import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131217

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun i => ⟨i.val, by have := i.2; omega⟩

theorem init_rel (x : Fin 6 → Bool) :
    Rel 6 8 emb (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  by_cases hw : w < 6
  · have e1 : wmap 6 8 emb w = w := by
      simp only [wmap, dif_pos hw]
      rfl
    rw [e1, List.getD_append _ _ _ _ (by simp [hw])]
  · have e1 : wmap 6 8 emb w = w + 2 := by
      simp only [wmap, dif_neg hw]
      omega
    rw [e1, List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem notCount_rel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro g _
  rfl

theorem fanin_rel (C : Circuit) (fan : FanInTwo C) :
    FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  unfold relabel at hg
  simp only [List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  have base := fan g0 hg0
  constructor
  · exact base.1
  · simp only [relGate, List.length_map]
    exact base.2

def x3 : Fin 6 → Bool := fun i => decide (i.val = 0 ∨ i.val = 1)
def x35 : Fin 6 → Bool := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 5)
def x39 : Fin 6 → Bool := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 5)
def x47 : Fin 6 → Bool := fun i => decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 5)

theorem bridge (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb C.output) false
      = C.eval (List.ofFn x) := by
  have rf := rel_fold 6 8 emb C.gates _ _ (init_rel x)
  have key := rf.2.2 C.output
  unfold Circuit.wires Circuit.eval relabel
  exact key

theorem mainthm : ∀ C : Circuit, FanInTwo C →
    (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (8641972007730872200 : Nat).testBit (tableIndex x)) →
    2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hev
  set C' := relabel 6 8 emb C with hC'
  have fan' : FanInTwo C' := fanin_rel C fan
  have hnot : PEqualNP.NotBracket.notCount C' = PEqualNP.NotBracket.notCount C := notCount_rel C
  obtain ⟨h, hmono, hbound, hnofall⟩ := PEqualNP.MarkedInversionRank.circuit_rank C' fan'

  have v3 : (C'.wires (List.ofFn x3 ++ [false,true])).getD (wmap 6 8 emb C.output) false = true := by
    rw [bridge C x3, hev x3]
    decide +kernel
  have v35 : (C'.wires (List.ofFn x35 ++ [false,true])).getD (wmap 6 8 emb C.output) false = false := by
    rw [bridge C x35, hev x35]
    decide +kernel
  have v39 : (C'.wires (List.ofFn x39 ++ [false,true])).getD (wmap 6 8 emb C.output) false = true := by
    rw [bridge C x39, hev x39]
    decide +kernel
  have v47 : (C'.wires (List.ofFn x47 ++ [false,true])).getD (wmap 6 8 emb C.output) false = false := by
    rw [bridge C x47, hev x47]
    decide +kernel

  have le1 : x3 ≤ x35 := by decide +kernel
  have le2 : x35 ≤ x39 := by decide +kernel
  have le3 : x39 ≤ x47 := by decide +kernel

  have lt1 : h x3 < h x35 := by
    have le := hmono le1
    have ne : h x3 ≠ h x35 := by
      intro heq
      have nf := hnofall x3 x35 le1 heq (wmap 6 8 emb C.output) v3
      rw [v35] at nf
      exact Bool.noConfusion nf
    omega
  have lt2 : h x39 < h x47 := by
    have le := hmono le3
    have ne : h x39 ≠ h x47 := by
      intro heq
      have nf := hnofall x39 x47 le3 heq (wmap 6 8 emb C.output) v39
      rw [v47] at nf
      exact Bool.noConfusion nf
    omega
  have lemid : h x35 ≤ h x39 := hmono le2
  have h2 : 2 ≤ h x47 := by omega
  have hb := hbound x47
  have hk : 1 < PEqualNP.NotBracket.notCount C' := by
    by_contra hc
    push_neg at hc
    have pw : (2:ℕ) ^ PEqualNP.NotBracket.notCount C' ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by norm_num) hc
    simp at pw
    omega
  rw [← hnot]
  omega

end PEqualNP.Outside.L_meta_131217

theorem PEqualNP.Outside.L_meta_131217 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (8641972007730872200 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  PEqualNP.Outside.L_meta_131217.mainthm
