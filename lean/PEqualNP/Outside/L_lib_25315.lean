import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25315

open PEqualNP.UniformTemplate

theorem foldl_len (n r m : ℕ) (rules : List Rule) (p init : List ℕ) :
    (rules.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) init).length =
      init.length + rules.length := by
  induction rules generalizing init with
  | nil => simp
  | cons rl rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    have h1 : (init ++ [evalRule n r m p init rl]).length = init.length + 1 := by simp
    omega

theorem getRel_append_left (l1 l2 : List ℕ) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ l1.length) :
    getRel (l1 ++ l2) i = getRel l1 i := by
  unfold getRel
  rw [List.getD_append l1 l2 0 (i - 1) (by omega)]

theorem getRel_boundary (l1 : List ℕ) (x : ℕ) (l2 : List ℕ) :
    getRel (l1 ++ x :: l2) (l1.length + 1) = x := by
  unfold getRel
  have hidx : l1.length + 1 - 1 = l1.length := by omega
  rw [hidx, List.getD_append_right l1 (x :: l2) 0 l1.length (Nat.le_refl _)]
  simp

theorem getRel_foldl (n r m : ℕ) (rules : List Rule) (p init : List ℕ) (k : ℕ)
    (h1 : 1 ≤ k) (hk : k ≤ init.length) :
    getRel (rules.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) init) k =
      getRel init k := by
  induction rules generalizing init with
  | nil => rfl
  | cons rl rest ih =>
    simp only [List.foldl_cons]
    have hlen : k ≤ (init ++ [evalRule n r m p init rl]).length := by
      simp; omega
    rw [ih (init ++ [evalRule n r m p init rl]) hlen]
    exact getRel_append_left init [evalRule n r m p init rl] k h1 hk

theorem round_split (n r m : ℕ) (A : List Rule) (x : Rule) (B : List Rule) (p : List ℕ) :
    UniformTemplate.round n r m (A ++ (x :: B)) p =
      B.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl])
        ((UniformTemplate.round n r m A p) ++ [evalRule n r m p (UniformTemplate.round n r m A p) x]) := by
  unfold UniformTemplate.round
  rw [List.foldl_append]
  rfl

theorem ex_eval (n r m : ℕ) (prv cur : List ℕ) (a i : ℕ) :
    evalRule n r m prv cur (Rule.ex a i) =
      maskOf (n ^ r) fun t => (List.range n).any fun v =>
        Nat.testBit (getRel cur i) (setDig n t a v) := rfl

end PEqualNP.Outside.L_lib_25315

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_25315 in
theorem PEqualNP.Outside.L_lib_25315 : ∀ (n r m : ℕ) (A B C D : List PEqualNP.UniformTemplate.Rule) (p q : List ℕ) (a i j : ℕ),
  1 ≤ i → i ≤ A.length → 1 ≤ j → j ≤ C.length →
  let sT : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.ex a i :: B)) p
  let sC : List ℕ := PEqualNP.UniformTemplate.round n r m (C ++ (PEqualNP.UniformTemplate.Rule.ex a j :: D)) q
  PEqualNP.UniformTemplate.getRel sC j = PEqualNP.UniformTemplate.getRel sT i →
  PEqualNP.UniformTemplate.getRel sC (C.length + 1) = PEqualNP.UniformTemplate.getRel sT (A.length + 1) := by
  intro n r m A B C D p q a i j hi1 hiA hj1 hjC sT sC hh

  have hsT : sT = UniformTemplate.round n r m (A ++ (Rule.ex a i :: B)) p := rfl
  have hsC : sC = UniformTemplate.round n r m (C ++ (Rule.ex a j :: D)) q := rfl
  rw [hsT] at hh ⊢; rw [hsC] at hh ⊢

  rw [round_split n r m A (Rule.ex a i) B p] at hh ⊢
  rw [round_split n r m C (Rule.ex a j) D q] at hh ⊢

  have hlenA : (UniformTemplate.round n r m A p).length = A.length := by
    have h := foldl_len n r m A p []
    simp at h
    exact h
  have hlenC : (UniformTemplate.round n r m C q).length = C.length := by
    have h := foldl_len n r m C q []
    simp at h
    exact h

  set sA := UniformTemplate.round n r m A p with hsA
  set sCp := UniformTemplate.round n r m C q with hsCp
  set xT := evalRule n r m p sA (Rule.ex a i) with hxT
  set xC := evalRule n r m q sCp (Rule.ex a j) with hxC

  have hinitT_len : A.length + 1 ≤ (sA ++ [xT]).length := by
    simp [List.length_append]; omega
  have hiT : i ≤ (sA ++ [xT]).length := by simp [List.length_append]; omega
  have hT_i : getRel (B.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) (sA ++ [xT])) i = getRel sA i := by
    rw [getRel_foldl n r m B p (sA ++ [xT]) i hi1 hiT]
    exact getRel_append_left sA [xT] i hi1 (by omega)
  have hT_out : getRel (B.foldl (fun cur rl => cur ++ [evalRule n r m p cur rl]) (sA ++ [xT])) (A.length + 1) = xT := by
    have h1 : 1 ≤ A.length + 1 := by omega
    rw [getRel_foldl n r m B p (sA ++ [xT]) (A.length + 1) h1 hinitT_len]
    have hsAlen : sA.length = A.length := hlenA
    have hbnd : getRel (sA ++ [xT]) (sA.length + 1) = xT := getRel_boundary sA xT []
    rw [← hsAlen]
    exact hbnd

  have hinitC_len : C.length + 1 ≤ (sCp ++ [xC]).length := by
    simp [List.length_append]; omega
  have hjC2 : j ≤ (sCp ++ [xC]).length := by simp [List.length_append]; omega
  have hC_j : getRel (D.foldl (fun cur rl => cur ++ [evalRule n r m q cur rl]) (sCp ++ [xC])) j = getRel sCp j := by
    rw [getRel_foldl n r m D q (sCp ++ [xC]) j hj1 hjC2]
    exact getRel_append_left sCp [xC] j hj1 (by omega)
  have hC_out : getRel (D.foldl (fun cur rl => cur ++ [evalRule n r m q cur rl]) (sCp ++ [xC])) (C.length + 1) = xC := by
    have h1 : 1 ≤ C.length + 1 := by omega
    rw [getRel_foldl n r m D q (sCp ++ [xC]) (C.length + 1) h1 hinitC_len]
    have hsClen : sCp.length = C.length := hlenC
    have hbnd : getRel (sCp ++ [xC]) (sCp.length + 1) = xC := getRel_boundary sCp xC []
    rw [← hsClen]
    exact hbnd

  rw [hT_i, hC_j] at hh

  have hexT : xT = maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit (getRel sA i) (setDig n t a v) := ex_eval n r m p sA a i
  have hexC : xC = maskOf (n ^ r) fun t => (List.range n).any fun v => Nat.testBit (getRel sCp j) (setDig n t a v) := ex_eval n r m q sCp a j
  rw [hT_out, hC_out, hexT, hexC]

  rw [← hh]
