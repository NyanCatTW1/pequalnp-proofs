import Mathlib
import PEqualNP.Defs
open Asymptotics Filter Nat

namespace PEqualNP.Outside.L_clb_434_aux

theorem master1 (k : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n+1)^k ≤ 2^n := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (show (1:ℝ) < 2 by norm_num)
  rw [isLittleO_iff] at h
  have h1 := h (show (0:ℝ) < (1/2:ℝ) by norm_num)
  rw [eventually_atTop] at h1
  obtain ⟨N, hN⟩ := h1
  refine ⟨N + 1, fun n hn => ?_⟩
  have h2 := hN (n+1) (by omega)
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^(n+1))] at h2
  have h2' : (↑(n+1):ℝ)^k ≤ 1/2 * (2:ℝ)^(n+1) := le_trans (le_abs_self _) h2
  have hrw : (1/2:ℝ) * (2:ℝ)^(n+1) = (2:ℝ)^n := by
    rw [pow_succ]; ring
  rw [hrw] at h2'
  exact_mod_cast h2'

theorem absorb (C k : ℕ) : ∃ N : ℕ, ∀ E : ℕ, N ≤ E → C * (E+1)^k ≤ 2^E := by
  obtain ⟨N, hN⟩ := master1 (k + (Nat.log 2 C + 1))
  refine ⟨N + 1, fun E hE => ?_⟩
  have hC : C < 2^(Nat.log 2 C + 1) := lt_pow_succ_log_self (by norm_num) C
  have hpow2 : 2^(Nat.log 2 C + 1) ≤ (E+1)^(Nat.log 2 C + 1) :=
    Nat.pow_le_pow_left (by omega) _
  calc C * (E+1)^k ≤ 2^(Nat.log 2 C + 1) * (E+1)^k := Nat.mul_le_mul (le_of_lt hC) (le_refl _)
    _ ≤ (E+1)^(Nat.log 2 C + 1) * (E+1)^k := Nat.mul_le_mul hpow2 (le_refl _)
    _ = (E+1)^k * (E+1)^(Nat.log 2 C + 1) := Nat.mul_comm _ _
    _ = (E+1)^(k + (Nat.log 2 C + 1)) := (pow_add _ _ _).symm
    _ ≤ 2^E := hN E (by omega)

end PEqualNP.Outside.L_clb_434_aux

theorem PEqualNP.Outside.L_clb_434 : (
  ∀ d c : ℕ, 3 ≤ d → ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q →
    let m := q
    let T := (2 * d - 3) * Nat.log 2 q - 1
    let L := 2 ^ T
    let r := 3 * d * (Nat.log 2 q + 1)
    let t := 4 * d - 1
    let s := 4 * d * ((2 * d - 1) * (4 * d - 3)) + 2 * r
    let M := d * s + 2 * d + 1
    let l := Nat.sqrt (Nat.log 2 q)
    let k := s + l * (l - 1)
    (q ^ d) ^ c + T + 3 < (q / (16 * k * l ^ 4 * (Nat.log 2 q + 1) ^ 2)) ^ l
  ) := by
  intro d c hd
  set C0 := 4*d*((2*d-1)*(4*d-3)) with hC0
  set B := C0 + 6*d + 1 with hB
  set u := Nat.log 2 (16*B) + 1 with hu
  obtain ⟨N1, hN1⟩ := PEqualNP.Outside.L_clb_434_aux.absorb (2*d+2) 1
  obtain ⟨N2, hN2⟩ := PEqualNP.Outside.L_clb_434_aux.master1 (2*(u+5))
  refine ⟨2^((4*(d*c+1))*(4*(d*c+1)) + 2*N2 + N1 + 5), ?_⟩
  intro q hq
  dsimp only
  rw [← pow_mul]
  set E := Nat.log 2 q with hEdef
  set l := Nat.sqrt E with hldef
  have hEbig : (4*(d*c+1))*(4*(d*c+1)) + 2*N2 + N1 + 5 ≤ E :=
    le_log_of_pow_le (by norm_num) hq
  have hE5 : 5 ≤ E := by omega
  have hqpos : 0 < q := by
    have h2 : 2^E ≤ q := pow_log_le_self 2 (by
      have hbig : 0 < 2^((4*(d*c+1))*(4*(d*c+1)) + 2*N2 + N1 + 5) := by positivity
      omega)
    have h1 : (0:ℕ) < 2^E := by positivity
    omega
  have hpq : 2^E ≤ q := pow_log_le_self 2 (by omega)
  have hplt : q < 2^(E+1) := lt_pow_succ_log_self (by norm_num) q
  have hlbig : 4*(d*c+1) ≤ l := by
    have h1 : (4*(d*c+1))*(4*(d*c+1)) ≤ E := by omega
    exact Nat.le_sqrt.mpr h1
  have hs2 : l^2 ≤ E := Nat.sqrt_le' E
  have hq2 : 2 ≤ q := by
    have ht : (2:ℕ)^1 ≤ 2^E := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

  have hTpos : 1 ≤ (2*d-3)*E := by
    have g1 : 1 ≤ 2*d-3 := by omega
    calc 1 = 1*1 := (one_mul 1).symm
      _ ≤ (2*d-3)*E := Nat.mul_le_mul g1 (by omega)
  have hlin : (2*d-3)*E + 4 ≤ 2^E := by
    have hN1' := hN1 E (by omega)
    rw [pow_one] at hN1'
    have s1 : (2*d-3)*E ≤ (2*d+2)*E := Nat.mul_le_mul (by omega) (le_refl E)
    have s4 : (2*d+2)*E + (2*d+2) = (2*d+2)*(E+1) := by ring
    omega
  have hstep2 : q^(d*c) + ((2*d-3)*E - 1) + 3 < q^(d*c+1) := by
    have hqcpos : 0 < q^(d*c) := by positivity
    rw [pow_succ]
    have hexp : q^(d*c)*q = q^(d*c)*(q-1) + q^(d*c) := by
      have hq1 : 1 ≤ q := by omega
      have hqq : q - 1 + 1 = q := Nat.sub_add_cancel hq1
      calc q^(d*c)*q = q^(d*c)*((q-1)+1) := by rw [hqq]
        _ = q^(d*c)*(q-1) + q^(d*c)*1 := by rw [mul_add]
        _ = q^(d*c)*(q-1) + q^(d*c) := by rw [mul_one]
    rw [hexp]
    have hstep2a : (2*d-3)*E - 1 + 3 < q^(d*c)*(q-1) := by
      have hqdc1 : q - 1 ≤ q^(d*c)*(q-1) := by
        calc q - 1 = 1*(q-1) := (one_mul _).symm
          _ ≤ q^(d*c)*(q-1) := Nat.mul_le_mul (by omega) (le_refl _)
      have hT3 : (2*d-3)*E - 1 + 3 = (2*d-3)*E + 2 := by omega
      rw [hT3]
      omega
    omega

  have hll : l*(l-1) ≤ E := by
    calc l*(l-1) ≤ l*l := Nat.mul_le_mul (le_refl l) (Nat.sub_le l 1)
      _ = l^2 := by rw [pow_two]
      _ ≤ E := hs2
  have hkbound : C0 + 2*(3*d*(E+1)) + l*(l-1) ≤ B*(E+1) := by
    have e1 : C0 ≤ C0*(E+1) := by
      calc C0 = C0*1 := (mul_one C0).symm
        _ ≤ C0*(E+1) := Nat.mul_le_mul (le_refl C0) (by omega)
    have hllt : l*(l-1) ≤ E+1 := by omega
    have hrhs : B*(E+1) = C0*(E+1) + 2*(3*d*(E+1)) + (E+1) := by
      rw [hB]; ring
    rw [hrhs]
    have hC0eq : C0 = 4*d*((2*d-1)*(4*d-3)) := hC0
    omega
  have hl4 : l^4 ≤ (E+1)^2 := by
    have h1 : l^4 = (l^2)^2 := by ring
    have h2 : (l^2)^2 ≤ E^2 := Nat.pow_le_pow_left hs2 _
    have h3 : E^2 ≤ (E+1)^2 := Nat.pow_le_pow_left (by omega) _
    rw [h1]
    exact h2.trans h3
  have h16B : 16*B ≤ (E+1)^u := by
    have h1 : 16*B < 2^u := lt_pow_succ_log_self (by norm_num) (16*B)
    have h2 : 2^u ≤ (E+1)^u := Nat.pow_le_pow_left (by omega) _
    exact (le_of_lt h1).trans h2
  have hA' : 16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2 ≤ (E+1)^(u+5) := by
    have st1 : 16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2 ≤
        16*(B*(E+1))*(E+1)^2*(E+1)^2 := by
      apply Nat.mul_le_mul
      · apply Nat.mul_le_mul
        · exact Nat.mul_le_mul (le_refl 16) hkbound
        · exact hl4
      · exact le_refl _
    have st2 : 16*(B*(E+1))*(E+1)^2*(E+1)^2 = (16*B)*((E+1)*(E+1)^2*(E+1)^2) := by ring
    have st3 : (E+1)*(E+1)^2*(E+1)^2 = (E+1)^5 := by ring
    calc 16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2 ≤ 16*(B*(E+1))*(E+1)^2*(E+1)^2 := st1
      _ = (16*B)*((E+1)*(E+1)^2*(E+1)^2) := st2
      _ = (16*B)*(E+1)^5 := by rw [st3]
      _ ≤ (E+1)^u*(E+1)^5 := Nat.mul_le_mul h16B (le_refl _)
      _ = (E+1)^(u+5) := by rw [← pow_add]
  have hpoly : (E+1)^(u+5) ≤ 2^(E/2) := by
    have hb1 : E+1 ≤ 2*(E/2+1) := by omega
    have hb4 : 2^(u+5) ≤ (E/2+1)^(u+5) := Nat.pow_le_pow_left (by omega) _
    have hb6 : (E/2+1)^(2*(u+5)) ≤ 2^(E/2) := hN2 (E/2) (by omega)
    calc (E+1)^(u+5) ≤ (2*(E/2+1))^(u+5) := Nat.pow_le_pow_left hb1 _
      _ = 2^(u+5)*(E/2+1)^(u+5) := mul_pow _ _ _
      _ ≤ (E/2+1)^(u+5)*(E/2+1)^(u+5) := Nat.mul_le_mul hb4 (le_refl _)
      _ = (E/2+1)^(2*(u+5)) := by
          rw [← pow_add]; ring_nf
      _ ≤ 2^(E/2) := hb6

  have hlpos : 1 ≤ l := by
    have : 4*(d*c+1) ≥ 4 := by omega
    omega
  have hkpos : 1 ≤ C0 + 2*(3*d*(E+1)) + l*(l-1) := by
    have h1 : l - 1 ≥ 1 := by omega
    have h2 : 1*1 ≤ l*(l-1) := Nat.mul_le_mul hlpos h1
    omega
  have hApos : 0 < 16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2 := by
    have p1 : 0 < 16 := by norm_num
    have p2 : 0 < C0 + 2*(3*d*(E+1)) + l*(l-1) := by omega
    have p3 : 0 < l^4 := by positivity
    have p4 : 0 < (E+1)^2 := by positivity
    positivity

  have hdiv : 2^(E/2) ≤ q / (16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2) := by
    apply (Nat.le_div_iff_mul_le hApos).mpr
    have m1 : 16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2 ≤ 2^(E/2) := hA'.trans hpoly
    have m2 : 2^(E/2) * (16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2) ≤ 2^(E/2) * 2^(E/2) :=
      Nat.mul_le_mul (le_refl _) m1
    have m3 : 2^(E/2) * 2^(E/2) = 2^(E/2 + E/2) := (pow_add 2 (E/2) (E/2)).symm
    have m4 : E/2 + E/2 ≤ E := by omega
    have m5 : 2^(E/2 + E/2) ≤ 2^E := Nat.pow_le_pow_right (by norm_num) m4
    calc 2^(E/2) * (16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2) ≤ 2^(E/2) * 2^(E/2) := m2
      _ = 2^(E/2 + E/2) := m3
      _ ≤ 2^E := m5
      _ ≤ q := hpq

  have hfinal : q^(d*c+1) ≤ (q / (16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2))^l := by
    have f3 : (E+1)*(d*c+1) ≤ (E/2)*l := by
      calc (E+1)*(d*c+1) ≤ (4*(E/2))*(d*c+1) := Nat.mul_le_mul (by omega) (le_refl _)
        _ = (E/2)*(4*(d*c+1)) := by ring
        _ ≤ (E/2)*l := Nat.mul_le_mul (le_refl _) hlbig
    calc q^(d*c+1) ≤ (2^(E+1))^(d*c+1) := Nat.pow_le_pow_left (le_of_lt hplt) _
      _ = 2^((E+1)*(d*c+1)) := (pow_mul 2 (E+1) (d*c+1)).symm
      _ ≤ 2^((E/2)*l) := Nat.pow_le_pow_right (by norm_num) f3
      _ = (2^(E/2))^l := pow_mul 2 (E/2) l
      _ ≤ (q / (16*(C0 + 2*(3*d*(E+1)) + l*(l-1))*l^4*(E+1)^2))^l := Nat.pow_le_pow_left hdiv _
  exact Nat.lt_of_lt_of_le hstep2 hfinal

