module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params
import Mathlib.Data.Int.GCD

/-! # Clearing estimate for small determinants -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

namespace Droplet

theorem tighten {b c k n : ℕ} (hc : 0 < c) (hs : c ≤ 2 ^ n) (hd : c ∣ b ^ k) :
    c ∣ b ^ n := by
  induction n generalizing c with
  | zero =>
    rw [pow_zero] at *
    exact dvd_of_eq (by omega)
  | succ n ih =>
    rw [pow_succ] at *
    let g := c.gcd b
    by_cases h : c.Coprime b
    · rw [(h.pow_right k).eq_one_of_dvd hd]
      exact one_dvd _
    have hg : 2 ≤ g := by
      have h₁ : g ≠ 1 := h
      have h₂ : 0 < g := Nat.gcd_pos_of_pos_left _ hc
      omega
    have hj : c / g * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hp : 0 < c / g := Nat.pos_of_mul_pos_right (hj.symm ▸ hc)
    have hu : c / g * 2 ≤ 2 ^ n * 2 :=
      (Nat.mul_le_mul_left _ hg).trans (hj.le.trans hs)
    have hv := ih hp (by omega) ((dvd_of_mul_right_eq _ hj).trans hd)
    exact hj ▸ mul_dvd_mul hv (Nat.gcd_dvd_right c b)

theorem det_bezout {k n b : ℕ} (a : ℤ) (ha : a ≠ 0)
    (hs : a.natAbs ≤ 2 ^ n) :
    ∃ c x y : ℤ, 0 < c ∧ c ∣ (b : ℤ) ^ n ∧ a * x = c + b ^ k * y := by
  let d : ℤ := b ^ k
  let g := a.gcd d
  have ha' : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ ha'
  have hd : g ∣ b ^ k := by
    simpa [d] using (show g ∣ d.natAbs from Nat.gcd_dvd_right ..)
  have hb : g ≤ a.natAbs := Nat.le_of_dvd ha' (Nat.gcd_dvd_left ..)
  refine ⟨g, a.gcdA d, -a.gcdB d, by exact_mod_cast hp, ?_, ?_⟩
  · exact_mod_cast tighten hp (hb.trans hs) hd
  · rw [mul_neg]
    exact (eq_sub_iff_add_eq.mpr (Int.gcd_eq_gcd_ab a d).symm)

open Scale Filter

theorem finite_clear (n : ℕ) {a : ℤ} (ha : a ≠ 0) (hs : a.natAbs ≤ 2 ^ roof n) :
    ∃ c x y : ℤ, 0 < c ∧ c ∣ dg n ∧ a * x = c + mg n * y := by
  simpa [mg, dg, pow_mul] using
    det_bezout (k := roof n * (n + 1)) (b := (roof n).factorial) a ha hs

theorem clear_scalar (a : ℕ → ℤ)
    (h : ∀ᶠ n in uf.f, a n ≠ 0 ∧ (a n).natAbs ≤ 2 ^ roof n) :
    ∃ c x y : HZ, Den c ∧ uf.cls a * x = c + M * y := by
  choose! c x y w using
    fun (n) (hn : a n ≠ 0 ∧ (a n).natAbs ≤ 2 ^ roof n) => finite_clear n hn.1 hn.2
  refine ⟨uf.cls c, uf.cls x, uf.cls y, den_D.of_dvd ?_ ?_, ?_⟩
  · ultra
    exact h.mono fun n hn => (w n hn).1
  · exact (cls_dvd ..).mpr (h.mono fun n hn => (w n hn).2.1)
  · unfold M
    ultra
    exact h.mono fun n hn => (w n hn).2.2

end Droplet
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
