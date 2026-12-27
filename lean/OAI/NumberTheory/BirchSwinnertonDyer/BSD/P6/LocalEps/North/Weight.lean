module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Branch
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Twist branch; shifts of the vertical disk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Brand
open scoped PowerSeries.WithPiTopology

variable {p : Nat.Primes}

abbrev On (b : Branch p) (n : ℤ) : Prop := ↑n = b

lemma exists_on (b : Branch p) (m : ℤ) : ∃ n, On b n ∧ m < n :=
  ⟨b.val + period p * (m.toNat + 1), by simp [On], by
    have := period_pos p
    have := mul_le_mul_of_nonneg_right (show 1 ≤ (period p : ℤ) by omega)
      (show 0 ≤ (m.toNat : ℤ) + 1 by omega)
    linarith [Int.self_le_toNat m]⟩

variable (p)

def G : ℚ_[p] := (γ p).val

lemma norm_G : ‖G p‖ = 1 := by
  exact PadicInt.isUnit_iff.mp (γ p).isUnit

lemma G_ne : G p ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_G]; simp)

abbrev ev (n : ℤ) : Λ p →+* ℚ_[p] :=
  (algebraMap _ _).comp (weight p n)

@[simp] lemma ev_C (n : ℤ) (a : ℤ_[p]) : ev p n (PowerSeries.C a) = (a : ℚ_[p]) := by
  change (weight p n _ : ℚ_[p]) = _
  rw [weight_C]

lemma continuous_ev (n : ℤ) : Continuous (ev p n) :=
  continuous_subtype_val.comp (continuous_weight p n)

lemma ev_X (n : ℤ) : ev p n PowerSeries.X = G p ^ n - 1 := by
  let f := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  rw [ev, RingHom.comp_apply, weight_X, map_sub, map_one]
  change (f (γ p ^ n)).val - 1 = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

lemma norm_ev (n : ℤ) {u : Λ p} (h : IsUnit u) : ‖ev p n u‖ = 1 :=
  PadicInt.isUnit_iff.mp (h.map (weight p n))

def tiny : ℝ := ‖(p : ℚ_[p])‖

lemma tiny_lt : tiny p < 1 := Padic.norm_p_lt_one

lemma norm_sub_G (n : ℤ) : ‖G p ^ n - 1‖ ≤ tiny p := by
  have h : red p 1 ((γ p ^ n).val - 1) = 0 := by
    rw [← principal_int]
    exact principal_small ..
  rw [← ev_X, ev, RingHom.comp_apply, weight_X]
  change ‖(γ p ^ n).val - 1‖ ≤ tiny p
  simpa [tiny, Padic.norm_p] using
    (red_eq_iff _ _ _).mp (show _ = red p 1 0 by rw [h,map_zero])

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]

def shift (n : ℤ) (w : R) : R := (G p ^ n) • (1+w) - 1

@[simp] lemma shift_zero (w : R) : shift p 0 w = w := by simp [shift]

lemma one_shift (n : ℤ) (w : R) :
    1 + shift p n w = (G p ^ n) • (1+w) := by simp [shift]

lemma shift_add (m n : ℤ) (w : R) :
    shift p (m+n) w = shift p m (shift p n w) := by
  rw [shift, shift, one_shift, zpow_add₀ (G_ne p), mul_smul]

lemma shift_map {S : Type*} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
    (f : R →ₐ[ℚ_[p]] S) (n : ℤ) (w : R) :
    f (shift p n w) = shift p n (f w) := by simp [shift]

variable [NormOneClass R] [IsUltrametricDist R]

lemma shift_le (n : ℤ) (w : R) : ‖shift p n w‖ ≤ max (tiny p) ‖w‖ := by
  rw [shift, smul_add, add_sub_right_comm, show G p ^ n • (1 : R) - 1 =
    (G p ^ n - 1) • (1 : R) by rw [sub_smul, one_smul]]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_smul, norm_one, mul_one, norm_smul, norm_zpow, norm_G, one_zpow, one_mul]
  exact max_le_max_right _ (norm_sub_G ..)

lemma shift_lt (n : ℤ) {w : R} (hw : ‖w‖ < 1) : ‖shift p n w‖ < 1 :=
  lt_of_le_of_lt (shift_le ..) (max_lt (tiny_lt _) hw)

lemma norm_shift (n : ℤ) {w : R} (hw : tiny p < ‖w‖) : ‖shift p n w‖ = ‖w‖ := by
  apply le_antisymm ((shift_le ..).trans (max_le hw.le le_rfl))
  have h := shift_le p (-n) (shift p n w)
  rw [← shift_add, neg_add_cancel, shift_zero] at h
  exact (le_max_iff.mp h).resolve_left hw.not_ge

def Solo (r : ℝ) : Prop :=
  ∀ (a b : ℚ_[p]) (i j : ℤ), a ≠ 0 → ‖a‖ * r ^ i = ‖b‖ * r ^ j → i = j

section Near

/-- Approximate equality up to a 1-unit (both arguments can be zero). -/
structure Near {F : Type*} [NormedField F] (ε : ℝ) (x y : F) : Prop where
  norm_eq : ‖x‖ = ‖y‖
  bound : ‖x - y‖ ≤ ε * ‖y‖

namespace Near

variable {F : Type*} [NormedField F] {ε : ℝ} {x y z : F}

lemma refl (h : 0 ≤ ε) (a : F) : Near ε a a := ⟨rfl, by simp; positivity⟩

lemma zero : Near ε (0 : F) 0 := ⟨rfl, by simp⟩

lemma eq_zero (h : Near ε x y) : x = 0 ↔ y = 0 := by
  rw [← norm_eq_zero, h.norm_eq, norm_eq_zero]

@[symm] lemma symm (h : Near ε x y) : Near ε y x :=
  ⟨h.norm_eq.symm, by rw [norm_sub_rev, h.norm_eq]; exact h.bound⟩

lemma mul_left (h : Near ε x y) (a : F) : Near ε (a*x) (a*y) :=
  ⟨by simp [h.norm_eq], by
    rw [← mul_sub, norm_mul, norm_mul, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left h.bound (norm_nonneg _)⟩

lemma mul_right (h : Near ε x y) (a : F) : Near ε (x*a) (y*a) := by
  simpa only [mul_comm a] using h.mul_left a

lemma inv (h : Near ε x y) : Near ε x⁻¹ y⁻¹ := by
  by_cases hx : x = 0
  · rw [h.eq_zero.mp hx, hx, inv_zero]; exact zero
  have hy := mt h.eq_zero.mpr hx
  convert (h.mul_left (x⁻¹ * y⁻¹)).symm using 1 <;> field_simp

variable [IsUltrametricDist F]

lemma of_bound (he : ε < 1) (h : ‖x - y‖ ≤ ε * ‖y‖) : Near ε x y := by
  refine ⟨?_,h⟩
  by_cases hy : y = 0
  · subst y
    simp at h
    rw [h]
  have H : ‖x - y‖ < ‖y‖ :=
    lt_of_le_of_lt h (mul_lt_of_lt_one_left (norm_pos_iff.mpr hy) he)
  simpa [H.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm H.ne

lemma trans (h : Near ε x y) (k : Near ε y z) : Near ε x z := by
  refine ⟨h.norm_eq.trans k.norm_eq, ?_⟩
  rw [← sub_add_sub_cancel x y z]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (k.norm_eq ▸ h.bound) k.bound)

instance : Trans (@Near F _ ε) (@Near F _ ε) (@Near F _ ε) := ⟨trans⟩

lemma mul {x' y' : F} (h : Near ε x y) (k : Near ε x' y') : Near ε (x*x') (y*y') :=
  (h.mul_right _).trans (k.mul_left _)

lemma div {x' y' : F} (h : Near ε x y) (k : Near ε x' y') : Near ε (x/x') (y/y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul k.inv

end Near

end Near

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
