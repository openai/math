module

public import OAI.NumberTheory.Beal.Jets.PrismLift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith.Local

/-- Base-prism data. -/
structure Fontaine (p : Nat.Primes) where
  A : Type
  [ring : CommRing A]
  [domain : IsDomain A]
  θ : A →+* ℂ_[p]
  norm_le (x) : ‖θ x‖ ≤ 1
  unit {x} : ‖θ x‖ = 1 → IsUnit x
  T : Submonoid A
  T_zero : 0 ∈ T
  T_dvd {x y} : x ∈ T → y ∈ T → ‖θ y‖ ≤ ‖θ x‖ → x ∣ y
  bracket : ℂ_[p] → A
  bracket_mem (x) : bracket x ∈ T
  bracket_spec {x} : ‖x‖ ≤ 1 → θ (bracket x) = x
  ker (x) : θ x = 0 → p.val - bracket p.val ∣ x
  frob (s : ℕ) : A ≃+* A
  frob_mem (s) {x} : x ∈ T → (frob s).symm x ∈ T
  frob_teich (s) {x} : x ∈ T → frob s x = x ^ (p.val ^ s)

  lift (m : ℕ) {B : Type} [CommRing B] (hp : (p.val : B) = 0) (c : OC p →+* B) :
    ∃ f : A →+* WittVector p B, ∀ x ∈ T, ∃ z : OC p,
      f x = WittVector.teichmuller p (c z) ∧ θ x = (z : ℂ_[p]) ^ (p.val ^ m)
  hom_ext {B : Type} [CommRing B] (hp : IsNilpotent (p.val : B)) (f g : A →+* B) :
    (∀ x ∈ T, f x = g x) → f = g

namespace Fontaine

attribute [instance] ring domain

variable {p : Nat.Primes} (F : Fontaine p)

lemma T_zero_of {x} (h : x ∈ F.T) (hx : F.θ x = 0) : x = 0 :=
  zero_dvd_iff.mp <| F.T_dvd F.T_zero h (by simp [hx])

@[simp] lemma bracket_zero : F.bracket 0 = 0 :=
  F.T_zero_of (F.bracket_mem _) (F.bracket_spec (by simp))

def atShift (s) := F.θ.comp (F.frob s).toRingHom

lemma atShift_apply (s x) : F.atShift s x = F.θ (F.frob s x) := rfl

lemma norm_atShift_le (s x) : ‖F.atShift s x‖ ≤ 1 := F.norm_le _

lemma unit_atShift {s x} (h : ‖F.atShift s x‖ = 1) : IsUnit x := by
  rw [atShift_apply] at h
  simpa using (F.unit h).map (F.frob s).symm

lemma atShift_T (s) {x} (hx : x ∈ F.T) : F.atShift s x = F.θ x ^ (p.val ^ s) := by
  rw [atShift_apply, F.frob_teich s hx, map_pow]

lemma atShift_T_ne (s) {x} (hx : x ∈ F.T) (hne : x ≠ 0) : F.atShift s x ≠ 0 := by
  rw [F.atShift_T s hx]
  exact pow_ne_zero _ (mt (F.T_zero_of hx) hne)

lemma atShift_add_T (s n) {x} (hx : x ∈ F.T) :
    F.atShift (s+n) x = F.atShift s x ^ (p.val ^ n) := by
  rw [F.atShift_T _ hx, F.atShift_T _ hx, pow_add, pow_mul]

def br (s) (x) := (F.frob s).symm (F.bracket x)

lemma br_mem (s x) : F.br s x ∈ F.T := F.frob_mem s (F.bracket_mem _)

@[simp] lemma frob_br (s x) : F.frob s (F.br s x) = F.bracket x :=
  (F.frob s).apply_symm_apply _

lemma br_spec (s) {x} (hx : ‖x‖ ≤ 1) : F.atShift s (F.br s x) = x := by
  rw [atShift_apply, frob_br, F.bracket_spec hx]

lemma br_succ (s) {x} (hx : ‖x‖ ≤ 1) : F.atShift (s+1) (F.br s x) = x ^ p.val := by
  rw [F.atShift_add_T _ _ (F.br_mem ..), F.br_spec _ hx, pow_one]

def param := p.val - F.bracket p.val

@[simp] lemma θ_param : F.θ F.param = 0 := by
  rw [param, map_sub, map_natCast, F.bracket_spec (norm_p_lt_one _ _).le, sub_self]

def ξ (s) := p.val - F.br s p.val

@[simp] lemma frob_ξ (s) : F.frob s (F.ξ s) = F.param := by simp [ξ, param]

@[simp] lemma atShift_ξ (s) : F.atShift s (F.ξ s) = 0 := by simp [atShift_apply]

lemma dvd_of_atShift {s x} (hx : F.atShift s x = 0) : F.ξ s ∣ x := by
  have h : F.param ∣ F.frob s x := F.ker _ hx
  rw [← F.frob_ξ s] at h
  simpa only [RingEquiv.symm_apply_apply] using map_dvd (F.frob s).symm h

lemma norm_sub_of_lt {x y : ℂ_[p]} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  have : ‖-y‖ < ‖x‖ := by simpa
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne',
    max_eq_left this.le]

lemma normP_pos (p : Nat.Primes) : 0 < ‖(p.val : ℂ_[p])‖ := by
  exact norm_pos_iff.mpr (by exact_mod_cast p.prop.ne_zero)

lemma normP_pow_lt {k} (hk : 1 < k) :
    ‖(p.val : ℂ_[p]) ^ k‖ < ‖(p.val : ℂ_[p])‖ := by
  simpa only [norm_pow, pow_one] using
    pow_lt_pow_right_of_lt_one₀ (normP_pos p) (norm_p_lt_one _ _) hk

lemma norm_succ_ξ (s) : ‖F.atShift (s+1) (F.ξ s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [ξ, map_sub, map_natCast, F.br_succ _ (norm_p_lt_one _ _).le]
  exact norm_sub_of_lt (normP_pow_lt p.prop.one_lt)

lemma atShift_ξ_ne {s t} (hne : t ≠ s) : F.atShift t (F.ξ s) ≠ 0 := by
  rw [ξ, map_sub, map_natCast, sub_ne_zero, ne_comm]
  intro ht
  have hs := F.br_spec s (norm_p_lt_one p _).le
  have H {x} (hx : x ∈ F.T) {i j} (h : i < j)
      (hi : F.atShift i x = p.val) (hj : F.atShift j x = p.val) : False := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [F.atShift_add_T _ _ hx, hi] at hj
    exact (normP_pow_lt (one_lt_pow₀ p.prop.one_lt (by omega))).ne (congrArg norm hj)
  rcases hne.lt_or_gt with h|h
  · exact H (F.br_mem ..) h ht hs
  · exact H (F.br_mem ..) h hs ht

lemma ξ_ne (s) : F.ξ s ≠ 0 := fun h =>
  F.atShift_ξ_ne (Nat.succ_ne_self s) (by rw [h, map_zero])

lemma param_ne : F.param ≠ 0 := by
  rw [← F.frob_ξ 0]
  exact (map_ne_zero_iff _ (F.frob _).injective).mpr (F.ξ_ne _)

end Fontaine
end OAI.NumberTheory.Beal.Jets
