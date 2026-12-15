module

public import OAI.NumberTheory.Beal.Jets.FontaineBase
public import Mathlib.Algebra.DualNumber
import OAI.NumberTheory.Transcendence.Shared.Smooth

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open DualNumber TrivSqZeroExt

section

variable {K : Type} [Field K] [CharZero K] {S : Type} [CommRing S]

private lemma dual_sq_zero (f : S →+* K) (u : S)
    (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) (hsq : u^2 = 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  have := OAI.NumberTheory.Transcendence.formallySmooth_charZero ℚ K
  have : Algebra.FormallySmooth ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have : Algebra.FormallySmooth ℤ K := .comp ℤ ℚ K
  have nil : IsNilpotent (RingHom.ker f.toIntAlgHom) := by
    have : RingHom.ker f.toIntAlgHom = Ideal.span {u} := by
      ext x
      exact (ker x).trans Ideal.mem_span_singleton.symm
    exact ⟨2, by rw [this, Ideal.span_singleton_pow, hsq, Ideal.span_singleton_eq_bot.mpr rfl]; rfl⟩
  let a := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℤ K) f.toIntAlgHom surj nil
  have ha x : f (a x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ℤ K) f.toIntAlgHom surj nil x
  let b := DualNumber.lift ⟨(a,-u), by simpa [sq] using hsq, fun _ => Commute.all ..⟩
  have hb (x : K[ε]) : b x = a (fst x) + a (snd x) * -u := rfl
  have hf x : f (b x) = fst x := by simp [hb, ha, (ker _).mpr dvd_rfl]
  have lift x : u ∣ x - a (f x) := (ker _).mp (by simp [ha])
  have bij : Function.Bijective b := by
    constructor
    · refine (injective_iff_map_eq_zero b).mpr ?_
      intro x hx
      have h : fst x = 0 := by rw [← hf, hx, map_zero]
      refine TrivSqZeroExt.ext h ?_
      change snd x = 0
      by_contra hn
      rw [hb, h, map_zero, zero_add] at hx
      exact neg_ne_zero.mpr hu (((isUnit_iff_ne_zero.mpr hn).map a).mul_right_eq_zero.mp hx)
    · intro x
      obtain ⟨y,hy⟩ := lift x
      obtain ⟨z,hz⟩ := lift y
      refine ⟨⟨f x, -f y⟩, (hb _).trans ?_⟩
      change a (f x) + a (-f y) * -u = x
      rw [map_neg]
      linear_combination -hy - u * hz - z * hsq
  let e := AlgEquiv.ofBijective b bij
  refine ⟨e.symm.toRingEquiv.toRingHom, fun x => ?_, ?_⟩
  · exact (hf (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
  · have : e.symm u = ⟨0,-1⟩ := e.symm_apply_eq.mpr
      ((hb ⟨0,-1⟩).trans (show a 0 + a (-1) * -u = u from by simp)).symm
    exact congrArg snd this

private lemma dual_surj [IsDomain S] (f : S →+* K) (u : S)
    (surj : Function.Surjective f)
    (ker : ∀ x, f x = 0 ↔ u ∣ x) (hu : u ≠ 0) :
    ∃ g : S →+* K[ε], (∀ x, fst (g x) = f x) ∧ snd (g u) = -1 := by
  have h0 := (ker _).mpr dvd_rfl
  let q := Ideal.Quotient.mk (Ideal.span {u^2})
  let f' := Ideal.Quotient.lift (Ideal.span {u^2}) f
    (by
      intro x hx
      exact (ker x).mpr ((dvd_pow_self _ two_ne_zero).trans (Ideal.mem_span_singleton.mp hx)))
  have hne : q u ≠ 0 := by
    intro h
    unfold q at h
    rw [Ideal.Quotient.eq_zero_iff_dvd] at h
    obtain ⟨x,hx⟩ := h
    have : 1 = u*x := mul_left_cancel₀ hu (by linear_combination hx)
    have := congrArg f this
    simp [h0] at this
  have hk y : f' y = 0 ↔ q u ∣ y := by
    constructor
    · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact fun h => map_dvd q ((ker x).mp h)
    · rintro ⟨z,rfl⟩
      rw [map_mul, show f' (q u) = 0 from h0, zero_mul]
  have hsq : q u ^ 2 = 0 := by
    unfold q
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]
  obtain ⟨g,hg,hgu⟩ := dual_sq_zero f' (q u)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ surj) hk hne hsq
  exact ⟨g.comp q, fun x => hg (q x), hgu⟩

end

variable {p : Nat.Primes} (F : Fontaine p)

lemma exists_dual :
    ∃ g : F.A →+* DualNumber ℂ_[p], (∀ x, fst (g x) = F.θ x) ∧ snd (g F.param) = -1 := by
  let P := RingHom.ker F.θ
  have : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let i := algebraMap F.A L
  have hu (y : P.primeCompl) : IsUnit (F.θ y) := isUnit_iff_ne_zero.mpr y.property
  let f : L →+* ℂ_[p] := IsLocalization.lift hu
  have hf x : f (i x) = F.θ x := IsLocalization.lift_eq hu x
  have surj : Function.Surjective f := by
    refine (IsLocalization.lift_surjective_iff hu).mpr (fun x => ?_)
    by_cases hx : ‖x‖ ≤ 1
    · exact ⟨(F.bracket x,1), by simp [F.bracket_spec hx]⟩
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have he : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp hx).le)
    have : F.θ (F.bracket x⁻¹) ≠ 0 := he.symm ▸ inv_ne_zero hn
    exact ⟨(1, ⟨F.bracket x⁻¹, this⟩), by simp [he,hn]⟩
  have hk x : f x = 0 ↔ i F.param ∣ x := by
    have h : (RingHom.ker f).under F.A = Ideal.span {F.param} := by
      ext y
      rw [Ideal.mem_span_singleton]
      change f (i y) = 0 ↔ _
      rw [hf]
      refine ⟨F.ker y, ?_⟩
      rintro ⟨z,rfl⟩
      simp
    rw [← RingHom.mem_ker, ← IsLocalization.map_under P.primeCompl L (RingHom.ker f), h,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  have hinj : Function.Injective i := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨g,hg,hgu⟩ := dual_surj f _ surj hk ((map_ne_zero_iff _ hinj).mpr F.param_ne)
  exact ⟨g.comp i, fun x => (hg (i x)).trans (hf x), hgu⟩

def dual := F.exists_dual.choose

@[simp] lemma fst_dual x : fst (F.dual x) = F.θ x := F.exists_dual.choose_spec.1 x

@[simp] lemma snd_dual_param : snd (F.dual F.param) = -1 := F.exists_dual.choose_spec.2

/-- Teichmüller fractions, as a subset of the dual numbers. -/
def Fraction (x : DualNumber ℂ_[p]) : Prop :=
  ∃ a ∈ F.T, ∃ b ∈ F.T, F.θ b ≠ 0 ∧ x * F.dual b = F.dual a

lemma frac_mul {x y} (hx : F.Fraction x) (hy : F.Fraction y) : F.Fraction (x*y) := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  obtain ⟨c,hc,d,hd,d0,he'⟩ := hy
  exact ⟨_, mul_mem ha hc, _, mul_mem hb hd, by rw [map_mul]; exact mul_ne_zero b0 d0,
    by rw [map_mul, mul_mul_mul_comm, he, he', map_mul]⟩

lemma frac_range {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ 1) : x ∈ F.dual.range := by
  obtain ⟨a,ha,b,hb,b0,he⟩ := hx
  have hn : ‖F.θ a‖ ≤ ‖F.θ b‖ := by
    rw [← F.fst_dual a, ← he, fst_mul, F.fst_dual, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  obtain ⟨c,rfl⟩ := F.T_dvd hb ha hn
  have hu : IsUnit (F.dual b) := by rwa [isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero]
  exact ⟨c, hu.mul_left_cancel (by rw [← map_mul, ← he, mul_comm])⟩

def jet (x : ℂ_[p]) : DualNumber ℂ_[p] :=
  if ‖x‖ ≤ 1 then F.dual (F.bracket x) else (F.dual (F.bracket x⁻¹))⁻¹

lemma jet_spec x : fst (F.jet x) = x ∧ F.Fraction (F.jet x) := by
  unfold jet
  split
  next h =>
    rw [F.fst_dual, F.bracket_spec h]
    exact ⟨rfl, _, F.bracket_mem x, _, F.T.one_mem, by simp, by simp⟩
  next h =>
    have hn : x ≠ 0 := by rintro rfl; simp at h
    have hs : F.θ (F.bracket x⁻¹) = x⁻¹ :=
      F.bracket_spec (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h).le)
    rw [fst_inv, F.fst_dual, hs, inv_inv]
    have hne : F.θ (F.bracket x⁻¹) ≠ 0 := by rw [hs]; exact inv_ne_zero hn
    refine ⟨rfl, _, F.T.one_mem, _, F.bracket_mem _, hne, ?_⟩
    rw [map_one]
    exact TrivSqZeroExt.inv_mul_cancel (by rwa [F.fst_dual])

@[simp] lemma fst_jet x : fst (F.jet x) = x := (F.jet_spec x).1

def D (x : ℂ_[p]) := snd (F.jet x)

lemma D_of {x} (hx : ‖x‖ ≤ 1) : snd (F.dual (F.bracket x)) = F.D x := by
  rw [D, jet, ite_eq_left hx]

@[simp] lemma D_zero : F.D 0 = 0 := by rw [← F.D_of (by simp)]; simp

lemma range_bound {x} (hx : x ∈ F.dual.range) (h0 : fst x = 0) : ‖snd x‖ ≤ 1 := by
  obtain ⟨a,rfl⟩ := hx
  rw [F.fst_dual] at h0
  obtain ⟨b,rfl⟩ : F.param ∣ a := F.ker _ h0
  rw [map_mul, DualNumber.snd_mul, F.snd_dual_param, F.fst_dual,
    F.fst_dual, F.θ_param, zero_mul, zero_add, neg_one_mul, norm_neg]
  exact F.norm_le _

lemma scale_mem (z : ℂ_[p]) {x} (hx : F.Fraction x) (h : ‖fst x‖ ≤ ‖z‖) :
    F.jet z⁻¹ * x ∈ F.dual.range := by
  refine F.frac_range (F.frac_mul (F.jet_spec _).2 hx) ?_
  rw [fst_mul, F.fst_jet, norm_mul, norm_inv, ← div_eq_inv_mul]
  exact div_le_one_of_le₀ h (norm_nonneg _)

lemma scale_bound {x} {z : ℂ_[p]} (hz : z ≠ 0) (h0 : fst x = 0)
    (hr : F.jet z⁻¹ * x ∈ F.dual.range) :
    ‖snd x‖ ≤ ‖z‖ := by
  have := F.range_bound hr (by rw [fst_mul, h0, mul_zero])
  rwa [DualNumber.snd_mul, F.fst_jet, h0, mul_zero, add_zero, norm_mul, norm_inv,
    ← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr hz)] at this

lemma D_add x y : ‖F.D (x+y) - F.D x - F.D y‖ ≤ max ‖x‖ ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨z, hz⟩ : ∃ z : ℂ_[p], ‖z‖ = max ‖x‖ ‖y‖ :=
    (max_choice ..).elim (fun h => ⟨x, h.symm⟩) (fun h => ⟨y, h.symm⟩)
  have hn : 0 < ‖z‖ := hz.symm ▸ lt_of_lt_of_le (norm_pos_iff.mpr hx) (le_max_left ..)
  rw [← hz]
  refine F.scale_bound (x := F.jet (x+y) - F.jet x - F.jet y) (norm_pos_iff.mp hn)
    (by simp) ?_
  rw [mul_sub, mul_sub]
  refine sub_mem (sub_mem ?_ ?_) ?_
  all_goals
    apply F.scale_mem _ (F.jet_spec _).2
    rw [F.fst_jet, hz]
  · exact IsUltrametricDist.norm_add_le_max ..
  · exact le_max_left ..
  · exact le_max_right ..

lemma D_mul x y : ‖F.D (x*y) - x * F.D y - y * F.D x‖ ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have h : ‖snd (F.jet (x*y) - F.jet x * F.jet y)‖ ≤ ‖x*y‖ := by
    refine F.scale_bound (mul_ne_zero hx hy) (by simp) ?_
    rw [mul_sub]
    exact sub_mem (F.scale_mem _ (F.jet_spec _).2 (by simp))
      (F.scale_mem _ (F.frac_mul (F.jet_spec _).2 (F.jet_spec _).2) (by simp))
  rw [snd_sub, DualNumber.snd_mul, F.fst_jet, F.fst_jet, norm_mul] at h
  rw [sub_sub, mul_comm y]
  exact h

end Fontaine
end OAI.NumberTheory.Beal.Jets
