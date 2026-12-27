module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace
import Mathlib.FieldTheory.IsSepClosed

/-!
# Operations on root packets
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

variable {E E' : IntermediateField ℚ ℂ} {q w w' : ℕ} {α β : ℝ} {Λ Λ' : Multiset ℂ}

lemma PureAt.mixedAt (h : PureAt E q w Λ) : MixedAt E q (w/2) Λ :=
  ⟨h.moment, h.integral, fun x hx σ ↦ (h.norm x hx σ).le⟩

lemma MixedAt.sum_mem (h : MixedAt E q α Λ) : Λ.sum ∈ E := by
  simpa using h.moment 1

lemma PureAt.sum_mem (h : PureAt E q w Λ) : Λ.sum ∈ E :=
  h.mixedAt.sum_mem

lemma PureAt.abs (h : PureAt E q w Λ) (x : ℂ) (hx : x ∈ Λ) :
    ‖x‖ = (q : ℝ) ^ ((w : ℝ)/2) := h.norm x hx (.id ℂ)

lemma MixedAt.abs (h : MixedAt E q α Λ) (x : ℂ) (hx : x ∈ Λ) :
    ‖x‖ ≤ (q : ℝ) ^ α := h.bound x hx (.id ℂ)

lemma MixedAt.mono (h : MixedAt E q α Λ) (he : E ≤ E') : MixedAt E' q α Λ :=
  ⟨fun n ↦ he (h.moment n), h.integral, h.bound⟩

lemma PureAt.mono (h : PureAt E q w Λ) (he : E ≤ E') : PureAt E' q w Λ :=
  ⟨fun n ↦ he (h.moment n), h.integral, h.norm⟩

lemma MixedAt.weaken (h : MixedAt E q α Λ) (hq : 0 < q) (hle : α ≤ β) : MixedAt E q β Λ :=
  ⟨h.moment, h.integral, fun x hx σ ↦
    (h.bound x hx σ).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) hle)⟩

lemma MixedAt.of_le (h : MixedAt E q α Λ) (hle : Λ' ≤ Λ)
    (hm : ∀ n : ℕ, (Λ'.map (· ^ n)).sum ∈ E') : MixedAt E' q α Λ' :=
  ⟨hm, fun _ hx ↦ h.integral _ (Multiset.mem_of_le hle hx),
    fun _ hx ↦ h.bound _ (Multiset.mem_of_le hle hx)⟩

lemma PureAt.of_le (h : PureAt E q w Λ) (hle : Λ' ≤ Λ)
    (hm : ∀ n : ℕ, (Λ'.map (· ^ n)).sum ∈ E') : PureAt E' q w Λ' :=
  ⟨hm, fun _ hx ↦ h.integral _ (Multiset.mem_of_le hle hx),
    fun _ hx ↦ h.norm _ (Multiset.mem_of_le hle hx)⟩

lemma MixedAt.zero : MixedAt E q α 0 :=
  ⟨by simp, by simp, by simp⟩

lemma PureAt.zero : PureAt E q w 0 :=
  ⟨by simp, by simp, by simp⟩

lemma PureAt.one : PureAt E q 0 {1} :=
  ⟨by simp, by simp [isIntegral_one], by simp⟩

lemma PureAt.tate (n : ℕ) : PureAt E q (2*n) {(q : ℂ)^n} where
  moment _ := by simp [pow_mem]
  integral := by simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) q).pow n
  norm := by
    rintro x hx σ
    rw [Multiset.mem_singleton.mp hx]
    simp

lemma MixedAt.add (h : MixedAt E q α Λ) (h' : MixedAt E q α Λ') :
    MixedAt E q α (Λ + Λ') where
  moment n := by
    rw [Multiset.map_add, Multiset.sum_add]
    exact E.add_mem (h.moment n) (h'.moment n)
  integral x hx := (Multiset.mem_add.mp hx).elim (h.integral x) (h'.integral x)
  bound x hx := (Multiset.mem_add.mp hx).elim (h.bound x) (h'.bound x)

lemma PureAt.add (h : PureAt E q w Λ) (h' : PureAt E q w Λ') :
    PureAt E q w (Λ + Λ') :=
  ⟨(h.mixedAt.add h'.mixedAt).moment, (h.mixedAt.add h'.mixedAt).integral,
    fun x hx ↦ (Multiset.mem_add.mp hx).elim (h.norm x) (h'.norm x)⟩

lemma MixedAt.pow (h : MixedAt E q α Λ) (n : ℕ) : MixedAt E (q^n) α (Λ.map (· ^ n)) where
  moment k := by simpa [pow_mul] using h.moment (n*k)
  integral y hy := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact (h.integral x hx).pow n
  bound y hy σ := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [map_pow, norm_pow, Nat.cast_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) (h.bound x hx σ) n).trans
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]

lemma PureAt.pow (h : PureAt E q w Λ) (n : ℕ) : PureAt E (q^n) w (Λ.map (· ^ n)) where
  moment := (h.mixedAt.pow n).moment
  integral := (h.mixedAt.pow n).integral
  norm y hy σ := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [map_pow, norm_pow, Nat.cast_pow, h.norm x hx, ← Real.rpow_natCast_mul (by positivity),
      mul_comm, Real.rpow_mul_natCast (by positivity)]

lemma MixedAt.tprod (h : MixedAt E q α Λ) (h' : MixedAt E q β Λ') (hq : 0 < q) :
    MixedAt E q (α+β) (Λ.bind fun x ↦ Λ'.map (x * ·)) where
  moment n := by
    simp [Multiset.map_bind, Multiset.sum_bind, mul_pow, Multiset.sum_map_mul_left,
      Multiset.sum_map_mul_right]
    exact E.mul_mem (h.moment _) (h'.moment _)
  integral z hz := by
    obtain ⟨x, hx, hz'⟩ := Multiset.mem_bind.mp hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz'
    exact (h.integral x hx).mul (h'.integral y hy)
  bound z hz σ := by
    obtain ⟨x, hx, hz'⟩ := Multiset.mem_bind.mp hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz'
    rw [map_mul, norm_mul, Real.rpow_add (by positivity)]
    exact mul_le_mul (h.bound x hx σ) (h'.bound y hy σ) (by positivity) (by positivity)

lemma PureAt.tprod (h : PureAt E q w Λ) (h' : PureAt E q w' Λ') (hq : 0 < q) :
    PureAt E q (w+w') (Λ.bind fun x ↦ Λ'.map (x * ·)) where
  moment := (h.mixedAt.tprod h'.mixedAt hq).moment
  integral := (h.mixedAt.tprod h'.mixedAt hq).integral
  norm z hz σ := by
    obtain ⟨x, hx, hz'⟩ := Multiset.mem_bind.mp hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz'
    rw [map_mul, norm_mul, Nat.cast_add, add_div, Real.rpow_add (by positivity),
      h.norm x hx σ, h'.norm y hy σ]

lemma MixedAt.norm_sum_le (h : MixedAt E q α Λ) (σ : ℂ →+* ℂ) :
    ‖σ Λ.sum‖ ≤ Λ.card * (q : ℝ) ^ α := by
  rw [map_multiset_sum]
  apply (norm_multiset_sum_le _).trans
  rw [Multiset.map_map]
  apply (Multiset.sum_map_le_sum_map _ (fun _ ↦ (q : ℝ) ^ α)
    (fun x hx ↦ h.bound x hx σ)).trans
  simp

lemma map_eq_of_moments (h : ∀ n : ℕ, (Λ.map (· ^ n)).sum ∈ E)
    (σ : ℂ →+* ℂ) (hσ : ∀ x ∈ E, σ x = x) :
    Λ.map σ = Λ := by
  refine BSD.Common.eq_of_power_sums fun n ↦ ?_
  simpa [map_multiset_sum] using hσ _ (h n)

lemma MixedAt.map_eq (h : MixedAt E q α Λ) (σ : ℂ →+* ℂ) (hσ : ∀ x ∈ E, σ x = x) :
    Λ.map σ = Λ :=
  map_eq_of_moments h.moment σ hσ

lemma PureAt.map_eq (h : PureAt E q w Λ) (σ : ℂ →+* ℂ) (hσ : ∀ x ∈ E, σ x = x) :
    Λ.map σ = Λ :=
  map_eq_of_moments h.moment σ hσ

lemma moments_iff :
    (∀ n : ℕ, (Λ.map (· ^ n)).sum ∈ E) ↔
    ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ E, σ x = x) → Λ.map σ = Λ := by
  constructor
  · intro h σ hσ
    exact map_eq_of_moments h σ.toRingHom hσ
  · intro h n
    have h' (σ : ℂ ≃+* ℂ) (hσ : ∀ x ∈ E, σ x = x) :
        σ (Λ.map (· ^ n)).sum = (Λ.map (· ^ n)).sum := by
      simpa [map_multiset_sum] using
        congrArg (fun l : Multiset ℂ ↦ (l.map (· ^ n)).sum) (h σ hσ)
    exact (BSD.Common.mem_subfield ..).mpr h'

private lemma aut_aux {k : Type} [Field k] [PerfectField k] [Algebra k ℂ]
    (σ : ℂ →ₐ[k] ℂ) : ∃ τ : ℂ ≃+* ℂ, ∀ x : ℂ, IsAlgebraic k x → τ x = σ x := by
  let B := algebraicClosure k ℂ
  let e := AlgEquiv.ofBijective (σ.restrictNormal B)
    (AlgHom.normal_bijective k B B _)
  obtain ⟨τ, hτ⟩ := BSD.Common.extend_aut (algebraMap B ℂ)
    (algebraMap B ℂ).injective e.toRingEquiv
  refine ⟨τ, fun x hx ↦ ?_⟩
  let y : B := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  exact (hτ y).trans (σ.restrictNormal_commutes B y)

/-- If testing weight on automorphisms rather than endomorphisms. -/
lemma aut_on_algebraic (σ : ℂ →+* ℂ) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : ℂ, IsAlgebraic ℚ x → τ x = σ x :=
  aut_aux σ.toRatAlgHom

lemma PureAt.ne_zero (h : PureAt E q w Λ) (hq : 0 < q) {x : ℂ} (hx : x ∈ Λ) : x ≠ 0 :=
  norm_pos_iff.mp (by rw [h.abs _ hx]; positivity)

lemma PureAt.adj_eq (h : PureAt E q w Λ) (hq : 0 < q) (x : ℂ) (hx : x ∈ Λ) :
    (q : ℂ) ^ w * x⁻¹ = starRingEnd ℂ x := by
  rw [← div_eq_mul_inv, div_eq_iff (h.ne_zero hq hx), Complex.conj_mul',
    ← Complex.ofReal_pow, h.abs _ hx,
    ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  simp

lemma PureAt.adj (h : PureAt E q w Λ) (hq : 0 < q) :
    PureAt E q w (Λ.map (fun x ↦ (q : ℂ) ^ w * x⁻¹)) where
  moment := moments_iff.mpr fun σ hσ ↦ by
    simpa using congrArg (Multiset.map (fun x ↦ (q : ℂ) ^ w * x⁻¹))
      (moments_iff.mp h.moment σ hσ)
  integral y hy := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [h.adj_eq hq x hx]
    exact (h.integral x hx).map (starRingEnd ℂ).toIntAlgHom
  norm y hy σ := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [h.adj_eq hq x hx]
    exact h.norm x hx (σ.comp (starRingEnd ℂ))

lemma exists_field_of_fg {P : Submodule ℚ ℂ} (hP : P.FG) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ x ∈ P, IsIntegral ℚ x → x ∈ E := by
  let s := {x | x ∈ P ∧ IsIntegral ℚ x}
  have le : Submodule.span ℚ s ≤ P := Submodule.span_le.mpr fun _ hx ↦ hx.1
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp (hP.of_le le)
  let E := IntermediateField.adjoin ℚ (t : Set ℂ)
  refine ⟨E, IntermediateField.finiteDimensional_adjoin (fun x hx ↦ (ht hx).2), ?_⟩
  have de : Submodule.span ℚ s ≤ E.toSubmodule := by
    rw [he]
    exact Submodule.span_le.mpr (IntermediateField.subset_adjoin ℚ _)
  exact fun x hx h ↦ de (Submodule.subset_span ⟨hx, h⟩)

namespace Rho
variable {G : Type} [Group G] (V : Rho G) [Finite (G ⧸ V.ρ.ker)]

lemma pureAt (hE : ∀ g, V.char g ∈ E) (q : ℕ) (g : G) : PureAt E q 0 (V.roots g) where
  moment n := by rw [sum_roots_pow]; exact hE _
  integral _ hx := V.isIntegral_root _ hx
  norm _ hx σ := by simpa using V.norm_map_root g σ hx

lemma finite_charField :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range V.char)) := by
  have := V.finite_range_char.to_subtype
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨g, rfl⟩
  exact (V.isIntegral_char g).tower_top

end Rho

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
