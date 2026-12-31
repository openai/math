module

public import OAI.ArithmeticGeometry.Langlands.Sen.Ice.Ch.Character
public import OAI.NumberTheory.Langlands.LocalFieldFinite
public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Galois.Infinite

import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous

/-! # A trace in the extension cut out by a near-periodic character -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Ice

open NumberTheory.Langlands

/-- Presentation of a subgroup as local absolute Galois group. -/
structure Base {p : ℕ} [Fact p.Prime] (H : Subgroup (Gp p)) where
  K : Type
  [field : NontriviallyNormedField K]
  [lf : LocalFld K]
  [ultra : IsUltrametricDist K]
  f : ClosureHom ℚ_[p] K
  ct : Continuous f.base
  range : f.range = H

attribute [instance] Base.field Base.lf Base.ultra

namespace Base

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Gp p)} (F : Base H)

def map : AbsGal F.K →ₜ* H :=
  ⟨F.f.galMap.codRestrict H (fun g => show F.f.galMap g ∈ H from F.range.le ⟨g,rfl⟩),
    F.f.galMap.continuous.subtype_mk _⟩

lemma surj : Function.Surjective F.map := by
  intro g
  obtain ⟨σ,h⟩ : (g : Gp p) ∈ F.f.range := by rw [F.range]; exact g.property
  exact ⟨σ,Subtype.ext h⟩

include F in
lemma isOpen : Open H := by
  have h := F.f.isOpen_range (F.f.base.finite_of_continuous_local F.ct)
  rwa [F.range] at h

open InfiniteGalois

lemma cut {K G : Type} [Field K] [CharZero K] [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : AbsGal K →ₜ* G) :
    ∃ L : IntermediateField K (AlgClosure K),
      FiniteDimensional K L ∧ IsGalois K L ∧ L.fixingSubgroup = χ.toMonoidHom.ker ∧
      Module.finrank K L ∣ Nat.card G := by
  let H : ClosedSubgroup (AbsGal K) :=
    ⟨χ.toMonoidHom.ker, isClosed_singleton.preimage χ.continuous⟩
  have : H.1.Normal := MonoidHom.normal_ker _
  let L := IntermediateField.fixedField H.1
  have e : L.fixingSubgroup = H.1 := fixingSubgroup_fixedField H
  have : FiniteDimensional K L := by
    rw [← isOpen_iff_finite, e]
    exact (isOpen_discrete ({1} : Set G)).preimage χ.continuous
  have : IsGalois K L := (normal_iff_isGalois L).mp (by rw [e]; infer_instance)
  refine ⟨L,‹_›,‹_›,e,?_⟩
  let i := (normalAutEquivQuotient H).symm.trans (QuotientGroup.quotientKerEquivRange χ.toMonoidHom)
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr i.toEquiv]
  exact Subgroup.card_subgroup_dvd_card _

variable {n : ℕ}

/--
If the character is nonzero mod p, a near-period gives an element whose trace
gains little on absolute depth.
-/
lemma trace_low [AxAPI] (c : Ch H n) {D : ℝ} (near : c.Near D)
    (g : H) (hg : Depth p (c.q g) 0)
    (L : IntermediateField F.K (AlgClosure F.K)) [FiniteDimensional F.K L] [IsGalois F.K L]
    (eq : L.fixingSubgroup = (c.chi.comp F.map).toMonoidHom.ker)
    (dv : Module.finrank F.K L ∣ p^n) :
    ∃ y : L, Deep p y (n + min D 0 - 2) ∧ Shallow p (Algebra.trace F.K L y) n := by
  obtain ⟨σ,rfl⟩ := F.surj g
  obtain ⟨z,hz,dz⟩ := c.algebraic F.isOpen near
  have fixed (τ : L.fixingSubgroup) : τ • F.f.bar z = F.f.bar z := by
    have h : c.chi (F.map τ.1) = 1 :=
      show τ.1 ∈ (c.chi.comp F.map).toMonoidHom.ker from eq.le τ.2
    exact (F.f.bar_galMap τ.1 z).symm.trans (congrArg _ (hz _ h))
  have mem : F.f.bar z ∈ L :=
    (fixedField_fixingSubgroup L).le fixed
  let v : L := ⟨_,mem⟩
  let t := F.f.base (c.q (F.map σ))
  let r := AlgEquiv.restrictNormalHom L σ
  refine ⟨r v - v - algebraMap F.K L t, ?_, ?_⟩
  · have a := dz (F.map σ)
    rw [Deep, ← (F.f.isometry_bar F.ct).norm_map_of_map_zero (map_zero _), map_sub, map_sub,
      F.f.commutes] at a
    change Deep p ((r v : AlgClosure F.K) - v - algebraMap F.K (AlgClosure F.K) t) _
    rw [AlgEquiv.restrictNormalHom_apply, show (v : AlgClosure F.K) = F.f.bar z from rfl,
      ← F.f.bar_galMap]
    exact a
  · rw [map_sub, map_sub, Algebra.trace_eq_of_algEquiv, sub_self, zero_sub,
      Algebra.trace_algebraMap, nsmul_eq_mul, Shallow, norm_neg, norm_mul]
    have nt : ‖t‖ = 1 := ((F.f.base.isometry_of_continuous_local F.ct).norm_map_of_map_zero
      (map_zero _) _).trans (depth_zero_iff.mp hg)
    rw [nt, mul_one, ← map_natCast F.f.base, (F.f.base.isometry_of_continuous_local F.ct).norm_map_of_map_zero
      (map_zero _), ← (depth_p_pow p n).norm_eq]
    obtain ⟨m,hm⟩ := dv
    rw [← Nat.cast_pow, hm, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((m : ℤ_[p]).property)

end Base
end OAI.ArithmeticGeometry.Langlands.Sen.Ice
