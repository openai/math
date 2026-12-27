module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal

import OAI.NumberTheory.BirchSwinnertonDyer.Reverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Rosati
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.L
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC

/-! # Elliptic normalization -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.UnitImpl

open Abelian Sonar Filter BSD BSD.Common CategoryTheory
open scoped TensorProduct

section

variable (A : AV ℚ)

private def dLie : End A.toGS →+* Module.End ℚ A.Lie where
  toFun f := GS.NatHom.lie f
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl

private lemma dLie_injective : Function.Injective (dLie A) := by
  intro (f : A.toGS ⟶ A.toGS) (g : A.toGS ⟶ A.toGS) e
  let i := algebraMap ℚ ℂ
  have h : (f.bc i).lie = (g.bc i).lie := by
    apply A.lie_ext
    intro x
    change f.lie = g.lie at e
    rw [f.lie_extend, g.lie_extend, e]
  apply GS.hom_ext_ac (a := i)
  intro x
  change (f.bc i).app (.id _) x = (g.bc i).app (.id _) x
  obtain ⟨y, rfl⟩ := (A.toGS.bc i).surjective_exp_complex x
  rw [(f.bc i).app_exp, (g.bc i).app_exp, h]

private lemma only_int (hd : A.dim = 1) :
    Function.Bijective (algebraMap ℤ (End A.toGS)) := by
  let e := RingEquiv.ofBijective (algebraMap ℚ (Module.End ℚ A.Lie))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (by
      change Module.finrank ℚ (A.Lie →ₗ[ℚ] A.Lie) = 1
      rw [Module.finrank_linearMap, A.finrank_lie, hd, one_mul]))
  let i := (e.symm.toRingHom.comp (dLie A)).toIntAlgHom
  have hi : Function.Injective i := e.symm.injective.comp (dLie_injective A)
  have : Module.Finite ℤ (End A.toGS) := GS.hom_finite _ _
  constructor
  · intro m n h
    have := congrArg i h
    simpa using this
  · intro f
    have hf := (Algebra.IsIntegral.isIntegral f (R := ℤ)).map i
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hf
    exact ⟨m, hi (by rw [i.commutes, hm])⟩

private lemma dim_endo (hd : A.dim = 1) :
    Module.finrank ℤ (A.toGS ⟶ A.toGS) = 1 := by
  have : Module.Free ℤ (End A.toGS) :=
    inferInstanceAs (Module.Free ℤ (A.toGS ⟶ A.toGS))
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr (only_int A hd)

private lemma rose_id (hd : A.dim = 1) (p : Polar A) (x) :
    p.rose ℚ ℂ x = x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add, a, b]
  | tmul c f =>
    obtain ⟨m, hm⟩ := (only_int A hd).2 f
    rw [Algebra.algebraMap_eq_smul_one] at hm
    change m • 𝟙 (A.toGS.bc (algebraMap ℚ ℚ)) = f at hm
    subst f
    rw [← TensorProduct.smul_tmul]
    generalize m • c = a
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, p.rose_id]

private lemma trace (hd : A.dim = 1) {δ d}
    (h : A.spec.IsDagger δ) (hd' : A.spec.Descends δ d) :
    LinearMap.trace ℂ _ d = 1 := by
  obtain ⟨p, rfl⟩ := isDagger_iff.mp h
  obtain rfl := p.descends_iff.mp hd'
  have hi : (p.dagger ℚ : Module.End ℂ (A.spec.HomC A.spec)) = LinearMap.id := by
    exact LinearMap.ext fun x =>
      (overHome A.toGS A.toGS ℚ).injective
        ((p.overHome_dagger ℚ x).trans (rose_id A hd p _))
  have hf : Module.finrank ℂ (A.spec.HomC A.spec) = 1 :=
    (home A.toGS A.toGS).finrank_eq.trans (by rw [Module.finrank_baseChange, dim_endo A hd])
  have := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ (A.spec.HomC A.spec))
  rw [hi, LinearMap.trace_id, hf, Nat.cast_one]

private lemma tau (hd : A.dim = 1) : A.spec.tau = 1 := by
  let P (n : ℤ) := ∃ δ d, A.spec.IsDagger δ ∧ A.spec.Descends δ d ∧
    LinearMap.trace ℂ _ d = (n : ℂ)
  have : P A.spec.tau := by
    apply Classical.epsilon_spec (p := P)
    obtain ⟨p⟩ := Polar.exists A
    exact ⟨1, _, _, p.isDagger, p.descends,
      (trace A hd p.isDagger p.descends).trans (Int.cast_one).symm⟩
  obtain ⟨δ, d, h, g, e⟩ := this
  exact_mod_cast e.symm.trans (trace A hd h g)

end

public theorem elliptic (A : Points ℚ) (hA : A.IsAV) (hd : A.dim = 1) :
    A.homDim A = 1 ∧ A.tau = 1 := by
  let A' := hA.av
  have hd' := A'.spec_dim.symm.trans hd
  exact ⟨(spec_homDim A'.toGS A'.toGS).trans (dim_endo A' hd'), tau A' hd'⟩

public theorem isogenous_Q (A B : Points ℚ) (hA : A.IsAV) (hB : B.IsAV)
    (h : ∀ᶠ v in cofinite, tones A.euler v 1 = tones B.euler v 1) :
    A.Isogenous B := by
  let X := hA.av
  let Y := hB.av
  apply (Points.spec_isogenous_iff X.toGS Y.toGS).mpr
  apply AV.isogenous_of_eventually_tr_eq
  have hi : Function.Injective (fun v : FPlace ℚ => v.toPrime) :=
    fun _ _ e => FPlace.asIdeal_injective (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e)
  filter_upwards [hi.tendsto_cofinite.eventually h] with v hv
  change tones X.spec.euler v.toPrime 1 = tones Y.spec.euler v.toPrime 1 at hv
  rw [X.spec_tones, Y.spec_tones, pow_one] at hv
  exact mul_left_cancel₀ (by exact_mod_cast v.q_pos.ne') hv

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.UnitImpl
