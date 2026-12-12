module

import Mathlib.Algebra.AlgebraicCard
public import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.FiniteRoots
import OAI.NumberTheory.Transcendence.Geo.Theta.Smoothing
import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicGraphFunctions
import OAI.NumberTheory.Transcendence.Fields.CountableImages
import all OAI.NumberTheory.Transcendence.Geo.An.Etale

/-!
# A single split cage for arcs through transcendental points. Uses Smoothing.constants; cf. Jet.KeelProof
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Grid VolumeComparison
open Adapter PeriodCalibration
open Filter Real Equiv
open scoped _root_.Topology Matrix.Norms.L2Operator Alphabet UpperHalfPlane

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
    {G : Type} [Group G] {F : MarkedSystems.Torsor P.A G}

open Polynomial

namespace Split

def Fly {A} [CommRing A] (d : Split P A) : Prop :=
  ∀ k : E →+* ℂ, ∀ s : ℂ → ℂ, AnalyticAt ℂ s 0 → Transcendental ℚ (s 0) →
    ∃ a : ℂ → A →+* ℂ, ∀ᶠ z in 𝓝 0, (a z).comp d.k = k ∧ a z d.s = s z ∧
      ∀ i, AnalyticAt ℂ (fun x => a x i) z

variable [FiniteDimensional ℚ E]
lemma inj {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (k : K →+* ℂ) (s : ℂ) (t : Transcendental ℚ s) :
    Function.Injective (eval₂RingHom k s) := by
  let := k.toAlgebra
  have : IsScalarTower ℚ K ℂ := .of_algebraMap_eq' (Subsingleton.elim ..)
  exact transcendental_iff_injective.mp (t.extendScalars K)

open Analytic

lemma flies {A} [CommRing A] (f : Polynomial E →+* A) (smooth : f.Smooth)
    (i : A →+* ℂ) (inj₀ : Function.Injective (i.comp f))
    (d : Split P A) (k : d.k = f.comp C) (s : d.s = f X) : d.Fly := by
  have : Countable E :=
    Set.countable_univ_iff.mp ((Algebraic.countable ℚ E).mono fun x _ =>
      Algebra.IsAlgebraic.isAlgebraic x)
  have : Countable (Polynomial E) := by rw [← Cardinal.mk_le_aleph0_iff]; simp
  intro g t ht tr
  let q z := eval₂RingHom g (t z)
  obtain ⟨σ,hσ⟩ := OAI.NumberTheory.Transcendence.Fields.conjugate_of_countable (i.comp f) (q 0) (Set.countable_range _)
    (fun r => by rw [map_eq_zero_iff _ inj₀, map_eq_zero_iff _ (inj g _ tr)])
  have u : HolAt (fun z => ⇑(q z)) 0 := by
    refine regAt_pi'.mpr ?_
    filter_upwards [ht.eventually_analyticAt] with z hz p
    rw [holAt_iff]
    induction p using Polynomial.induction_on' with
    | add p q i j => simp only [map_add]; exact i.add j
    | monomial n r =>
      simp only [q,← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,coe_eval₂RingHom,
        eval₂_C,eval₂_X]
      exact analyticAt_const.mul (hz.pow _)
  obtain ⟨a,h,-,e⟩ := _root_.AlgebraicGeometry.Sp.exists_lift u smooth
    (x := σ.toRingHom.comp i) (RingHom.ext hσ)
  refine ⟨a,?_⟩

  filter_upwards [e,h.eventually] with z ez hz
  rw [k,s,← RingHom.comp_assoc,← RingHom.comp_apply,ez]
  exact ⟨RingHom.ext (fun _ => eval₂_C ..),eval₂_X ..,fun _ => (hz.apply _).analyticAt⟩

lemma flight (h : Anchor P) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (_ : Algebra.Smooth ℚ A)
      (d : Split P A), d.Fly := by
  obtain ⟨s,tr⟩ : ∃ s : ℂ, Transcendental ℚ s := by
    by_contra! g
    have : Uncountable ℂ := Complex.ofReal_injective.uncountable
    exact Set.not_countable_univ ((Algebraic.countable ℚ ℂ).mono fun z _ => not_not.mp (g z))
  let k := E.val.toRingHom
  obtain ⟨S,l⟩ := laces h k s
  obtain ⟨A,_,f,i,a,e,j,r⟩ := Smoothing.constants (inj k s tr) S.finite_toSet
  obtain ⟨d,k',s'⟩ := l i j (fun _ hx => r hx) (f.comp C) (f X)
    (by rw [← RingHom.comp_assoc,e]; ext; exact eval₂_C ..)
    (by rw [← RingHom.comp_apply,e]; exact eval₂_X ..)
  have : Algebra.Smooth ℚ E := ⟨formallySmooth_charZero ℚ E,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Algebra.Smooth E (Polynomial E) := .mk
  have sm := RingHom.smooth_algebraMap.mpr (Algebra.Smooth.comp ℚ E (Polynomial E))
  exact ⟨A,_,(f.comp (algebraMap _ _)).toAlgebra,sm.comp a,d,
    flies f a i (by rw [e]; exact inj k s tr) d k' s'⟩

end Split

end OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep
