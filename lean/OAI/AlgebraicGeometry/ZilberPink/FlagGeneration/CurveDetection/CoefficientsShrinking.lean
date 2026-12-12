module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCoefficients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LineMap
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalLoops
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RationalSections
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BoundaryPullback
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Meridian

/-!
# Restriction of the tensor factors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Tangent Coefficients LogLattice

variable {S : Hall}
  {k n : Type} [DecidableEq k] [Fintype k] [DecidableEq n] [Fintype n]
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι}

variable {Q : Plain E ι}

open Polynomial

private lemma over_pass
    {s : P.Strip} {t : Q.Strip} {g : Hom Q.H P.H} {f : Pass t.total.H s.total.H}
    (h : s.Over t g f.toHom)
    {p y a} (e : Over t p y a) :
    Over s (g.pt p) y (f.lift ∘ a) := by
  filter_upwards [e] with z hz
  change _ ∧ s.total.H.loc _ _ = _
  rw [Function.comp_apply, f.loc_lift,h.base_pt,h.z_pt,hz.1]
  exact ⟨rfl,hz.2⟩

private lemma test_of_over
    {s : P.Strip} {t : Q.Strip} {g : Hom Q.H P.H} {f : Pass t.total.H s.total.H}
    (h : s.Over t g f.toHom) (pol : t.poly = s.poly.map g.ψ)
    {L : Coeff s.total.H n} {u δ} {p : Q.H.Pt}
    (k : Test s L u δ (g.pt p)) :
    Test t (L.pull f) (u.map g.ψ) δ p := by
  constructor
  · intro c hc a M m e
    rw [Polynomial.map_map] at hc
    exact k.clean c hc _ _ (meridian_pass f m) (over_pass h e)
  · intro c hc ho a M m e
    rw [Polynomial.map_map] at ho
    rw [Plain.Strip.eval,pol,Polynomial.map_map] at hc
    exact k.other c hc ho _ _ (meridian_pass f m) (over_pass h e)
  · intro a M m e
    exact k.infinity _ _ (meridian_pass f m) (over_pass h e)

variable [Current] {V : Panel 2 S k} {D : MobiusBoundary P}
  {L : Coeff D.out.total.H n} {B : Bool → Coeff D.out.total.H (Fin 2)}

lemma TensorFactorTest.shrink (W : TensorFactorTest V D L B) (a : Q.Shrinks P) :
    TensorFactorTest V (D.shrink a) (L.pull (D.shrinkArrow a).out)
      (fun i => (B i).pull (D.shrinkArrow a).out) := by
  let f := D.shrinkArrow a
  have o : D.out.Over (D.shrink a).out a.incl f.out.toHom := D.out.shrink_over a
  have t : (D.shrink a).out.poly = D.out.poly.map a.incl.ψ := rfl
  refine {
    mon := W.mon.map a.incl.ψ
    sep := ?_
    inhabited := W.inhabited
    good := W.good.pull _
    goodB := fun i => (W.goodB i).pull _
    wt := W.wt
    wtB := W.wtB
    gradeB := W.gradeB
    span := fun r => (W.span r).over f.out o
    relay := ?_
    test := fun p => test_of_over o t (W.test _)
    testB := ?_
  }
  · rw [t]; exact W.sep.map
  · intro g hg
    obtain ⟨p,hp,s⟩ := section_open a.incl Function.injective_id a.incl_X hg
    have ne : P.alg p ≠ 0 := by simpa only [← map_zero P.alg,Ne,P.injective_alg.eq_iff]
    obtain ⟨d,hd,r⟩ := W.relay _ ne
    refine ⟨d,hd,fun S' b u => ?_⟩
    obtain ⟨j,w,⟨H⟩,⟨T⟩⟩ := r S' b u
    obtain ⟨i,rfl,v⟩ := s S' j w
    exact ⟨i,v,⟨f.link i H⟩,f.twins i T⟩
  · intro i p
    have h := test_of_over (p := p) o t (W.testB i _)
    rwa [Polynomial.map_one] at h
