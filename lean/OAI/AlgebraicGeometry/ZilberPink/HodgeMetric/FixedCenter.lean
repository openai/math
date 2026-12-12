module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Semialgebraic
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep

/-!
# Fixed-center finiteness

 By good covers, as e.g.
OAI.NumberTheory.Transcendence.Exponential.Flow.Conventions.Component (assembly cf
Jacobi.Pure.FG).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Geo Set

private lemma at_center (p : Placement B.D) (x : ι → ℂ) :
    {y ∈ range p.f | center B y = x}.Finite := by
  let X := {t // center B (p.f t) = x}
  have : SASpace univ X := SASpace.subtype ((sa_center p).eq (by sadef))
  have := Effective.EffQE.assemblyStep
  have := Effective.DNF.assemblyStepQE
  have := SATopology.assemblyStep
  obtain ⟨n,U,h⟩ := SATopology.exists_good_cover univ X
  let f (z : X) := p.f z.val
  have c : Continuous f := p.cont.comp continuous_subtype_val
  have one (i) : (f '' U i).Subsingleton := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    have := (h.contractible i ⟨z,hz⟩).space
    have e : (fun _ : U i => f z) = fun v => f v.val :=
      B.D.covering.eq_of_comp_eq continuous_const (c.comp continuous_subtype_val)
        (funext fun v => B.face.injective_coord (z.property.trans v.val.property.symm))
        ⟨z,hz⟩ rfl
    exact congrFun e ⟨w,hw⟩
  apply (finite_iUnion fun i => (one i).finite).subset
  rintro _ ⟨⟨z,rfl⟩,e⟩
  obtain ⟨i,hz⟩ := h.cover ⟨z,e⟩
  exact mem_iUnion.mpr ⟨i,_,hz,rfl⟩

lemma Window.fixed {S : Set B.D.Mark} (w : Window S) (x : ι → ℂ) :
    {y ∈ S | center B y = x}.Finite := by
  obtain ⟨t,h⟩ := w
  apply (t.finite_toSet.biUnion fun p _ => at_center p x).subset
  rintro y ⟨hy,e⟩
  obtain ⟨p,hp,r⟩ := h y hy
  exact mem_iUnion₂.mpr ⟨p,hp,r,e⟩

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
