module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Reduction
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistTateQuotient
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistCorrectedFamily
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistExistence
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLocalSigns
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistBounds

/-!
# Twisting the coefficient family
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open SignTwist

theorem twistStep [Tangent.Current] : TwistStep := by
  intro S k _ _ V h
  obtain ⟨ι,fin,P,D,n,T,f⟩ := h
  obtain ⟨B,⟨m⟩⟩ := twistGeometry_exists f.monic f.sep
  obtain ⟨r,hr,l⟩ := m.pier
  obtain ⟨d,hd,u⟩ := f.relay r hr
  refine ⟨d,hd,fun S' g hg => ?_⟩
  obtain ⟨p,k,rel⟩ := u S' g hg
  obtain ⟨j,e,speed,c⟩ := l S' p k
  rw [← e] at rel
  refine ⟨_,inferInstance,_,inferInstance,B,m.geo,m.wing,j,n,fun w => m.hoist (T w),
    m.good_wing,speed,?_,m.correctedLattice_familyBounds f.afloat,
    fun _ h => m.beacon (T := T) c rel h⟩
  intro w
  obtain ⟨a,v,b⟩ := f.worth w
  refine ⟨a - 1,m.sturdy (f.big w) (f.good w) (f.wt w) (f.done_ w)
    (m.signConditions _ (f.shines w)) (by simpa using v),?_⟩
  intro s
  rw [sub_add_cancel]
  exact b (g.lift s)
