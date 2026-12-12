module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.BoundaryPeriods
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Compatibility
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.SmallLevel

/-! # Raw recital

Direct use of dyadic transport computed on markings (so no Tether extension).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)
variable {E sng k}
open Tangent Jacobi.Dyadic Period

variable [HodgeRealization] [Current] (r : Scene E sng k) (c : IntegralCoordinates sng.toScore)

namespace Scene

omit [HodgeRealization] in
lemma docked (x y) (e : r.X.H.loc x = r.X.H.loc y) :
    r.monodromyAction x y (r.X.H.dock e) ∈ sng.Γ ∧
      J.act (r.monodromyAction x y (r.X.H.dock e)) (r.mast x) = r.mast y := by
  obtain ⟨g,m,h⟩ := (DomainLaws.proj_fiber ..).mp
    (show sng.π (r.mast x) = sng.π (r.mast y) by rw [r.mast_loc,r.mast_loc,e])
  rw [r.cone_dock e m h]; exact ⟨m,h⟩

lemma slide (x y) (e : r.X.H.loc x = r.X.H.loc y) :
    ∃ m, GeneralLinearGroup.map (algebraMap ℚ ℂ) m =
      c.T.rep (r.monodromyAction x y (r.X.H.dock e)) :=
  c.T.mem_pts (J.Gamma_rat _ (r.docked x y e).1)

omit [DomainLaws] [PureDomainLaws] [HodgeRealization] [Current] in
lemma dmap_rat {n : Type} [DecidableEq n] [Fintype n] (m : GL n ℚ) :
    dmap (GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) m) =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) m :=
  Units.ext (Matrix.ext fun _ _ => dAlg.commutes _)

def bat : ArithmeticSystem 2 r.X.H c.t where
  tr x y p := (c.T.onPts ℚ_[2] (r.cone x y p)).val
  continuous_tr x y := continuous_subtype_val.comp (c.T.continuous_onPts.comp (r.continuous_cone x y))
  tr_trans x y z p q := by rw [r.cone_trans x y,map_mul]; rfl
  tr_sail _ _ _ := by rw [r.cone_sail,map_one]; rfl
  shift x y e := (r.slide c x y e).choose
  tr_dock x y e := by
    apply dmap_injective
    rw [dmap_rat,(r.slide c x y e).choose_spec]
    exact congrArg Subtype.val (Dyadic.natural ..)

lemma bat_tr (x y p) :
    dmap ((r.bat c).tr x y p) = c.T.rep (r.monodromyAction x y p) :=
  congrArg Subtype.val (Dyadic.natural ..)

lemma bat_shift (x y e) :
    GeneralLinearGroup.map (algebraMap ℚ ℂ) ((r.bat c).shift x y e) =
      c.T.rep (r.monodromyAction x y (r.X.H.dock e)) :=
  (r.slide c x y e).choose_spec

lemma bat_four : LevelFour (r.bat c) :=
  fun x y p => c.small _ (r.ticket x y p).val (r.ticket_mem ..)
    (congrArg Subtype.val (r.trace ..).symm) _ (r.bat_tr ..)

variable (t : Tune r c)

def playUnit (x : r.X.H.Mark) : GL c.t ℂ :=
  ((r.post x).play.unit c.toRateQuotient t.cut (t.good _)).unit

def panel : Panel 2 r.X.H c.t where
  toArithmeticSystem := r.bat c
  fiber x := sng.toScore.sound c.T (r.mast x)
  weight x y := by rw [Score.sound_W,Score.sound_W]
  morph x y e := by
    refine MHS.isHom_iff.mpr ⟨isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩,fun a => ?_⟩
    obtain ⟨m,h⟩ := r.docked x y e
    rw [Score.sound_action,Score.sound_action,← h,PointedDomain.h_act m.1]
    change (GeneralLinearGroup.map (algebraMap ℚ ℂ) ((r.bat c).shift x y e)).val * _ = _ * (GeneralLinearGroup.map _ _).val
    rw [← Units.val_mul, ← Units.val_mul]
    rw [r.bat_shift, ← map_mul, ← map_mul, inv_mul_cancel_right]
  P := r.playUnit c t
  P_eq x y e := by
    obtain ⟨m,h⟩ := r.docked x y e
    rw [r.bat_shift]
    exact Units.ext (Play.equivariance _ _ _ _ ((r.post x).moves (r.post y) m h))

def recital : BoundaryPeriods r c t where
  V := r.panel c t
  f := r.mast
  loc := r.mast_loc
  fiber _ := rfl
  period _ := rfl
  four := r.bat_four c
  g := r.monodromyAction
  tr := r.bat_tr c
  scale := r.cone_scale
  escapes x F _ := r.escape x F

open PeriodBounds.FlagInterpolation

lemma adapted (x) :
    ((r.panel c t).fiber x).F =
      push (r.playUnit c t x).val (std (tone k.P.grade ∘ t.cut.f)) :=
  (r.post x).play.adapted _ _ (t.good _)

lemma floor : ∃ h : ℤ, ∀ x, ((r.panel c t).fiber x).F h = ⊤ := by
  obtain ⟨h,f⟩ := (finite_range (tone k.P.grade ∘ t.cut.f)).bddBelow
  refine ⟨h,fun x => ?_⟩
  rw [adapted,push,std_top.mpr (fun i => f (mem_range_self i)), Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (msurj_gl _)

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
