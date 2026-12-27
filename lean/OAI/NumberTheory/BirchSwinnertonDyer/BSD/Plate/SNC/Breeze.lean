module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Lyric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.LogF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SheafFamily

/-!
# Sheaf family of the smooth direct image
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

open SheafFamily
abbrev canopy := outside R ⋙ QP.toScene r ⋙ SceneCat.forget
abbrev shelter := canopy r ⋙ StageCat.space
abbrev underSky := wind r ⋙ StageCat.space

abbrev updraft : Base (underSky r) (shelter r) where
  app K := K.rise r
  natural u := u.winds r

/-- Smooth direct image. -/
@[instance_reducible]
def Breeze : SheafFamily (shelter r) where
  obj K := K.J r
  pull u := u.jPull r
  pull_id K x s := DFunLike.congr_fun (DFunLike.congr_fun (K.jPull_id r) x) (s x)
  pull_comp u v x s := DFunLike.congr_fun (DFunLike.congr_fun (jPull_comp r u v) x) (s _)

instance : Module ℂ (((Breeze r).obj K).stalk x) :=
  inferInstanceAs (Module ℂ ((K.J r).stalk x))

instance : (Breeze r).Linear ℂ where
  obj K := inferInstanceAs ((K.J r).Linear ℂ)
  pull u := (u.square r).linear

namespace Breeze

@[instance_reducible] def cup : (Breeze r).Pair (Breeze r) (Breeze r) where
  app K := K.jCup r
  natural u := (u.square r).cup

theorem cup_bilinear : (cup r).Bilinear ℂ :=
  fun _ => Stage.jCup_bilinear _ _

@[instance_reducible] def bar : (Breeze r).Hom (Breeze r) where
  app K := K.jBar r
  natural u x s := ((u.square r).bar x (s _)).symm

theorem bar_semilinear : (bar r).Semilinear (starRingEnd ℂ) :=
  fun _ => Stage.jBar_semilinear _ _

theorem bar_cup : (cup r).CommSq (cup r) (bar r) (bar r) (bar r) :=
  fun _ => Stage.jBar_cup _ _

theorem bar_invol : (bar r).comp (bar r) = (Breeze r).id :=
  Map.ext fun _ => Stage.jBar_involutive _ _

@[instance_reducible]
def cast : (Air r).Hom (Breeze r).ΓTh where
  app K := (K.air r).dRToJ (K.rise r)
  natural u a := ((u.square r).global_map a).symm

theorem cast_linear : (cast r).Linear ℂ :=
  fun _ => Stage.dRToJ_linear _ _

theorem cast_bijective : Function.Bijective ((cast r).app K) :=
  Stage.dRToJ_bijective _ _

theorem cast_cup : (airCup r).CommSq (cup r).ΓTh (cast r) (cast r) (cast r) :=
  fun _ => Stage.dRToJ_cup _ _

theorem cast_bar : (cast r).comp (Glob.bar.pre (wind r)) =
    (bar r).ΓTh.comp (cast r) :=
  Theory.Hom.ext fun _ => Stage.dRToJ_bar _ _

end Breeze

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
