module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Soft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.MetricSoft

/-!
# Smooth-direct-image theory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

namespace Breeze
open SheafFamily

@[instance_reducible]
def openTo : (Breeze r).Map (updraft r) (SmF.pre (wind r)) where
  app K := K.jOpen r
  natural := by
    intro K L u x s
    exact ((Sheaf.Map.rebase_eq_iff ..).mp (u.square r).natural x s).symm

theorem openTo_linear : (openTo r).Linear ℂ :=
  fun _ => Stage.jOpen_linear _ _

theorem openTo_bar : (openTo r).comp (bar r) =
    (SmF.bar.pre (wind r)).comp (openTo r) :=
  Map.ext fun _ => Stage.jOpen_bar _ _

theorem openTo_cup : (cup r).CommSq (SmF.cup.pre (wind r)) (openTo r) (openTo r) (openTo r) :=
  fun _ => Stage.jOpen_cup _ _

theorem openTo_cast : (openTo r).ΓTh.comp (cast r) = SmF.fromGlob.pre (wind r) :=
  Theory.Hom.ext fun _ => Stage.dRToJ_open _ _

end Breeze

/-- Hypercohomology theory via smooth direct image. -/
abbrev Cadence := (Breeze r).rTh

namespace Cadence
open SheafFamily

abbrev bar : (Cadence r).Hom (Cadence r) := (Breeze.bar r).rTh

theorem bar_semilinear : (bar r).Semilinear (starRingEnd ℂ) :=
  (Breeze.bar_semilinear r).rTh

theorem bar_invol : (bar r).comp (bar r) = (Cadence r).id :=
  (Map.comp_rTh _ _).symm.trans ((congrArg (fun u => u.rTh) (Breeze.bar_invol r)).trans (id_rTh _))

abbrev toSm : (Cadence r).Hom (Sm.pre (wind r)) := (Breeze.openTo r).rTh

theorem toSm_bar : (toSm r).comp (bar r) = (Sm.bar.pre (wind r)).comp (toSm r) :=
  without_expected_type Map.rTh_sq' (Breeze.openTo_bar r)

theorem toSm_linear : (toSm r).Linear ℂ :=
  (Breeze.openTo_linear r).rTh

abbrev cast : (Air r).Hom (Cadence r) := (Breeze r).unitToTh.comp (Breeze.cast r)

theorem cast_linear : (cast r).Linear ℂ :=
  ((Breeze r).unitToTh_linear ℂ).comp (Breeze.cast_linear r)

theorem toSm_cast : (toSm r).comp (cast r) = Sm.fromGlob.pre (wind r) := by
  apply Theory.Hom.ext
  intro K a
  change (K.jOpen r).RΓ ((K.J r).η.Γ _) = (K.air r).deRham.η.Γ ((K.air r).dRToΓ a)
  rw [Sheaf.Map.RΓ_η]
  exact congrArg _ ((K.air r).dRToJ_open (K.rise r) a)

end Cadence

end SNC

theorem Stage.qi_η_of_pair {X : Type} [TopologicalSpace X] (M : Stage X) {A : Sheaf X}
    (p : M.deRham.Pair A A) (u : ∀ x a, p x (M.germ x 1) a = a) :
    A.η.Γ.QI := by
  have := M.t2
  have := M.paracompactSpace
  exact A.qi_η.Γ_soft (M.soft_of_pair p u) A.flabby_R.soft

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

theorem qi_j_η : (K.J r).η.Γ.QI := by
  apply (K.dome r).qi_η_of_pair ((K.jCup r).comp (K.jPlain r) (K.J r).id)
  intro x a
  change K.jCup r x (K.jPlain r x ((K.dome r).germ x 1)) a = _
  rw [K.jPlain_germ r (K.dome r).good_one,map_one]
  exact Stage.jCup_one_left ..

namespace Cadence

theorem cast_qi : ((cast r).app K).QI :=
  (K.qi_j_η r).comp (DG.Hom.qi_of_bijective _ (Breeze.cast_bijective K r))

theorem toSm_qi : ((toSm r).app K).QI := by
  change (K.jOpen r).RΓ.QI
  apply (K.qi_j_η r).comp_right_iff.mp
  rw [show (K.jOpen r).RΓ.comp _ = (K.air r).deRham.η.Γ.comp (K.jOpen r).Γ
      from DG.Hom.ext (K.jOpen r).RΓ_η]
  exact ((K.air r).qi_η_of_pair _ (K.air r).deRhamCup_one_left).comp
    (DG.Hom.qi_of_bijective _ (Stage.jOpen_Γ_bijective _ _))

end Cadence

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
