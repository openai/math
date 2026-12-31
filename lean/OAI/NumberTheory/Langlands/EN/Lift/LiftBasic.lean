module

public import OAI.NumberTheory.Langlands.EN.Lift
public import OAI.NumberTheory.Langlands.EN.LiftGeo.LiftGeoBasic
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Basic metric properties of Gaussian lift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Lift

open Langlands

variable {K : LabelKit} {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C]
  {W : World K V} {S : LMS.Stage C n} {F : SGFun K.groupoid (Row.core C)}
  (L : Lift W S F) {A : Lab K}

theorem isometry_gen (A) : Isometry (L.gen.map (A := A)) :=
  Isometry.of_dist_eq L.gen_isometric

theorem tight_gen (x : State W.gen A) : L.gen.Tight x :=
  L.gen.isometric_iff.mp L.gen_isometric x

theorem tight_sunAt (p : RefSite V) (x : State W.gen A) :
    (L.geo p).Tight (W.sunAt p x) := by
  rw [LiftGeo.Tight, L.map_sunAt, (S.sun p).dist_zero, (W.sunAt p).norm]
  exact L.tight_gen x

theorem tight_sun (v) (x : State W.gen A) : (L.loc v).Tight (W.sun v x) :=
  L.tight_sunAt (.loc v) x

theorem map_sun (v) (x : State W.gen A) :
    (L.loc v).map (W.sun v x) = S.R v (L.gen.map x) :=
  L.map_sunAt (.loc v) x

theorem map_dilate [WorldLaw W] (x : State W.gen A) (t : ℝ) :
    L.gen.map (dilate t x) = dilate t (L.gen.map x) :=
  (L.isometry_gen A).dilate (L.gen.map_zero A) t x

end OAI.NumberTheory.Langlands.EN.Lift
