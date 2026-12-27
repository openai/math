module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Delivery

/-!
# Each fleet is ready

Readiness for use as a fixed analytic recurrence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet
open _root_.CategoryTheory CategoryTheory Rope P3.Vol P3.Paired Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {B : Basin} (F : Fleet B)

lemma lane_nonneg (U : Entries F.S) (n : ℤ) :
    (F.lane U n).seq.toShape.Nonneg :=
  litY_nonneg _ _ _ _

variable {I : Type} {u v : I → ℝ}
    (hp : Poly u v) (he : ExpLin v u) (U : Entries F.S)

section
include hp he

lemma sails : Pond.Sails (pmSys _) u v (fun _ => F.cove.pmY U) :=
  (Cove.Control.const v F.cove).sailsY hp he (fun _ => U.property)

lemma crew {n : I → ℤ} (hn : Poly u (fun i => n i)) :
    Lines.Crew u v n (fun _ => F.lines U) :=
  (Control.const v F).crew hp he hn (fun _ => U.property)

lemma perturbation {n : I → ℤ} (hn : Poly u (fun i => n i)) (t : I → Tag) :
    Ticks u v (fun _ => 5) (fun _ => 10*F.P.T)
      (fun i => (((F.pair U).blocks - Blocks.basic _).get (t i) (n i)).mat) := by
  rw [pair_blocks]
  exact (F.sails hp he U).perturbation hp F.quality (program_quality _)
    t hn (F.crew hp he U hn) (F.crew hp he U (dst_cost hn t))

end

lemma pace_poly : Poly speed pace := by
  unfold pace
  growth_bound

lemma speed_exp : ExpLin pace speed := by
  unfold pace
  growth_bound

theorem beacon : Beacon F.archive where
  zero := F.zero
  splits := F.splits
  nonneg := F.lane_nonneg
  slender U := (Control.const pace F).slender pace_poly speed_exp (Poly.refl speed)
    (fun _ => U.property)
  ticks U := ⟨_,fun t => F.perturbation pace_poly speed_exp U (Poly.refl speed) (fun _ => t)⟩
  ticks_map {U V} f :=
    (Control.const pace F).laneCoeff pace_poly speed_exp (Poly.refl speed)
      (fun _ => U.property) (fun _ => V.property) f.hom

theorem ready : Ready F.manifest := F.beacon.ready

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet
