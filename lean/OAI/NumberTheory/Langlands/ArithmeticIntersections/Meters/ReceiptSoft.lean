module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ShotSoft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console.Relay

/-!
# Fixed slopes are projected by the same flags
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]


open Arith Measurements Filter Lantern First
open scoped _root_.Topology

variable [VerticalSystem] [TestAPI]

lemma Written.mellow {p} [Fact p.Prime] (x : Story.Cube) (σ m t) :
    Written p fun a => mellow a.listener x σ m t :=
  fun _ => (Ink.heat m).sup (Ink.test (fun e => x.radio (e.ang _)) (fun _ => x.radio_valid _)
    (isDepth_peak σ x.a x.b m t))

namespace Drum

variable {o : OrdFrame} (d : Drum o) (c : Case o)

lemma soft_listed : (d.softShot c).Listed := by
  intro n p m t
  unfold softShot softTone
  exact Written.belt _ _ fun _ => ((Written.mellow _ _ _ _).echo (c.m.ι n)).echo (d.I n)

variable [Pricing] [ReadingGlow] {E} (h : Boxable E c)
include h

lemma approximates {p} (hp : p ∈ E) {t} (ht : 0 ≤ t) :
    Tendsto (fun j => dist ((d.shotOrd c).glimpse p t j)
      ((d.softShot c).glimpse p t j)^2) (sky o.U p) (𝓝 0) := by
  obtain ⟨_,_,_,_,u⟩ := d.illum_ord c h
  obtain ⟨_,_,_,_,v⟩ := d.soft_illum c h
  refine ((d.stiller c h t).comp (sky_n o.U p)).congr' ?_
  filter_upwards [sky_shines o.U p, (sky_n o.U p).eventually u, (sky_n o.U p).eventually v]
    with j hj uj vj
  have hm : (0 : ℝ) ≤ j.m := by positivity
  exact (hj.scans.dist_sq (j.L.sensorRow _) ((uj j.ear.listener hp).tame hm ht)
    ((vj j.ear.listener hp).tame hm ht) (d.soft_curve c h _ j.ear.listener hp hm ht)).symm

lemma soft_projected [HaveSun] {B : Base} [Full B.R] {T} {s} {u : Console o.U B}
    (good : u.Broadcasting E T s) {x} (hx : u.Projected E (d.shotOrd c) x) :
    u.Projected E (d.softShot c) x := by
  intro p hp t ht
  obtain ⟨a,ha⟩ := good.record hp
    ((d.soft_illum c h).sailed.affordable (d.soft_listed c) hp ht)
  have z := (good.live hp).square (hx hp _ ht) ha (d.approximates c h hp ht)
  rwa [dist_eq_zero.mp (sq_eq_zero_iff.mp z)]

end Drum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
