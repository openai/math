module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Afterglow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Hosts
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# High visit at the paired colours

At absolute dates and at the long chamber as well, the q visit
uses exactly the tablet. The p visit at the long paired chamber
has the same limiting calibration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Gig Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K}
variable {I : Type} {U : UFrame I}

namespace Spark

variable (b : Spark g)

def tablet : Tablet g := ⟨b.hub,b.twin.hub,b.colors⟩

lemma tablet_hub : b.tablet.hub = b.center := b.colors_hub

lemma tablet_right : b.tablet.col b.tablet.y = b.center := b.twin.colors_hub

lemma tablet_atTurn (r) : (b.atTurn r).tablet = b.tablet.shift r := by
  change Tablet.mk b.hub b.twin.hub (b.atTurn r).colors = _
  rw [show (b.atTurn r).colors = _ from funext (b.atTurn_colors r)]
  rfl

lemma tablet_shift_zero : b.tablet.shift 0 = b.tablet := by
  rw [← b.tablet_atTurn,b.atTurn_zero]

lemma tablet_rat (hb : b.Short) : g.clock.RatLen (b.tablet.shift 0).hub := by
  rw [tablet_shift_zero,tablet_hub]
  exact hb.rat.center


lemma tablet_tunes (U : UFrame I) (r : I → g.d.Leg → ℝ) :
    b.tablet.Tunes U r (b.bothSpin r) where
  paints a _ := by
    change Tendsto (fun i =>
      g.clock.shift (-r i) ((b.atTurn (r i)).colors a)) U.f (𝓝 (b.colors a))
    simp only [atTurn_colors, ClockData.shift_neg_shift]
    exact tendsto_const_nhds
  hubs := .of_forall fun _ => rfl
  xm := b.sub_union b.hub_mem
  ym := b.twin_sub_union b.twin.hub_mem

lemma bothSpin_zero (I : Type) :
    b.bothSpin (0 : I → g.d.Leg → ℝ) = b.both I := by
  refine Ramp.ext rfl ?_
  funext i
  change (b.atTurn 0).colors = _
  rw [b.atTurn_zero]; rfl

lemma tablet_tunes_zero (U : UFrame I) :
    b.tablet.Tunes U (0 : I → g.d.Leg → ℝ) (b.both I) :=
  b.bothSpin_zero I ▸ b.tablet_tunes U 0

end Spark

namespace Telemetry

variable {b : Spark g}

namespace Afterglow.Good
variable {x : Afterglow g s q I} (h : x.Good U b)
include h

lemma hosts : Hosts x.land x.visit := by
  cases e : x.land with
  | long _ => exact (h.long e).1
  | absolute _ =>
    obtain ⟨⟨k,hk⟩,vis⟩ := h.absolute e
    obtain ⟨i,hi,res⟩ := (h.nonneg.and h.restores).exists
    refine ⟨x.l.turns i,?_,fun _ => hi _, res, vis i⟩
    ext j a
    change x.k j _ = x.k i _
    rw [hk j,hk i]


lemma tunes : b.tablet.Tunes U x.land.r (x.pal b) := by
  rw [h.ref]
  exact b.tablet_tunes U _

lemma shot (hb : b.Short) :
    Shot U x.land (x.pal b) b.tablet x.visit 0 where
  eligible := h.eligible
  tunes := h.tunes
  hosts := h.hosts
  drift := by
    rw [h.ref,show x.visit.lag = x.l.lag from rfl,sub_self]
    exact tendsto_const_nhds
  rational := b.tablet_rat hb

end Afterglow.Good

namespace Wave.OK

variable {w : Wave g s q p I} (hw : w.OK U)
include hw

lemma displacement :
    Tendsto (w.x.lag - w.y.lag) U.f (𝓝 0) := by
  change Tendsto (fun i => w.x.lag i - w.y.lag i) _ _
  simpa only [Function.comp_def,Config.lag_mul,Config.lag_inv,Config.lag_one,
      Lander.lag_motion,sub_eq_add_neg]
    using ((g.continuous_lag s).tendsto 1).comp hw.close

lemma shot_right (hb : b.Short) :
    Shot U w.glow.land (w.glow.pal b) b.tablet w.y.visit 0 where
  eligible := (hw.glow hb).eligible
  tunes := (hw.glow hb).tunes
  hosts := w.y_mem
  drift := hw.displacement
  rational := b.tablet_rat hb

end Wave.OK
end Telemetry
end OAI.NumberTheory.Langlands.ArithmeticShtukas
