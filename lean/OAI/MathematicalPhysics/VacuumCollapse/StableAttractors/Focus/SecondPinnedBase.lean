module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedTesting -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI

-- internal

/-!
# Housing the surgery construction

Before using the periodic evolution estimates we have to package
the approximate play as an admissible background. Most of the
requirements are simple regularity consequences of [V] K and the
reference deck. Around the source we have additional work to ensure
the outflow conditions.

Main result: `Presented.polyBase`; see `Second.Aug.Poly` for
what that's packaging. `Companion.guards` and `inward` give
additional margins needed even after editing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
open scoped Accelerate
public section
noncomputable section

open scoped Dominance Source.Config

open Aug Gauge Set Metric Filter Topology ER Cyl Wedge
open Source (Config)

variable {c : Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {p q : ℋ (Play c)}
local notation "k" => K.val

namespace Presented
variable (h : Presented v K p)
include h

/-! ## Returning to companions -/

omit [c.Ready] in
/-- The edited play is a companion. -/
theorem companion {u : ℋ (Feed ℝ)} (hu : Retune K p u) (hq : Edited K p u q) :
    Companion v K p q := /-impl-/ by
  refine ⟨h, ?_, hq.candidate.mono fun h => h.solves, ?_⟩
  · evt [hq.stage, hq.feed, hu.speed, h.approx.fixed] with he hf hs hb
    refine ⟨he.trans hb.1, ?_⟩
    unfold Play.rates Feed.rates
    rw [hf, hs]
    exact hb.2
  · apply hq.close.mono_norm
    evt [h.approx.fixed] with hf
    rw [← dist_eq_norm, ← hf.1, dist_comm]
    exact le_rfl

/-! ## Polynomial base -/

theorem candidate : Ev p.Candidate := /-impl-/ by
  obtain ⟨r, -, hr⟩ := h.approx.tail
  obtain ⟨C, -, hs⟩ := snap_estimate c (c.r+1) (by budget c [])
  evt [hr, h.approx.solves, h.stage] with hr hp hv
  obtain ⟨v, hv', he⟩ := hs 0 p.tail p.slots _
    ((hr.lower (by omega)).mono (le_max_left _ _)) (le_max_right _ _)
  exact ⟨hp, Snap.hasC_iff.mpr ⟨v, hv'.has, he.mono fun _ hy => hv.small hy⟩⟩

theorem metric_limit (x : ℋ (X 4)) (hx : Ev (x ∈ j.D.wedge)) :
    ∃ g, Cv (p.G x) g ∧ Temporal (unpack g) := /-impl-/ by
  obtain ⟨-, z, hz, ht⟩ := h.lab_origin (h.refl.phi_in hx)
  have hb : K.Bd (-1/4) (p.G x - j.base.g (p.phi x)) := h.refl.g hx
  exact ⟨z, hz.perturb_bd hb (by norm_num), ht⟩

theorem ray_limit (t : ℋ ℝ) (w : List (Fin 4)) (hw : w.length ≤ 3*c.W) :
    ordinary.Dom (pds w p.g (p.ray t)) 1 := /-impl-/ by
  simp only [Play.ray, ← h.soundD.center]
  have h₁ := (h.refl.axis_duo t (show w.length < watch c by budget c [hw])).2
  have h₂ := (h.lab_origin (h.refl.phi_in (Ev.all (h.soundD.axis_mem_wedge t)))).1
  have hd := forget_drift (j := j) (h₁.mono (by dominance only [drift_mag K j]))
  exact (hd.along_add (h₂.lower (by budget c [hw]))).along_bound _ le_rfl

omit [c.Ready] in
theorem inputs : ∃ (B : Set (X 3)) (r : ℋ ℝ), Box B ∧ K.Modt r ∧
    Ev (p.feed.Bound c B (forceReg c) r) := /-impl-/ by
  obtain ⟨a, ha, hm⟩ := h.approx.msg (profileReg c)
  obtain ⟨b, hb, hf⟩ := h.approx.force
  have box : Box j.box := Box.of_axis h.guard.compact fun x hx => (h.guard.packed x hx).1
  refine ⟨j.box, max (max a b) ‖j.base.feed.speed‖, box, by dominance only [ha, hb], ?_⟩
  evt [hm, hf, h.approx.profile, h.approx.fixed] with hm hf hp he
  have he : p.feed.speed = j.base.feed.speed := he.2
  exact ⟨by rw [he]; exact le_max_right .., hp, hm.mono (le_max_of_le_left (le_max_left ..)),
    (hf.lower (by unfold forceReg; omega)).mono (le_max_of_le_left (le_max_right ..))⟩

theorem monitor : K.Modt (p.monitor j.base.toStage) := /-impl-/ by
  obtain ⟨b, hb⟩ := h.G_poly
  obtain ⟨hf, hs⟩ := h.refl.displays
  exact ⟨_, (hf.bd.mpr fun x _ => (hb x).lower (wm _)).prodMk_max
    ((hs.bd (b := 0)).mpr fun t _ => (h.refl.slotsK t).mono (by dominance only))⟩

/-- Channel support margins persist: the lab region that matters
is the image by `phi` of a fixed region, and `phi` is uniformly
close to the base map. -/
theorem channels : ∃ d > 0, Ev (j.base.par.Channels ⊤
    {x | closedBall x d ⊆ p.inside} d) := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := h.house.settings.buffer h.baseCharts
  have hb : Ev (∀ y, dist (j.base.phi y) (p.phi y) ≤ d/2) := by
    refine Ev.forall_iff.mpr fun y => ?_
    have hb : K.g.Dom (p.phi y - j.base.phi y) (j.drift k) := (h.full y).sub.val
    simp only [dist_comm (j.base.phi _) _, dist_eq_norm]
    dominance only [hb, Companion.fee K j, hd]
  refine ⟨_, half_pos hd, ?_⟩
  evt [hb, h.approx.fixed, h.approx.solves] with hb hf hs
  rw [← hf.1]
  exact hc.transfer hd.le hf.1 h.baseCharts
    (fun t _ => hs.charts.pose_valid t)
    (fun y _ => (hs.charts.psi_reg y).continuousAt)
    (fun y _ => hb y)

theorem settings_ok : Ev p.Settings := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := h.channels
  evt [hc, h.approx.fixed] with hc hf
  exact h.house.settings.of_buffer hf.1 hd.le (by unfold Play.Buffer; rw [hf.1]; exact hc)

end Presented

/-!
## Guard

We need outflow even with slice perturbations (`Aug.Play.Guard`,
a test against nearby admissible data on one slice). We get stronger
pointwise metric margins `GuardsAt` for such slices, using
`Guards.stability` from `Third.Wedge.Robust`.
We work with `q` a companion: we also want margins at `q` itself,
and it'll just be a special case of the tests.

Compare outflow arguments in [V] K8.6, L7.1.
Here we have the following variant instead of e.g. directly
estimating Taylor remainder by tail splitting. We can afford slice
jet perturbations of size `k^(-1/4)`, the same size as the metric
difference. Within a microscopic window (radius to power `N+1`
dominated by this size in our gauge), outflow can use Taylor control —
bounded derivatives in this gauge, on `q` itself by `micro_duo`;
the test slice will have alignment at the source by the pose equation
(`Testing`). Outside such window one can use value closeness alone.
-/

namespace Companion

variable (h : Companion v K p q)
include h

-- begin internal

private theorem tests_guarded :
    Ev (j.D.Guards q.aligned j.D.wedge ∧ q.Guard false (k ^ (-1/4 : ℝ))) := by
  -- Use SliceSafe with a standard guard margin but k-dependent tolerance.
  have hd := h.deck
  have hwinds := hd.good.winds
  have hrates : Source.Good c j.D.b := hd.nest.rates.symm ▸ h.house.feed.rates
  have gb : j.D.Guards j.base.aligned j.D.wedge :=
    hd.nest.guards.mono (fun _ h => h.1)
  have ht : ¬ K.g.Dom (1 : ℋ ℝ) (k ^ (-1/4 : ℝ)) := by dominance only
  suffices ∃ δ > 0, Ev (j.D.SliceSafe c q.aligned j.D.wedge (k ^ (-1/4 : ℝ)) δ) by
    obtain ⟨δ, hδ, hs⟩ := this
    have hk : Ev (0 ≤ k ^ (-1/4 : ℝ)) := by dominance only
    evt [hk, hs, h.fixed, h.solves] with hk hs hf hv
    have he : q.D = j.D.wedge := by rw [hf.1]; rfl
    have hb := hf.2.trans hd.nest.rates.symm
    exact ⟨hs.guards h.soundD he hb hk hδ hv, hs.guard h.soundD he hb hk hδ⟩
  refine gb.stability h.soundD hrates h.pos hd.nest.echo (Or.inr rfl)
    (fun x hx => (hwinds.aligned_reg x (h.inside hx)).continuousAt.continuousWithinAt)
    hwinds.aligned_echo ht ?_ ?_
  · intro x hx
    simp only [← Play.tensor_pull, tensor, ← unpack_sub]
    exact (h.pull hx).dom.clm unpackCLM
  · intro x hx hz
    simp only [← Play.tensor_pull]
    have small : K.Bd (-1/(20*c.N)) (j.D.rel x) := by
      dominance only [hz, show 1 ≤ c.N by budget c []]
    have d := (h.micro_duo hx small (show (c.N+1 : ℕ) ≤ 4*c.N+10 by budget c [])).1
    have hb : K.g.Sym (c.N+1 : ℕ) j.base.pull x 1 1 :=
      ((h.ref_pull hx).lower (by budget c [])).of_ordinary
    exact ((d.mono (by dominance only)).along_add hb).along_unpack

-- end internal

/-- Metric margins on the wedge. -/
theorem guards : Ev (j.D.Guards q.aligned j.D.wedge) := /-impl-/
  (tests_guarded h).mono And.left

/-! ## Lab cone -/

/-- The geometric cone condition after change of chart is stable:
compare pose jets. -/
theorem inward : ∃ ε > 0, Ev (j.D.InwardImage q.phi ε) := /-impl-/ by
  refine Drum.InwardImage.stable_cv h.baseCharts.pose_valid h.pos h.baseCharts.pose_per
    h.deck.nest.inward ?_
    (fun _ _ ht => (h.slotsCv ht).fst.fst.lower (by budget c []))
  evt [h.fixed, h.solves] with hf hq
  have he : q.L = j.root.L := congrArg Stage.L hf.1
  rw [← he]
  exact hq.charts.pose_per

end Companion

/-- Non-wave part of the polynomial base hypotheses. -/
theorem Presented.polyBase (h : Presented v K p) : PolyBase K j.base.toStage p := /-impl-/ by
  refine ⟨h.approx.fixed.mono fun h => h.1, h.house.stage, h.settings_ok, h.approx.feed, h.candidate,
    ?_, h.metric_limit, ?_, h.ray_limit, h.inputs, h.monitor, h.channels, ?_⟩
  · exact ⟨_, cv_const.congr_ev (h.approx.fixed.mono fun h => h.2.symm),
      h.house.feed.rates, h.house.feed.near⟩
  · intro t
    obtain ⟨-, z, hz, hv⟩ := h.origin t
    exact ⟨z, h.refl.originCv _ hz, hv⟩
  · exact ⟨k ^ (-1/4 : ℝ), by dominance only, Ev.and (by dominance only)
      ((Companion.tests_guarded h.refl).mono And.right)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
