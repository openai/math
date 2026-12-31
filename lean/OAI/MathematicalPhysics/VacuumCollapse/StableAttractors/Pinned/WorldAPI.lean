module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Aligned -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Harbor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Support -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

-- internal

/-!
# Causal support

Background lemmas for spectral exclusion [V M]. Builds on `WorldImpl`
(which has propagation costs and reconstruction).

`World.origin` traces nonvanishing of a wave back to initial data or
forcing, causally between standard parts. Though the metric for the wave
can be wrinkly, the cones converge; we get causality on the background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
open scoped Accelerate

public section
noncomputable section

open scoped Source.Config

open Focus Aug Set Cyl ER Filter Topology
variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {p : ℋ (Play c)}

/-! ## Geometry on the base -/

namespace World
variable [c.Ready] (h : World v K p)
include h

theorem temporal {x : X 4} (hx : x ∈ tube 1) : TemporalAt 1 j.G x := /-impl-/
  (h.deck.good.glass_temporal hx).of_le (by budget c [])

theorem reg : (spacetime j.G).Regular 1 := /-impl-/ regular_spacetime fun _ => h.temporal

-- begin internal

private theorem bounded : ∃ C, ∀ x ∈ tube 1, temporalSize (j.G x) ≤ C := by
  have hp : Periodic (temporalSize ∘ j.G) j.root.L :=
    fun x => congrArg temporalSize (h.deck.good.glass_periodic x)
  obtain ⟨C, hC⟩ := ((PeriodCompact.tube h.positive _).image hp (fun x hx =>
    let ht := h.temporal hx
    (ht.temporal.temporalSize_cont.comp ht.smooth.continuousAt).continuousWithinAt)).bddAbove
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

-- end internal

/-- Speed bound on the aligned cylinder. -/
theorem speed :
    ∃ C > 0, ∀ x y : X 4, (spacetime j.G).Le x y → dist x y ≤ C*(y 0 - x 0) := /-impl-/ by
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨C, hC, hbound⟩ := temporal_norm_le 3 B
  refine ⟨C, hC, fun x y hle => ?_⟩
  let f : X 4 →L[ℝ] ℝ := C • ContinuousLinearMap.proj 0
  rw [mul_sub]
  apply hle.dist_le_coord h.reg (F := id) (f := f)
    (fun _ _ => contDiffAt_id) (fun _ _ => f.contDiff.contDiffAt)
  intro z hz w hw
  rw [fderiv_id, f.hasFDerivAt.fderiv]
  exact hbound _ (h.temporal hz).temporal (hB z hz) _ hw

/-- Causality transfers to lab coordinates. -/
theorem toLab {x y : X 4} (hxy : (spacetime j.G).Le x y) :
    (spacetime (j.root.G .inner)).Le (j.base.phi x) (j.base.phi y) := /-impl-/ by
  have hc := h.baseCharts.lower (j := 1) (by budget c [])
  have hm : MapsTo j.base.phi (tube 1) (tube 1) :=
    fun _ => (hc.phi_tube (by norm_num)).mpr
  refine hxy.map_le h.reg (regular_spacetime fun z hz =>
    (h.deck.good.bg.geometry.geo.good.good _ z hz).of_le (by budget c [])) ?_
  intro z hz
  change X 4 at z
  change z ∈ tube 1 at hz
  have hd : (spacetime j.G).diff (spacetime (j.root.G .inner)).toAtlas j.base.phi z =
      jac j.base.phi z :=
    (Atlas.diff_euclid hz (hm hz)).trans
      (eJac_of_cAt (tube_thick one_pos) hz (hc.phi_reg z))
  refine ⟨(Atlas.mapAt_from_euclid hz).mpr
    ((Atlas.plotAt_euclid hz).mpr
      ⟨?_, _, .rfl, .of_forall hc.phi_reg⟩), ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] using hm
  · rw [hd]
    exact (hc.phi_det le_rfl z).ne'
  · intro w hw
    rw [hd]
    change Future (j.root.G .inner _) _ _
    change Future (j.root.glass z) _ _ at hw
    rw [j.root.glass_align] at hw
    constructor
    · rw [← Mat.pull_bil]
      exact hw.1
    · rw [dtCov_dot, Play.phi, Source.chart_mv (hc.pose_reg _) (hc.pose_valid _),
        X.cons_zero, ← dtCov_dot w]
      exact hw.2

end World

/-! ## Wave cones -/

namespace Cone

open Wave
open Wave.Energy

variable [c.Ready] {p : Play c} (h : p.Host)
include h

theorem quiet_aligned {u : Field} {S : Set (X 4)}
    (hs : S ⊆ p.D) (hu : COn 2 u S)
    (he : ∀ x ∈ S, pds [0, 0] u x = (p.alignedEqn x).acc u x) :
    Quiet p.alignedEqn.prin u (pd 0 u) S := /-impl-/ by
  have hr : COn 1 p.alignedEqn S := fun _ hx =>
    (h.solves.alignedEqn_reg h.stage h.settings _ (hs hx)).lower (by budget c [])
  exact .of_linear
    ⟨fun x hx => (hr x hx).fst, fun _ hx =>
      h.solves.alignedEqn_good h.stage h.settings (hs hx)⟩
    (fun x hx => (hr x hx).snd.continuousAt.continuousWithinAt) hu he

-- begin internal

private theorem regular : (ST.coord p.D p.aligned).Regular 1 :=
  ST.regular_coord_temporal
    (by rw [Thick, h.stage.lip.closure_interior]; exact subset_closure)
    (fun _ hx => (h.solves.aligned_temporal hx).of_le (by budget c []))

private def body (D : Set (X 4)) (a : ℝ) (u f : Field) : Set (X 4) :=
  {x | x ∈ D ∧ ((x 0 = a ∧ (u x, pd 0 u x) ≠ 0) ∨ f x ≠ 0)}

/-- Trace nonzero data causally, for the aligned metric itself. -/
private theorem trace {a b : ℝ} (hab : a < b) {u f : Field}
    (hu : COn 2 u (p.slab (Icc a b)))
    (he : EqOn (forward p.alignedEqn u) f (p.slab (Icc a b)))
    {x : X 4} (hx : x ∈ p.slab (Icc a b)) (hn : (u x, pd 0 u x) ≠ 0) :
    ∃ y ∈ closure (body (p.slab (Icc a b)) a u f),
      (ST.coord p.D p.aligned).LeIn (p.slab (Icc a b)) y x := by
  let S := p.slab (Icc a b)
  let F := closure (body S a u f)
  -- Stage barriers give an escape window on the spatial interior.
  let U := interior p.D ∩ Wave.slab (Icc a b)
  have hw : Energy.Window (Icc a b) U := Harbor.window h.stage.closed h.stage.small
  have hcU : closure U = S := Harbor.closure_window h.stage.closed h.stage.cones hab
  have hesc : Escapes (fun y => (p.alignedEqn.prin y).metric) 1 U :=
    Harbor.escape fun _ _ => h.solves.barrier h.stage h.settings h.out
  have hs : U ⊆ S := hcU ▸ subset_closure
  have hq : Quiet p.alignedEqn.prin u (pd 0 u) (closure U \ F) := by
    rw [hcU]
    refine quiet_aligned h (fun _ hy => hy.1.1) (fun _ hy => hu _ hy.1) fun y hy => ?_
    apply sub_eq_zero.mp ((he hy.1).trans _)
    exact of_not_not fun hfy => hy.2 (subset_closure ⟨hy.1, Or.inr hfy⟩)
  have h₀ : ∀ y ∈ U \ F, y 0 = a → u y = 0 ∧ pd 0 u y = 0 := by
    intro y hy ht
    have : (u y, pd 0 u y) = 0 := of_not_not fun hn =>
      hy.2 (subset_closure ⟨hs hy.1, Or.inl ⟨ht, hn⟩⟩)
    exact Prod.mk.inj this
  have hj : ¬ jet u (pd 0 u) =ᶠ[𝓝[U] x] 0 := by
    have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcU.symm ▸ hx)
    have hv := (hu x hx).pd (i := 0) (show (1 : ℕ∞) + 1 ≤ 2 by decide)
    intro hj
    have hf := ((hu x hx).continuousAt.prodMk hv.continuousAt).eventually_ne hn
    obtain ⟨y, heq, hny⟩ := (hj.and (hf.filter_mono nhdsWithin_le_nhds)).exists
    exact hny (Prod.ext (congrFun heq none) (congrFun heq (some 0)))
  have hU : closure U ⊆ p.D := by rw [hcU]; exact fun _ hy => hy.1
  change ∃ y ∈ F, (ST.coord p.D p.aligned).LeIn S y x
  rw [← hcU]
  refine support_window hw hesc (regular h) hU ?_
    (isClosed_closure.inter isClosed_closure) hq h₀ hj
  intro y hy w hw
  rw [h.solves.aligned_prin (hU hy)] at hw
  exact (h.solves.aligned_temporal (hU hy)).temporal.wpOf_future.mp hw

-- end internal

end Cone

/-! ## Causality in the limit -/

namespace World
open scoped Dominance

variable [c.Ready] (h : World v K p)
include h

theorem near {x : ℋ (X 4)} (hx : Ev (x ∈ j.D.wedge)) :
    K.Bd (-1/4) (p.aligned x - j.G x) := /-impl-/ by
  have hz := (h.refl.pull hx).dom
  simp only [← Play.tensor_pull, Job.G, tensor, ← unpack_sub]
  exact Scale.Bd.of_dom (hz.clm unpackCLM)

-- begin internal

private theorem converge {a b : ℋ ℝ} {A B : ℝ} (hab : Ev (A ≤ a ∧ b ≤ B))
    {x y : X 4} {x' y' : ℋ (X 4)} (hx : Cv x' x) (hy : Cv y' y)
    (hLe : Ev ((ST.coord p.D p.aligned).LeIn (p.slab (Icc a b)) y' x')) :
    (spacetime j.G).Le y x := by
  refine (ST.limit_leIn_coord (d := fun [Cur] => p.D) (g := fun [Cur] => p.aligned)
    (E := fun [Cur] => p.slab (Icc a b)) h.reg
    (fun _ hz => h.inside hz.1)
    (h.valid.compact_slab (I := Icc A B) isCompact_Icc) ?_ ?_ hy hx).le
  · evt [hLe, h.host, h.stage, hab] with hLe hp hs hab
    rw [← hs]
    exact ⟨Cone.regular hp, fun _ hz => ⟨hz.1, Icc_subset_Icc hab.1 hab.2 hz.2⟩, hLe⟩
  intro z hz ε hε
  refine ⟨{w | dist (j.G w) (j.G z) < ε/2},
    (h.temporal (h.inside hz.1)).smooth.continuousAt (Metric.ball_mem_nhds _ (half_pos hε)), ?_⟩
  have hf : Ev (∀ w ∈ j.D.wedge, dist (p.aligned w) (j.G w) < ε/2) := by
    refine Ev.forall_iff.mpr fun w => Ev.imp_iff.mpr fun hw => ?_
    simp only [dist_eq_norm]
    dominance only [h.near hw, hε]
  evt [hf, h.stage] with hf hs
  intro w hw hm _
  rw [hs] at hm
  exact (dist_triangle _ (j.G w) _).trans_lt ((add_lt_add (hf w hm) hw).trans_eq (add_halves ε))

-- end internal

/-- Nonzero data have an origin (at initial slice or in forcing) causally
related in the limit. -/
theorem origin {a b : ℋ ℝ} {f u : ℋ Field}
    (ha : ordinary.Dom a 1) (hb : ordinary.Dom b 1) (hab : Ev (a < b))
    (hu : Ev (COn 2 u (j.base.slab (Icc a b))))
    (he : Ev (EqOn (forward p.alignedEqn u) f (j.base.slab (Icc a b))))
    {x : X 4} {x' : ℋ (X 4)} (hx : Ev (x' ∈ j.base.slab (Icc a b))) (hcx : Cv x' x)
    (hn : Ev ((u x', pd 0 u x') ≠ 0)) :
    ∃ (y : X 4) (y' : ℋ (X 4)), (spacetime j.G).Le y x ∧ Cv y' y ∧
      Ev (y' ∈ j.base.slab (Icc a b)) ∧
      (Ev (y' 0 = a ∧ (u y', pd 0 u y') ≠ 0) ∨ Ev (f y' ≠ 0)) := /-impl-/ by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  have hbd : Ev (-A ≤ a ∧ b ≤ B) := by
    evt [ha, hb]
    simp only [Real.norm_eq_abs, abs_one, mul_one, abs_le] at ha hb
    exact ⟨ha.1, hb.2⟩
  -- First go back to closure of the origins, by energy propagation.
  have ht : Ev (∃ z ∈ closure (Cone.body (j.base.slab (Icc a b)) a u f),
      (ST.coord p.D p.aligned).LeIn (p.slab (Icc a b)) z x') := by
    evt [h.host, h.stage, hab, hu, he, hx, hn] with hp hs hab hu he hx hn
    rw [← hs] at hu he hx ⊢
    exact Cone.trace hp hab hu he hx hn
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp ht
  -- Move infinitesimally for actual nonvanishing, and take standard part.
  have hn : Ev (∃ y' ∈ Cone.body (j.base.slab (Icc a b)) a u f, dist z y' < 1/K.val) :=
    hz.mono fun hz => Metric.mem_closure_iff.mp hz.1 _ (one_div_pos.mpr K.pos)
  obtain ⟨y', hy⟩ := Ev.exists_iff.mp hn
  have hdy : Ev (‖z-y'‖ ≤ 1/K.val) := hy.mono fun hy => by rw [← dist_eq_norm]; exact hy.2.le
  have hcv : Cv (z-y') 0 := cv_zero_iff.mpr (by dominance only [hdy])
  have hm : Ev (y' ∈ j.base.slab (Icc (-A) B)) := by
    evt [hy, hbd]
    exact ⟨hy.1.1.1, Icc_subset_Icc hbd.1 hbd.2 hy.1.1.2⟩
  obtain ⟨y, -, hcy⟩ := exists_cv_mem (h.valid.compact_slab isCompact_Icc) hm
  have hcz : Cv z y := by simpa using hcv.add hcy
  refine ⟨y, y', ?_, hcy, hy.mono fun hy => hy.1.1,
    Ev.or_iff.mp (hy.mono fun hy => hy.1.2)⟩
  exact h.converge hbd hcx hcz (hz.mono fun hz => hz.2)

end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
