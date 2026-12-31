module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondClearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEAttach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondHomeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossingAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindClear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindDecode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWindHorizon -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI

-- internal

/-!
# Aligned ray API

Segments, past flights and labels, high-order tail asymptotics
away from the poles, through-H flight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

open scoped Accelerate FastAdditive
set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology Ray Cyl Wedge

variable {c : Source.Config}

@[expose] section

/-- Interior-to-H launch. -/
structure Pilot (s : Station c) (t : ℝ) (z : Phase 3) : Prop where
  ne : z.2 ≠ 0
  inside : s.airGap (event t z) < 0

/-- Aligned landing point at observation time u. -/
def land (s : Station c) (t : ℝ) (z : Phase 3) (u : ℝ) :=
  event u (flow s.glass 0 t u z)

/-- Comoving phase at observation time u, referenced to zero. -/
def frost (s : Station c) (t : ℝ) (z : Phase 3) (u : ℝ) :=
  uncomPhase focus s.v 0 u (flow s.glass 0 t u z)

end

lemma glass_align (s : Station c) : s.glass = s.orbit.aligned := /-impl-/
  funext (ER.tensor_pullTen _ _)

variable [c.Ready] {s : Station c} {x : X 4} {t u : ℝ} {z : Phase 3}
local notation "H" => (s.H Side.inner)
local notation "G" => (s.G Side.inner)

/-! Membership tests for a wedge in aligned (glass) coordinates. -/
namespace Deck
variable {D : Drum} (h : s.Deck D)
include h
omit [c.Ready]

lemma punct_iff : x ∈ D.punct ↔ X.tail x ≠ focus := /-impl-/ by rw [Drum.punct, h.sound.center]; rfl

lemma punct_of_clear (hx : x ∈ s.clear) : x ∈ D.punct := /-impl-/
  h.punct_iff.mpr (clear_nonfocus hx)

lemma air_wedge (hx : s.airGap x ≤ 0) : x ∈ D.wedge := /-impl-/
  h.good.solves.charts.psi_phi x ▸ h.nest.inside _ hx

lemma air_interior (hx : s.airGap x ≤ 0) (hp : x ∈ D.punct) :
    x ∈ interior (D.wedge ∩ D.punct) := /-impl-/ by
  rw [interior_inter, D.isOpen_punct.interior_eq]
  have e := h.nest.strict _ hx
  rw [h.good.solves.charts.psi_phi] at e
  exact ⟨e hp, hp⟩

end Deck

namespace Good
variable (hs : s.Good)
include hs

set_option linter.unusedSectionVars false -- uniform hs and [c.Ready] API

lemma biAttractor : BiAttractor s.G s.H := /-impl-/ hs.geo.biAttractor

lemma horTwo : IsHorizon 2 .inner G univ H := /-impl-/
  (hs.biAttractor.attractor _).horizon.of_le (by decide)

lemma sideTwo : GoodSide 2 .inner G := /-impl-/
  (hs.biAttractor.attractor _).good.of_le (by decide)

lemma hasNS : ∃ p, NorthSouth G s.L H s.mark.orbit p := /-impl-/
  hs.geo.ns.imp fun _ => And.left

-- begin internal

omit hs [c.Ready] in
private lemma gen_pole {p : Orbit} (ho : IsOrbit G s.L p) (hp : p.On .inner H) :
    p.ang 0 ∈ s.poles := by
  refine ⟨(hp 0).1, ?_⟩
  rw [ho.hor hp]
  simpa using ho.ang_periodic 0

private lemma pole_echo {θ : X 3} (hp : θ ∈ s.poles) :
    Function.Periodic (fun t => horFlow .inner G H 0 t θ) s.L := by
  intro t
  dsimp only
  rw [← hs.horTwo.flow_trans hs.sideTwo 0 s.L _ (ne_zero_of_mem_shell hp.1), hp.2]
  simpa only [zero_add] using congrFun ((hs.geo.horPeriodic _).hor_flow (hs.geo.periodic _) .inner 0 t) θ

private lemma pole_fixed {θ : X 3} (hp : θ ∈ s.poles) (n : ℤ) :
    horFlow .inner G H 0 (n * s.L) θ = θ := by
  refine Eq.trans ?_ ((hs.horTwo.flow_self (mem_univ 0) (ne_zero_of_mem_shell hp.1)).trans (ang_of_mem hp.1))
  simpa using (hs.pole_echo hp).zsmul n 0

-- end internal

lemma poles_eq {south : Orbit} (h : NorthSouth G s.L H s.mark.orbit south) :
    s.poles = {s.mark.orbit.ang 0, south.ang 0} := /-impl-/ by
  ext θ
  change _ ↔ θ = _ ∨ θ = _
  constructor
  · intro hp
    apply or_iff_not_imp_left.mpr
    intro hn
    refine tendsto_nhds_unique tendsto_const_nhds ((h.late hs.pos hp.1 hn).congr fun n => ?_)
    simpa using hs.pole_fixed hp (n : ℤ)
  · rintro (rfl | rfl)
    · exact gen_pole h.north h.liftN
    · exact gen_pole h.south h.liftS

lemma poles_finite : s.poles.Finite := /-impl-/ by
  obtain ⟨_, h⟩ := hs.hasNS; rw [hs.poles_eq h]; exact finite_singleton _ |>.insert _

lemma north_pole : s.mark.orbit.ang 0 ∈ s.poles := /-impl-/ by
  obtain ⟨_, h⟩ := hs.hasNS; exact gen_pole h.north h.liftN

lemma poles_tile (n : ℕ) (hn : 0 < n) : (s.tile n).poles = s.poles := /-impl-/ by
  obtain ⟨p, h⟩ := hs.hasNS
  have h' : NorthSouth G (s.tile n).L H s.mark.orbit p :=
    { h with north := h.north.tile n, south := h.south.tile n }
  exact ((hs.tile hn).poles_eq h').trans (hs.poles_eq h).symm

lemma glass_temporal (hx : x ∈ tube 1) :
    TemporalAt (8 * c.N) s.glass x := /-impl-/ by
  rw [glass_align]; exact hs.winds.aligned_temporal _ hx

lemma glass_periodic : Periodic s.glass s.L := /-impl-/ by
  rw [glass_align]; exact hs.winds.aligned_echo

-- begin internal

private lemma maps : s.orbit.Charts (Aug.mid c) := hs.solves.charts

-- end internal

lemma airGap_open : IsOpen {x | s.airGap x < 0} := /-impl-/ by
  exact hs.horTwo.open_gap_neg.preimage hs.maps.homeo.continuous

lemma phi_echo_int (n : ℤ) (x : X 4) :
    s.orbit.phi (x + X.cons (n * s.L) 0) = s.orbit.phi x + X.cons (n * s.L) 0 := /-impl-/
  (hs.winds.echo.zsmul n).chart x

lemma airGap_periodic : Periodic s.airGap s.L := /-impl-/ by
  intro x
  exact (congrArg (gap H) (hs.winds.echo.chart x)).trans (gap_periodic (hs.geo.horPeriodic _) _)

lemma airGap_focus (t : ℝ) : s.airGap (X.cons t focus) = 0 := /-impl-/ hs.gap_ray t

lemma airGap_tube (hx : s.airGap x ≤ 0) : x ∈ interior (tube 1) := /-impl-/ by
  rw [tube_interior]
  have ha : s.orbit.phi x ∈ tube 0.5 :=
    (sub_nonpos.mp hx).trans (hs.horTwo.lt_half_univ _).le
  exact (tube_mem.mp ((hs.maps.phi_tube (by norm_num)).mp ha)).trans_lt (show _ < 1 by norm_num)

lemma mem_clear (hx : x ∈ interior (tube 1)) (hp : X.tail x ≠ focus)
    (ht : x ∈ interior {x | TemporalAt ⊤ s.glass x}) : x ∈ s.clear := /-impl-/ by
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hx, mem_interior_iff_mem_nhds.mp ht,
    (show ContinuousAt X.tail x by fun_prop).eventually_ne hp] with y hy hT hp
  exact ⟨hy, hp, hT⟩

lemma clear_airGap (hx : s.airGap x ≤ 0) (hp : X.tail x ≠ focus) :
    x ∈ s.clear := /-impl-/ by
  obtain ⟨D, hd, -⟩ := hs.exists_deck
  exact hs.mem_clear (hs.airGap_tube hx) hp (hd.temporalAt ⟨hd.air_wedge hx, hd.punct_iff.mpr hp⟩)

lemma clear_inside (hx : s.airGap x < 0) : x ∈ s.clear := /-impl-/ by
  refine hs.clear_airGap hx.le fun he => hx.ne ?_
  rw [← X.cons_tail x, he, hs.airGap_focus]

-- begin internal

private lemma fromAir (x) (k : ℕ∞) : ChartAt k s.orbit.phi x := by
  obtain ⟨_, hd, -⟩ := hs.exists_deck
  exact { hs.winds.charted.chart x with
    reg := (hd.phi x (mem_univ _)).of_le (WithTop.coe_le_coe.mpr le_top) }

private lemma toAir (x) (k : ℕ∞) : ChartAt k s.orbit.psi x := by
  obtain ⟨_, hd, -⟩ := hs.exists_deck
  exact { hs.winds.charted.unchart x with
    reg := (hd.psi x (mem_univ _)).of_le (WithTop.coe_le_coe.mpr le_top) }

omit hs [c.Ready] in
private lemma pullEuler : s.glass = pullMetric s.orbit.phi G := glass_align _

private lemma pullAir : pullMetric s.orbit.psi s.glass = G := by
  rw [glass_align]
  exact hs.winds.charted.pull_unchart

-- end internal

lemma clear_euler (hx : x ∈ s.clear) :
    TemporalAt ⊤ G (s.orbit.phi x) := /-impl-/ by
  rw [← hs.pullAir]
  apply (hs.toAir _ _).temporalAt
  rw [hs.maps.psi_phi]
  exact temporal_clear hx

/-! ### Phase changes -/

lemma event_euler (t : ℝ) (z : Phase 3) :
    event t (s.euler t z) = s.orbit.phi (event t z) := /-impl-/
  (hs.fromAir (event t z) 0).event_cot

lemma event_align (t : ℝ) (z : Phase 3) :
    event t (s.align t z) = s.orbit.psi (event t z) := /-impl-/
  (hs.toAir (event t z) 0).event_cot

lemma euler_reg (t : ℝ) (z : Phase 3) :
    CAt ⊤ (fun p => s.euler p.1 p.2) (t, z) := /-impl-/
  (hs.fromAir (event t z) ⊤).cot_reg

lemma align_reg (t : ℝ) (z : Phase 3) :
    CAt ⊤ (fun p => s.align p.1 p.2) (t, z) := /-impl-/
  (hs.toAir (event t z) ⊤).cot_reg

lemma align_euler (t : ℝ) (z : Phase 3) : s.align t (s.euler t z) = z := /-impl-/ by
  exact hs.winds.charted.unchart_chart t z

lemma euler_align (t : ℝ) (z : Phase 3) : s.euler t (s.align t z) = z := /-impl-/ by
  exact hs.winds.charted.chart_unchart t z

lemma euler_echo (t : ℝ) (z : Phase 3) (n : ℤ) :
    s.euler (t + n * s.L) z = s.euler t z := /-impl-/ by
  exact congrFun (Zoom.echo_lift (hs.phi_echo_int n) t) z

lemma euler_dil (t : ℝ) (z : Phase 3) (r : ℝ) :
    s.euler t (Ray.dil r z) = Ray.dil r (s.euler t z) := /-impl-/
  cot_dil _ _ _ _

lemma euler_tube : event t (s.euler t z) ∈ tube 1 ↔ event t z ∈ tube 1 := /-impl-/ by
  rw [hs.event_euler]; exact hs.maps.phi_tube (by norm_num)

lemma euler_ne : (s.euler t z).2 ≠ 0 ↔ z.2 ≠ 0 := /-impl-/ by
  refine ⟨fun h => ?_, (hs.fromAir (event t z) 0).cot_snd_ne⟩
  rw [← hs.align_euler t z]
  exact (hs.toAir (event t (s.euler t z)) 0).cot_snd_ne h

lemma cov_euler (hx : event t z ∈ tube 1) :
    cov (s.glass (event t z)) 0 z.2 =
      (jac s.orbit.phi (event t z)).tp.mv
        (cov (G (event t (s.euler t z))) 0 (s.euler t z).2) := /-impl-/ by
  rw [pullEuler]
  exact (hs.fromAir (event t z) 0).momentum_pull («G» := s.G .inner)
    (hs.sideTwo.good _ ((hs.maps.phi_tube (by norm_num)).mpr hx)).eventually_temporal.self_of_nhds 0

lemma euler_segment :
    Segment G t u (s.euler t z) (tube 1) ↔ Segment s.glass t u z (tube 1) := /-impl-/ by
  constructor
  · intro h
    rw [← hs.pullAir] at h
    rw [← hs.align_euler t z]
    exact h.map_cot (fun _ _ => hs.toAir _ _) (fun _ => (hs.maps.psi_tube (by norm_num)).mpr)
  · intro h
    rw [pullEuler] at h
    exact h.map_cot (fun _ _ => hs.fromAir _ _) (fun _ => (hs.maps.phi_tube (by norm_num)).mpr)

-- begin internal

private lemma euler_flows (hu : Flows s.glass 0 t u z) :
    flow G 0 t u (s.euler t z) = s.euler u (flow s.glass 0 t u z) := by
  rw [pullEuler] at hu ⊢
  exact (hu.map_cot_null (fun _ _ => hs.fromAir _ _)).2

-- end internal

lemma euler_flow (hu : Segment s.glass t u z (tube 1)) :
    flow G 0 t u (s.euler t z) = s.euler u (flow s.glass 0 t u z) := /-impl-/
  hs.euler_flows hu.1

lemma euler_land (hu : Segment s.glass t u z (tube 1)) :
    s.orbit.phi (s.land t z u) = event u (flow G 0 t u (s.euler t z)) := /-impl-/ by
  rw [hs.euler_flow hu, hs.event_euler]; rfl

section
omit hs
variable {f g : X 3 → X 3} {p : X 3}

lemma sky_kernel (hp : p ≠ 0) (hf : fderiv ℝ f p p = 0) :
    SkyRank f p ↔ ∀ v, fderiv ℝ f p v = 0 → ∃ r : ℝ, v = r • p := /-impl-/ by
  have ha : p ⬝ᵥ p ≠ 0 := by simpa
  constructor
  · intro h v hv
    refine ⟨(p ⬝ᵥ v)/(p ⬝ᵥ p), sub_eq_zero.mp (h _ ?_ ?_)⟩
    · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ ha, sub_self]
    · rw [map_sub, map_smul, hv, hf, smul_zero, sub_self]
  · intro h v hv he
    obtain ⟨r, rfl⟩ := h v he
    rw [dotProduct_smul, smul_eq_mul] at hv
    rw [(mul_eq_zero.mp hv).resolve_right ha, zero_smul]

lemma sky_axial {v : X 3} (df : DifferentiableAt ℝ f p)
    (h : ∀ r : ℝ, 0 < r → f (r • p) = f p + (r - 1) • v) :
    fderiv ℝ f p p = v := /-impl-/ by
  have hd : HasDerivAt (fun r : ℝ => r • p) p 1 := by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p
  refine (df.hasFDerivAt.comp_hasDerivAt_of_eq _ hd (one_smul ℝ p).symm).unique ?_
  refine HasDerivAt.congr_of_eventuallyEq (f := fun r => f p + (r - 1) • v) ?_ ?_
  · simpa using (((hasDerivAt_id' (1 : ℝ)).sub_const 1).smul_const v).const_add (f p)
  · exact (lt_mem_nhds zero_lt_one).mono h

lemma sky_zero (df : DifferentiableAt ℝ f p) (h : ∀ r : ℝ, 0 < r → f (r • p) = f p) :
    fderiv ℝ f p p = 0 := /-impl-/
  sky_axial df fun r hr => by simpa using h r hr

lemma sky_bijective (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g (f p))
    (h : g ∘ f =ᶠ[𝓝 p] id) : Function.Bijective (fderiv ℝ f p) := /-impl-/ by
  have e := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ dg df, fderiv_id] at e
  have h' : Function.LeftInverse (fderiv ℝ g (f p)) (fderiv ℝ f p) := DFunLike.congr_fun e
  exact ⟨h'.injective,
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ f p).toLinearMap)).mp h'.injective⟩

lemma sky_pre (hp : p ≠ 0)
    (df : DifferentiableAt ℝ f (g p)) (dg : DifferentiableAt ℝ g p)
    (hf : fderiv ℝ f (g p) (g p) = 0)
    (hg : fderiv ℝ g p p = g p) (hi : Function.Bijective (fderiv ℝ g p)) :
    SkyRank f (g p) ↔ SkyRank (f ∘ g) p := /-impl-/ by
  have hn : g p ≠ 0 := by
    rw [← hg]
    exact fun h => hp (hi.1 (by rw [map_zero, h]))
  have hd := fderiv_comp _ df dg
  rw [sky_kernel hn hf, sky_kernel hp (by rw [hd, ContinuousLinearMap.comp_apply, hg, hf])]
  rw [hd]
  constructor
  · intro h v hv
    obtain ⟨r, e⟩ := h _ hv
    exact ⟨r, hi.1 (by rw [map_smul, hg]; exact e)⟩
  · intro h v hv
    obtain ⟨u, rfl⟩ := hi.2 v
    obtain ⟨r, rfl⟩ := h u hv
    exact ⟨r, by rw [map_smul, hg]⟩

lemma sky_post (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g (f p))
    (hi : Function.Injective (fderiv ℝ g (f p))) :
    SkyRank (g ∘ f) p ↔ SkyRank f p := /-impl-/ by
  unfold SkyRank
  rw [fderiv_comp _ dg df]
  have e (v) : fderiv ℝ g (f p) v = 0 ↔ v = 0 := (by rw [← hi.eq_iff (a := v), map_zero])
  simp only [ContinuousLinearMap.comp_apply, e]

lemma sky_germ (h : f =ᶠ[𝓝 p] g) : SkyRank f p ↔ SkyRank g p := /-impl-/ by
  unfold SkyRank; rw [h.fderiv_eq]
end

lemma dmom : DifferentiableAt ℝ (fun p => s.euler t (z.1, p)) z.2 := /-impl-/
  DifferentiableAt.comp (f := fun p => (t, z.1, p)) _
    ((hs.euler_reg t z).differentiableAt (by decide)) (by fun_prop)

lemma sky_euler {f : X 3 → X 3} (hz : z.2 ≠ 0)
    (df : DifferentiableAt ℝ f (s.euler t z).2)
    (hf : ∀ r : ℝ, 0 < r → f (r • (s.euler t z).2) = f (s.euler t z).2) :
    SkyRank f (s.euler t z).2 ↔ SkyRank (fun p => f (s.euler t (z.1, p)).2) z.2 := /-impl-/ by
  let w := s.euler t z
  have de := (hs.dmom (t := t) (z := z)).snd
  refine sky_pre (g := fun p => (s.euler t (z.1, p)).2) hz df de (sky_zero df hf) (sky_axial de ?_) ?_
  · intro r _
    change (s.euler t (Ray.dil r z)).2 = _
    rw [hs.euler_dil, sub_smul, one_smul, add_sub_cancel]; rfl
  · have dg : DifferentiableAt ℝ (fun p => s.align t (w.1, p)) w.2 :=
      DifferentiableAt.comp (f := fun p => (t, w.1, p)) _
        ((hs.align_reg t w).differentiableAt (by decide)) (by fun_prop)
    exact sky_bijective de dg.snd
      (Eventually.of_forall fun p => congrArg Prod.snd (hs.align_euler t (z.1, p)))

omit hs in
lemma diff_sky {g : GField} (hu : Flows g 0 t u z) :
    DifferentiableAt ℝ (fun p => (flow g 0 t u (z.1, p)).1) z.2 := /-impl-/
  hu.differentiableAt.fst.comp (f := fun p => (z.1, p)) _ (by fun_prop)

lemma euler_rank (hu : Segment s.glass t u z (tube 1)) :
    SkyRank (fun p => (flow G 0 t u ((s.euler t z).1, p)).1) (s.euler t z).2 ↔
    SkyRank (fun p => (flow s.glass 0 t u (z.1, p)).1) z.2 := /-impl-/ by
  have he := (hs.euler_segment.mpr hu).1
  let P (x) := (s.euler u (x, 0)).1
  let Q (x) := (s.align u (x, 0)).1
  have dP (x) : DifferentiableAt ℝ P x :=
    ((hs.euler_reg u (x, 0)).differentiableAt (by decide)).fst.comp
      (f := fun x => (u, x, 0)) _ (by fun_prop)
  have dQ (x) : DifferentiableAt ℝ Q x :=
    ((hs.align_reg u (x, 0)).differentiableAt (by decide)).fst.comp
      (f := fun x => (u, x, 0)) _ (by fun_prop)
  have hi : Function.LeftInverse Q P :=
    fun x => congrArg Prod.fst (hs.align_euler u (x, 0))
  rw [hs.sky_euler hu.1.start.snd_ne (diff_sky he) (fun _ hr => (congrArg Prod.fst (he.flow_dil hr) :))]
  refine (sky_germ ?_).trans (sky_post (diff_sky hu.1) (dP _) (sky_bijective (dP _) (dQ _)
    (Eventually.of_forall hi)).1)
  have hc : ContinuousAt (fun p => (t, u, z.1, p)) z.2 := by fun_prop
  exact (hc.eventually hu.1.eventually).mono fun _ hp => (congrArg Prod.fst (hs.euler_flows hp) :)

/-! ### Past -/

lemma attract_in : IsAttractor 0 .inner G H := /-impl-/
  hs.biAttractor.attractor _

lemma euler_ball (hx : event t z ∈ tube 1) : (s.euler t z).1 ∈ ball 1 := /-impl-/
  tube_mem_cons.mp (hs.euler_tube.mpr hx)

lemma hor_mem {d : X 3} (hd : d ∈ shell 3) (n : ℤ) :
    horFlow .inner G H (n * s.L) 0 d ∈ s.poles ↔ d ∈ s.poles := /-impl-/ by
  let a := (n * s.L : ℝ)
  have hn := ne_zero_of_mem_shell hd
  have e : horFlow .inner G H 0 a (horFlow .inner G H a 0 d) = d := by
    rw [hs.horTwo.flow_trans hs.sideTwo _ _ _ hn, hs.horTwo.flow_self (mem_univ _) hn, ang_of_mem hd]
  constructor
  · intro hp
    rw [← e, hs.pole_fixed hp]
    exact hp
  · intro hp
    have hi := (hs.horTwo.flow_bij hs.sideTwo 0 a).injOn
    rwa [hi (hs.horTwo.flow_mem hs.sideTwo a 0 hn) hd (e.trans (hs.pole_fixed hp n).symm)]

lemma lift_reg {k : ℕ∞} (t) (z) :
    CAt k (fun p => (p.1, s.euler p.1 p.2)) (t, z) := /-impl-/
  contDiffAt_fst.prodMk ((hs.euler_reg _ _).of_le (WithTop.coe_le_coe.mpr le_top))

lemma airLabel_flow (hu : Segment s.glass t u z (tube 1)) :
    s.airLabel u (flow s.glass 0 t u z) = s.airLabel t z := /-impl-/ by
  rw [airLabel, ← hs.euler_flow hu]
  exact hs.attract_in.label_flow (hs.euler_segment.mpr hu)

section
variable (hx : event t z ∈ tube 1) (hz : z.2 ≠ 0)
include hx hz

lemma past_segment (hu : u ≤ t) : Segment s.glass t u z (tube 1) := /-impl-/
  hs.euler_segment.mp
    (hs.sideTwo.segment le_rfl (hs.euler_ne.mpr hz) (hs.euler_ball hx) (by simpa [Side.sign]))

lemma airLabel_reg :
    CAt 2 (fun p => s.airLabel p.1 p.2) (t, z) := /-impl-/
  (hs.lift_reg t z).thenPost (hs.attract_in.label_reg t (hs.euler_ball hx) (hs.euler_ne.mpr hz))

lemma airLabel_mem : s.airLabel t z ∈ shell 3 := /-impl-/
  hs.attract_in.label_mem t (hs.euler_ball hx) (hs.euler_ne.mpr hz)

set_option linter.unusedVariables false in -- ht redundant; preserve API
lemma airLabel_rank (ht : len z.1 < 1) :
    PastRank s.G s.H t (s.euler t z) ↔ SkyRank (fun p => s.airLabel t (z.1, p)) z.2 := /-impl-/ by
  have he := hs.euler_ball hx
  have hn := (hs.euler_ne (t := t)).mpr hz
  have hd := hs.attract_in.label_fixed_reg t he hn
  unfold PastRank
  exact hs.sky_euler (t := t) hz ((hd.differentiableAt (by decide)).comp
    (f := fun p => ((s.euler t z).1, p)) _ (by fun_prop))
    (fun _ hr => hs.attract_in.label_dil t he hn hr)

lemma airLabel_dil {r : ℝ} (hr : 0 < r) :
    s.airLabel t (Ray.dil r z) = s.airLabel t z := /-impl-/ by
  rw [airLabel, hs.euler_dil]
  exact hs.attract_in.label_dil t (hs.euler_ball hx) (hs.euler_ne.mpr hz) hr

lemma airLabel_echo (n : ℤ) :
    s.airLabel (t + n * s.L) z =
      horFlow .inner G H (n * s.L) 0 (s.airLabel t z) := /-impl-/ by
  rw [airLabel, hs.euler_echo]
  exact hs.attract_in.label_period ((hs.geo.periodic _).int_mul n) t
    (hs.euler_ball hx) (hs.euler_ne.mpr hz)

lemma airLabel_echo_mem (n : ℤ) :
    s.airLabel (t + n * s.L) z ∈ s.poles ↔ s.airLabel t z ∈ s.poles := /-impl-/ by
  rw [hs.airLabel_echo hx hz, hs.hor_mem (hs.airLabel_mem hx hz)]

lemma fair_iff :
    s.airLabel t z ∉ s.poles ↔
      s.zoom.Basin t (s.euler t z) ∧ X.tail (s.flake t z).1 ≠ 0 := /-impl-/ by
  obtain ⟨p, h⟩ := hs.hasNS
  rw [hs.poles_eq h, Set.mem_insert_iff, mem_singleton_iff, not_or]
  have he := hs.euler_ball hx
  have hb : _ ↔ ¬s.airLabel t z = _ := hs.winds.basin_poles h (hs.euler_ne.mpr hz) he
  rw [and_comm, ← hb]
  exact and_congr_right fun hx => not_congr (hs.winds.y_zero_iff 0 hx he).symm

variable (hf : s.airLabel t z ∉ s.poles)
include hf

lemma flake_y : X.tail (s.flake t z).1 ≠ 0 := /-impl-/
  ((hs.fair_iff hx hz).mp hf).2

lemma air_basin : s.zoom.Basin t (s.euler t z) := /-impl-/
  ((hs.fair_iff hx hz).mp hf).1

lemma flake_neg : (s.flake t z).2 0 < 0 := /-impl-/
  (hs.air_basin hx hz hf).neg

omit hf hx hz in
lemma frost_sample (hu : Segment s.glass t u z (tube 1)) :
    s.zoom.sample 0 t (s.euler t z) u = s.frost t z u := /-impl-/ by
  change uncomPhase _ _ _ _ (s.align u (flow G _ _ _ _)) = _
  rw [hs.euler_flow hu, hs.align_euler]
  rfl

lemma frost_limit : Tendsto (s.frost t z) atBot (𝓝 (s.flake t z)) := /-impl-/
  (hs.air_basin hx hz hf).limit.congr' ((eventually_le_atBot t).mono fun _ hu =>
    hs.frost_sample (hs.past_segment hx hz hu))

lemma flake_flow (hu : Segment s.glass t u z (tube 1)) :
    s.flake u (flow s.glass 0 t u z) = s.flake t z := /-impl-/ by
  rw [flake, ← hs.euler_flow hu]
  exact (hs.air_basin hx hz hf).label_flow (hs.euler_segment.mpr hu).1 0

lemma flake_dil {r : ℝ} (hr : 0 < r) : s.flake t (Ray.dil r z) = Ray.dil r (s.flake t z) := /-impl-/ by
  rw [flake, hs.euler_dil]; exact (hs.air_basin hx hz hf).label_dil 0 hr

lemma flake_echo (n : ℤ) :
    s.flake (t + n * s.L) z = dilPhase s.v (depth s.v (n * s.L) 0) (s.flake t z) := /-impl-/ by
  have he := hs.winds.echo.zsmul n
  have hb := hs.air_basin hx hz hf
  rw [flake, hs.euler_echo, (he.basin hb).label_change 0 (0 + n * s.L), he.label hb, zero_add]
  rfl

lemma flake_y_inj {w : Phase 3} (hy : event u w ∈ tube 1) (hw : w.2 ≠ 0)
    (hf' : s.airLabel u w ∉ s.poles) :
    X.tail (s.flake t z).1 = X.tail (s.flake u w).1 ↔
      s.airLabel t z = s.airLabel u w := /-impl-/
  hs.winds.y_eq_iff 0 (hs.air_basin hx hz hf)
    (hs.air_basin hy hw hf') (hs.euler_ball hx) (hs.euler_ball hy)

end
end Good

lemma Deck.air_inside {D : Drum} (h : s.Deck D) (hx : s.airGap x < 0) :
    x ∈ interior (D.wedge ∩ D.punct) := /-impl-/
  h.air_interior hx.le (h.punct_of_clear (h.good.clear_inside hx))

namespace Pilot
variable (h : s.Pilot t z) (hs : s.Good)
include h hs

set_option linter.unusedSectionVars false -- uniform h hs and [c.Ready] API

lemma near : ∀ᶠ p in 𝓝 (t, z), s.Pilot p.1 p.2 := /-impl-/ by
  have ce := tendsto_event (continuousAt_fst (p := (t, z))) continuousAt_snd
  filter_upwards [ce (hs.airGap_open.mem_nhds h.inside),
    (continuousAt_snd (p := (t, z))).snd.eventually_ne h.ne] with p hx hn
  exact ⟨hn, hx⟩

lemma clear : event t z ∈ s.clear := /-impl-/ hs.clear_inside h.inside

lemma small : len z.1 < 1 := /-impl-/ by
  simpa [tube_interior, event] using hs.airGap_tube h.inside.le

lemma tube_mem : event t z ∈ tube 1 := /-impl-/
  tube_mem_cons.mpr (h.small hs).le

lemma dil {r : ℝ} (hr : 0 < r) : s.Pilot t (Ray.dil r z) := /-impl-/
  ⟨smul_ne_zero hr.ne' h.ne, h.inside⟩

lemma echo (n : ℤ) : s.Pilot (t + n * s.L) z := /-impl-/
  ⟨h.ne, by rw [event, (hs.airGap_periodic.int_mul n).cons]; exact h.inside⟩

lemma euler_inside : gap H (event t (s.euler t z)) < 0 := /-impl-/ by
  rw [hs.event_euler]
  exact h.inside

lemma euler_small : len (s.euler t z).1 < 1 := /-impl-/ by
  rw [← rad_cons t]
  exact hs.horTwo.rad_lt_of_gap (h.euler_inside hs).le

lemma self_seg : Segment s.glass t t z (tube 1) := /-impl-/
  hs.past_segment (h.tube_mem hs) h.ne le_rfl

-- begin internal

private lemma visit : Visit s.G s.H t (s.euler t z) :=
  ⟨t, hs.euler_segment.mpr (h.self_seg hs), by rw [flow_self]; exact h.euler_inside hs⟩

-- end internal

section
variable (hu : Segment s.glass t u z (tube 1))
include hu

lemma land_lt : s.airGap (s.land t z u) < 0 ↔ u < s.airTime t z := /-impl-/ by
  rw [airGap, hs.euler_land hu]
  exact (h.visit hs).gap_lt hs.biAttractor (hs.euler_segment.mpr hu)

lemma land_eq : s.airGap (s.land t z u) = 0 ↔ u = s.airTime t z := /-impl-/ by
  rw [airGap, hs.euler_land hu]
  exact (h.visit hs).gap_eq hs.biAttractor (hs.euler_segment.mpr hu)

lemma time_flow : s.airTime u (flow s.glass 0 t u z) = s.airTime t z := /-impl-/ by
  rw [airTime, ← hs.euler_flow hu]
  exact (h.visit hs).hTime_flow hs.biAttractor (hs.euler_segment.mpr hu)

lemma cross_flow : s.airCross u (flow s.glass 0 t u z) = s.airCross t z := /-impl-/ by
  rw [airCross, ← hs.euler_flow hu]
  exact (h.visit hs).hLabel_flow hs.biAttractor (hs.euler_segment.mpr hu)

lemma land_le : s.airGap (s.land t z u) ≤ 0 ↔ u ≤ s.airTime t z := /-impl-/ by
  rw [le_iff_lt_or_eq, h.land_lt hs hu, h.land_eq hs hu, ← le_iff_lt_or_eq]
end

lemma time_gt : t < s.airTime t z := /-impl-/ by
  apply (h.land_lt hs (h.self_seg hs)).mp
  rw [land, flow_self]
  exact h.inside

lemma flight (hu : u ≤ s.airTime t z) :
    Segment s.glass t u z (tube 1) := /-impl-/ by
  rcases le_total u t with hu'|hu'
  · exact hs.past_segment (h.tube_mem hs) h.ne hu'
  · exact hs.euler_segment.mp (((h.visit hs).crosses hs.biAttractor).mono
      (mem_uIcc_of_le hu' hu))

lemma segment (hu : u ≤ s.airTime t z) :
    Segment s.glass t u z (interior (tube 1)) := /-impl-/ by
  have hf := h.flight hs hu
  refine ⟨hf.1, fun a ha => hs.airGap_tube ((h.land_le hs (hf.mono ha)).mpr ?_)⟩
  exact ha.2.trans (max_le (h.time_gt hs).le hu)

lemma land_label (he : u = s.airTime t z) :
    s.airCross t z = horFlow .inner G H u 0 (X.tail (s.orbit.phi (s.land t z u))) := /-impl-/ by
  rw [hs.euler_land (h.flight hs he.le), he]
  rfl

lemma land_phi_ne (he : u = s.airTime t z) : X.tail (s.orbit.phi (s.land t z u)) ≠ 0 := /-impl-/ by
  have hr := hs.horTwo.rad_mem (mem_univ _) ((h.land_eq hs (h.flight hs he.le)).mpr he)
  exact rad_pos.mp ((show 0 < (0.24 : ℝ) by norm_num).trans hr.1)

lemma recover_phi (he : u = s.airTime t z) :
    s.orbit.phi (s.land t z u) = X.cons u
      (horPos H u (horFlow .inner G H 0 u (s.airCross t z))) := /-impl-/ by
  have ht : (s.orbit.phi (s.land t z u)) 0 = u := by simp [land, event]
  have hp := hs.horTwo.pos_eq (mem_univ _) ((h.land_eq hs (h.flight hs he.le)).mpr he)
  rw [ht] at hp
  have hn := h.land_phi_ne hs he
  rw [h.land_label hs he, hs.horTwo.flow_trans hs.sideTwo _ _ _ hn, hs.horTwo.flow_self (mem_univ _) hn,
    hs.horTwo.pos_ang, hp]
  exact X.ext_tail (by simpa using ht) (by simp)

section
variable (hu : Segment s.glass t u z (tube 1))
include hu

lemma land_focus :
    X.tail (s.land t z u) = focus ↔
      u = s.airTime t z ∧ s.airCross t z = s.mark.orbit.ang 0 := /-impl-/ by
  obtain ⟨_, ns⟩ := hs.hasNS
  constructor
  · intro hx
    have ht : s.land t z u = X.cons u focus := by
      rw [← X.cons_tail (s.land t z u), hx]; simp [land, event]
    have he := (h.land_eq hs hu).mp (by rw [ht, hs.airGap_focus])
    refine ⟨he, ?_⟩
    rw [h.land_label hs he, ht, hs.winds.axial, Mark.x, event, X.tail_cons, ← hs.horTwo.flow_ang]
    exact ns.north.hor ns.liftN _ _
  · rintro ⟨he, hp⟩
    have ht : s.land t z u = X.cons u focus := by
      apply hs.maps.homeo.injective
      change s.orbit.phi _ = s.orbit.phi _
      rw [h.recover_phi hs he, hp, ns.north.hor ns.liftN, hs.winds.axial]
      exact congrArg (fun z : Phase 3 => X.cons u z.1) (ns.liftN u).2.symm
    rw [ht, X.tail_cons]

end

lemma advance (hu : u < s.airTime t z) :
    s.Pilot u (flow s.glass 0 t u z) := /-impl-/
  ⟨(h.flight hs hu.le).1.good.snd_ne, (h.land_lt hs (h.flight hs hu.le)).mpr hu⟩

lemma before (hu : u < s.airTime t z) : Segment s.glass t u z s.clear := /-impl-/
  ⟨(h.flight hs hu.le).1, fun _ ha =>
    (h.advance hs (ha.2.trans_lt (max_lt (h.time_gt hs) hu))).clear hs⟩

lemma through (hc : s.airCross t z ≠ s.mark.orbit.ang 0) :
    ∀ᶠ u in 𝓝 (s.airTime t z), Segment s.glass t u z s.clear := /-impl-/ by
  have hf := h.flight hs le_rfl
  have hs' : Segment s.glass t (s.airTime t z) z s.clear := by
    refine ⟨hf.1, fun a ha => hs.clear_airGap ((h.land_le hs (hf.mono ha)).mpr
      (ha.2.trans (max_le (h.time_gt hs).le le_rfl))) ?_⟩
    exact fun he => hc ((h.land_focus hs (hf.mono ha)).mp he).2
  exact (show ContinuousAt (fun u => (t, u, z)) (s.airTime t z) by fun_prop).eventually
    (hs'.eventually isOpen_interior)

lemma time_reg : CAt 9 (fun p => s.airTime p.1 p.2) (t, z) := /-impl-/
  (hs.lift_reg t z).thenPost ((h.visit hs).hTime_reg hs.biAttractor (h.euler_small hs))

lemma cross_reg : CAt 9 (fun p => s.airCross p.1 p.2) (t, z) := /-impl-/
  (hs.lift_reg t z).thenPost ((h.visit hs).hLabel_reg hs.biAttractor (h.euler_small hs))

lemma cross_mem : s.airCross t z ∈ shell 3 := /-impl-/
  (h.visit hs).hLabel_mem hs.biAttractor

lemma land_dil {r : ℝ} (hr : 0 < r) (hu : u ≤ s.airTime t z) :
    s.land t (Ray.dil r z) u = s.land t z u := /-impl-/ by
  rw [land, (h.flight hs hu).1.flow_dil hr]; rfl

lemma time_dil {r : ℝ} (hr : 0 < r) :
    s.airTime t (Ray.dil r z) = s.airTime t z := /-impl-/ by
  symm; apply ((h.dil hs hr).land_eq hs ((h.flight hs le_rfl).to_dil hr)).mp
  rw [h.land_dil hs hr le_rfl, h.land_eq hs (h.flight hs le_rfl)]

lemma cross_dil {r : ℝ} (hr : 0 < r) :
    s.airCross t (Ray.dil r z) = s.airCross t z := /-impl-/ by
  rw [(h.dil hs hr).land_label hs (h.time_dil hs hr).symm,
    h.land_label hs rfl, h.land_dil hs hr le_rfl]

lemma cross_rank :
    SkyRank (fun p => (flow s.glass 0 t (s.airTime t z) (z.1, p)).1) z.2 ↔
    SkyRank (fun p => s.airCross t (z.1, p)) z.2 := /-impl-/ by
  have he := (h.visit hs).hLabel_rank hs.biAttractor (h.euler_small hs)
  refine (hs.euler_rank (h.flight hs le_rfl)).symm.trans (he.symm.trans ?_)
  have hd := ((h.visit hs).hLabel_reg hs.biAttractor (h.euler_small hs)).differentiableAt (by decide)
  refine hs.sky_euler (t := t) h.ne (hd.comp (f := fun p => (t, (s.euler t z).1, p)) _ (by fun_prop)) ?_
  intro r hr
  have e := h.cross_dil hs hr
  rw [airCross, hs.euler_dil] at e
  exact e

lemma land_echo (n : ℤ) (u) :
    s.land (t + n * s.L) z (u + n * s.L) = s.land t z u + X.cons (n * s.L) 0 := /-impl-/ by
  rw [land, land, event, event, ← X.cons_add, add_zero, (hs.glass_periodic.int_mul n).flow]

lemma time_echo (n : ℤ) : s.airTime (t + n * s.L) z = s.airTime t z + n * s.L := /-impl-/ by
  have hg := h.flight hs le_rfl
  have hg' := ((hs.glass_periodic.int_mul n).segment _).mpr hg
  symm; apply ((h.echo hs n).land_eq hs hg').mp
  rw [h.land_echo hs, hs.airGap_periodic.int_mul n _, h.land_eq hs hg]

lemma cross_echo (n : ℤ) :
    s.airCross (t + n * s.L) z = horFlow .inner G H (n * s.L) 0 (s.airCross t z) := /-impl-/ by
  have hn := h.land_phi_ne hs rfl
  rw [(h.echo hs n).land_label hs (h.time_echo hs n).symm, h.land_label hs rfl,
    h.land_echo hs, hs.phi_echo_int, X.tail_add, X.tail_cons, add_zero,
    ← hs.horTwo.flow_trans hs.sideTwo _ (0 + n * s.L) _ hn,
    ((hs.geo.horPeriodic _).int_mul n).hor_flow ((hs.geo.periodic _).int_mul n), zero_add]

lemma cross_echo_mem (n : ℤ) :
    s.airCross (t + n * s.L) z ∈ s.poles ↔ s.airCross t z ∈ s.poles := /-impl-/ by
  rw [h.cross_echo hs, hs.hor_mem (h.cross_mem hs)]

lemma euler_exits : Exits s.G t (s.euler t z) := /-impl-/
  hs.biAttractor.exits (h.euler_inside hs) (hs.euler_ne.mpr h.ne)

lemma segment_iff :
    Segment s.glass t u z (tube 1) ↔ u ≤ endTime s.G t (s.euler t z) := /-impl-/
  hs.euler_segment.symm.trans ((h.euler_exits hs).inner_iff (hs.biAttractor.good.of_le (by decide)))

lemma end_reg : CAt 2 (fun p => endTime s.G p.1 (s.euler p.1 p.2)) (t, z) := /-impl-/
  (hs.lift_reg t z).thenPost ((h.euler_exits hs).reg_rim
    (hs.biAttractor.good.of_le (by decide)) (by constructor <;> norm_num))

variable (hf : s.airLabel t z ∉ s.poles)
include hf

/-! ### Clear air and infinite contact -/

lemma basin : s.zoom.Basin t (s.euler t z) := /-impl-/
  hs.air_basin (h.tube_mem hs) h.ne hf

-- begin internal

private lemma aim_eq : s.zoom.align.aim (0, t, z) = s.flake t z :=
  hs.winds.charted.label_align (hs.winds.charted.basin_align.mpr (h.basin hs hf)) 0

private lemma aim_near :
    (fun p => s.flake p.1 p.2) =ᶠ[𝓝 (t, z)] fun p => s.zoom.align.aim (0, p) := by
  have hp := hs.winds.decodes.nhds (h.basin hs hf)
  filter_upwards [(hs.lift_reg (k := 1) t z).continuousAt.eventually hp] with p hp
  exact (hs.winds.charted.label_align (hs.winds.charted.basin_align.mpr hp) 0).symm

omit h hs hf [c.Ready] in
private lemma metric_align : s.zoom.metric = s.glass := (glass_align s).symm

omit h hs hf [c.Ready] in
private lemma view_air (t u : ℝ) (z : Phase 3) :
    s.zoom.align.view u (0, t, z) = s.frost t z u := by
  change uncomPhase _ _ _ _ (cot id u (flow s.zoom.metric _ _ _ _)) = _
  rw [metric_align, cot_id]
  rfl

private lemma clear_tail :
    CAt ⊤ (fun p => s.zoom.align.aim (0, p)) (t, z) ∧
    ∀ (l : ℋ (ℝ × Phase 3)) (u : ℋ ℝ), Cv l (t, z) → Follows u atBot →
      ordinary.Sym ⊤ (fun x : ℝ × (ℝ × Phase 3) =>
        s.zoom.align.view x.1 (0, x.2) - s.zoom.align.aim (0, x.2))
          (u, l) 1 (depth s.v 0 u ^ (αs s.v 0 / 5)) := by
  let x := (s.flake t z).1
  have hy : X.tail x ≠ 0 := hs.flake_y (h.tube_mem hs) h.ne hf
  obtain ⟨D, hd, -, pack⟩ :=
    hs.exists_home_deck (box := {x}) isCompact_singleton (by simpa) zero_lt_one
  apply hs.winds.clear_tail hd.nest (hd.clear ordinary) _
    (hs.winds.charted.basin_align.mpr (h.basin hs hf))
  · rw [metric_align]
    intro a ha
    exact (temporal_clear (h.before hs (ha.trans_lt (h.time_gt hs))).mem).smooth
  · rwa [h.aim_eq hs hf]
  · rw [h.aim_eq hs hf]
    have he : x 0 ≤ (D.upper - 2) * rho D.b (X.tail x) :=
      (pack x (Or.inl (mem_singleton x))).2.2
    rw [hd.nest.rates] at he
    exact he.trans_lt (mul_lt_mul_of_pos_right (sub_lt_self _ (by norm_num))
      (hs.source.weights.rho_pos.mpr hy))

-- end internal

lemma flake_reg : CAt ⊤ (fun p => s.flake p.1 p.2) (t, z) := /-impl-/ by
  exact (h.clear_tail hs hf).1.congr_of_eventuallyEq (h.aim_near hs hf)

lemma flake_rank :
    PastRank s.G s.H t (s.euler t z) ↔
    ∀ w, z.2 ⬝ᵥ w = 0 →
      fderiv ℝ (fun p => X.tail (s.flake t (z.1, p)).1) z.2 w = 0 → w = 0 := /-impl-/ by
  rw [hs.airLabel_rank (h.tube_mem hs) h.ne (h.small hs)]
  let E (p) := s.euler t (z.1, p)
  let L := label .inner G H t
  let Y := fun q => X.tail (s.zoom.label 0 t q).1
  have de : DifferentiableAt ℝ E z.2 := hs.dmom
  have hb := h.basin hs hf
  have hx := hs.euler_ball (h.tube_mem hs)
  have dl : DifferentiableAt ℝ L (E z.2) :=
    (hs.attract_in.label_fixed_reg t hx (hs.euler_ne.mpr h.ne)).differentiableAt (by decide)
  have dy : DifferentiableAt ℝ Y (E z.2) := by
    have dz : DifferentiableAt ℝ (s.zoom.label 0 t) (E z.2) :=
      (hs.winds.decodes.label_reg hb 0).differentiableAt (by decide)
    unfold Y; fun_prop
  unfold SkyRank
  refine forall_congr' fun w => imp_congr_right fun _ => imp_congr ?_ Iff.rfl
  change fderiv ℝ (L ∘ E) z.2 w = 0 ↔ fderiv ℝ (Y ∘ E) z.2 w = 0
  rw [fderiv_comp _ dl de, fderiv_comp _ dy de]
  exact (hs.winds.y_kernel 0 hb hx _).symm

/-- Uniform error through all derivatives in launch and observation times
and phase parameters (V I,K). -/
lemma frost_error {p : ℋ (ℝ × Phase 3)} {u : ℋ ℝ}
    (hp : Cv p (t, z)) (hu : Follows u atBot) :
    ordinary.Sym ⊤ (fun r : ℝ × (ℝ × Phase 3) =>
      s.frost r.2.1 r.2.2 r.1 - s.flake r.2.1 r.2.2)
      (u, p) 1 (depth s.v 0 u ^ (αs s.v 0 / 5)) := /-impl-/ by
  refine ((h.clear_tail hs hf).2 p u hp hu).congr ?_
  evt [hp.eventually (h.aim_near hs hf).eventuallyEq_nhds] with hp
  filter_upwards [(continuousAt_snd (p := (u, p))).eventually hp] with x hx
  exact congrArg₂ (· - ·) (view_air (s := s) _ _ _).symm hx

section
omit h hf
lemma cv_depth {u : ℋ ℝ} (hu : Follows u atBot) : Cv (depth s.v 0 u) 0 := /-impl-/ by
  simp only [depth, sub_zero]
  exact Real.tendsto_exp_atBot.comp (hu.const_mul_atBot hs.source.pos)

omit hs in
lemma cvpow {d : ℋ ℝ} (hd : Cv d 0) {r : ℝ} (hr : 0 < r) : Cv (d^r) 0 := /-impl-/ by
  simpa [Real.zero_rpow hr.ne'] using hd.rpow_const (Or.inr hr.le)

lemma cv_dil {x : ℋ (X 3)} {x₀ : X 3} (hx : Cv x x₀) {d : ℋ ℝ} (hd : Cv d 0) :
    Cv (Wedge.dil s.v d x) 0 := /-impl-/ by
  apply tendsto_pi_nhds.mpr; intro i
  simpa [dil_apply] using (cvpow hd (hs.source.weights.wt_mem i).1).mul (tendsto_pi_nhds.mp hx i)

omit hs [c.Ready] in
lemma land_tail (s : Station c) (t z u) :
    X.tail (s.land t z u) = Wedge.dil s.v (depth s.v 0 u) (s.frost t z u).1 + focus := /-impl-/ by
  simp [land, event, frost, uncomPhase, dilPhase, dil_dil_inv (depth_pos _ _ _)]
end

lemma frost_cv {p : ℋ (ℝ × Phase 3)} {u : ℋ ℝ}
    (hp : Cv p (t, z)) (hu : Follows u atBot) :
    Cv (s.frost p.1 p.2 u) (s.flake t z) ∧ Cv (X.tail (s.land p.1 p.2 u)) focus := /-impl-/ by
  have hd := cv_depth hs hu
  have he := (h.frost_error hs hf hp hu).val.cv_zero
    (cvpow hd (div_pos (hs.source.weights 0).1 (by norm_num)))
  have hf' : Cv (s.frost p.1 p.2 u) (s.flake t z) := by
    simpa using he.add (hp.post (h.flake_reg hs hf).continuousAt)
  refine ⟨hf', ?_⟩
  simp only [land_tail]
  simpa using (cv_dil hs (hf'.post continuousAt_fst) hd).add_const focus

/-- Contact form at infinity (positive momentum convention). -/
lemma flake_contact (v : ℝ × Phase 3) :
    (s.flake t z).2 ⬝ᵥ fderiv ℝ (fun p => (s.flake p.1 p.2).1) (t, z) v =
      cov (s.glass (event t z)) 0 z.2 ⬝ᵥ X.cons v.1 v.2.1 := /-impl-/ by
  let p := s.euler t z
  let L := s.zoom.label 0
  let w := fderiv ℝ (fun q => s.euler q.1 q.2) (t, z) v
  have hb := h.basin hs hf
  have d := hs.winds.decodes
  have me : Moves (fun q => s.euler q.1 q.2) (t, z) v p w :=
    .of_diff ((hs.euler_reg _ _).differentiableAt (by decide))
  have eq : fderiv ℝ s.orbit.phi (event t z) (X.cons v.1 v.2.1) = X.cons v.1 w.1 := by
    have m := Moves.id (t, z) v
    exact ((m.fst.cons m.snd.fst).trans (.of_diff
      ((hs.fromAir _ 0).reg.differentiableAt (by decide)))).eq (m.fst.cons me.fst)
        (Eventually.of_forall fun q => (hs.event_euler q.1 q.2).symm)
  have dl : DifferentiableAt ℝ (fun q => L q.1 q.2) (t, p) :=
    ((d.aim 0 hb).differentiableAt (by decide)).comp (f := fun q => (0, q)) _ (by fun_prop)
  -- Covector pulled back, label differential paired by taut invariance.
  rw [hs.cov_euler (h.tube_mem hs), dotProduct_comm _ (X.cons _ _), Mat.dot_tp_mv,
    jac_mv, eq]
  have e := (((Moves.id (t, z) v).fst.pair me).trans (.of_diff dl)).fst.velocity
  unfold flake
  rw [e, d.label_time hb]
  refine (d.label_taut hb _ _).trans ?_
  have he : p.2 ⬝ᵥ (rhs G 0 t p).1 = ham (G (event t p)) 0 p.2 :=
    (hs.euler_segment.mpr (h.self_seg hs)).1.start.taut_rhs
  change taut p (w - v.1 • rhs G 0 t p) = cov (G (event t p)) 0 p.2 ⬝ᵥ _
  rw [taut, Prod.fst_sub, Prod.smul_fst, dotProduct_sub, dotProduct_smul, smul_eq_mul, he, cov, X.dot_cons]
  ring

end Pilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
