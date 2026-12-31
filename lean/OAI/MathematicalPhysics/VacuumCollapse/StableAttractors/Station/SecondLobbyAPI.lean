module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondAugChannelPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondETile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCentralAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCompareAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindCompare

-- internal

/-!
# Lobby port API

Lobby stability, tile, aligned rays and contact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

open scoped Accelerate FastAdditive
set_option autoImplicit false
public section
noncomputable section

open Set Filter Topology Ray Cyl Veil Kernel
variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ} {x : Pt} {p q : Port}
local notation "G" => (s.G Side.inner)

set_option linter.unusedSectionVars false -- uniform [c.Ready] and hl hs API

/-- FIR clearance via placement in a strict superlevel. -/
lemma Good.quiet (hs : s.Good) {f : Pt → ℝ} (hf : Continuous f)
    (he : Periodic f s.L) (hc : ∃ d > 0, (s.par .inner).Channels ⊤ {x | R < f x} d)
    (hx : f (s.orbit.phi x) < R) : s.Quiet x := /-impl-/ by
  have hn := (hf.comp hs.solves.charts.homeo.continuous).continuousAt (ge_mem_nhds hx)
  obtain ⟨d, hd, c⟩ := hc
  refine ⟨_, hn, d, hd, c.enlarge ?_⟩
  rintro y hy ⟨z, hz, rfl⟩
  obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.mp hz
  change R < f _ at hy
  rw [step, hs.phi_echo_int, he.int_mul n] at hy
  exact hy.not_ge hu

lemma Good.channel_support (hs : s.Good) : ∃ K : Set Pt, IsCompact K ∧ ∀ W,
    (∃ d > 0, (s.par .inner).Channels ⊤ W d) ↔ K ⊆ W := /-impl-/ by
  obtain ⟨d, hd, h⟩ := hs.bg.setup.inner.channels
  exact ⟨_, h.patch_compact,
    fun _ => ⟨fun ⟨_, _, h⟩ => h.patch_subset, fun i => ⟨d, hd, h.of_patch i⟩⟩⟩

-- begin internal

private lemma grow (hs : s.Good) (h0 : 0 ≤ R) (h1 : R < 0.01)
    (h : ConeTube s.G s.H R) (hc : ∃ d > 0, (s.par .inner).Channels ⊤ {x | R < rad x} d) :
    ∃ r > R, s.Lobby r := by
  obtain ⟨k, hk, hc'⟩ := hs.channel_support
  have : ∃ a > R, ∀ x ∈ k, a ≤ rad x := by
    rcases k.eq_empty_or_nonempty with e|e
    · exact ⟨_, h1, by simp [e]⟩
    obtain ⟨x, hx, hm⟩ := hk.exists_isMinOn e continuous_rad.continuousOn
    exact ⟨_, (hc' _).mp hc hx, fun _ hy => hm hy⟩
  obtain ⟨a, ha, hk⟩ := this
  obtain ⟨U, hU, h⟩ := h.enlarge h0
  obtain ⟨r, hr, hu⟩ := exists_between (lt_min (lt_min hU h1) ha)
  rw [lt_min_iff, lt_min_iff] at hu
  exact ⟨r, hr, h0.trans_lt hr, hu.1.2, h.mono hu.1.1.le, (hc' _).mpr fun x hx => hu.2.trans_le (hk x hx)⟩

-- end internal

lemma Good.exists_lobby (hs : s.Good) (he : s.Enhanced) : ∃ R, s.Lobby R := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := hs.bg.setup.inner.channels
  have hg := grow hs le_rfl (by norm_num) (he.central.tube hs.biAttractor)
    ⟨d, hd, hc.enlarge fun _ hx => hx.2.2⟩
  obtain ⟨r, -, hr⟩ := hg
  exact ⟨_, hr⟩

-- begin internal

omit [c.Ready] in
private lemma inlet_iff : s.Inlet R p ↔ rad p.1 < R ∧ p.2 ≠ 0 ∧ s.past p ∉ s.poles :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

omit [c.Ready] in
private lemma outlet_iff : s.Outlet R p ↔ rad p.1 < R ∧ p.2 ≠ 0 ∧ s.cross p ∉ s.poles :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

-- end internal

lemma Good.inlet_tile (hs : s.Good) (n : ℕ) (hn : 0 < n) :
    (s.tile n).Inlet R p ↔ s.Inlet R p := /-impl-/ by
  rw [inlet_iff, hs.poles_tile n hn, inlet_iff]; rfl

lemma Good.outlet_tile (hs : s.Good) (n : ℕ) (hn : 0 < n) :
    (s.tile n).Outlet R p ↔ s.Outlet R p := /-impl-/ by
  rw [outlet_iff, hs.poles_tile n hn, outlet_iff]; rfl

lemma Good.ordinary_tile (hs : s.Good) (n : ℕ) (hn : 0 < n) :
    (s.tile n).Ordinary R p ↔ s.Ordinary R p := /-impl-/
  and_congr (hs.inlet_tile n hn) (hs.outlet_tile n hn)

section
variable (hs : s.Good) (hp : s.airGap p.1 < 0) (hne : p.2 ≠ 0)
include hs hp hne

lemma Good.aim_pilot : s.Pilot p.time (s.aim p) := /-impl-/ by
  have hg := temporal_clear (hs.clear_inside hp)
  refine ⟨hg.eventually_temporal.self_of_nhds.skyMom_ne
    (ne_zero_of_mem_shell (ang_mem hne)), ?_⟩
  rwa [aim, Sky.event_phase]

lemma Good.aim_reg : CAt ⊤ (fun p => (p.time, s.aim p)) p := /-impl-/ by
  have hg := temporal_clear (hs.clear_inside hp)
  exact (StageRay.c_head contDiffAt_fst).prodMk ((Sky.phase_reg hg _).comp
    (f := fun p => (p.1, ang p.2)) p (by fun_prop))

end

namespace Lobby
open scoped Source.Config
variable (hl : s.Lobby R)
include hl

lemma mono {r : ℝ} (hr : 0 < r) (hle : r ≤ R) : s.Lobby r := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := hl.channels
  exact ⟨hr, hle.trans_lt hl.small, hl.cone.mono hle, d, hd,
    hc.enlarge fun _ hx => hle.trans_lt hx⟩

variable (hs : s.Good)
include hs

set_option linter.unusedVariables false in -- hs, hn redundant, retained for compatibility
lemma tile {n : ℕ} (hn : 0 < n) : (s.tile n).Lobby R := /-impl-/ by
  obtain ⟨d, hd, hc⟩ := hl.channels
  refine ⟨hl.pos, hl.small, hl.cone, d, hd, hc.tiled ?_⟩
  intro i _ x; simp [rad]

lemma enlarge : ∃ R' > R, s.Lobby R' := /-impl-/
  grow hs hl.pos.le hl.small hl.cone hl.channels

lemma phi_germ (hx : x ∈ tube R) : s.orbit.phi =ᶠ[𝓝 x] id := /-impl-/ by
  filter_upwards [continuous_rad.continuousAt.eventually_lt_const
    ((show rad x ≤ R from hx).trans_lt hl.small)] with y hy
  apply hs.solves.charts.phi_far
  have h1 : ‖X.tail y‖ ≤ rad y := norm_le_len _
  have h2 : (0.25 : ℝ) ≤ ‖focus‖ := by norm_num [focus, X.norm_cons]
  rw [norm_sub_rev]; linarith only [hy, h1, h2, norm_sub_norm_le focus (X.tail y)]

lemma inside (hx : x ∈ tube R) : s.airGap x < 0 := /-impl-/ by
  rw [airGap, (hl.phi_germ hs hx).self_of_nhds]
  exact sub_neg.mpr ((show rad x ≤ R from hx).trans_lt (hl.small.trans
    ((by norm_num : (0.01 : ℝ) < 0.24).trans (hs.horTwo.range x trivial).1)))

lemma clear (hx : x ∈ tube R) : x ∈ s.clear := /-impl-/
  hs.clear_inside (hl.inside hs hx)

lemma quiet (hx : x ∈ tube R) : s.Quiet x := /-impl-/ by
  obtain ⟨r, hr, i⟩ := hl.enlarge hs
  apply hs.quiet continuous_rad (fun _ => by simp [rad]) i.channels
  rw [(hl.phi_germ hs hx).self_of_nhds]
  exact lt_of_le_of_lt hx hr

lemma psi_germ (hx : x ∈ tube R) : s.orbit.psi =ᶠ[𝓝 x] id := /-impl-/ by
  filter_upwards [hl.phi_germ hs hx] with y hy using by simpa [hy] using hs.solves.charts.psi_phi y

lemma glass_germ (hx : x ∈ tube R) : s.glass =ᶠ[𝓝 x] G := /-impl-/ by
  rw [glass_align]
  filter_upwards [(hl.phi_germ hs hx).eventuallyEq_nhds] with y hy
  change pullMetric s.orbit.phi G y = _
  rw [pullMetric, hy.self_of_nhds, jac_congr hy]; simp

lemma euler_eq {t : ℝ} {z : Phase 3} (hx : event t z ∈ tube R) :
    s.euler t z = z := /-impl-/ by
  have h : (fun x => X.tail (s.orbit.phi (X.cons t x))) =ᶠ[𝓝 z.1] id := by
    have c : Tendsto (X.cons t) (𝓝 z.1) (𝓝 (event t z)) := by change ContinuousAt _ _; fun_prop
    filter_upwards [c.eventually (hl.phi_germ hs hx)] with y hy; simp [hy]
  simp only [euler, Wedge.sliceLift]; rw [jac_congr h]
  exact Prod.ext h.self_of_nhds (by simp)

section
variable (hp : p.1 ∈ tube R)
include hp

lemma aim_eq : s.aim p = s.launch p := /-impl-/ by
  rw [aim, launch, Sky.phase, Sky.phase, (hl.glass_germ hs hp).self_of_nhds]

lemma euler_aim : s.euler p.time (s.aim p) = s.launch p := /-impl-/ by
  rw [hl.euler_eq hs, hl.aim_eq hs hp]
  rwa [aim, Sky.event_phase]

lemma past_eq : s.airLabel p.time (s.aim p) = s.past p := /-impl-/ by
  rw [airLabel, hl.euler_aim hs hp]; rfl

lemma cross_eq : s.airCross p.time (s.aim p) = s.cross p := /-impl-/ by
  rw [airCross, hl.euler_aim hs hp]; rfl

lemma reach_eq : s.reach p = hTime s.G s.H p.time (s.launch p) := /-impl-/ by
  rw [reach, airTime, hl.euler_aim hs hp]

lemma phi_hit {t : ℝ} (ht : Segment s.glass p.time t (s.aim p) (tube 1)) :
    s.orbit.phi (p.hit s.glass t) = p.hit G t := /-impl-/ by
  change s.orbit.phi (event t (flow s.glass 0 p.time t (s.aim p))) =
    event t (flow G 0 p.time t (s.launch p))
  rw [← hs.event_euler, ← hs.euler_flow ht, hl.euler_aim hs hp]

omit hs hl hp in
lemma rank_port {d : X 3} (hd : d ≠ 0) {g : Mat 4} (hg : Temporal g)
    {f : X 3 → X 3} (df : DifferentiableAt ℝ f (g.skyMom (ang d)))
    (hf : ∀ r : ℝ, 0 < r → f (r • g.skyMom (ang d)) = f (g.skyMom (ang d)))
    (hr : SkyRank f (g.skyMom (ang d))) :
    SkyRank (fun u => f (g.skyMom (ang u))) d := /-impl-/ by
  let m := fun u => g.skyMom (ang u)
  have dm : DifferentiableAt ℝ m d :=
    ((hg.skyMom_reg _).differentiableAt (by decide)).comp d (f := fun u => (g, ang u))
      (by fun_prop)
  have hm := hg.skyMom_ne (ne_zero_of_mem_shell (ang_mem hd))
  have dl : DifferentiableAt ℝ (Sky.label g) (m d) :=
    ((hg.label_reg hm).differentiableAt (by decide)).comp (m d) (f := fun u => (g, u))
      (by fun_prop)
  have hl := Good.sky_zero dl fun r h => by simp [Sky.label, ang_smul h]
  have e : Sky.label g ∘ m = ang := by funext u; simp [m, hg.label_skyMom]
  intro v hv hz
  change fderiv ℝ (f ∘ m) d v = 0 at hz
  rw [fderiv_comp d (show DifferentiableAt ℝ f (m d) from df) dm] at hz
  obtain ⟨r, he⟩ := (Good.sky_kernel hm (Good.sky_zero df hf)).mp hr _ hz
  change fderiv ℝ m d v = r • m d at he
  have a : fderiv ℝ ang d v = 0 := by
    rw [← e, fderiv_comp d dl dm, ContinuousLinearMap.comp_apply, he, map_smul, hl, smul_zero]
  simpa [fderiv_ang hd, tanPart, ang, smul_dotProduct, hv, hd] using a

lemma larger : ∃ r, s.Lobby r ∧ ∀ᶠ q : Port in 𝓝 p, q.1 ∈ tube r := /-impl-/ by
  obtain ⟨_, hr, i⟩ := hl.enlarge hs
  exact ⟨_, i, (continuous_rad.comp continuous_fst).continuousAt.eventually
    (ge_mem_nhds ((show rad p.1 ≤ R from hp).trans_lt hr))⟩

lemma glass_temp : TemporalAt ⊤ s.glass p.1 := /-impl-/
  temporal_clear (hl.clear hs hp)

variable (hne : p.2 ≠ 0)
include hne

lemma aim_reg : CAt ⊤ (fun p => (p.time, s.aim p)) p := /-impl-/
  hs.aim_reg (hl.inside hs hp) hne

lemma aim_pilot : s.Pilot p.time (s.aim p) := /-impl-/
  hs.aim_pilot (hl.inside hs hp) hne

lemma rayPass : RayPass s.G s.H p.time (s.euler p.time (s.aim p)) := /-impl-/ by
  rw [hl.euler_aim hs hp]
  exact (hl.cone.pass _ hp).ray (s.launch p).2 (by
    rw [← hl.aim_eq hs hp]
    exact (hl.aim_pilot hs hp hne).ne)

lemma past_mem : s.past p ∈ shell 3 := /-impl-/ by
  have b := hl.aim_pilot hs hp hne
  rw [← hl.past_eq hs hp]; exact hs.airLabel_mem (b.tube_mem hs) b.ne

lemma past_reg : CAt 2 s.past p := /-impl-/ by
  have b := hl.aim_pilot hs hp hne
  obtain ⟨_, i, h⟩ := hl.larger hs hp
  exact ((hl.aim_reg hs hp hne).lower le_top |>.thenPost
    (hs.airLabel_reg (b.tube_mem hs) b.ne)).congr_of_eventuallyEq
    (h.mono fun q hq => (i.past_eq hs hq).symm)

lemma cross_mem : s.cross p ∈ shell 3 := /-impl-/ by
  rw [← hl.cross_eq hs hp]; exact (hl.aim_pilot hs hp hne).cross_mem hs

lemma cross_reg : CAt 9 s.cross p := /-impl-/ by
  have b := hl.aim_pilot hs hp hne
  obtain ⟨_, i, h⟩ := hl.larger hs hp
  exact ((hl.aim_reg hs hp hne).lower le_top |>.thenPost
    (b.cross_reg hs)).congr_of_eventuallyEq (h.mono fun q hq => (i.cross_eq hs hq).symm)

lemma reach_reg : CAt 9 s.reach p := /-impl-/
  (hl.aim_reg hs hp hne).lower le_top |>.thenPost ((hl.aim_pilot hs hp hne).time_reg hs)

omit hl hp hne in
lemma aim_shift (n : ℤ) : s.aim (p.shift (n * s.L)) = s.aim p := /-impl-/ by
  simp [aim, Port.shift, Sky.phase, hs.glass_periodic.int_mul n _]

omit hl hp hne hs in
lemma rad_shift (t : ℝ) : rad (p.shift t).1 = rad p.1 := /-impl-/ by
  simp [rad, Port.shift]

omit hl hp hne hs in
lemma time_shift (t : ℝ) : (p.shift t).time = p.time + t := /-impl-/ by
  simp [Port.time, Port.shift]

omit hl hne hs in
lemma tube_shift (t : ℝ) : (p.shift t).1 ∈ tube R := /-impl-/ by
  simpa only [Cyl.tube, mem_ofPred_eq, rad_shift] using hp

lemma past_echo (n : ℤ) :
    s.past (p.shift (n * s.L)) =
      horFlow .inner G (s.H .inner) (n * s.L) 0 (s.past p) := /-impl-/ by
  have b := hl.aim_pilot hs hp hne
  rw [← hl.past_eq hs (tube_shift hp _), ← hl.past_eq hs hp, time_shift, aim_shift hs]
  exact hs.airLabel_echo (b.tube_mem hs) b.ne n

lemma cross_echo (n : ℤ) :
    s.cross (p.shift (n * s.L)) =
      horFlow .inner G (s.H .inner) (n * s.L) 0 (s.cross p) := /-impl-/ by
  rw [← hl.cross_eq hs (tube_shift hp _), ← hl.cross_eq hs hp, time_shift, aim_shift hs]
  exact (hl.aim_pilot hs hp hne).cross_echo hs n
end

lemma ordinary_cofinite (hx : rad x < R) :
    {d ∈ shell 3 | ¬ s.Ordinary R (x, d)}.Finite := /-impl-/ by
  have h1 := (hl.cone.bijOn_pastLabel hx).2.1
  have h2 := (hl.cone.bijOn_hLabel hx).2.1
  have fin {f : X 3 → X 3} (hf : InjOn f (shell 3)) : (shell 3 ∩ f ⁻¹' s.poles).Finite :=
    Set.Finite.of_finite_image (hs.poles_finite.subset (image_subset_iff.mpr inter_subset_right))
      (hf.mono inter_subset_left)
  refine ((fin h1).union (fin h2)).subset ?_
  rintro d ⟨hd, h⟩
  by_contra hn
  have a := ne_zero_of_mem_shell hd
  apply h
  exact ⟨⟨hx, a, fun he => hn (.inl ⟨hd, by simpa [past, launch, ang_of_mem hd] using he⟩)⟩,
    hx, a, fun he => hn (.inr ⟨hd, by simpa [cross, launch, ang_of_mem hd] using he⟩)⟩

lemma inlet_near (hi : s.Inlet R p) : ∀ᶠ q in 𝓝 p, s.Inlet R q := /-impl-/ by
  filter_upwards [(continuous_rad.comp continuous_fst).continuousAt.eventually_lt_const hi.rad,
    continuousAt_snd.eventually_ne hi.ne, (hl.past_reg hs hi.rad.le hi.ne).continuousAt.eventually
      (hs.poles_finite.isClosed.isOpen_compl.mem_nhds hi.past)] with q h1 h2 h3 using ⟨h1, h2, h3⟩

lemma outlet_near (ho : s.Outlet R p) : ∀ᶠ q in 𝓝 p, s.Outlet R q := /-impl-/ by
  filter_upwards [(continuous_rad.comp continuous_fst).continuousAt.eventually_lt_const ho.rad,
    continuousAt_snd.eventually_ne ho.ne, (hl.cross_reg hs ho.rad.le ho.ne).continuousAt.eventually
      (hs.poles_finite.isClosed.isOpen_compl.mem_nhds ho.cross)] with q h1 h2 h3 using ⟨h1, h2, h3⟩

lemma ordinary_near (ho : s.Ordinary R p) : ∀ᶠ q in 𝓝 p, s.Ordinary R q := /-impl-/
  (hl.inlet_near hs ho.1).and (hl.outlet_near hs ho.2)

lemma inlet_shift (n : ℤ) : s.Inlet R (p.shift (n * s.L)) ↔ s.Inlet R p := /-impl-/ by
  rw [inlet_iff, inlet_iff, rad_shift]
  refine and_congr_right fun hr => and_congr_right (a := p.2 ≠ 0) fun hn => ?_
  rw [hl.past_echo hs hr.le hn, hs.hor_mem (hl.past_mem hs hr.le hn)]

lemma outlet_shift (n : ℤ) : s.Outlet R (p.shift (n * s.L)) ↔ s.Outlet R p := /-impl-/ by
  rw [outlet_iff, outlet_iff, rad_shift]
  refine and_congr_right fun hr => and_congr_right (a := p.2 ≠ 0) fun hn => ?_
  rw [hl.cross_echo hs hr.le hn, hs.hor_mem (hl.cross_mem hs hr.le hn)]

lemma ordinary_shift (n : ℤ) : s.Ordinary R (p.shift (n * s.L)) ↔ s.Ordinary R p := /-impl-/
  and_congr (hl.inlet_shift hs n) (hl.outlet_shift hs n)

/-! ### Contact -/

omit hl hs in
lemma contact_ne (hc : s.Contact p q) : p.2 ≠ 0 ∧ q.2 ≠ 0 := /-impl-/ by
  obtain ⟨_, a, b, _⟩ := hc
  exact ⟨fun e => ne_zero_of_mem_shell a (by simp [e]),
    fun e => ne_zero_of_mem_shell b (by simp [e])⟩

-- begin internal

private lemma contact_iff_aux (hp : p.1 ∈ tube R) (hn : p.2 ≠ 0) (hq : q.1 ∈ tube R)
    (hm : q.2 ≠ 0) :
    s.Contact p q ↔ ∃ t ∈ Icc p.time q.time, t ≤ s.reach p ∧
      s.land p.time (s.aim p) t = s.land q.time (s.aim q) t := by
  have a := hl.aim_pilot hs hp hn; have b := hl.aim_pilot hs hq hm
  have e {u} := a.segment_iff hs (u := u)
  rw [hl.euler_aim hs hp] at e
  constructor
  · rintro ⟨t, -, -, ⟨h1, he⟩, h2, h⟩
    have sa := (e (u := t)).mpr he
    have sb := b.flight hs (h2.trans (b.time_gt hs).le)
    have heq : s.land p.time (s.aim p) t = s.land q.time (s.aim q) t := by
      apply (Function.LeftInverse.injective hs.solves.charts.psi_phi)
      exact (hl.phi_hit hs hp sa).trans (h.trans (hl.phi_hit hs hq sb).symm)
    have ht := (b.land_lt hs sb).mpr (h2.trans_lt (b.time_gt hs))
    rw [← heq, a.land_lt hs sa] at ht
    exact ⟨_, ⟨h1, h2⟩, ht.le, heq⟩
  · rintro ⟨t, ⟨h1, h2⟩, ht, h⟩
    have sa := a.flight hs ht
    have sb := b.flight hs (h2.trans (b.time_gt hs).le)
    exact ⟨_, ang_mem hn, ang_mem hm, ⟨h1, e.mp sa⟩, h2, (hl.phi_hit hs hp sa).symm.trans
      ((congrArg s.orbit.phi h).trans (hl.phi_hit hs hq sb))⟩

-- end internal

lemma contact_shift (hp : p.1 ∈ tube R) (hq : q.1 ∈ tube R) (n : ℤ) :
    s.Contact (p.shift (n * s.L)) (q.shift (n * s.L)) ↔ s.Contact p q := /-impl-/ by
  by_cases h : p.2 ≠ 0 ∧ q.2 ≠ 0
  swap
  · exact iff_of_false (fun hc => by have a := contact_ne hc; exact h a) (fun hc => h (contact_ne hc))
  rw [hl.contact_iff_aux hs (tube_shift hp _) h.1 (tube_shift hq _) h.2,
    hl.contact_iff_aux hs hp h.1 hq h.2]
  have a := hl.aim_pilot hs hp h.1; have b := hl.aim_pilot hs hq h.2
  rw [← Equiv.exists_congr_right (Equiv.addRight (n * s.L))]
  simp [time_shift, aim_shift hs, reach, a.land_echo hs, b.land_echo hs, a.time_echo hs]

section
variable (hp : p.1 ∈ tube R) (hne : p.2 ≠ 0)
variable (hq : q.1 ∈ tube R) (hne' : q.2 ≠ 0)
include hp hne hq hne'

lemma contact_iff :
    s.Contact p q ↔ ∃ t ∈ Icc p.time q.time, t ≤ s.reach p ∧
      p.hit s.glass t = q.hit s.glass t := /-impl-/
  hl.contact_iff_aux hs hp hne hq hne'

lemma contact_ch (hch : Ch G p.1 q.1) :
    s.Contact p q ↔ Cone.contact s.G p.1 q.1 (ang p.2) = ang q.2 := /-impl-/ by
  simp only [Contact, hl.cone.meet_iff hp hq hch (ang_mem hne), Cone.contact]
  exact ⟨by rintro ⟨_, e⟩; rw [e], fun e => ⟨_, Prod.ext rfl e⟩⟩

omit hq hne' in
lemma hit_cv {u : ℋ Port} (hu : Cv u p) {t : ℋ ℝ} {z : ℝ} (ht : Cv t z) (hz : z ≤ s.reach p) :
    Cv (u.hit s.glass t) (p.hit s.glass z) := /-impl-/ by
  have hf := ((hl.aim_pilot hs hp hne).flight hs hz).1.reg.continuousAt
  have ha := hu.post (hl.aim_reg hs hp hne).continuousAt
  have hc := hf.tendsto.comp (ha.fst_nhds.prodMk_nhds (ht.prodMk_nhds ha.snd_nhds))
  exact X.continuous_cons.continuousAt.tendsto.comp (ht.prodMk_nhds hc.fst_nhds)

-- begin internal

omit hq hne' in
private lemma limit_left {u v : ℋ Port} (hu : Cv u p) (hc : Ev (s.Contact u v))
    (hv : ∀ r > R, Ev (v.1 ∈ tube r)) :
    ∃ z ∈ Icc p.time (s.reach p), ∃ t : ℋ ℝ, Cv t z ∧ Ev (t ≤ v.time) ∧
      Cv (v.hit s.glass t) (p.hit s.glass z) := by
  obtain ⟨r, hr, i⟩ := hl.enlarge hs
  have a := hu.post (hl.aim_reg hs hp hne).continuousAt
  have b := hu.post (hl.reach_reg hs hp hne).continuousAt
  have m : Ev (u.1 ∈ tube r) := (hu.post (continuous_rad.comp continuous_fst).continuousAt)
    (ge_mem_nhds ((show rad p.1 ≤ R from hp).trans_lt hr))
  have e : Ev (∃ t, u.time ≤ t ∧ t ≤ s.reach u ∧ t ≤ v.time ∧ u.hit s.glass t = v.hit s.glass t) := by
    evt [hc, m, hv r hr] with c h k
    obtain ⟨t, ⟨lo, y⟩, hi, h⟩ := (i.contact_iff hs h (contact_ne c).1 k (contact_ne c).2).mp c
    exact ⟨_, lo, hi, y, h⟩
  rw [Ev.exists_iff] at e
  obtain ⟨t, h⟩ := e
  simp only [Ev.and_iff] at h
  obtain ⟨lo, hi, y, e⟩ := h
  obtain ⟨z, mem, ht⟩ := exists_cv_uIcc a.fst_nhds b
    ((lo.and hi).mono fun h => mem_uIcc_of_le h.1 h.2)
  have ht₀ : p.time ≤ s.reach p := ((hl.aim_pilot hs hp hne).time_gt hs).le
  rw [uIcc_of_le ht₀] at mem
  exact ⟨z, mem, t, ht, y, (hl.hit_cv hs hp hne hu ht mem.2).congr_ev e⟩

-- end internal

lemma not_contact_near (hc : ¬ s.Contact p q) :
    ∀ᶠ r in 𝓝 (p, q), ¬ s.Contact r.1 r.2 := /-impl-/ by
  refine eventually_of_follows fun x hx => Ev.not_iff.mpr fun he => ?_
  have hu : Cv x.1 p := hx.fst_nhds
  have hv : Cv x.2 q := hx.snd_nhds
  obtain ⟨z, ⟨lo, hi⟩, t, ht, hy, h⟩ := hl.limit_left hs hp hne hu he (fun _ hr =>
    (hv.post (continuous_rad.comp continuous_fst).continuousAt)
      (ge_mem_nhds ((show rad q.1 ≤ R from hq).trans_lt hr)))
  have hz := le_of_tendsto_of_tendsto ht (hv.post (hl.aim_reg hs hq hne').continuousAt).fst_nhds hy
  exact hc ((hl.contact_iff hs hp hne hq hne').mpr
    ⟨z, ⟨lo, hz⟩, hi, tendsto_nhds_unique h
      (hl.hit_cv hs hq hne' hv ht (hz.trans ((hl.aim_pilot hs hq hne').time_gt hs).le))⟩)

end

/-- No remote contacts (positive delays). -/
lemma remote (hp : s.Outlet R p) (hq : s.Inlet R q) :
    ∃ N : ℤ, ∀ᶠ r in 𝓝 (p, q), ∀ n : ℤ, N ≤ n →
      ¬ s.Contact r.1 (r.2.shift (n * s.L)) := /-impl-/ by
  suffices ∀ᶠ x : (Port × Port) × ℤ in 𝓝 (p, q) ×ˢ atTop,
      ¬ s.Contact x.1.1 (x.1.2.shift (x.2 * s.L)) by
    obtain ⟨a, ha, b, hb, h⟩ := mem_prod_iff.mp this
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_mem_set.mpr hb)
    exact ⟨N, (eventually_mem_set.mpr ha).mono fun r hr n hn => @h (r, n) ⟨hr, hN n hn⟩⟩
  refine eventually_of_follows fun x hx => Ev.not_iff.mpr fun he => ?_
  have hv : Cv x.1.2 q := hx.fst.snd_nhds
  have hqv := hv.ev (hl.inlet_near hs hq)
  obtain ⟨z, ⟨_, hi⟩, t, ht, -, h⟩ := hl.limit_left hs hp.rad.le hp.ne hx.fst.fst_nhds he (by
    intro r hr; evt [hqv] with hq'
    exact tube_shift (hq'.rad.trans hr).le _)
  have hneg : Follows (t - x.2 * s.L) atBot := by
    have hL := (tendsto_intCast_atTop_atTop.comp hx.snd).atTop_mul_const hs.pos
    simp only [sub_eq_add_neg]
    exact Filter.Tendsto.add_atBot ht (tendsto_neg_atTop_atBot.comp hL)
  have hf := ((hl.aim_pilot hs hq.rad.le hq.ne).frost_cv hs
      (by rw [hl.past_eq hs hq.rad.le]; exact hq.past)
      (hv.post (hl.aim_reg hs hq.rad.le hq.ne).continuousAt) hneg).2
  have e : X.tail (p.hit s.glass z) = focus := by
    refine tendsto_nhds_unique (h.post X.continuous_tail.continuousAt) (hf.congr_ev ?_)
    evt [hqv] with hq'
    have a := (hl.aim_pilot hs hq'.rad.le hq'.ne).land_echo hs x.2 (t - x.2 * s.L)
    change X.tail _ = X.tail (s.land (Port.time _) (s.aim _) t)
    rw [time_shift, aim_shift hs]
    rw [sub_add_cancel] at a
    rw [a, X.tail_add, X.tail_cons, add_zero]
  have b := hl.aim_pilot hs hp.rad.le hp.ne
  have a := ((b.land_focus hs (b.flight hs hi)).mp e).2
  rw [hl.cross_eq hs hp.rad.le] at a
  exact hp.cross (a.symm ▸ hs.north_pole)

lemma at_reach (hp : p.1 ∈ tube R) (hne : p.2 ≠ 0) :
    s.reach p ∈ Icc p.time (endTime s.G p.time (s.launch p)) ∧
    Segment G p.time (s.reach p) (s.launch p) (tube 1) ∧
    gap (s.H .inner) (p.hit G (s.reach p)) = 0 := /-impl-/ by
  have b := hl.aim_pilot hs hp hne
  have h := b.flight hs le_rfl
  rw [← hl.euler_aim hs hp]
  refine ⟨⟨(b.time_gt hs).le, (b.segment_iff hs).mp h⟩, hs.euler_segment.mpr h, ?_⟩
  rw [reach, ← hl.phi_hit hs hp h]
  exact (b.land_eq hs h).mpr rfl

/-! ### Stability -/

variable {T : ℋ (Station c)} (hc : Cvg T s) (hg : Ev T.Good)
include hc hg

lemma persist : Ev (T.Lobby R) := /-impl-/ by
  have hp : Ev (∃ L ∈ Ioc (0 : ℝ) s.L, ∀ d, Periodic (T.G d) L) := by
    evt [hc.period, hg] with h g
    exact ⟨_, ⟨g.pos, h.le⟩, g.geo.periodic⟩
  have m (d) : MetCmp 2 (T.G d) 0 (s.G d) :=
    MetCmp.of_le (hc.met d) (by budget c [] [farLevel])
  evt [hl.cone.transfer hl.pos.le (hg.mono (fun h => h.biAttractor)) ⟨_, hp⟩
    m, hc.par] with a b
  exact ⟨hl.pos, hl.small, a, by rw [b]; exact hl.channels⟩

lemma launch_cv {u : ℋ Port} (hp : p.1 ∈ tube R) (hne : p.2 ≠ 0) (hu : Cv u p) :
    Cv (T.launch u) (s.launch p) := /-impl-/ by
  have b := hl.aim_pilot hs hp hne
  have x : Cv u.1 p.1 := hu.fst_nhds
  have y : Cv u.2 p.2 := hu.snd_nhds
  have t := (hu.post (hl.aim_reg hs hp hne).continuousAt).fst_nhds
  have z := x.post X.continuous_tail.continuousAt
  have r : Ev (X.tail u.1 ∈ ball 1) :=
    z.post continuous_len.continuousAt (ge_mem_nhds (show len (X.tail p.1) < 1 from b.small hs))
  have cm : Cv (T.G .inner u.1) (G p.1) := by
    simpa [Port.time] using (hc.met .inner (t := u.time) (t₀ := p.time) (by simpa using t) z r).val
  have hg0 : Temporal (G p.1) := by
    rw [← (hl.glass_germ hs hp).self_of_nhds]
    exact (hl.glass_temp hs hp).eventually_temporal.self_of_nhds
  have y' := y.post (continuousAt_ang hne)
  have cy : Cv (T.G .inner u.1, ang u.2) (G p.1, ang p.2) := cm.prodMk_nhds y'
  have cn := cy.post (hg0.skyMom_reg _).continuousAt
  exact z.prodMk_nhds cn

open Wedge.Zoom -- internal

-- begin internal

omit hc hg in
private lemma fair (hp : p.1 ∈ tube R) (hne : p.2 ≠ 0) : s.past p ∉ s.poles ↔
    s.zoom.Basin p.time (s.launch p) ∧ X.tail (s.zoom.aim (0, p.time, s.launch p)).1 ≠ 0 := by
  have b := hl.aim_pilot hs hp hne
  rw [← hl.past_eq hs hp, ← hl.euler_aim hs hp]
  exact hs.fair_iff (b.tube_mem hs) b.ne

-- end internal

lemma inlet_persist (hv : Ev (T.v = s.v)) {u : ℋ Port} (hp : s.Inlet R p) (hu : Cv u p) :
    Ev (T.Inlet R u) := /-impl-/ by
  obtain ⟨hb, hn⟩ := (hl.fair hs hp.rad.le hp.ne).mp hp.past
  have t : Cv u.time p.time := (hu.post (hl.aim_reg hs hp.rad.le hp.ne).continuousAt).fst_nhds
  have z := hl.launch_cv hs hc hg hp.rad.le hp.ne hu
  have f : FollowsZoom T.zoom 0 s.zoom := by
    simpa using hs.winds.follows (hg.mono (fun h => h.winds)) (hc.soft hs hg hv) 0
  have x : len (s.launch p).1 < 1 := (hl.aim_pilot hs hp.rad.le hp.ne).small hs
  have a := f.basin (t := u.time) (by simpa) z x hb
  have v : Cv (offset 0 (0, u.time, T.launch u)) (0, p.time, s.launch p) := by
    simpa [Wedge.Zoom.offset] using (cv_const (a := (0 : ℝ))).prodMk_nhds (t.prodMk_nhds z)
  have c0 := (f.label v x hb).val
  have y : Ev (X.tail (T.zoom.aim (0, u.time, T.launch u)).1 ≠ 0) :=
    (Cv.post c0.fst_nhds X.continuous_tail.continuousAt).eventually_ne hn
  evt [hg, hl.persist hs hc hg, hu.ev (hl.inlet_near hs hp), a, y] with g i j k l
  exact ⟨j.rad, j.ne, (i.fair g j.rad.le j.ne).mpr ⟨k, l⟩⟩

end Lobby

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
