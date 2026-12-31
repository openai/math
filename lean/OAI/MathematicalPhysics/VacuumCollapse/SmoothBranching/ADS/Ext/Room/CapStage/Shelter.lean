module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCapStageChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastHush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Mantel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Halo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Through-wall motion at a station

ADS `rell`: applying the stationary slide mechanism through motion
in several chambers, with two kinds of radial motion, and including
motion relative to a clearance level. We upgrade waste terrain from
the simple motion-free datum using separation and margin.

The dawn waste uses two entirely different mechanisms:

* polar caps and upper region avoid the waste;
* a thin-shoulder test avoiding a terminal, but not avoiding all
  waste, achieves the terrain's margin via its tighter motion rate.

Includes contraction compatibility near the relief pipe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open Ultra ZoomCalc Radial Crew Station

open Banks Zones AxK

/-! ## Fee in quiet tests -/

section
variable [Request] [Design] [Forecast] [Block]

theorem fee_mono : Monotone fee := by
  intro i j hij
  dsimp [fee]
  have hp : 0 ≤ openingYear.x / openingYear.menu.v 244.3 := by
    dsimp [openingYear]; eprice [Stage.Lane.startWt_pos .main]
  gcongr

/-- Quiet probes still available at the end of the session. -/
theorem fee_last : fee (opening.N+1) ≤ openingYear.x / openingYear.menu.v 243.92 := by
  have h (y : Year) : y.x / y.menu.v 243.95 +
      ↑(y.menu.v 241 + 1) * (y.x / y.menu.v 244.3) ≤ y.x / y.menu.v 243.92 := by
    rw [← add_halves (y.x / y.menu.v 243.92)]
    apply add_le_add <;> eprice [y.pos]
  exact h openingYear

variable [Forecast.Ready]

theorem fee_big (i : ℕ) :
    2 * (Ell.tieLoss * clearanceFee) ≤ fee i := by
  refine le_trans ?_ (fee_mono (Nat.zero_le _))
  simp only [clearanceFee, Ell.tieLoss, fee, Nat.cast_zero, zero_mul, add_zero]
  eprice [Stage.Lane.startWt_pos .main]

omit [Forecast] [Forecast.Ready] in
theorem pad_clearance : (s 700 : ℝ) ≤ clearanceFee := by
  dsimp [clearanceFee, Stage.Lane.startWt]
  price []

theorem fee_clearance (i : ℕ) : clearanceFee ≤ fee i := by
  have h : 0 ≤ clearanceFee := le_trans (by price []) pad_clearance
  have h' := fee_big i
  simp only [Ell.tieLoss, Nat.cast_pow, Nat.cast_ofNat] at h'
  karith [h', h]

theorem fee_pad (i : ℕ) : s 700 ≤ fee i :=
  pad_clearance.trans (fee_clearance i)

end

/-! ## Separation and margin -/

section
variable [Zoom] [SlideTheory] {h : K} {m : ℝ} {W D : Set (KV 4)}

/-- Across waste-free chamber: the extension stays available through
chamber probes. Its whole disc avoids the waste. -/
theorem chamber_track {c : Chamber} (hc : c.OK h)
    (avoid : Disjoint c.region W) :
    TrackBasin h c.probes m W D := by
  intro a ha
  obtain ⟨V, hv⟩ := SlideTheory.extend hc a ha
  exact ⟨_, _, hv, Or.inl (avoid.mono_left (hc.stable _ ha.2.1))⟩

/-- Across terminal-free hush chamber: the extension achieves extra
motion margin. -/
theorem hush_track {z : Hush} {p : ℝ} (hz : z.OK h p)
    (hm : 2 * m ≤ p)
    (avoid : Disjoint z.away D) :
    TrackBasin h (z.quiet p) m W D := by
  intro a ha
  obtain ⟨V, hv, hv'⟩ := SlideTheory.quiet hz a ha
  exact ⟨_, _, hv, Or.inr ⟨by karith [hm], avoid.mono_left (hz.stable _ ha.2.1),
    fun _ ht _ hy => (hv' _ ht _ hy).mono (by karith [hm])⟩⟩

omit [SlideTheory] in
theorem track_union {P Q} (hp : TrackBasin h P m W D)
    (hq : TrackBasin h Q m W D) :
    TrackBasin h (P ∪ Q) m W D := by
  intro a ha
  obtain ⟨R, hsub, track, ha⟩ :
      ∃ R ⊆ P ∪ Q, TrackBasin h R m W D ∧ a ∈ R :=
    ha.elim (fun h => ⟨_, Set.subset_union_left, hp, h⟩)
      (fun h => ⟨_, Set.subset_union_right, hq, h⟩)
  obtain ⟨p,V,hv,hv'⟩ := track a ha
  refine ⟨p, V, ⟨hv.toSlide, hv.nonneg, hv.patch, hv.center, ?_⟩, hv'⟩
  intro y hy
  obtain ⟨b,hb,hb'⟩ := hv.extend y hy
  exact ⟨_, hsub hb, hb'⟩

end

section
variable [Request] [Design] [Block]

theorem polar_in_upper (b : Band) : (polar b.p).region ⊆ (upper b).region :=
  fun _ hx => ⟨hx.1, Or.inl hx.2⟩

variable [Forecast]

theorem WD_anti (b : Band) (z : Hush) : Antitone (WD b z) :=
  fun _ _ hij => Set.union_subset_union Set.Subset.rfl (z.quiet_anti (fee_mono hij))

structure Shelter (b : Band) (z : Hush) (h : K) : Prop where
  polar_ok : (polar b.p).OK h
  upper_ok : (upper b).OK h
  hush_ok : z.OK h (s 700)

namespace Shelter
variable [Forecast.Ready] [SlideTheory] {b : Band} {z : Hush} {h : K}

theorem test (ok : Shelter b z h) (i) : Test (WD b z i) :=
  ((SlideTheory.chamber ok.polar_ok).union (SlideTheory.chamber ok.upper_ok)).union
    (SlideTheory.hush (ok.hush_ok.mono (fee_pad i)).toClear)

theorem track (ok : Shelter b z h) (i) {W D}
    (avoid : Disjoint (upper b).region W) (buried : Disjoint z.away D) :
    TrackBasin h (WD b z i) (Ell.tieLoss * clearanceFee) W D :=
  track_union
    (track_union (chamber_track ok.polar_ok (avoid.mono_left (polar_in_upper b)))
      (chamber_track ok.upper_ok avoid))
    (hush_track (ok.hush_ok.mono (fee_pad i)) (fee_big i) buried)

open Canals Relay

theorem sound [Backdrop] [Silo.Vista]
    (ok : Shelter b z dawnGroundK.h) {d : Banks.Dawn}
    {hall commit taper pipe}
    (hd : Jetty.Bond hall commit taper pipe d)
    (enter : (upper b).region ⊆ commit 9)
    (buried : Disjoint z.away (hull d.B)) :
    d.Sound (WD b z) := by
  have avoid := Set.disjoint_left.mpr fun _ hx => hd.clear le_rfl (enter hx)
  exact hd.sound _ (fun _ _ => WD_anti b z (Nat.le_succ _)) (fun i _ => ok.track i avoid buried)

end Shelter
end

section
open Ext.Stage Radial.Stage Relay
variable [Request] [Design] [Forecast] [Block] [Backdrop] [Silo.Vista]
  [Script] [Bell] [AlmanacTables] [Zoom] [Desk] [Desk.Compact] [Scenario]
/-- On return, motion (if required) is in a chamber avoiding the
waste, by keeping to the band. -/
theorem chamber_bands [SlideTheory]
    {c : Chamber} (hc : c.OK Scenario.ground.h)
    {X} (hb : Jetty.BandBond X) (keeps : c.region ⊆ X 7.8) :
    ∃ S, (Jetty.bands X S).Sound (fun _ => c.probes) := by
  obtain ⟨S,h⟩ := hb
  refine ⟨S, h _ (fun _ _ => Set.Subset.rfl) ?_⟩
  intro _ _ a ha
  obtain ⟨V,hv⟩ := SlideTheory.extend hc _ ha
  exact ⟨_, _, hv, (hc.stable _ ha.2.1).trans keeps⟩

theorem empty_bands {X} (hb : Jetty.BandBond X) :
    ∃ S, (Jetty.bands X S).Sound (fun _ => ∅) := by
  obtain ⟨S,h⟩ := hb
  exact ⟨S, h _ (fun _ _ => Set.Subset.rfl) (fun _ _ _ ha => ha.elim)⟩

end
/-! ## Pipe motion -/

section
variable [Zoom]

theorem high_srad_sub [AxK.Theory] {p : ℝ} {x y : KV 4}
    (h : High p (x - y)) : High p (srad x - srad y) := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨_, hq, price_srad_sub h⟩

theorem polar_axis_contract [AxK.Theory] {x : KV 4}
    {u} (hu : u ∈ Set.Icc (0 : K) 1) (hr : srad (contract u x) = srad x) :
    (x 3)^2 ≤ (contract u x 3)^2 := by
  have h := srad_sq (contract u x)
  rw [hr, srad_sq x] at h
  change _ = (u * x 1)^2 + (u * x 2)^2 + _ at h
  have hu' : u^2 ≤ 1 := by karith [hu.1 * hu.2, hu.2]
  karith [h, hu' * add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2))]

/-- Polar caps contract inward. -/
theorem hood_contract [AxK.Theory] {p : K} {a : ℝ} {x : KV 4}
    {u} (hu : u ∈ Set.Icc (0 : K) 1) (hr : srad (contract u x) = srad x)
    (hx : hood p a x) : hood p a (contract u x) := by
  have h : (sdir x 2)^2 ≤ (sdir (contract u x) 2)^2 := by
    change ((srad x)⁻¹ * _)^2 ≤ ((srad _)⁻¹ * _)^2
    rw [hr, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (polar_axis_contract hu hr) (sq_nonneg _)
  intro t ht
  exact (div_le_div_of_nonneg_right (sub_le_sub_left h 1) (sq_nonneg p)).trans (hx t ht)

theorem cap_abs_axis [AxK.Theory] {x : KV 4}
    (hr : |srad x - 3| ≤ 0.5) (hc : cylrad x ≤ 0.1 * srad x) :
    2.1 ≤ |x 3| := by
  have hc2 := sq_le_sq₀ (cylrad_nonneg x) (by karith [srad_nonneg x]) |>.mpr hc
  have hr' := (abs_le.mp hr).1
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  karith [hc2, srad_sq' x, hr' * hr', hr']

end

section
variable [Request] [Design] [Block] [Forecast]
variable {p : Pipe}

theorem rect_margin [AxK.Theory] (hp : p.Sound) {x}
    (hx : x ∈ p.rect 0.221 0.662) :
    |srad x - 3| ≤ 0.5 ∧ 2.1 ≤ |x 3| := by
  rcases hx with ⟨hr,hc⟩
  have hr' : |srad x - 3| ≤ 0.5 := by
    have hf : |(srad x - 3) / p.s| ≤ 1 :=
      abs_le.mpr ⟨by karith [abs_le.mp hr, hp.ep_le], by karith [abs_le.mp hr, hp.ep_le]⟩
    rw [abs_div, abs_of_pos hp.s_pos, div_le_iff₀ hp.s_pos, one_mul] at hf
    karith [hf, hp.s_le]
  exact ⟨hr', cap_abs_axis hr' (by karith [hc, hp.p_le * srad_nonneg x, srad_nonneg x])⟩

variable {b : Band} {a : K → Pin}

omit [Forecast] in
/-- Sharp stripe motions. At any meeting of a chamber
probe with the stripe we can use a polar-cap probe. -/
theorem polar_at_stripe {dawnH}
    (pol : (polar b.p).OK dawnH)
    (upr : (upper b).OK dawnH)
    (cross : (upper b).region ∩ p.rect 0.221 0.662 ⊆ (polar b.p).region)
    (ha : a ∈ (polar b.p).probes ∪ (upper b).probes)
    (hit : ∃ t ∈ delta, (a t).2 ∈ p.rect 0.221 0.662) :
    a ∈ (polar b.p).probes := by
  rcases ha with ha | ha
  · exact ha
  rcases ha with ⟨ha,hx,hv⟩
  obtain ⟨t,ht,hh⟩ := hit
  have hx' := cross ⟨upr.stable _ hx (hv t ht).1.snd, hh⟩
  have le : (polar b.p).frame.T ≤ (upper b).frame.T :=
    show ↑(s 275) ≤ T.sVal + s 267 by price []
  refine ⟨ha, pol.stable _ hx' ?_, fun t ht =>
    ⟨(hv t ht).1.mono le, (hv t ht).2.mono le⟩⟩
  change High _ (_ - _)
  rw [← neg_sub]
  exact ((hv t ht).1.snd.mono le).neg

/-- Geometry needed at the relief pipe: not just motion at fixed
points, but closure on encounter. The cap field says in the larger
upper chamber as well we can use the polar rate on crossing. -/
structure Crosses (b : Band) (z : Hush) (h : K) (p : Pipe) : Prop where
  ok : Shelter b z h
  pipe : p.Sound
  scale : p.s = T.sZ
  thick : Low (s 275) p.ep
  swift : Low (s 275) p.p
  cap : (upper b).region ∩ p.rect 0.221 0.662 ⊆ (polar b.p).region
  clear {x : KV 4} : 2 ≤ |x 3| → x ∈ z.away ∧ ¬ z.near x

namespace Crosses

/-- Both motions near the stripe have polar-grade speed. -/
private def speed (a : K → Pin) : Prop :=
  ∀ t ∈ delta, High (s 275) (a t - a 0) ∧ High (s 275) (stride T.sZ (a 0) (a t))

variable {z : Hush} {h : K} {i : ℕ}

private theorem speed_quiet [Forecast.Ready] [AxK.Theory]
    (ha : a ∈ z.quiet (fee i)) : speed a := by
  intro t ht
  have hb := (ha.2.2.1 t ht).mono (fee_pad i)
  refine ⟨hb.mono (by price []), ?_⟩
  exact ((high_srad_sub hb.snd).div (show Low T.sVal T.sZ by zprice [])).mono (by price [])

private theorem runs (hc : Crosses b z h p) (ha : speed a)
    (t) (ht : t ∈ delta) :
    High 0 ((srad (a t).2 - srad (a 0).2) / (p.s * p.ep)) ∧
    High 0 (p.p⁻¹ • ((a t).2 - (a 0).2)) := by
  rw [hc.scale, ← div_div]
  exact ⟨by simpa using! (ha t ht).2.div hc.thick,
    by simpa using hc.swift.inv.smul_high (ha t ht).1.snd⟩

omit [Forecast] in
private theorem axis_start (ha : speed a)
    (t) (ht : t ∈ delta) (hx : 2.1 ≤ |(a t).2 3|) :
    2 ≤ |(a 0).2 3| := by
  have hv : High (s 275) ((a t).2 3 - (a 0).2 3) := (ha t ht).1.snd.apply 3
  have hv' := hv.abs_lt (show Low _ (0.1 : K) by zprice [])
  rw [abs_of_pos (show (0 : K) < 0.1 by karith)] at hv'
  karith [hx, hv', abs_sub_abs_le_abs_sub ((a t).2 3) ((a 0).2 3)]

variable [AxK.Theory] [SlideTheory] [Forecast.Ready]

theorem track (hc : Crosses b z h p) (i) : p.Track (WD b z i) := by
  intro a ha hit
  obtain ⟨t, ht, hx⟩ := hit
  obtain ⟨hr, he⟩ := rect_margin hc.pipe hx
  have safe : ∃ t ∈ delta, |srad (a t).2 - 3| ≤ 0.5 ∧ 2 ≤ |(a t).2 3| :=
    ⟨_, ht, hr, by karith [he]⟩
  rcases ha with ha | ha
  · -- Chamber. Use polar motion and its hood, closed under contraction.
    obtain ⟨ha, hx, hv⟩ := polar_at_stripe hc.ok.polar_ok hc.ok.upper_ok
      hc.cap ha ⟨_, ht, hx⟩
    refine ⟨ha.snd, hc.runs hv, fun u hu => ⟨contractPath u a, ?_, fun _ _ => rfl⟩⟩
    obtain ⟨harc, hs⟩ := SlideTheory.contract_arc ha hu hc.ok.polar_ok.nonneg
      (fun t ht => (hv t ht).1) safe
    have hr := (hs 0 zero_mem_delta).1
    refine Or.inl (Or.inl ⟨harc, ⟨?_, hood_contract hu hr hx.2⟩, ?_⟩)
    · unfold belt
      rw [show srad _ = _ from hr]
      exact hx.1
    · intro t ht
      refine ⟨(hs t ht).2, ?_⟩
      unfold stride
      rw [hr, (hs t ht).1]
      exact (hv t ht).2
  · -- Quiet motion. On contact with the stripe, the contraction
    -- starts high on the axis; hence no terminal proximity condition.
    have hv := speed_quiet ha
    refine ⟨ha.1.snd, hc.runs hv, fun u hu => ⟨contractPath u a, ?_, fun _ _ => rfl⟩⟩
    have nn : 0 ≤ fee i := (hc.ok.hush_ok.mono (fee_pad i)).nonneg
    obtain ⟨harc, hs⟩ := SlideTheory.contract_arc ha.1 hu nn ha.2.2.1 safe
    have safe' : 2 ≤ |(contractPath u a 0).2 3| :=
      (axis_start hv t ht he).trans (sq_le_sq.mp
        (polar_axis_contract hu (hs 0 zero_mem_delta).1))
    exact Or.inr ⟨harc, (hc.clear safe').1, (fun t ht => (hs t ht).2),
      fun hn => ((hc.clear safe').2 hn).elim⟩

end Crosses
end

/-! ## Initial regularity -/

section
variable [Zoom]

theorem watches_union {P Q} {G : Ground K} {S}
    (hp : Watches P G S) (hq : Watches Q G S) :
    Watches (P ∪ Q) G S :=
  ⟨fun _ ha => ha.elim (hp.source _) (hq.source _),
    fun _ ha => ha.elim (hp.gauge _) (hq.gauge _),
    fun _ ha => ha.elim (hp.venue _) (hq.venue _)⟩

structure ClearView (c : Chamber) (G : Ground K) : Prop where
  source : ∀ x ∈ c.region, G.S x = 0
  gauge : ∀ x ∈ c.region, G.H x = 0
  hol : ∀ x ∈ c.region, Hol G.venue (disc c.frame.T x)

theorem ClearView.watches {c : Chamber} {G} (h : ClearView c G) {r}
    (ok : c.OK r) :
    Watches c.probes G G.S := by
  have stay {a} (ha : a ∈ c.probes) {t} (ht : t ∈ delta) :
      (a t).2 ∈ c.region :=
    ok.stable _ ha.2.1 (ha.2.2 _ ht).1.snd
  exact
    ⟨fun _ ha => (Arc.const 0).congr fun _ ht => (h.source _ (stay ha ht)).symm,
     fun _ ha => (Arc.const 0).congr fun _ ht => (h.gauge _ (stay ha ht)).symm,
     fun _ ha => h.hol _ ha.2.1 ha.1.snd (fun _ ht => (ha.2.2 _ ht).1.snd)⟩

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise in
theorem quiet_watches [TransferTheory] {z : Hush} {p e} {G : Hy (Ground ℝ)}
    (h : Ground.Open G e) (hp : e ≤ p) :
    Watches (z.quiet p) (Ground.shadow G) (Ground.shadow G).S := by
  have goes {a} (ha : a ∈ z.quiet p) :
      Set.MapsTo (fun t => (a t).2) delta (disc e (a 0).2) :=
    fun _ ht => (ha.2.2.1 _ ht).snd.mono hp
  exact
    ⟨fun _ ha => (h.source.mono (Set.subset_univ _)).hol_shadowZ ha.1.snd (goes ha),
     fun _ ha => (h.gauge.mono (Set.subset_univ _)).hol_shadowZ ha.1.snd (goes ha),
     fun _ ha => h.warm.hol _ ha.1.snd (goes ha)⟩

end

section
open Ell Silo Ext.Stage Radial.Stage
variable [Request] [Design] [Forecast] [Block] [Backdrop] [Vista]

theorem Shelter.watches [Respond] [BackdropFit] [TransferTheory] [Forecast.Ready]
    {b : Band} {z : Hush} (ok : Shelter b z dawnGroundK.h)
    (hp : ClearView (polar b.p) dawnGroundK)
    (hu : ClearView (upper b) dawnGroundK) :
    Watches (WD b z 0) dawnGroundK dawnGroundK.S :=
  watches_union
    (watches_union (hp.watches ok.polar_ok) (hu.watches ok.upper_ok))
    (quiet_watches BackdropFit.isOpen (fee_clearance 0))

end

/-! ## Using different operators on different probes

Mechanism for blending near the chamber. On most probes the two
operators are allowed to appear. On sharp probes the mask is
identically one, so we needn't check sharp regularity for the
ordinary operator. Consequently we can ask its motion estimate
just through a smaller aperture (`Q`). On this latter aperture
the mask isn't necessarily one, but movements are then tiny
enough for it.

On **every** call (no matter how few motion probes are asked for)
we need real gains in analytic width.
-/

section
variable [Zoom]

structure Foyer (P Q : ℕ → Roger) (mask : Point → K) (w : ℝ) : Prop where
  shrinks : Antitone P
  test (i) : Test (P i)
  speed {i} : ∀ a ∈ P i, ∀ t ∈ delta, High 0 (a t - a 0)
  subset (i) : Q i ⊆ P i
  split {i} : ∀ a ∈ P i,
    (a ∈ Q i ∧ (∀ t ∈ delta, High w (a t - a 0))) ∨ ∀ t ∈ delta, mask (a t).2 = 1
  pass : Mask w ∅ mask

namespace Foyer

variable {P Q : ℕ → Roger} {ψ : Point → K} {w : ℝ}

theorem passes (h : Foyer P Q ψ w) (i) {u} (hw : w ≤ u) : Mask u (P i) ψ :=
  { h.pass with
    hol := fun x _ ha hm => h.pass.hol x ha (fun _ ht => disc_anti hw (hm ht))
    watches := by
      intro a ha
      rcases h.split a ha with ⟨_,hv⟩|hone
      · exact h.pass.hol _ ((h.test i).arc _ ha).snd (fun _ ht => (hv _ ht).snd)
      · exact (Arc.const 1).congr (fun _ ht => (hone _ ht).symm) }

theorem needed_base (h : Foyer P Q ψ w) (i) :
    Keeper.needed (1 - ψ) (P i) ⊆ Q i := by
  rintro a ⟨ha,t,ht,hne⟩
  rcases h.split a ha with ⟨hq,_⟩ | hone
  · exact hq
  · exact (hne (sub_eq_zero.mpr (hone _ ht).symm)).elim

end Foyer

variable [Request] [Design] [Forecast]

/-- Paying for steps of the dial. Possibly the same probes
throughout, but width changes each step. -/
def Salary (a : Agency) (d : Dial) (P : ℕ → Roger) : Prop :=
  ∀ i ≤ d.N, a.Feels (d.width i) (P i) (d.width (i+1)) (P (i+1))

theorem Foyer.tests [KeeperTheory] [AxK.Theory] {k : Keeper} {Q} {A : Arena} {w}
    (h : Foyer A.probe Q k.mask w) {d : Dial} (hw : w ≤ d.first)
    (base : Salary k.base d Q)
    (sharp : Salary k.sharp d A.probe) (i) (hi : i ≤ d.N) :
    k.Tests d A i where
  test := h.test i
  shrinks := h.shrinks (Nat.le_succ _)
  through a ha := shutter_arc ((h.test _).arc _ ha).snd
    (fun _ ht => high_srad_sub (h.speed _ ha _ ht).snd)
  mask := h.passes _ (hw.trans (d.first_le_width _))
  base := by
    intro g hs hu ho
    obtain ⟨hu',ho'⟩ := base i hi hs hu (ho.mono (h.subset i))
    exact ⟨hu', ho'.mono (h.needed_base _)⟩
  sharp := by
    intro g hs hu ho
    obtain ⟨hu',ho'⟩ := sharp i hi hs hu ho
    exact ⟨hu', fun _ ha => ho' _ ha.1⟩

end

section
variable [Request] [Design] [Block] [Forecast] [Forecast.Ready] [SlideTheory]

theorem Shelter.foyer {b : Band} {z : Hush} {h} (ok : Shelter b z h)
    {ψ} (pass : Mask Band.cost ∅ ψ) (one : ∀ x ∈ (upper b).region, ψ x = 1) :
    Foyer (WD b z) (fun i => z.quiet (fee i)) ψ Band.cost where
  shrinks := WD_anti b z
  test := ok.test
  speed {i} := by
    rintro a ((ha|ha)|ha) t ht
    · exact (ha.2.2 _ ht).1.mono ok.polar_ok.nonneg
    · exact (ha.2.2 _ ht).1.mono ok.upper_ok.nonneg
    · exact (ha.2.2.1 _ ht).mono ((ok.hush_ok.mono (fee_pad i)).nonneg)
  subset _ := Set.subset_union_right
  split {i} := by
    rintro a ((ha|ha)|ha)
    · exact Or.inr fun _ ht => one _ <| polar_in_upper b <|
        ok.polar_ok.stable _ ha.2.1 (ha.2.2 _ ht).1.snd
    · exact Or.inr fun _ ht => one _ <| ok.upper_ok.stable _ ha.2.1 (ha.2.2 _ ht).1.snd
    · exact Or.inl ⟨ha, fun _ ht => (ha.2.2.1 _ ht).mono
        (le_trans (by price []) (fee_pad i))⟩
  pass := pass

end

section
variable [Zoom]

theorem chamber_foyer [SlideTheory] {c : Chamber} {h} (ok : c.OK h)
    {w ψ} (pass : Mask w ∅ ψ) (one : ∀ x ∈ c.region, ψ x = 1) :
    Foyer (fun _ => c.probes) (fun _ => ∅) ψ w where
  shrinks _ _ _ := Set.Subset.rfl
  test _ := SlideTheory.chamber ok
  speed _ ha _ ht := (ha.2.2 _ ht).1.mono ok.nonneg
  subset _ := Set.empty_subset _
  split _ ha := Or.inr fun _ ht => one _ <| ok.stable _ ha.2.1 (ha.2.2 _ ht).1.snd
  pass := pass

theorem empty_foyer (w : ℝ) :
    Foyer (fun _ => ∅) (fun _ => ∅) (fun _ => 0) w where
  shrinks _ _ _ := Set.Subset.rfl
  test := Weather.empty_ok.test
  speed _ ha := ha.elim
  subset _ := Set.empty_subset _
  split _ ha := ha.elim
  pass :=
    { lifts := ⟨(fun _ => 0), fun _ _ _ _ => Reads.zero⟩
      hol := fun _ _ _ _ => Arc.const 0
      watches := fun _ ha => ha.elim
      bound := fun _ => Price.zero
      time := fun _ _ => rfl
      axial := fun _ _ => rfl
      rev := fun _ => rfl }

end

/-! ## Pilot band probe

At a polar band point we may need a probe at a cheaper motion
price than for the upper region as a whole.
-/

section
variable [Request] [Design] [Block]

theorem band_layer_upper (b : Band) : b.layer 0 ⊆ (upper b).region := by
  rintro x ⟨hrs,hz,_⟩
  have hr : belt 0.385 x := by
    intro t ht
    exact le_trans hrs (le_trans (show (0.2 : K) ≤ K.real 0.385 from by
      norm_num [map_div₀, map_ofNat]) (K.real_strictMono.monotone ht.le))
  refine ⟨hr, Or.inr ?_⟩
  have hz' := hz 6 (by karith)
  rw [map_ofNat, ← neg_div, div_le_iff₀ (mon_pos _)] at hz'
  have hon : High (s 265) (6 * Band.B) := by zprice []
  apply hon.price.of_abs_le
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (hz'.trans (le_abs_self _)) (abs_nonneg _)

theorem band_probes [Forecast] (b : Band) (z : Hush) (i) :
    b.probes 0 ⊆ WD b z i := by
  rintro a ⟨ha,hx,hv⟩
  have hx' : (a 0).2 ∈ (upper b).region := band_layer_upper b hx
  by_cases hp : b.polar (a 0).2
  · have le : (polar b.p).frame.T ≤ (b.frame (a 0).2).T := by
      change ↑(s 275) ≤ b.rate _
      rw [Band.rate, ite_eq_left hp]
      price []
    have hm : hood b.p 0.625 (a 0).2 := capped.mono hp (by karith)
    exact Or.inl (Or.inl ⟨ha, ⟨hx'.1, hm⟩,
      fun _ ht => ⟨(hv _ ht).1.mono le, (hv _ ht).2.mono le⟩⟩)
  have he : (upper b).frame = b.frame (a 0).2 := by
    rw [Band.frame, Band.rate, ite_eq_right hp]; rfl
  exact Or.inl (Or.inr ⟨ha, hx', fun _ ht => he.symm ▸ hv _ ht⟩)

end

/-! ## Geometric room for motion

Points in the polar chamber are very far from the equatorial
cluster. The upper chamber has this component too; elsewhere
it is afforded a faster motion rate, because the radial coordinate
keeps it away from that cluster.
-/

section
variable [Zoom] [AxK.Theory]

omit [AxK.Theory] in
theorem shell_of_belt {x : KV 4} {a} (ha : a < 0.45) (hb : belt a x) :
    |srad x - 3| ≤ 0.45 := by
  rw [show (0.45 : K) = K.real 0.45 by norm_num [map_div₀, map_ofNat]]
  exact hb 0.45 ha

omit [AxK.Theory] in
theorem half_of_belt {x : KV 4} {a} (ha : a < 0.45) (hb : belt a x) :
    |srad x - 3| ≤ 0.5 :=
  (shell_of_belt ha hb).trans (by karith)

private theorem unit {x : KV 4} (hr : srad x ≠ 0) : sdir x ⬝ᵥ sdir x = 1 := by
  rw [sdir, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have h : ksp x ⬝ᵥ ksp x = srad x ^ 2 := by
    rw [srad_sq]
    simp [dotProduct, Fin.sum_univ_succ, ksp, sq, add_assoc]
  rw [h, ← sq, ← mul_pow, inv_mul_cancel₀ hr, one_pow]

theorem hood_axis {x : KV 4} {p a} (hx : hood p a x) (ha : a^2 < 1)
    (hp : p ∈ Set.Ioc (0 : K) 0.1) (hr : |srad x - 3| ≤ 0.5) :
    2.1 ≤ |x 3| := by
  have hpos : 0 < srad x := by karith [abs_le.mp hr]
  have h := hx 1 ha
  rw [map_one, lat, div_le_iff₀ (sq_pos_of_pos hp.1), one_mul] at h
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg (srad x))
  have hx3 : srad x * sdir x 2 = x 3 := mul_inv_cancel_left₀ hpos.ne' _
  rw [mul_sub, mul_one, ← mul_pow, hx3] at h₁
  have hp' := pow_le_pow_left₀ hp.1.le hp.2 2
  apply cap_abs_axis hr
  apply le_of_sq_le_sq _ (by karith [hpos])
  karith [hp' * sq_nonneg (srad x), h₁, srad_sq' x]

end

section
variable [Request] [Design] [Block]

/-- Facing away from the cluster. -/
def distant (x : KV 4) : Prop :=
  2.1 ≤ |x 3| ∨ 0.059 * T.sZ ≤ srad x - 3

theorem distant_loft [AxK.Theory] {b : Band} (ok : b.OK) (hp : b.p ≤ 0.1)
    {x} (hx : x ∈ loft b) : distant x := by
  have hr := half_of_belt (by karith : (0.387 : ℝ) < 0.45) hx.1
  rcases hx.2 with h | h
  · exact Or.inl (hood_axis h (by karith) ⟨ok.pos,hp⟩ hr)
  right
  have hz : -b.z x ≤ 0.001 := by
    have h' := (h.high (by price [])).abs_lt (show Low 0 (0.001 : K) by zprice [])
    rw [abs_of_nonneg (le_max_right _ _), abs_of_pos (by karith : (0 : K) < 0.001)] at h'
    exact (le_max_left _ _).trans h'.le
  obtain ⟨_,hc⟩ := ok.crown
  have hr' : srad x ≠ 0 := ne_of_gt (by karith [abs_le.mp hr])
  rw [Band.z, Band.σ, ← neg_div, div_le_iff₀ (mon_pos _)] at hz
  karith [hz, (hc.size _ (unit hr')).1]

theorem upper_in_loft (b : Band) : (upper b).region ⊆ loft b := by
  intro x hx
  constructor
  · exact capped.mono hx.1 (by karith)
  · rcases hx.2 with hx | hx
    · exact Or.inl (capped.mono hx (by karith))
    · exact Or.inr (hx.mono (by price []))

theorem polar_axis [AxK.Theory] {p} (hp : p ∈ Set.Ioc (0 : K) 0.1)
    {x} (hx : x ∈ (polar p).region) : 2.1 ≤ |x 3| :=
  hood_axis hx.2 (by karith) hp
    (half_of_belt (by karith : (0.385 : ℝ) < 0.45) hx.1)

theorem lower_in_polar (p) (U : Set (KV 4)) :
    (lower T.sZ p U).region ⊆ (polar p).region :=
  fun _ hx => ⟨hx.1, capped.mono hx.2.1 (by karith)⟩

theorem lower_probes_polar (p) (U : Set (KV 4)) :
    (lower T.sZ p U).probes ⊆ (polar p).probes := by
  rintro a ⟨ha,hx,hv⟩
  have le : (polar p).frame.T ≤ (lower T.sZ p U).frame.T :=
    show ↑(s 275) ≤ T.sVal + s 289 by price []
  exact ⟨ha, lower_in_polar p U hx, fun _ ht => ⟨(hv _ ht).1.mono le, (hv _ ht).2.mono le⟩⟩

theorem axis_low {x : KV 4} (hx : 2.1 ≤ |x 3|) : Low 0 (x 3) :=
  (show Low 0 (2.1 : K) by zprice []).of_abs_le (by
    rwa [abs_of_pos (by karith : (0 : K) < 2.1)])

theorem distant.patch {x : KV 4} (hx : distant x) (h : K)
    {w} (hw : T.sVal ≤ w) : Ell.Patch h w x := by
  right
  rcases hx with hx | hx
  · exact Or.inr ((axis_low hx).mono (le_trans (by price []) hw))
  · have hp : Low T.sVal ((0.059 : K)*T.sZ) := by zprice []
    left
    apply (hp.mono hw).of_abs_le
    rw [abs_of_pos (mul_pos (by karith) (mon_pos _))]
    exact hx.trans (le_abs_self _)

end

/-! ## Polar wager

The reserved stress comes with conservation off a tip.
Near this tip the aperture to waste applies; we don't ever
ask the late stages to buy conservation there.
-/

section
open Polaris Relay
variable [Request] [Design] [Block] [Forecast]

/-- Matching the relief pipe to the geometry of the polar reservation. -/
structure Plumb (p : Pipe) (P : Pier) : Prop where
  sound : p.Sound
  radial : P.s = p.s
  scale : p.s = T.sZ
  p_eq : P.p = p.p
  ep_eq : P.ep = p.ep
  standard : ∃ a b : ℝ, p.p = K.real a ∧ p.ep = K.real b

variable {p : Pipe} {P : Pier}

omit [Forecast] in
private theorem adjust {x y : K} (h : LEstd x y)
    {z : K} (hz : 0 < z) (st : ∃ a, z = K.real a) : x ≤ y + 0.001 * z := by
  obtain ⟨a,rfl⟩ := st
  have ha : 0 < a := K.real_strictMono.lt_iff_lt.mp (by rwa [map_zero])
  by_contra! hx
  apply h
  refine ⟨0.001 * a, by karith [ha], ?_⟩
  rw [map_mul, show K.real 0.001 = 0.001 by norm_num [map_div₀, map_ofNat]]
  karith [hx]

private theorem stripe_rad (hp : p.Sound) {x : KV 4}
    (hx : |(srad x - 3) / p.s - 0.116| ≤ p.ep) :
    0 < srad x := by
  have : 0 < (srad x - 3) / p.s := by karith [abs_le.mp hx, hp.ep_le]
  rw [lt_div_iff₀ hp.s_pos] at this
  karith [this]

theorem Plumb.support (h : Plumb p P) : Pairs.strip P ⊆ p.rect 0.220 0.660 := by
  rintro x ⟨hr,hc⟩
  rw [Pier.R, h.radial, rp, h.ep_eq] at hr
  have he := h.sound.ep_pos
  refine ⟨by karith [hr,he], ?_⟩
  have hpos := stripe_rad h.sound (x := x) (by karith [hr,he])
  rw [← div_le_iff₀ hpos]
  rw [h.p_eq, Polaris.u] at hc
  karith [hc, h.sound.p_pos]

theorem Plumb.tip (h : Plumb p P) : Pairs.tip P ⊆ Jetty.strip p := by
  obtain ⟨_,_,stp,ste⟩ := h.standard
  have he := h.sound.ep_pos
  have hp := h.sound.p_pos
  rintro x ⟨⟨hr,hc⟩,ha⟩
  rw [Pier.R, h.radial, rp, h.ep_eq] at hr
  rw [h.p_eq, Polaris.u] at hc ha
  have hr := adjust hr he ⟨_, ste⟩
  have hc := adjust hc hp ⟨_, stp⟩
  have ha := adjust ha hp ⟨_, stp⟩
  have hpos := stripe_rad h.sound (x := x) (by karith [hr,he])
  exact ⟨⟨by karith [hr,he], (div_le_iff₀ hpos).mp (by karith [hc, hp])⟩,
    (le_div_iff₀ hpos).mp (by karith [ha,hp])⟩

theorem stripe_exit {S} (hp : p.Sound) (hx : Jetty.strip p ⊆ S) : p.Exit Sᶜ := by
  rintro x ⟨out,hr,hc⟩
  have he := hp.ep_pos
  have hv := mul_pos hp.p_pos (stripe_rad hp (x := x) (by karith [hr,he]))
  refine ⟨hr, ?_⟩
  by_contra! low
  exact out (hx ⟨⟨by karith [hr,he], by karith [hc,hv]⟩, by karith [low,hv]⟩)

variable [AxK.Theory] [Forecast.Ready]

private theorem stripe_speed {b : Band} {z : Hush} {i} {a} (ha : a ∈ WD b z i) :
    Arc a ∧ Crosses.speed a := by
  rcases ha with (ha|ha)|ha
  · exact ⟨ha.1, ha.2.2⟩
  · have le : ↑(s 275) ≤ (upper b).frame.T :=
      show ↑(s 275) ≤ T.sVal + s 267 by price []
    exact ⟨ha.1, fun _ ht => ⟨(ha.2.2 _ ht).1.mono le, (ha.2.2 _ ht).2.mono le⟩⟩
  · exact ⟨ha.1, Crosses.speed_quiet ha⟩

variable [Backdrop] [Silo.Vista]
  {hall : Hall K} {commit taper : Year.Rank → Set (KV 4)} {d : Banks.Dawn}

theorem Plumb.wager (h : Plumb p P) (b : Band) (z : Hush)
    (bank : Jetty.Bond hall commit taper p d)
    {f J} (res : Pairs.Resonant P Silo.dawnVenueK (s 274) f J)
    (axes : Ell.KSymM J) (unif : UniformZ opening.first J)
    (late : stop openingYear 8 + 100 * opening.gain ≤ f) :
    Wager (WD b z 0) d p f J where
  pricey := late
  warm := by
    refine ⟨unif, ?_⟩
    intro a ha
    obtain ⟨ha,hv⟩ := stripe_speed ha
    have le : (s 274 : ℝ) ≤ s 275 := by price []
    apply res.wide (a 0).2 ha.snd
    intro t ht
    refine ⟨(hv _ ht).1.snd.mono le, ?_⟩
    rw [Pier.R, Pier.R, h.radial, h.scale, ← sub_div, sub_sub_sub_cancel_right]
    exact (hv _ ht).2.mono le
  symm := axes
  support := fun _ hx => h.support (res.support hx)
  bound := res.price
  div x hx := by
    have out : x ∉ Pairs.tip P := fun hh => hx (bank.exit (h.tip hh))
    rw [res.conservation out]
    exact Price.zero

end

/-! ## Turning separation into clear views -/

section
open Canals T T.Glide T.Bridge

theorem shadow_zero [Zoom] {A R : Type} [Reps A R] [AddCommGroup A] [AddCommGroup R]
    [RepsGroup A R] {g : Hy (V 4 → R)} {x : KV 4}
    (hx : x ∉ hull (Function.support g)) :
    shadowZ (KV 4) A g x = 0 := by
  apply Reads.ofZ_eq
  apply Reads.zero.congr
  have h : ¬ Ev (g (rep x) ≠ 0) := fun h => hx ⟨_, .rep x, h⟩
  exact (ev_not.mpr h).mono (fun h => (not_ne_iff.mp h).symm)

variable [Request] [Design] [Block]

def Gap (p : ℝ) (x : KV 4) : Prop :=
  Low p (|srad x - Magnitude.base.rad| + |x 3|)

theorem axis_gap {x : KV 4} (hx : 2 ≤ |x 3|) : Gap 0 x := by
  refine (show Low 0 (2 : K) by zprice []).of_abs_le ?_
  rw [abs_of_pos (by karith : (0 : K) < 2)]
  exact hx.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _))

theorem Gap.mono {x : KV 4} {p q} (h : Gap p x) (le : p ≤ q) : Gap q x :=
  Low.mono h le

theorem distant.gap {x : KV 4} (h : distant x) : Gap sVal x := by
  rcases h with hx | hx
  · exact (axis_gap (by karith [hx])).mono (by price [])
  have hr : 0.05 * sZ ≤ srad x - Magnitude.base.rad := by
    change _ ≤ _ - (3 + sZ * K.real ridgeR)
    rw [ridgeR, map_div₀, map_one, map_ofNat]
    karith [hx, (mon_pos _ : 0 < sZ)]
  have hl : Low sVal (0.05 * sZ) := by zprice []
  apply hl.of_abs_le
  rw [abs_of_pos (mul_pos (by karith) (mon_pos _))]
  exact ((hr.trans (le_abs_self _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))).trans (le_abs_self _)

theorem Gap.escapes {x : KV 4} {p} (h : Gap p x) (small : p ≤ sVal) :
    ¬ Tiny .base x := by
  intro ht
  have ha : High sVal (sZ * mon (s 299) + mon hVal) := by zprice []
  have le := add_le_add ht.1 ht.2
  have ha' := (ha.mono small).abs_lt h
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg (x 3)))] at ha'
  exact (ha'.trans_le (le.trans (le_abs_self _))).false

variable [Forecast] [Ridge] [Loop] [Backdrop] [Silo.Vista] [Early] [Bridge.Dawn]

theorem Gap.source {x : KV 4} {p} (h : Gap p x) (small : p ≤ sVal) :
    dawnGroundK.S x = 0 :=
  shadow_zero (fun hs => h.escapes small (Dawn.sector.source hs).1)

theorem Gap.gauge {x : KV 4} {p} (h : Gap p x) (small : p ≤ sVal) :
    dawnGroundK.H x = 0 :=
  shadow_zero (fun hs => h.escapes small (Dawn.sector.gauge hs).1)

variable [Outlook]

theorem chamber_view {c : Chamber} {p} (hp : 0 ≤ p) (small : p ≤ sVal)
    (wide : p ≤ c.frame.T)
    (gap : ∀ x ∈ c.region, Gap p x) :
    ClearView c dawnGroundK where
  source _ hx := (gap _ hx).source small
  gauge _ hx := (gap _ hx).gauge small
  hol _ hx :=
    ((Outlook.view .main).range.crisp p hp (by rwa [one_mul]) (gap _ hx)).mono
      (disc_anti wide)

variable [AxK.Theory]

theorem polar_view {p} (hp : p ∈ Set.Ioc (0 : K) 0.1) :
    ClearView (polar p) dawnGroundK := by
  refine chamber_view (p := 0) le_rfl (by price []) (show (0 : ℝ) ≤ s 275 by price [])
    (fun _ hx => axis_gap ?_)
  exact le_trans (by karith) (polar_axis hp hx)

theorem upper_view {b : Band} (ok : b.OK) (hp : b.p ≤ 0.1) :
    ClearView (upper b) dawnGroundK :=
  chamber_view (by price []) le_rfl (show sVal ≤ sVal + s 267 by price [])
    (fun _ hx => (distant_loft ok hp (upper_in_loft _ hx)).gap)

end

section
open Relay Canals T.Glide
variable [Request] [Design] [Block] [Forecast] [Backdrop] [Silo.Vista]

theorem burial {hall commit taper pipe} {d : Banks.Dawn} (hd : Jetty.Bond hall commit taper pipe d)
    (y : Slip) (reg : hall.ann.Regular (s 582)) :
    Disjoint (hush hall y).away (hull d.B) := by
  have low {a w} (h : Pos w a) : Low w a := by
    intro hi
    have g := hi.mul_price h.inv
    rw [mul_inv_cancel₀ h.pos.ne', add_neg_cancel] at g
    exact (show Low 0 (1 : K) by zprice []) g
  rw [Set.disjoint_left]
  rintro x ⟨hl,ho⟩ hb
  rcases hd.buried hb with hb | hb
  · have hp := mul_pos reg.a.pos reg.wide.pos
    rcases hl with hl | hl
    · karith [hb, hl, hp]
    have dn : Low (s 640) (0.9 * (hall.ann.a * hall.ann.wide)) :=
      ((show Low 0 (0.9 : K) by zprice []).mul
        ((low reg.a).mul (low reg.wide))).mono (by price [])
    have lt := hl.abs_lt dn
    rw [abs_of_pos (mul_pos (by karith) hp)] at lt
    karith [abs_lt.mp lt, hb]
  · have h := ho 1 (by karith)
    rw [map_one] at h
    karith [hb,h]

end

/-! ## Stability and masks -/

section
variable [Zoom] [AxK.Theory]

theorem belt.high {x y : KV 4} {a} (hx : belt a x) (hy : High 0 (y - x)) :
    belt a y := by
  apply capped.high hx
  apply (high_srad_sub hy).of_abs_le
  simpa using abs_abs_sub_abs_le_abs_sub (srad y - 3) (srad x - 3)

private theorem dir_price (x : KV 4) (hx : srad x ≠ 0) :
    Price 0 (sdir x 2) := by
  apply (show Price 0 (1 : K) by zprice []).of_abs_le
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, sq_abs, one_pow]
  have h := unit hx
  simp [dotProduct, Fin.sum_univ_succ] at h
  karith [h, sq_nonneg (sdir x 0), sq_nonneg (sdir x 1)]

theorem lat_high {p} (hp : Low 0 p) {x y : KV 4}
    (hr : |srad x - 3| ≤ 0.5) (hy : High 0 (y - x)) :
    High 0 (lat p y - lat p x) := by
  have rx : Low 0 (srad x) := by
    apply (show Low 0 (1 : K) by zprice []).of_abs_le
    rw [abs_one]; exact le_trans (by karith [abs_le.mp hr]) (le_abs_self _)
  have dy := high_srad_sub hy
  have ry : Low 0 (srad y) := by simpa using rx.add dy
  have ex : srad x * sdir x 2 = x 3 := mul_inv_cancel_left₀ rx.ne_zero _
  have ey : srad y * sdir y 2 = y 3 := mul_inv_cancel_left₀ ry.ne_zero _
  have de : High 0 (sdir y 2 - sdir x 2) := by
    rw [show sdir y 2 - sdir x 2 = ((y - x) 3 - sdir x 2 * (srad y - srad x)) / srad y by
      rw [Pi.sub_apply, eq_div_iff ry.ne_zero]
      karith [ex, ey]]
    zprice [hy.apply 3, dir_price x rx.ne_zero, dy, ry]
  unfold lat
  rw [← sub_div, show (1 - ((sdir y) 2)^2) - _ =
    -(sdir y 2 - sdir x 2) * (sdir y 2 + sdir x 2) by karith]
  zprice [de, dir_price x rx.ne_zero, dir_price y ry.ne_zero, hp]

theorem hood.high {x y : KV 4} {p a} (hx : hood p a x) (hp : Low 0 p)
    (hr : |srad x - 3| ≤ 0.5) (hy : High 0 (y - x)) :
    hood p a y :=
  capped.high hx (lat_high hp hr hy)

omit [AxK.Theory] in
theorem thin_shell {x : KV 4} (hx : belt 0.385 x) : |srad x - 3| ≤ 0.5 :=
  half_of_belt (by karith : (0.385 : ℝ) < 0.45) hx

end

section
variable [Request] [Design] [Block] [Zoom] [AxK.Theory]

theorem polarAt_disk {σ p} (hp : Low 0 p) {x} (hx : x ∈ (polarAt σ p).region) :
    disc 0 x ⊆ (polarAt σ p).region :=
  fun _ hy => ⟨hx.1.high hy, hx.2.high hp (thin_shell hx.1) hy⟩

theorem polarAt_axis {σ p} (hp : p ∈ Set.Ioc (0 : K) 0.1)
    {x} (hx : x ∈ (polarAt σ p).region) : 2.1 ≤ |x 3| :=
  hood_axis hx.2 (by karith) hp (thin_shell hx.1)

end

section
variable [Request] [Design] [Block] [AxK.Theory]

theorem polar_ok {p} (hp : Low 0 p) (small : p ∈ Set.Ioc (0 : K) 0.1) (h) :
    (polar p).OK h := by
  have pos : (0 : ℝ) ≤ s 275 := by price []
  exact
    ⟨pos, (mon_pos _).ne', fun _ hx => thin_shell hx.1,
     fun _ hx _ hy => polarAt_disk hp hx (High.mono hy pos),
     fun _ hx => Or.inr (Or.inr ((axis_low (polar_axis small hx)).mono pos))⟩

theorem lower_ok {p} (hp : Low 0 p) (small : p ∈ Set.Ioc (0 : K) 0.1)
    {U : Set (KV 4)} (stable : ∀ x ∈ (lower T.sZ p U).region,
      disc (T.sVal + s 289) x ⊆ U) (h) :
    (lower T.sZ p U).OK h := by
  have pos : 0 ≤ T.sVal + s 289 := by price []
  refine ⟨pos, (mon_pos _).ne', fun _ hx => thin_shell hx.1,
    fun _ hx y hy => ⟨hx.1.high (High.mono hy pos),
      hx.2.1.high hp (thin_shell hx.1) (High.mono hy pos), stable _ hx hy⟩, ?_⟩
  intro x hx
  exact Or.inr (Or.inr ((axis_low (polar_axis small (lower_in_polar p U hx))).mono pos))

variable [MantelTheory]

omit [AxK.Theory] in
private theorem under {b : Band} (ok : b.OK) {r : ℝ} (hr : r ≤ s 267)
    {x y} (hx : |srad x - 3| ≤ 0.45)
    (low : Price r (max (-b.z x) 0)) (hy : High (T.sVal + s 267) (y - x)) :
    Price r (max (-b.z y) 0) := by
  have d := ((MantelTheory.z ok hx hy).mono hr).abs.price
  apply (low.add d).of_le (le_max_right _ _)
  apply max_le
  · karith [le_max_left (-b.z x) (0 : K), neg_le_abs (b.z y - b.z x)]
  · exact add_nonneg (le_max_right _ _) (abs_nonneg _)

theorem upper_ok {b : Band} (ok : b.OK) (hp : Low 0 b.p) (small : b.p ≤ 0.1) (h) :
    (upper b).OK h := by
  have pos : 0 ≤ T.sVal + s 267 := by price []
  refine ⟨pos, (mon_pos _).ne', fun _ hx => thin_shell hx.1, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨hx.1.high (High.mono hy pos), hx.2.imp (fun hh =>
      hh.high hp (thin_shell hx.1) (High.mono hy pos))
      (fun hx' => under ok (by price [])
        (shell_of_belt (by karith) hx.1) hx' hy)⟩
  · exact fun _ hx => (distant_loft ok small (upper_in_loft b hx)).patch h
      (show T.sVal ≤ T.sVal + s 267 by price [])
theorem loft_stable {b : Band} (ok : b.OK) (hp : Low 0 b.p) {x} (hx : x ∈ loft b) :
    disc (T.sVal + s 267) x ⊆ loft b := by
  have pos : 0 ≤ T.sVal + s 267 := by price []
  intro y hy
  exact ⟨hx.1.high (High.mono hy pos), hx.2.imp (fun hh =>
    hh.high hp (half_of_belt (by karith) hx.1) (High.mono hy pos))
    (fun hx' => under ok (by price [])
      (shell_of_belt (by karith) hx.1) hx' hy)⟩

end

section
variable [Request] [Design] [Block] {b : Band} {f : KV 4 → K}

private theorem sift {x : KV 4} (hx : belt 0.385 x) : |srad x - 3| ≤ 0.3851 := by
  rw [show (0.3851 : K) = K.real 0.3851 by norm_num [map_ofNat]]
  exact hx _ (by karith)

private theorem expanded {x : KV 4} (hx : |srad x - 3| < 0.387) : belt 0.387 x :=
  capped.of_le (hx.le.trans (by norm_num [map_ofNat]))

theorem mantel_one (m : b.Mantel f) {x} (hx : x ∈ (upper b).region) :
    f x = 1 := by
  apply m.one _ (sift hx.1)
  rcases hx.2 with hx | hx
  · exact Or.inl ((hx (0.626^2) (by karith)).trans (by norm_num [map_ofNat]))
  · have lo : Low (s 264) ((0.5 : K) * mon (s 264)) := by zprice []
    have h := (hx.high (by price [])).abs_lt lo
    rw [abs_of_pos (mul_pos (by karith) (mon_pos _)),
      abs_of_nonneg (le_max_right _ _)] at h
    right; karith [(le_max_left _ _).trans h.le]

theorem mantel_support (m : b.Mantel f) : Function.support f ⊆ loft b := by
  intro x hx
  obtain ⟨hr,hx⟩ := m.support _ hx
  refine ⟨expanded hr, ?_⟩
  rcases hx with hx | hx
  · exact Or.inl (capped.of_le (hx.trans (by norm_num [map_ofNat])))
  · right
    have h : Price (s 263) (mon (s 264) : K) := by zprice []
    exact h.of_le (le_max_right _ _) (max_le (by karith [hx]) (mon_pos _).le)

theorem hood_one (m : b.Hood f) {U x} (hx : x ∈ (lower T.sZ b.p U).region) :
    f x = 1 :=
  m.one _ (sift hx.1) ((hx.2.1 (0.616^2) (by karith)).trans (by norm_num [map_ofNat]))

theorem hood_support (m : b.Hood f) : Function.support f ⊆ floorCap b.p := by
  intro x hx
  obtain ⟨hr,hx⟩ := m.support _ hx
  exact ⟨expanded hr, capped.of_le (hx.trans (by norm_num [map_ofNat]))⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage
