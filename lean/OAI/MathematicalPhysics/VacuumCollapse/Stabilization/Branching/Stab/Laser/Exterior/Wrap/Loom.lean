module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.WrapWeft
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Outer.Match
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Process
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserExteriorPacketIO
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

open scoped Names

open_stabilization_methods

/-!
# Dressed exterior candidates

Install the dressing construction for a campaign and certify the
candidates used in the aperture. We record clearance, notably of
the patch from the moving tip.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Board Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Aperture (Outer)
open Branching.Stab.Laser.GlobalK (Request)
open scoped SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]
variable [Process] [Finale] [Cusp.Engine]
variable {e : Cal.Env}

local notation "P" => Cue e
local notation "B" => board e
local notation "pa" => Finale.path e
local notation "m" => Finale.env e
local notation "U" => disk e
local notation "Φ" => Beam.φ (Layout.Suit.beam e)

/-! ## Choices -/

def ValidSpool (r : Request e) (d d' : Hy ℝ) : Prop :=
  Ev (d ≤ d') ∧
    ∀ i, (B).CutVar r.twist U (Finale.spot r) (fun p => Finale.pair r p i) d' (fun _ => rhs r i)

variable (e) in
def ValidReel (d : Hy ℝ) : Prop :=
  (B).Cut U pa d ∧ ∀ r : Request e, Asked r → ∃ d', ValidSpool r d d'

def reel (e : Cal.Env) : Hy ℝ := @Classical.epsilon (Hy ℝ) ⟨0⟩ (ValidReel e)

def spool (r : Request e) : Hy ℝ :=
  @Classical.epsilon (Hy ℝ) ⟨0⟩ (ValidSpool r (reel e))

def shuttle (r : Request e) : Hy (Duo (Laser.Band e.θ)) := fun i =>
  (B).dsew pulse.K (reel e) (spool r) (pa r.point) (Finale.response r i)
    (m r.point) (Finale.denv r 0 i) (rhs r i)

@[instance_reducible] def makeOuter : Outer where
  path g := fun p =>
    (board g).sew pulse.K (reel g) (Finale.path g p) (Finale.env g p)
  response r := Duo.cx (shuttle r)
  view g := fun p => (board g).tagNow (Finale.path g p).l
  bforce r := Process.bforce r

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Wrap.makeOuter
attribute [local instance] makeOuter

/-! ## Campaign context -/

variable [Layout.Suit] [Tracks]

variable (e) in
structure Loom : Prop where
  axle : (B).Axle
  socket : (B).Socket
  plan : Plan.Good e
  framed : (B).fleet.Framed
  album : Album.Good e
  silver : (B).Silver (Layout.Suit.beam e)
  compliant : Process.Compliant e Φ
  audio : Process.Audio e
  finale : Finale.Valid e
  able : Finale.Able e

lemma loom [Requested] [Optics.Threats] [Layout.World] [Layout.Basic]
    [Mount.API] [Spot] [Plan.API] [Album.Media] [SilverAPI] [Process.API] [Finale.API]
    (he : Requested.valid e) : Loom e := by
  have a := Mount.API.axle he
  refine ⟨a, ⟨Spot.on he, Spot.off he, ?_⟩, Plan.good he, Layout.Basic.framed he, Album.good he,
    SilverAPI.silver he, Process.API.compliant he, Process.API.audio he,
    Finale.API.valid he, Finale.API.able he⟩
  intro x hx i k hy
  have g := a.fleet_core
  exact disjoint_left.mp (Layout.World.valid he).locus (subset_closure
    ⟨i, k, g.diamond_closure i g.six_lt_maxT le_rfl hy⟩) hx

-- Elementary lemmas within the common campaign context.

set_option linter.unusedSectionVars false

namespace Loom
open scoped SmoothBranching.Ultra.Grow

variable (h : Loom e)

include h

lemma reel_ok : ValidReel e (reel e) := Classical.epsilon_spec h.able.cut

lemma spool_ok {r : Request e} (hr : Asked r) : ValidSpool r (reel e) (spool r) :=
  Classical.epsilon_spec (h.reel_ok.2 r hr)

lemma pleat : (B).Pleat Φ U pa m (reel e) :=
  ⟨h.axle, h.silver.phase, h.audio.medium, h.compliant.roll, h.finale.trim, h.finale.press,
    h.finale.accurate, h.able.play, h.able.lock, h.reel_ok.1⟩

lemma valid : e.θ.Valid := h.pleat.valid

omit h in section

lemma mem {p : Hy P} : Ev (‖p‖ < 6) ↔ Ev (p ∈ U) := by simp [disk]

lemma zero : Ev ((0 : P) ∈ U) := mem.mp (.of_forall (by simp))

lemma asked {r : Request e} (hr : Outer.Due r) : Asked r := ⟨hr.good, hr.linear, hr.disk⟩

lemma point {r : Request e} (hr : Asked r) : Ev (r.point ∈ U) := mem.mp hr.disk

lemma limited {p : Hy P} (hp : Ev (p ∈ U)) : ‖p‖ ≲ 1 :=
  .trans (.of_abs_le ((mem.mpr hp).mono fun h => by simpa using h.le)) (.const 6)

lemma nil {p : Hy P} {z : Hy ℂ} (hp : Ev (p ∈ U)) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Asked (.nil p z i) :=
  ⟨.of_nil (limited hp) hz i, (by intro h; cases h), mem.mpr hp⟩

end

variable {r : Request e}

lemma freeze (hr : Asked r) :
    (B).Pleat Φ U (Finale.spot r) (Finale.spotEnv r) (reel e) :=
  h.pleat.freeze (point hr)

lemma twist (hr : Asked r) :
    (B).PleatD r.twist U (Finale.spot r) (Finale.spotEnv r) (reel e)
      (Finale.pair r) (Finale.denv r) (fun _ => rhs r) (spool r) :=
  ⟨hr.good.twist_bound, h.audio.pair_medium hr, h.compliant.pair_roll hr, h.finale.pair_trim hr,
    h.finale.pair_press hr, h.finale.pair_accurate hr,
    (h.able.pair_play hr).mono fun hy _ _ => hy,
    (h.able.pair_lock hr).mono fun hy _ _ => hy,
    (hr.good.rhs_onAir h.axle.P_pos (h.compliant.target hr)).echo.mono fun hy _ _ => hy,
    (h.spool_ok hr).1, (h.spool_ok hr).2⟩

variable {p : Hy (Cue e)} (hp : Ev (p ∈ disk e))

omit h in
lemma unlead {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f c : Hy (E → F)} {x : Hy E} {A s : Hy ℝ}
    (hs : A ≺ s) (hc : AllJetAt .base 1 c x)
    (hf : AllJetAt .base A (fun x => f x - s • c x) x) :
    AllJetAt .base s f x := by
  have j := hc.const_smul (c := s) .rfl
  simp only [mul_one] at j
  simpa using (hf.mono (Budget.of_bound _ hs.bound)).add j

include hp

lemma ξ (x : Hy Sp) : AllJetAt .base pulse.σ (fun u => (pa u.1).l.ξ u.2) (p, x) := by
  obtain ⟨c, a, -⟩ := h.compliant.ahead
  obtain ⟨_, _, hA, j⟩ := a.diff
  apply unlead (c := fun u => (c u.1).ξ u.2) hA
  · simpa [fee] using! a.rate.ξ p hp x
  · have t := j.ξ p hp x
    change AllJetAt _ _ (fun u : P × Sp =>
      (pa u.1).l.ξ u.2 - (Process.root e).ξ u.2 - pulse.σ • (c u.1).ξ u.2) _ at t
    simpa [h.compliant.origin.ξ, fee] using! t

lemma ζ (x : Hy Sp) : AllJetAt .base pulse.σ (fun u => (pa u.1).l.ζ u.2) (p, x) := by
  obtain ⟨c, a, -⟩ := h.compliant.ahead
  obtain ⟨_, _, hA, j⟩ := a.diff
  apply unlead (c := fun u => (c u.1).ζ u.2) hA
  · simpa [fee] using! a.rate.ζ p hp x
  · have t := j.ζ p hp x
    change AllJetAt _ _ (fun u : P × Sp =>
      (pa u.1).l.ζ u.2 - (Process.root e).ζ u.2 - pulse.σ • (c u.1).ζ u.2) _ at t
    simpa [h.compliant.origin.ζ, fee] using! t

omit h hp in
lemma sigma_near : pulse.σ ≺ 1 := by
  exact (show pulse.σ ≺[pulse.sub] 1 by ugrow [pulse.a_sub, pulse.σ_sub]).strict

lemma y_near (x : Hy Sp) : ‖(pa p).l.Y x - x‖ ≺ 1 := by
  simp only [Lilt.Y, Pi.add_apply, id_eq, add_sub_cancel_left]
  exact (Budget.bound_base.mp (h.ξ hp x 0).val).trans_strict sigma_near

lemma z_near (x : Hy Sp) : ‖(pa p).l.Z x - x‖ ≺ 1 := by
  simp only [Lilt.Z, Pi.add_apply, id_eq, add_sub_cancel_left]
  exact (Budget.bound_base.mp (h.ζ hp x 0).val).trans_strict sigma_near

lemma fit : Ev ((B).Fitted (pa p).l) := filter_all _ => (¡h.pleat.fit) p ¡hp

/-! ## Tip clearance -/

local notation "tip" => Cusp.Input.tip (Wedge.Capsule.Packet.i (full B (pa p)))

omit hp in
lemma origin_box (t : ℝ) :
    sp (tx t 0 : V 4) ∈ (B).M.box (B).tag := by rw [sp_tx]; exact h.axle.zero_box

lemma tip_move :
    Ev (∀ t, (pa p).l.Y ((B).X (tx t 0)) = tip t) := by
  filter_upwards [h.fit hp] with _ hf t
  rw [h.axle.Y_box hf (h.origin_box t), Frame.chart_tx]
  rfl

lemma tip_chip : Ev (∀ t, tip t ∈ (B).chip) := by
  filter_upwards [h.fit hp, h.tip_move hp] with _ hf hm t
  rw [← hm, h.axle.Y_chip hf]
  exact h.axle.X_box_chip (h.origin_box t)

lemma tip_near (t : Hy ℝ) : ‖tip t - (B).X (tx t 0)‖ ≺ 1 :=
  Bound.trans_strict (.of_ev_eq ((h.tip_move hp).mono fun hh => by rw [hh]))
    (h.y_near hp ((B).X (tx t 0)))

lemma tip_nhd {x : Hy Sp}
    (hd : ¬ dist (sp x) ((Base.show0 e).ref.s (x 0)).ray.1 ≺ 1) :
    1 ≲ ‖x - tip (x 0)‖ := by
  by_contra hn
  apply hd
  refine Bound.trans_strict (.of_abs_le ?_)
    ((show ‖x - tip (x 0)‖ ≺ 1 from hn).add (h.tip_near hp (x 0)))
  refine .of_forall ?_
  intro _
  have he : ((Base.show0 e).ref.s (x 0)).ray.1 = sp ((B).X (tx (x 0) 0)) := by
    rw [Board.X, Frame.chart_tx, sp_tx]; rfl
  rw [abs_of_nonneg dist_nonneg, he, dist_eq_norm_sub, ← sp_sub]
  exact ((norm_sp_le _).trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans (le_abs_self _)

/-! ## Patches and clear regions -/

variable {i : Fin (Base.count e)}
omit hp

lemma patch_disj (i) : Disjoint (closure (Outer.patch e i)) (B).chip :=
  (h.axle.chip_clear i).symm.mono_left
    (closure_mono ((B).fleet.diamond_mono _ (mul_le_mul_of_nonneg_right
      (by norm_num) h.axle.fleet_core.L_pos.le)))

lemma off {x} (hx : x ∈ Outer.patch e i) : x ∉ (B).chip :=
  disjoint_left.mp (h.patch_disj i) (subset_closure hx)

lemma patch_dia (i) : Outer.patch e i ⊆ (B).fleet.diamond i (B).fleet.maxT :=
  (B).fleet.diamond_mono _ h.axle.fleet_core.seven_lt_maxT.le

lemma patch_ref (i) : Outer.patch e i ⊆ (B).D :=
  (h.patch_dia i).trans (h.axle.fleet_core.diamond _)

include hp in
lemma contains : Ev (∀ i x k, x - (B).fleet.step k ∈ Outer.patch e i → x ∈ Outer.zone e p) := by
  filter_upwards [h.fit hp] with _ hf i x k hx
  have off : x ∉ (B).chip := by
    simpa using mt (h.axle.chip_add _ k).mp (h.off hx)
  rw [← h.axle.Y_off hf off]
  apply (h.axle.Y_D hf (by norm_num)).mpr
  simpa using! h.axle.fleet_core.perD (h.patch_ref _ hx) k

lemma panel {x} (hx : x ∈ Outer.patch e i ∩ (B).fleet.clear) : x ∈ (B).panel :=
  ⟨⟨h.patch_ref _ hx.1, hx.2⟩, h.off hx.1⟩

lemma patch_time {x : Hy Sp} (hx : Ev (x ∈ Outer.patch e i)) :
    ∃ M : ℝ, Ev (|x 0| ≤ M) :=
  ⟨(B).fleet.P, hx.mono fun hx =>
    let g := h.framed.diamond_time (h.patch_dia i hx)
    (abs_of_pos g.1).le.trans g.2.le⟩

include hp in
lemma patch_far {x : Hy Sp} (hx : Ev (x ∈ Outer.patch e i)) :
    1 ≲ ‖x - tip (x 0)‖ := by
  have g := h.axle.fleet_core
  obtain ⟨c, hc, hu⟩ := (g.diamond_compact i g.seven_lt_maxT).exists_cthickening_subset_open
    h.axle.closed.isOpen_compl (disjoint_left.mp (h.patch_disj i))
  refine ⟨_, inv_pos.mpr hc, ?_⟩
  filter_upwards [hx, h.tip_chip hp] with _ hx hm
  rw [abs_one, abs_norm, ← div_eq_inv_mul, le_div_iff₀ hc, one_mul]
  exact le_of_not_gt fun h => hu (Metric.mem_cthickening_of_dist_le _ x _ _ (subset_closure hx)
    (by rw [dist_comm, dist_eq_norm]; exact h.le)) (hm _)

lemma cap (v : Wedge.View) : (B).M.D v 1 1 ⊆ sp ⁻¹' Ha.ki :=
  fun x hx => (h.plan.cap x (((hx.1 : (B).M.f x < 1).le).trans
    (by norm_num))).le.trans (by norm_num)

lemma patch_small {x : Hy Sp} (hx : Ev (x ∈ Outer.patch e i)) : Ev (‖sp x‖ ≤ 0.5) :=
  hx.mono fun hx => (norm_le_rad _).trans
    (le_trans (h.cap (B).tag (h.patch_ref _ hx) : rad (sp x) ≤ 0.133) (by norm_num))

lemma zone_cube [UIdx] (p : P) : Outer.zone e p ⊆ sp ⁻¹' Ha.cube := by
  intro x hx
  have h₁ : rad (sp x) ≤ 0.133 := h.cap (Outer.view e p) hx
  exact mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans (h₁.trans (by norm_num)))

lemma visible [UIdx] (p : P) : Outer.outside e p ⊆ Outer.visible e :=
  fun _ hx => ⟨hx.2, h.zone_cube p hx.1⟩

include hp in
lemma tip_visible : Ev (∀ t, tip t ∈ Outer.visible e) :=
  (h.tip_chip hp).mono fun hx t =>
    ⟨h.axle.chip_isClear (hx t), mem_closedBall_zero_iff.mpr
      ((h.axle.chip_sp (hx t)).trans (by norm_num))⟩

/-! ## The path -/

local notation "hi" => Aperture.order (Cal.Env.θ e)

lemma room : hi + 20 ≤ weftOrder e.θ := (suborder h.valid).1

lemma sheet : Sheet U (Outer.outside e) := (h.pleat.motion .base).sheet_front h.axle

include hp in
lemma persists : Ev (∀ x ∈ Outer.outside e p, ∀ᶠ q in 𝓝 p, x ∈ Outer.outside e q) := by
  filter_upwards [h.sheet, hp] with _ hs hp x hx
  exact ((continuous_id.prodMk continuous_const).continuousAt.eventually
    (hs.eventually_mem (x := (p, x)) ⟨hp, hx⟩)).mono fun _ hy => hy.2

variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]

include hp in
lemma high : Aperture.High (B).τ (Outer.path e) p where
  u x := (h.pleat.field hp x).of_le (.of_forall (Nat.sub_le_sub_left (by decide) _))
  slots t := h.pleat.slots hp t _
  page x := h.pleat.page hp x
  page_smooth := filter_all _ => fun x =>
    ((¡h.compliant.pages) p ¡hp 0 x).add ((¡h.finale.pages) p ¡hp 0 x)
  source x := ((h.pleat.source hp x).of_le h.room).jet
  negligible x := ((h.pleat.source hp x).of_le h.room).2.little
  rem x := (h.pleat.rem_hi hp x).of_le (.of_forall h.room)

lemma cradle :
    Aperture.Cradle (B).τ ((B).venue + 4) (Outer.path e) 6 (Outer.outside e) where
  chair _ hp := h.pleat.chair (mem.mp hp) h.plan.venue_pos rfl h.socket (.of_forall rfl)
  high _ hp := h.high (mem.mp hp)
  time _ hp := h.pleat.sew_time (mem.mp hp)
  persists _ hp := h.persists (mem.mp hp)
  good _ hp := h.pleat.good (mem.mp hp)
  locus _ hp := (h.fit (mem.mp hp)).mono fun hf =>
    (h.axle.panel_locus h.socket).trans (h.axle.panel_sub hf)

lemma copy : Ev (Laser.Band.Copy (Outer.path e 0) (Album.Base.zero e).band (Outer.outside e 0)) :=
  filter_all _ => h.socket.copy h.axle ¡h.pleat.pos (h.cap _) ((¡h.pleat.showtime) 0 ¡zero) rfl
    (congrArg Run.toTake h.album.base) h.compliant.origin ¡h.compliant.start ¡h.finale.quiet

include hp in
lemma site : Outer.Site p where
  contains := h.contains hp
  central := .of_forall (fun hx => h.zone_cube _ hx)
  «tip» := h.tip_visible hp
  spot _ _ hx := (h.pleat.field_high hp (h.patch_small hx) (h.patch_far hp hx)).of_le
    (.of_forall h.room)

/-! ## Responses -/

lemma answer (hr : Asked r) :
    Aperture.Answer ((Outer.path e r.point).take (B).τ) ((B).venue + 4)
      (Outer.outside e r.point) r.kind r.twist (finalForce r) r.act (Outer.response r) := by
  refine (h.freeze hr).answer (h.twist hr) zero h.plan.venue_pos rfl h.socket
    (.of_forall rfl) (.of_forall (fun _ => rfl)) (.of_forall (fun _ => rfl)) hr.good.unit fun hk =>
    filter_all _ => fun i => (congrArg₂ (· + ·) ((¡(h.compliant.pinned hr hk)) i)
      ((¡(h.finale.pinned hr hk)) i)).trans (add_zero _)

lemma probe_field (hr : Asked r) {w : Hy ℂ} (hw : ‖w‖ ≲ 1)
    {x : Hy Sp} (hs : Ev (‖sp x‖ ≤ 0.5))
    (hx : 1 ≲ ‖x - ((B).full (pa r.point)).i.tip (x 0)‖)
    (hf : fare (B).P r.twist (x 0) ≲ 1) :
    JetAt pulse.poly (hi + 20) 1 (Outer.response r w).u.uncurry x :=
  (((h.freeze hr).probe_high (h.twist hr) zero hw hs hx).mono
    (Budget.of_bound _ hf)).of_le (.of_forall h.room)

lemma probe_source (hr : Asked r) {w : Hy ℂ} (hw : ‖w‖ ≲ 1)
    {x : Hy Sp} (hf : fare (B).P r.twist (x 0) ≲ 1) :
    Frail pulse.poly hi 1 (Outer.response r w).source.uncurry x :=
  ((((h.freeze hr).probe (h.twist hr) zero h.plan.venue_pos hw).source x).mono
    (Budget.of_bound _ hf)).of_le ((Nat.le_add_right ..).trans h.room)

lemma good : Outer.Good e where
  cradle := h.cradle
  copy := h.copy
  site _ hp := h.site (mem.mp hp)
  answer _ hr := h.answer (asked hr)
  target _ hr := h.compliant.target (asked hr)
  diamond _ hr := h.compliant.diamond (asked hr)
  spot _ hr _ hw _ _ hx :=
    let a := asked hr
    h.probe_field a hw (h.patch_small hx) (h.patch_far (point a) hx)
      (Pleat.fare_bound (h.twist a) _ (h.patch_time hx))
  source _ hr _ hw _ _ hx :=
    let a := asked hr
    let j := h.probe_source a hw (Pleat.fare_bound (h.twist a) _ (h.patch_time hx))
    ⟨j.1, j.2.little⟩
  away _ hp x hx hd := by
    have hs : Ev (‖sp x‖ ≤ 0.5) :=
      hx.mono fun h => (norm_le_rad _).trans (h.trans (by norm_num))
    have hp := mem.mp hp
    have ht := h.tip_nhd hp hd
    refine ⟨(h.pleat.field_high hp hs ht).of_le
      (.of_forall ((Nat.add_le_add_left (by decide) _).trans h.room)), ?_⟩
    intro z hz i _ hw
    exact (h.probe_field (nil hp hz i) hw hs ht
      (.of_ev_eq (hz.mono fun h => fare_of_unit _ h _))).of_le (.of_forall (Nat.le_add_right ..))

end Loom

variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]

theorem makeOuterAPI [Requested] [Optics.Threats] [Layout.World] [Layout.Basic]
    [Mount.API] [Spot] [Plan.API] [Album.Media] [SilverAPI] [Process.API] [Finale.API] :
    Outer.API where
  good he := (loom he).good

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Wrap.makeOuterAPI

/-! ## Agreement on overlaps -/

lemma response_key [UIdx] (r : Request e) (i : Bool) :
    Outer.response r (Duo.key i) = shuttle r i :=
  Duo.cx_key ..

namespace Loom

variable (h : Loom e)
include h

lemma panel_wing {l : Lilt e.θ} (hf : (B).Fitted l) {c : Plus} (hc : (B).Gleam l c)
    {x} (hx : x ∈ (B).panel) : c.wing x = 0 := by
  rw [← h.axle.Y_off hf hx.2]
  exact hc.wing_flat x ⟨h.axle.face_sub hx.1, by
    rintro ⟨z, hz, e⟩; exact hx.2 (h.axle.sector_chip ⟨z, hz.1, e⟩)⟩

lemma panel_path {p : Hy P} (hp : Ev (p ∈ U)) :
    Ev (EqOn (Outer.path e p).u.uncurry ((Process.path e p).rep.eval pulse.K) (B).panel) := by
  filter_upwards [hp, h.pleat.showtime, h.pleat.pos] with _ hp hs hd
  have hf := (hs _ hp).scroll.lilt.fit
  apply (h.axle.panel_field hf hd).trans
  intro x hx
  exact add_eq_left.mpr (h.panel_wing hf (hs _ hp).gleam hx)

lemma panel_dpath {r : Request e} (hr : Asked r) (i : Bool) :
    Ev (EqOn (Outer.response r (Duo.key i)).u.uncurry
      (dEval pulse.K (Process.path e r.point).rep (Process.response r i).rep) (B).panel) := by
  have g := h.twist hr
  filter_upwards [point hr, h.pleat.showtime, h.pleat.pos, g.showtime, g.pos] with _ hp hs hd hg he
  rw [response_key]
  apply (h.axle.panel_dfield (hs _ hp) hd he).trans
  intro x hx
  exact add_eq_left.mpr (h.panel_wing (hs _ hp).scroll.lilt.fit ((hg _ hp).gleam i) hx)

lemma overlap (i) :
    Outer.patch e i ∩ (B).fleet.clear ⊆ (B).key.overlap i (8 * (B).fleet.L) :=
  fun _ hx => ⟨(B).fleet.diamond_mono i
    (mul_le_mul_of_nonneg_right (by norm_num) h.axle.fleet_core.L_pos.le) hx.1,
    h.axle.fleet_core.clear_subset hx.2⟩

end Loom

theorem makeOuterMatch [Requested] [Optics.Threats] [Layout.World] [Layout.Basic]
    [Mount.API] [Spot] [Plan.API] [Album.Media] [SilverAPI] [Process.API] [Finale.API]
    [Kit] [GlobalK.RawE] [Process.Mesh] :
    Outer.Match where
  realize he p hp i :=
    have h := loom he
    have hz := Loom.mem.mp hp
    ((h.panel_path hz).and (Process.Mesh.match_path he p hz i)).mono fun ⟨a, b⟩ _ hx =>
      (a (h.panel hx)).trans (b (h.overlap _ hx)).symm
  variation he _ hr i j :=
    have h := loom he
    have hz := Loom.asked hr
    ((h.panel_dpath hz j).and (Process.Mesh.match_response he hz i j)).mono fun ⟨a, b⟩ _ hx =>
      by
        rw [show GlobalK.probe j = Duo.key j by cases j <;> rfl]
        exact (a (h.panel hx)).trans (b (h.overlap _ hx)).symm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Wrap.makeOuterMatch

end

/-!
# Binding after aperture

Identifications on the clear wedge, registration and slow auxiliary
geometry. The metadata themselves (choices of representatives,
registration maps, etc.) are read straight off the exterior profiles.
-/

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Board Branching.EAlg SmoothBranching.EAlg Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open Aperture (Outer)
open Branching.Stab.Laser.GlobalK (Request)
open scoped SmoothBranching.Weyl.Fast Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

section
open SmoothBranching.Ultra.NearJet.Extensions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : ℕ} {a b : Hy ℝ} {f : Hy (E → F)} {x : Hy E}

lemma small_of_jet (hf : JetAt .base k a f x) (ha : a ≺ b) : Small k b f x :=
  ⟨hf.cd, (Budget.bound_base.mp hf.bound).trans_strict ha⟩

lemma tends_of_small {g : E → F} {x₀ : E} (hg : ContDiffAt ℝ k g x₀)
    (hf : ∀ x : Hy E, Near (𝓝 x₀) x → Small k 1 (f - g) x) :
    TendsCAt k uf @f g x₀ := by
  refine TendsCAt.of_nearJet fun x hx => ?_
  have h := hf x hx
  simpa using (NearJet.of_jnorm hx h.1 (near_zero_iff.mpr h.2)).add (hg.nearJet hx)

lemma tends_high {g : E → F} {x₀ : E} (hg : ContDiffAt ℝ ∞ g x₀)
    (hf : ∀ x : Hy E, AllSmall 1 (f - g) x) :
    TendsCAt ∞ uf @f g x₀ :=
  TendsCAt.infty fun n => tends_of_small (hg.of_le (WithTop.coe_le_coe.mpr le_top)) fun x _ => hf x n

lemma tends_joint {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : Hy (P → E → F)} {p : Hy P} {g : E → F} {x₀ : E}
    (hg : ContDiffAt ℝ ∞ g x₀) (ha : a ≺ 1)
    (h : ∀ x : Hy E, AllJetAt .base a (fun v => f v.1 v.2 - g v.2) (p, x)) :
    TendsCAt ∞ uf (fun _ => f p) g x₀ :=
  tends_high hg (fun x k => small_of_jet (fix_jet (h x k)) ha)

lemma center_id (x : Hy E) : AllJetAt .base 1 (fun z => z - x) x :=
  (AllJetAt.id (x := (0 : Hy E)) (Budget.of_bound _ (Bound.const _))).slide
    (v := x) (.of_forall (sub_self _)) (.of_forall .rfl)

lemma center_move {s : Hy (E → E)}
    (hs : AllJetAt .base a (fun z => s z - z) x) (ha : a ≲ 1) :
    AllJetAt .base 1 (fun z => s z - s x) x := by
  have h := (hs.sub (.const hs.val)).mono (Budget.of_bound _ ha)
  refine (h.add (center_id x)).congr (.of_forall (.of_forall fun z => ?_))
  beta_reduce
  abel

lemma near_fderiv {g : Hy (E → F)}
    (ha : AllJetAt .base a (f - g) x) (hs : a ≺ 1)
    (hf : Ev (DifferentiableAt ℝ f x)) (hg : Ev (DifferentiableAt ℝ g x)) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≺ 1 :=
  Bound.trans_strict (.of_ev_eq (filter_all _ => congrArg _ (fderiv_sub ¡hf ¡hg).symm))
    ((Budget.bound_base.mp ha.fderiv.val).trans_strict hs)

end

variable [Keys] [Album.Base] [Base] [Layout] [Plan] [Mount]
variable [Process] [Finale] [Cusp.Engine]
variable [Layout.Suit] [Tracks] [Aperture.Data]
variable {e : Cal.Env}

@[instance_reducible] def makeData : Data where
  rep e := fun p => (Process.path e p).rep
  drep _ p ζ i := fun j => (Process.response (.nil p ζ i) j).rep
  Y e := fun p => (Process.path e p).l.Y
  Z e := fun p => (Process.path e p).l.Z
  under e := fun p => (Process.path e p).l.under

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Wrap.makeData
attribute [local instance] makeOuter makeData

local notation "P" => Cue e
local notation "B" => board e
local notation "pa" => Finale.path e
local notation "m" => Finale.env e
local notation "U" => disk e
local notation "Φ" => Beam.φ (Layout.Suit.beam e)
local notation "r₀" => Process.root e
local notation "τ₀" => Base.show0 e
local notation "l(" q ")" => Scroll.l (Process.path e q)
local notation "σ" => Scale.σ pulse

variable (e) in
structure Knot : Prop extends Loom e where
  good : Aperture.Good e
  view [UIdx] : Aperture.view e = Outer.view e
  tie (p : Hy P) (hp : Ev (p ∈ U)) : Outer.Tie p

lemma knot [Requested] [Optics.Threats] [Layout.World] [Layout.Basic]
    [Mount.API] [Spot] [Plan.API] [Album.Media] [SilverAPI] [Process.API] [Finale.API]
    [Aperture.API] [Outer.Link]
    (he : Requested.valid e) : Knot e :=
  ⟨loom he, Aperture.good he, Outer.Link.view_eq e, fun p hp => Outer.Link.tie he p (Loom.mem.mpr hp)⟩

-- Results below in the common campaign context.

set_option linter.unusedSectionVars false

variable [Capsule.ForwardAPI] [Capsule.ClipAPI] [MoldAPI] [MoldStencilAPI]
variable [Cusp.EmitAPI] [Cusp.LocatorAPI]

namespace Knot

variable (h : Knot e) {p : Hy (Cue e)} (hp : Ev (p ∈ disk e))

include h

/-! ## Basic identifications -/

lemma outside_eq [UIdx] (p : P) : outside e B p = (B).front l(p) := by
  unfold outside D
  rw [h.view]
  rfl

include hp

lemma sub : Ev (outside e B p ⊆ (B).now l(p)) :=
  (h.fit hp).mono fun hf => by rw [h.outside_eq]; exact h.axle.front_sub hf

lemma open_outside : Ev (IsOpen (outside e B p)) :=
  (h.fit hp).mono fun hf => by rw [h.outside_eq]; exact h.axle.front_open hf

local notation "inp" => Capsule.Packet.i (Board.full B (pa p))

lemma stem_jet (y : Hy Sp) : AllJetAt .base 1 (inp).u.uncurry y :=
  fun k => fix_jet (h.pleat.cut.ready.stem p hp y (.of_forall trivial) k)

lemma aux_field : Ev ((inp).Framed univ) := by
  have r := h.pleat.cut.ready
  let n := Cusp.buffer e.θ
  have cs : Ev (∀ y, ContDiffAt ℝ n (inp).s.uncurry y) :=
    ev_forall.mpr fun y => (fix_jet (r.settings p hp y (.of_forall trivial) n)).cd
  have cu : Ev (∀ y, ContDiffAt ℝ n (inp).u.uncurry y) :=
    ev_forall.mpr fun y => (h.stem_jet hp y n).cd
  filter_upwards [hp, r.well, r.law, cs, cu] with _ hp well law cs cu
  exact (law _ hp).framed ⟨(well _ hp).toFine, fun _ _ _ => cs _, fun _ _ _ => cu _⟩ h.valid

lemma slots_eq : Ev (slots e p = l(p).slots) :=
  (h.tie p hp).fn.mono fun t => t.slots

lemma frame_eq : Ev (frame e p = l(p).frame) :=
  (h.slots_eq hp).mono fun hs => by unfold frame; rw [hs]

lemma param_eq : Ev (param e B p = m p) := by
  filter_upwards [(h.tie p hp).env, hp, h.pleat.showtime, h.pleat.pos] with _ he hp hs hd
  apply (congrArg Ground.uncurry he).trans
  exact h.socket.env h.axle (hs p hp) hd rfl

lemma u_eq : Ev (EqOn (u e p) ((B).fresh pulse.K (reel e) (pa p)) (outside e B p)) := by
  filter_upwards [(h.tie p hp).fn, h.fit hp] with _ ht hf
  rw [h.outside_eq]
  exact (ht.u.mono (h.visible p)).trans (h.axle.sew_front hf)

section
omit h in
lemma germ {R : Type} {f g : Hy (P → R)}
    (h : ∀ p : Hy P, Ev (p ∈ U) → Ev (f p = g p)) :
    Ev (f =ᶠ[𝓝 p] g) := by
  have t : Ev (∀ p ∈ U, f p = g p) := ev_forall.mpr fun p => ev_imp.mpr (h p)
  exact (t.and hp).mono fun ⟨a, b⟩ =>
    ((show IsOpen U from Metric.isOpen_ball).eventually_mem b).mono a

omit h in
lemma joint {S R : Type} [TopologicalSpace S] {f g : Hy (P → S → R)}
    (h : ∀ p : Hy P, Ev (p ∈ U) → Ev (f p = g p)) (x : Hy S) :
    Ev (Function.uncurry f =ᶠ[𝓝 (p, x)] Function.uncurry g) :=
  (germ hp h).mono fun t =>
    ((continuous_fst.continuousAt (x := (p, x))).eventually t).mono fun y h => congrFun h y.2

end

lemma u_joint {y : Hy Sp} (hy : Ev (y ∈ outside e B p)) :
    Ev (Function.uncurry (u e) =ᶠ[𝓝 (p, y)] fun a => (B).fresh pulse.K (reel e) (pa a.1) a.2) := by
  have t : Ev (∀ p ∈ U, EqOn (u e p) ((B).fresh pulse.K (reel e) (pa p)) (outside e B p)) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => h.u_eq hp
  filter_upwards [hp, hy, t, h.sheet] with _ hp hy t hs
  simp only [h.outside_eq] at hy t
  exact (hs.eventually_mem (x := (p, y)) ⟨hp, hy⟩).mono fun _ hx => t _ hx.1 hx.2

section

variable {ζ : Hy ℂ} (hz : Ev (‖ζ‖ = 1)) (i : OKey e)
local notation "rq" => Request.nil p ζ i
local notation "dr" => Finale.response rq
local notation "dl(" j ")" => Scroll.l (Process.response rq j)

omit h hp in
lemma grad_key {E : Type} [AddCommGroup E] [Module ℝ E] (a : Arc e E) (j) [UIdx] :
    a.grad p (.nil ζ i j) = a.nil p ζ i (Duo.key j) := by cases j <;> rfl

include hz

lemma nil_agree (j) : Ev (Outer.Agree e ((Aperture.band e).grad p (.nil ζ i j)) (shuttle rq j)) := by
  simp only [grad_key, ← response_key]
  exact (h.tie p hp).nil ζ hz i _ (.const _)

lemma dslots_eq (j) :
    Ev (((Aperture.band e).grad p (.nil ζ i j)).slots = dl(j).slots) :=
  (h.nil_agree hp hz i j).mono fun ht => ht.slots

lemma dparam_eq (j) :
    Ev (dparam e B p ζ i j = Finale.denv rq 0 j) := by
  simp only [dparam, grad_key]
  have g := h.twist (Loom.nil hp hz i)
  filter_upwards [(h.tie p hp).denv ζ hz i (Duo.key j) (.const _),
    hp, h.pleat.showtime, h.pleat.pos, g.pos] with _ ht hp hs hd he
  apply (congrArg Ground.uncurry ht).trans
  change ((B).τ.scene.denv ((Outer.path e p).u) (Outer.response rq (Duo.key j)).u).uncurry = _
  rw [response_key]
  apply (congrArg Ground.uncurry (h.socket.hold_denv h.axle
    (h.axle.panel_field (hs p hp).scroll.lilt.fit hd)
    (h.axle.panel_dfield (hs p hp) hd he))).trans
  symm
  unfold Finale.denv
  apply add_eq_left.mpr
  exact smul_zero _

lemma du_eq (j) :
    Ev (EqOn (du e p ζ i j) ((B).dfresh pulse.K (reel e) (spool rq) (pa p) (dr j))
      (outside e B p)) := by
  filter_upwards [h.nil_agree hp hz i j, h.fit hp] with _ ht hf
  rw [h.outside_eq]
  exact (ht.u.mono (h.visible p)).trans (h.axle.dsew_front hf)

end

lemma param_diff (x : Hy Sp) : AllJetAt .base σ
    (fun a => param e B a.1 a.2 - (B).key.param a.2) (p, x) := by
  have he := joint hp (fun _ => h.param_eq) x
  have d := h.finale.change p hp x
  simp only [fee, fare_one, mul_one] at d
  exact d.congr (he.mono fun t => t.sub .rfl)

lemma param_jet (x : Hy Sp) :
    AllJetAt .base 1 (Function.uncurry (param e B)) (p, x) := by
  have d := h.finale.press.setting p hp x
  simp only [fee, fare_one, mul_one] at d
  exact d.congr (joint hp (fun _ => h.param_eq) x)

omit hp in
lemma param_base_cd (x : Sp) : ContDiffAt ℝ ∞ (B).key.param x := by
  refine contDiffAt_infty.mpr fun k => ?_
  have hu := fix_jet (h.param_jet Loom.zero x k)
  have hd := fix_jet (h.param_diff Loom.zero x k)
  exact eventually_const.mp ((hu.cd.and hd.cd).mono fun ⟨u, d⟩ => by simpa using (u.sub d))

lemma param_tends (x : Sp) :
    TendsCAt ∞ uf (fun _ => param e B p) (B).key.param x := by
  exact tends_joint (f := param e B) (h.param_base_cd x) Loom.sigma_near (h.param_diff hp)

lemma licensed : Ev ((B).LiltProper l(p)) :=
  filter_all _ => ((¡h.pleat.showtime) p ¡hp).scroll.lilt

omit hp in
lemma root_proper : (B).LiltProper r₀ :=
  eventually_const.mp (((h.licensed Loom.zero).and h.compliant.start).mono fun ⟨h, g⟩ =>
    g.slow ▸ h)

/-! ## Slot registration -/

lemma slots_diff (t : Hy ℝ) :
    AllJetAt .base σ (fun a => slots e a.1 a.2 - (B).τ.slots a.2) (p, t) := by
  obtain ⟨c, a, -⟩ := h.compliant.ahead
  obtain ⟨_, _, hA, j⟩ := a.diff
  apply Loom.unlead (c := fun u => (c u.1).slots u.2) hA
  · simpa using! a.rate.slots p hp t
  · have d := j.slots p hp t
    simp only [fare_one, mul_one] at d
    rw [← h.compliant.origin.slots]
    refine d.congr ((joint hp (f := slots e)
      (g := fun q => l(q).slots) (fun _ => h.slots_eq) t).mono fun hs =>
      hs.mono fun z he => ?_)
    change slots e z.1 z.2 = _ at he
    beta_reduce
    rw [he]
    rfl

lemma frame_diff (t : Hy ℝ) :
    AllJetAt .base σ (frame e p - (B).frame) t :=
  fun n => (fix_jet (h.slots_diff hp t n)).fst

omit hp in
lemma album_take : (Album.Base.zero e).band.take (B).τ = (B).τ :=
  congrArg Run.toTake h.album.base

omit hp in
lemma guide_slots [UIdx] (p : P) :
    guideSlots e p = (r₀).slots + σ • ((Album.Base.beam e) p).band.slots := by
  have hh : (Album.Base.zero e).band.slots = (B).τ.slots := congrArg Take.slots h.album_take
  rw [h.compliant.origin.slots, ← hh]; rfl

lemma slots_small (t : Hy ℝ) :
    AllSmall σ (fun a => slots e a.1 a.2 - guideSlots e a.1 a.2) (p, t) := by
  obtain ⟨c, a, he⟩ := h.compliant.ahead
  obtain ⟨_, _, hA, j⟩ := a.diff
  have d := j.slots p hp t
  simp only [fare_one, mul_one] at d
  intro k
  apply small_of_jet _ hA
  refine (d k).congr (joint hp
    (f := fun q => slots e q - guideSlots e q) (fun q hq => ?_) t)
  filter_upwards [hq, h.slots_eq hq, he] with _ hq hs he
  have hh : (c q).slots = ((Album.Base.beam e) q).band.slots := (he q hq).slots
  rw [hs, h.guide_slots, ← hh, ← sub_sub]
  rfl

section
variable {ζ : Hy ℂ} (hz : Ev (‖ζ‖ = 1)) (i : OKey e)
local notation "rq" => Request.nil p ζ i
local notation "dr" => Finale.response rq
local notation "dl(" j ")" => Scroll.l (Process.response rq j)

omit h hp in
lemma guide_nil [UIdx] (j) :
    (Album.guide e).grad p (.nil ζ i j) = σ • Album.Base.echo e ζ i (Duo.key j) := by
  rw [grad_key]; rfl

include hz in
lemma dslots_small (j) (t : Hy ℝ) :
    AllSmall σ
      (((Aperture.band e).grad p (.nil ζ i j)).slots -
        ((Album.guide e).grad p (.nil ζ i j)).band.slots) t := by
  obtain ⟨c, a, he⟩ := h.compliant.pair_ahead (Loom.nil hp hz i)
  obtain ⟨A, _, hA, g⟩ := a.diff j
  intro k
  apply small_of_jet _ hA
  refine ((fix_jet (g.slots p hp t k)).mono
    (.of_ev_eq (hz.mono fun h => by rw [fare_of_unit _ h, mul_one]))).congr ?_
  filter_upwards [he, h.dslots_eq hp hz i j] with _ he hs
  have hh : (c j).slots = (Album.Base.echo e ζ i (Duo.key j)).band.slots := (he j).slots
  rw [hs, guide_nil]
  change dl(j).slots - σ • (Album.Base.echo e ζ i (Duo.key j)).band.slots =ᶠ[𝓝 t] _
  rw [← hh]
  exact .rfl

end

local notation "v" => Aperture.view e p

lemma rates_eq : Ev ((v).r = (B).tag.r) := .of_forall (by intro; rw [h.view]; rfl)

lemma rates_near : ‖(v).r - (τ₀).ref.r‖ ≺ 1 :=
  near_zero_iff.mp ((Near.const 0).congr
    ((h.rates_eq hp).mono fun he => by change (v).r = (τ₀).ref.r at he; simp [he]))

lemma frame_cd : Ev (ContDiff ℝ ∞ (frame e p)) :=
  filter_all _ => by rw [¡(h.frame_eq hp)]; exact (¡(h.fit hp)).frame_cd

lemma close_slots : CloseSlots (τ₀).ref (v).r (frame e p) where
  rates := h.rates_near hp
  diff := (h.frame_cd hp).mono fun c => c.differentiable (by simp)
  value t := (Budget.bound_base.mp (h.frame_diff hp t).val).trans_strict Loom.sigma_near
  derivative t := by
    have hh := near_fderiv (h.frame_diff hp t) Loom.sigma_near
      ((h.frame_cd hp).mono fun c => c.differentiable (by simp) _)
      (.of_forall (h.axle.frame_cd.differentiable (by simp) _))
    refine Bound.trans_strict (.of_abs_le (.of_forall ?_)) hh
    intro _
    rw [abs_norm, abs_norm]
    simpa only [norm_one, mul_one, sub_apply] using!
      (fderiv ℝ (frame e p) t - fderiv ℝ (B).frame t).le_opNorm 1

lemma coord_eq : Ev ((v).coord = (B).tag.coord ∘ Z e p) :=
  .of_forall (by intro; rw [h.view]; rfl)

lemma coord_cd : Ev (ContDiff ℝ ∞ (v).coord) :=
  filter_all _ => by rw [¡(h.coord_eq hp)]; exact h.axle.coord_cd.comp (¡(h.fit hp)).Z_cd

lemma forward (x : Hy Sp) : AllJetAt .base σ (fun a => Y e a.1 a.2 - a.2) (p, x) := by
  change AllJetAt _ _ (fun a : P × Sp => l(a.1).Y a.2 - a.2) _
  simp only [Lilt.Y, Pi.add_apply, id_eq, add_sub_cancel_left]
  exact h.ξ hp x

lemma backward (x : Hy Sp) : AllJetAt .base σ (fun a => Z e a.1 a.2 - a.2) (p, x) := by
  change AllJetAt _ _ (fun a : P × Sp => l(a.1).Z a.2 - a.2) _
  simp only [Lilt.Z, Pi.add_apply, id_eq, add_sub_cancel_left]
  exact h.ζ hp x

lemma coord_diff (x : Hy Sp) : AllJetAt .base σ ((v).coord - (B).tag.coord) x := by
  by_cases hx : Ev (x ∈ (B).chip)
  · have hd : AllJetAt .base σ (fun z => Z e p z - z) x :=
      fun k => fix_jet (h.backward hp x k)
    have hh (z : Hy Sp) (hz : Ev (z ∈ segment ℝ (Z e p x) x)) :
        AllJetAt .base 1 (B).tag.coord z := by
      apply h.axle.coord_jet (C := 0.25)
      filter_upwards [hz, hx, h.fit hp] with _ hz hx hf
      have hs : (pa p).l.Z x ∈ (B).chip := (h.axle.Y_chip hf).mp (by rw [hf.right]; exact hx)
      obtain ⟨_, _, ha, hb, hab, hz⟩ := hz
      rw [← hz]
      apply mem_closedBall_zero_iff.mp
      exact (convex_closedBall 0 0.25)
        (mem_closedBall_zero_iff.mpr (h.axle.chip_sp hs))
        (mem_closedBall_zero_iff.mpr (h.axle.chip_sp hx)) ha hb hab
    have j := hd.comp_sub_centered (g := id)
      (center_move hd Loom.sigma_near.bound) (center_id x) hh
    simp only [one_mul] at j
    exact j.congr ((h.coord_eq hp).mono fun he => by rw [he]; exact .rfl)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hx, h.fit hp, h.coord_eq hp] with _ hx hf he
    rw [he]
    exact (h.axle.closed.isOpen_compl.eventually_mem hx).mono fun _ hx =>
      sub_eq_zero.mpr (congrArg _ (h.axle.Z_off hf hx))

lemma close : Close (τ₀).ref v where
  rates := h.rates_near hp
  diff _ _ := (h.coord_cd hp).mono fun c => c.differentiable (by simp) _
  value x _ := (Budget.bound_base.mp (h.coord_diff hp x).val).trans_strict Loom.sigma_near
  derivative x _ := near_fderiv (h.coord_diff hp x) Loom.sigma_near
    ((h.coord_cd hp).mono fun c => c.differentiable (by simp) _)
    (.of_forall (h.axle.coord_cd.differentiable (by simp) _))

lemma registration : Registration e B (τ₀).ref p where
  left := (h.fit hp).mono fun g => g.left
  right := (h.fit hp).mono fun g => g.right
  time _ := (h.fit hp).mono fun g => g.Y_time _
  shift _ := (h.licensed hp).mono fun g => g.Y_add _
  off := (h.fit hp).mono fun g _ => h.axle.Y_off g
  forward := h.forward hp
  backward := h.backward hp
  coord := h.coord_eq hp
  rates := h.rates_eq hp
  coord_periodic := by
    filter_upwards [h.coord_eq hp, h.licensed hp] with _ he g
    rw [he]
    intro x
    change (B).tag.coord (l(p).Z _) = _
    rw [g.Z_add, h.axle.tag_per]
    rfl
  domain _ := (h.fit hp).mono fun g => by
    unfold D
    rw [h.view]
    exact h.axle.Y_D g (by norm_num)
  clear _ := (h.fit hp).mono fun g => h.axle.Y_clear g _
  sector := by
    filter_upwards [h.fit hp, h.frame_eq hp] with _ g he
    rw [X, he]; exact fun _ => h.axle.Y_sector g
  close := h.close hp
  close_slots := h.close_slots hp
  frame_ok := filter_all _ => by rw [¡(h.frame_eq hp)]; exact (¡(h.fit hp)).ok
  tends_slots _ := by
    refine tends_high ?_ fun t n => small_of_jet (fix_jet (h.slots_diff hp t n)) Loom.sigma_near
    rw [← h.compliant.origin.slots]
    exact h.root_proper.fit.slots_cd.contDiffAt
  tends_frame _ := tends_high h.axle.frame_cd.contDiffAt
    (fun t n => small_of_jet (h.frame_diff hp t n) Loom.sigma_near)
  slot := h.slots_small hp

/-! ## Slow auxiliary shadow -/

lemma under_pulled (x : Hy Sp) :
    AllJetAt .base σ (fun a => l(a.1).under (l(a.1).Y a.2) - (r₀).under a.2) (p, x) := by
  obtain ⟨c, a, -⟩ := h.compliant.ahead
  obtain ⟨_, _, hA, j⟩ := a.diff
  apply Loom.unlead (c := fun a => ((r₀).dfilm (c a.1)).under a.2) hA
  · simpa [fee] using! a.rate.under p hp x
  · have hd := j.under p hp x
    simp only [fee, fare_one, mul_one] at hd
    refine hd.congr (.of_forall (.of_forall fun z => ?_))
    change _ = l(z.1).under _ - (r₀).under ((r₀).Y z.2) - _
    rw [h.compliant.origin.Y]; rfl

lemma tends_y (x) : TendsCAt ∞ uf (fun _ => l(p).Y) id x :=
  tends_high contDiffAt_id fun y k => small_of_jet (fix_jet (h.forward hp y k)) Loom.sigma_near

lemma tends_z (x) : TendsCAt ∞ uf (fun _ => l(p).Z) id x :=
  tends_high contDiffAt_id fun y k => small_of_jet (fix_jet (h.backward hp y k)) Loom.sigma_near

lemma under_tends (x) : TendsCAt ∞ uf (fun _ => l(p).under) (r₀).under x := by
  have j : TendsCAt ∞ uf (fun _ => l(p).under ∘ l(p).Y) (r₀).under x :=
    tends_high h.root_proper.lit.under.contDiffAt fun y k =>
      small_of_jet (fix_jet (h.under_pulled hp y k)) Loom.sigma_near
  refine ((h.tends_z hp x).andThen j).congr ?_ .rfl
  exact (tendsto_fst.eventually (h.fit hp)).mono fun ⟨_, y⟩ hf => congrArg _ (hf.right y)

lemma under_periodic : Ev (Function.Periodic (under e p) (tx (B).P 0)) :=
  (h.licensed hp).mono fun g x => repeats_one_diag.mp g.echo.under x trivial

lemma low :
    Ev (∀ z ∈ (B).S.lower,
      l(p).g (l(p).Y ((B).X z)) = l(p).under (l(p).Y ((B).X z))) :=
  filter_all _ => fun _ hz => (¡h.compliant.roll.lilt.g.lower) p ¡hp hz

omit hp in
lemma root_low :
    EqOn ((r₀).under ∘ (B).X) ((B).key.base ∘ (B).X) (closure (B).S.lower) := by
  have c : Continuous (B).key.base := continuous_iff_continuousAt.mpr fun x =>
    by simpa only [tx_sp] using! (h.socket.on_air.smooth (x 0) trivial (sp x)).continuousAt
  refine EqOn.closure ?_ (h.root_proper.lit.under.continuous.comp h.axle.X_cd.continuous)
    (c.comp h.axle.X_cd.continuous)
  intro z hz
  refine Eq.trans ?_ (h.compliant.origin.field (h.axle.sector_sub
    ⟨z, h.axle.sector_valid.lower_subset hz, rfl⟩))
  refine eventually_const.mp (((h.low Loom.zero).and h.compliant.start).mono fun ⟨lo, s⟩ => ?_)
  have ht := lo z hz
  rw [s.slow, h.compliant.origin.Y] at ht
  exact ht.symm

lemma sector : Ev (MapsTo (X e p) (B).S.domain (outside e B p)) := by
  filter_upwards [h.fit hp, h.registration hp |>.sector] with _ hf he z hz
  rw [← he hz, h.outside_eq]
  exact h.axle.sector_front hf hz

omit hp in
lemma box_nhds : (B).M.box (B).tag ∈ 𝓝 0 := by
  have a := h.axle.sector_valid
  have hr : Continuous (B).tag.r.rho := a.weights.continuous_rho
  refine (((continuous_apply 0).abs.continuousAt.eventually
    (gt_mem_nhds (a := (B).M.R * (B).M.Z) ?_)).and
    ((hr.comp continuous_sp).continuousAt.eventually
      (gt_mem_nhds (a := (B).M.R) ?_))).mono fun x hx => ⟨hx.1.le, hx.2.le⟩
  · simpa using neg_neg_iff_pos.mp a.bot_neg
  · simpa using! a.R_pos

omit hp in
lemma align : ∃ δ > 0, ∀ p : Hy P, Ev (‖p‖ < 6) →
    Ev (∀ z, ‖sp z‖ < δ → Y e p ((B).X z) = X e p z) := by
  obtain ⟨δ, hd, hm⟩ := Metric.mem_nhds_iff.mp h.box_nhds
  refine ⟨δ, hd, fun p hp => ?_⟩
  have hp := Loom.mem.mp hp
  filter_upwards [h.frame_eq hp, h.fit hp] with _ he hf z hz
  rw [X, he]
  exact h.axle.Y_box hf (hm (mem_ball_zero_iff.mpr hz))

lemma lower : Ev (∀ z ∈ (B).S.lower,
    (rep e p).g (X e p z) = under e p (X e p z) ∧
    u e p (X e p z) = under e p (X e p z) ∧
    ∀ t : ℝ, (rep e p).amp (X e p z, t) = 0) := by
  filter_upwards [(h.registration hp).sector, h.low hp, h.fit hp, h.pleat.lower,
    (h.tie p hp).fn, hp, h.compliant.roll.shine one_pos] with _ he hl hf hu ht hp hw z hz
  have hd := h.axle.sector_valid.lower_subset hz
  rw [← he hd]
  exact ⟨hl z hz, (ht.u (h.visible p (h.axle.sector_front hf hd))).trans (hu p hp z hz),
    hw p hp _ (h.axle.sector_sub ⟨z, hd, rfl⟩) (fun r => h.axle.low hz r.2.1)⟩

omit hp in
lemma origin : Ev (Y e 0 = id ∧ ∀ x ∈ outside e B 0,
    (rep e 0).g x = (B).key.base x ∧ (rep e 0).φ x = Φ x ∧ ∀ θ, (rep e 0).amp (x, θ) = 0) := by
  filter_upwards [h.sub Loom.zero, h.compliant.start] with _ ho s
  have r := h.compliant.origin
  rw [← s.slow] at r
  rw [now, r.Y, image_id] at ho
  exact ⟨r.Y, fun _ hx => ⟨r.field (ho hx), s.phase (ho hx), fun _ => s.amp (ho hx)⟩⟩

omit hp in
lemma shadow : ∃ f : TenField, Function.Periodic f (tx (B).P 0) ∧
    EqOn (f ∘ (B).X) ((B).key.base ∘ (B).X) (closure (B).S.lower) ∧
    ∀ p : Hy P, Ev (‖p‖ < 6) →
      ∀ x, TendsCAt ∞ uf (fun _ => under e p) f x :=
  ⟨(r₀).under, fun x => repeats_one_diag.mp h.root_proper.echo.under x trivial,
    h.root_low, fun _ hp => h.under_tends (Loom.mem.mp hp)⟩

/-! ## Periodicity and support -/

lemma scroll : Ev ((B).ScrollProper (pa p).toScroll) :=
  filter_all _ => (¡h.compliant.roll.proper) p ¡hp

lemma shift : Ev ((rep e p).Periodic (outside e B p) (B).P) := by
  filter_upwards [h.sub hp, h.scroll hp] with _ hs g
  exact ⟨fun x hx => repeats_one_diag.mp g.lilt.echo.g x (hs hx),
    fun x hx => repeats_one_diag.mp g.wave_echo.amp x (hs hx),
    fun x hx => repeats_one_diag.mp g.wave_echo.φ x (hs hx)⟩

variable {y : Hy Sp}

lemma circular (hy : Ev (y ∈ outside e B p)) :
    Ev (Far.Circular (fun θ => (rep e p).amp (y, θ))) :=
  filter_all _ => (¡(h.scroll hp)).flash.circular y ((¡(h.sub hp)) ¡hy)

lemma here {w : Hy Wave}
    (hw : ∀ s : ℝ, 0 < s → Ev ((B).Shine s l(p) w))
    (hy : Ev (y ∈ outside e B p)) (θ : Hy ℝ) (ha : Ev (w.amp (y, θ) ≠ 0)) :
    Here e B (Z e p y) := by
  have g (s) (hs : 0 < s) : Ev (l(p).Z y ∈ (B).rays s) := by
    filter_upwards [hw s hs, hy, h.sub hp, h.fit hp, ha] with _ hw hy hu hf h
    change (B).Fitted l(p) at hf
    by_contra hn
    have hi := hw _ (hf.Y_mem_now.mp (by rw [hf.right]; exact hu hy)) hn θ
    rw [hf.right] at hi; exact h hi
  refine ⟨(g 1 one_pos).mono (fun hx => hx.2.1), Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  have wp := pow_pos h.axle.fleet_core.width_pos 2
  refine (g _ (div_pos (pow_pos he 2) wp)).mono fun hy => ?_
  rw [dist_zero_right, Prod.norm_def]
  have hn := (div_lt_div_iff_of_pos_right wp).mp hy.2.2
  exact max_lt
    (lt_of_pow_lt_pow_left₀ 2 he.le
      (by rw [Real.norm_eq_abs, sq_abs]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hn))
    ((norm_le_rad _).trans_lt (lt_of_pow_lt_pow_left₀ 2 he.le
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hn)))

lemma support (hy : Ev (y ∈ outside e B p)) (θ : Hy ℝ) :
    Ev ((rep e p).amp (y, θ) ≠ 0) → Here e B (Z e p y) :=
  h.here hp (w := (pa p).w) (fun _ hs => filter_all _ =>
    (¡(h.compliant.roll.shine hs)) p ¡hp) hy θ

lemma nil (ζ : Hy ℂ) (hz : Ev (‖ζ‖ = 1)) (i : OKey e)
    (a : ∀ y : Hy Sp, Ev (y ∈ outside e B p) → OffTip e B y →
      ∀ j, NilAway e B p ζ i y j) :
    Nil e B p ζ i := by
  have g := h.compliant.pair_roll (Loom.nil hp hz i)
  have sc := (g.proper.and hp).mono fun ⟨t, hp⟩ => t p hp
  refine {
    slot := h.dslots_small hp hz i
    away := a
    circular := fun y j hy => filter_all _ =>
      ((¡sc).flash j).circular y ((¡(h.sub hp)) ¡hy)
    support := fun _ θ j hy =>
      h.here hp (w := (Finale.response (.nil p ζ i) j).w)
        (fun _ hs => filter_all _ => (¡(g.shine hs)) p ¡hp j) hy θ
    shift_g := filter_all _ => fun x hx => (¡sc).lilt.echo.g x ((¡(h.sub hp)) hx)
    shift_amp := filter_all _ => fun x hx => (¡sc).wave_echo.amp x ((¡(h.sub hp)) hx)
    shift_phase := filter_all _ => fun x hx => (¡sc).wave_echo.φ x ((¡(h.sub hp)) hx) }

end Knot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap
