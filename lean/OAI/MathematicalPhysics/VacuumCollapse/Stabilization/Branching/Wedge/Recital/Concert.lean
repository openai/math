module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Head
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeMonitor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global.Interface
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Recital

open scoped Names

open_stabilization_methods

/-!
# Playback at a station

Two parts: regularity over the wedge, reduced to finding a local model;
and then preparation of the smooth coefficients for this model.
In `Rehearsal` we'll conclude, including the local solve.
-/

/-!
# Stage geometry and rough playback

Setting for the local part of wedge regularity at a station. We set
up the regions and the geometry shared by both smoothing steps.
Using just finite-regularity background data we can feed the playback
theory its rough inputs and deduce the spatial plume bounds necessary
for the first smoothing step.

Afterwards we study the wedge in smooth frames. `Shore`: all-orders
bounds away from red; `Airwave`: this plus a core wedge-field estimate.
We derive global regularity (`Daylight.tour`, `Performance.sounds`) from:
a prepared primer matching the true field on a fixed dip, good Airwave
bounds for playback, and a local solution (modulo smooth fields)
in the wedge sector. The proof builds a global model by pasting near
red; global smoothing itself is abstracted in `Global.Steps`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Wedge
open Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ultra SmoothBranching.Ultra Filter Set SmoothBranching.Weyl Branching.Cusp SmoothBranching.Cusp Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast
sb_fix_matrix

section

open Stagecraft Branching.Stab SmoothBranching.Stab
open scoped Cusp.Fast

variable {θ : Turf}
local notation "FF" => V 4 → Ten ℝ
local notation "Field" => Ground (Ten ℝ)

/-- Local design at sector level `w`. Normally 2, the largest sector (`stage`). -/
abbrev club (τ : Take θ) (M : Mold) (w : ℝ) : Capsule :=
  ⟨M.core τ.view w, τ.cut, τ.P⟩

abbrev stage (τ : Take θ) (M : Mold) : Sector := (club τ M 2).S
/-- Full wedge (Eulerian). -/
abbrev gate (τ : Take θ) (M : Mold) := Global.full τ M

abbrev enter (τ : Take θ) := Frame.chart τ.frame
abbrev leave (τ : Take θ) := Frame.unchart τ.frame

lemma leave_sp (τ : Take θ) (y : V 4) :
    sp (leave τ y) = τ.view.coord y := sp_tx ..

variable [Engine] [Gear.Climate] [Tracks]

/-- Arena for both smoothing steps. -/
structure Concert (s : Show θ) (τ : Hy (Take θ)) (M : Mold) (γ : ℕ) : Prop
    extends Vocal s τ M where
  rider : Global.Rider τ M γ
  fit : ∃ ε : ℝ, 0 < ε ∧ Ev (M.Fit s.ref τ.view ε)
  maps : Ev (M.Maps s.ref τ.rates τ.frame)
  sector (w : Hy ℝ) : Ev (|w| ≤ 2) → WValid (club τ M w).S

variable {s : Show θ} {τ : Hy (Take θ)} {M : Mold} {γ : ℕ}
  {B : Budget} {A : Hy (ℝ → ℝ)} {z : Hy (Song θ)}

lemma exists_concert [MoldAPI] [VocalGeometryAPI] [Global.BaseAPI] (h : Vocal s τ M) :
    ∃ γ, Concert s τ M γ := by
  obtain ⟨γ, r⟩ := Global.BaseAPI.rider h
  exact ⟨γ, h, r, h.fit, h.maps, fun _ => h.wValid⟩

namespace Concert

variable (h : Concert s τ M γ)
include h

lemma backdrop : Global.Background τ γ := h.rider.background
lemma curtain (hz : WInput .base τ M.lo z A) : Global.SongBackground τ γ A z :=
  h.rider.songBackground hz

lemma hall : WValid (stage τ M) :=
  h.sector 2 (.of_forall (by norm_num))

end Concert

/-! ## Two coordinate systems on the wedge; the overlap of two dips -/

omit [Engine] [Gear.Climate] [Tracks] in
lemma level : |(2 : ℝ)| ≤ 2 := by norm_num

/-- Fixed-instance part of Concert used frequently. -/
structure Theatre (s : Show θ) (τ : Take θ) (M : Mold) (ε : ℝ) : Prop where
  fit : M.Fit s.ref τ.view ε
  maps : M.Maps s.ref τ.rates τ.frame
  on : τ.On
  period : τ.P = s.P

namespace Theatre

omit [Tracks] [Gear.Climate]
variable {τ : Take θ} {ε : ℝ} (h : Theatre s τ M ε)
include h

lemma built : M.Built s.ref := h.fit.built
lemma valid : (stage τ M).Valid := h.fit.valid level

lemma coord₀ (x) : 0 ≤ τ.view.ρ x := h.valid.weights.rho_nonneg _
lemma tier : M.lo + 1 ≤ M.hi + 2 := by linarith only [h.built.hi, h.built.lo]

lemma out (x) : leave τ (enter τ x) = x := unchart_chart (h.maps.ok _)
lemma back (x) : enter τ (leave τ x) = x := chart_unchart (h.maps.ok _)

lemma coord (x) : τ.view.coord (enter τ x) = sp x := by rw [← leave_sp, h.out]

lemma sent : MapsTo (enter τ) (stage τ M).domain (gate τ M) := h.maps.map level level

lemma sent' {w} (hw : |w| ≤ 2) :
    MapsTo (enter τ) (club τ M w).S.domain (gate τ M) :=
  h.sent.mono_left (M.core_subset h.valid.weights (le_trans (le_abs_self _) hw))
lemma caught {x} (hx : x ∈ gate τ M) (he : ‖τ.view.coord x‖ ≤ ε) :
    leave τ x ∈ (stage τ M).domain :=
  ⟨trivial, by rw [leave_sp]; exact h.fit.sector_of_mem level level hx he⟩

lemma ki {x} (hx : x ∈ gate τ M) : sp x ∈ Ha.ki :=
  (h.built.inside _ ((M.mem_D ..).mp hx).1.le).le

lemma notAxis {x} (hx : x ∈ gate τ M) : τ.view.coord x ≠ 0 := by
  intro he
  have e := ((M.mem_D ..).mp hx).2 (by rw [he, norm_zero]; exact h.built.rad_pos.le)
  simp [View.v, Wedge.View.ρ, he] at e

lemma axis {x} (hx : sp x = 0) : sp (enter τ x) ∈ Ha.ki := by
  refine le_trans (h.on.foot (x 0) trivial (sp (enter τ x)) ⟨sp x, ?_, ?_⟩).1.le (by norm_num)
  · rw [hx]; exact Metric.mem_closedBall_self h.on.reg.pos.le
  · exact (sp_tx ..).symm

lemma hood {x} (hx : ‖τ.view.coord x‖ ≤ τ.cut) :
    sp x ∈ τ.tip.footprint τ.cut (x 0) :=
  ⟨sp (leave τ x), by simpa [leave_sp] using hx,
    (sp_tx (leave τ x 0) _).symm.trans (congrArg sp (h.back x))⟩

lemma high (d) : Global.high τ M d ⊆ gate τ M :=
  fun x hx => (M.mem_D ..).mpr ⟨hx.1, fun hr => (hx.2 hr).trans_le
    (Mold.bar_le h.tier _ _ (h.coord₀ x))⟩

lemma low (d) : Global.low τ M d ⊆ Global.high τ M d := by
  intro x hx
  refine ⟨hx.1, fun hr => (hx.2 hr).trans_le ?_⟩
  unfold Mold.bar Mold.drop
  gcongr
  · exact h.coord₀ x
  · split
    · exact le_rfl
    · rename_i hd
      exact mul_le_mul_of_nonneg_right (by linarith only) (Mold.Shape.win_nonneg _
        (h := div_nonneg (h.coord₀ x) (not_le.mp hd).le))

lemma roomyHigh : Roomy ε (M.primerRegion τ) :=
  (h.fit.dip level level (by rw [add_sub_cancel_left]; norm_num)
    ⟨h.built.pos.le, by linarith only [h.built.pos]⟩).toRoomy

/-- Through the charts: lower sector → primer dip. -/
lemma mount : MapsTo (enter τ) (stage τ M).lower (M.primerRegion τ) := by
  intro x hx
  refine ⟨((M.mem_D ..).mp (h.sent (h.valid.lower_subset hx))).1, fun _ => ?_⟩
  have hn := h.coord₀ (enter τ x)
  refine lt_of_lt_of_le ?_ (Mold.le_bar h.tier _ _ hn)
  unfold View.v Wedge.View.ρ at *
  rw [h.coord] at hn ⊢
  refine hx.2.2.2.trans_le (mul_le_mul_of_nonneg_left ?_ hn)
  exact le_sub_comm.mp ((Real.rpow_le_one hn (hx.2.1.trans h.valid.R.2).le
    h.valid.δ.1.le).trans (by rw [← show (stage τ M).lo = M.lo from rfl]; linarith only))

/-- Inside any low dip, points also close enough to red come from lower sector. -/
lemma duck {d x} (hd : 0 < d) (hx : x ∈ Global.low τ M d)
    (hr : ‖τ.view.coord x‖ ≤ M.rad) (he : ‖τ.view.coord x‖ ≤ ε)
    (hb : τ.view.ρ x ≤ d) :
    leave τ x ∈ (stage τ M).lower := by
  have hy := h.caught (h.high d (h.low d hx)) he
  refine ⟨hy.1, hy.2.1, hy.2.2.1, ?_⟩
  rw [leave_sp]
  have hv := hx.2 hr
  rw [Mold.bar_tip ..] at hv
  · exact hv.trans_le (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg
      (h.coord₀ x) _)|>.trans (sub_le_self _ zero_le_one)) (h.coord₀ x))
  · exact hd
  · exact hb

lemma enter_c : Continuous (enter τ) := continuous_iff_continuousAt.mpr
  fun _ => (cd_chart (h.on.slots _ trivial).fst).continuousAt

lemma leave_c : Continuous (leave τ) := continuous_iff_continuousAt.mpr
  fun _ => (cd_unchart (h.on.slots _ trivial).fst (h.maps.ok _)).continuousAt

/-- High dips also clear playback near red (though not necessarily lower). -/
lemma behind {d x} (hd : 0 < d) (hx : x ∈ Global.high τ M d)
    (hr : ‖τ.view.coord x‖ ≤ M.rad) (hb : τ.view.ρ x ≤ d) :
    ∀ᶠ y in 𝓝 x, ‖sp y‖ < 0.6 ∧
      sp (leave τ y) 0 < (stage τ M).ρ (sp (leave τ y)) * ((stage τ M).lo + 5) := by
  have hc := continuous_sp.comp h.leave_c
  refine Eventually.and (continuous_sp.norm.continuousAt (gt_mem_nhds
    (lt_of_le_of_lt ((norm_le_rad _).trans (h.ki (h.high d hx))) (by norm_num)))) ?_
  refine (isOpen_lt ((continuous_apply 0).comp hc)
    ((h.valid.continuous_ρ.comp hc).mul continuous_const)).mem_nhds ?_
  change sp (leave τ x) 0 < (stage τ M).ρ (sp (leave τ x)) * _
  rw [leave_sp]
  have hv := hx.2 hr
  rw [Mold.bar_tip _ _ _ hd hb] at hv
  exact hv.trans_le (mul_le_mul_of_nonneg_left ((sub_le_self _ (Real.rpow_nonneg
    (h.coord₀ x) _)).trans (add_le_add le_rfl (by norm_num : (1 : ℝ) ≤ 5))) (h.coord₀ x))

end Theatre

namespace Concert

variable (h : Concert s τ M γ)
include h

noncomputable def width := h.fit.choose

lemma pos : 0 < h.width := h.fit.choose_spec.1

lemma theatre : Ev (Theatre s τ M h.width) := by
  filter_upwards [h.fit.choose_spec.2, h.maps, h.on, h.near.period] with _ a b c d
    using ⟨a, b, c, d⟩

lemma rates : Near (𝓝 s.rates) τ.rates :=
  (Near.const _).trans_dist (near_zero_iff.mpr (by
    simpa only [← dist_eq_norm_sub, dist_comm] using (little_one_iff.mp h.near.rates)))

lemma frame (t : Hy ℝ) : ∃ w, Near (𝓝 w) (τ.frame t) ∧ w.OK := by
  have hf : Function.Periodic s.frame s.P :=
    fun _ => congrArg Prod.fst (h.base_on.periodic.q _)
  have hc : IsCompact (range s.frame) :=
    hf.compact_of_continuous (lt_of_lt_of_le zero_lt_one h.base_on.one).ne'
      (continuous_iff_continuousAt.mpr fun _ =>
        (h.base_on.slots _ trivial).fst.continuousAt)
  obtain ⟨_, ⟨u, rfl⟩, hl⟩ := hc.exists_near (.of_forall (mem_range_self t))
  exact ⟨_, hl.trans_dist (near_zero_iff.mpr (by simpa only [← dist_eq_norm_sub, dist_comm]
    using (h.near.frame_close h.base_on t).1)), h.base_on.reg.ok u trivial⟩

lemma safe {x : Hy (V 4)} (hx : Ev (sp x ∈ Ha.ki)) :
    SafeValue (τ.u.uncurry x) := by
  obtain ⟨_, hc, hg, hK⟩ := h.near.good_compact h.base_on
  obtain ⟨w, hw, hl⟩ := hc.exists_near ((hx.and hK).mono fun h => h.2 (x 0) _ h.1)
  exact ⟨w, hl, hg w hw⟩

end Concert

/-! ## The rough booth -/

abbrev mainTape (τ : Take θ) (_ : ℤ) := τ.tape
abbrev raw (τ : Take θ) (tape : ℤ → Page) : Capsule.Packet θ := ⟨τ.tip, tape⟩
abbrev opening (τ : Take θ) := raw τ (mainTape τ)
abbrev chorus (z : Song θ) : Capsule.Packet θ := ⟨songTip z, z.tape⟩
/-- Constant image. -/
abbrev still {E : Type} (a : E) (_ : ℝ) := a

omit [Engine] [Gear.Climate] [Tracks] in
lemma zero_mem : Ev ((0 : ℝ) ∈ @univ ℝ) := .of_forall trivial

namespace Concert

variable (h : Concert s τ M γ)
include h

lemma loft (p : Hy (ℤ → Page)) {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    Loft univ (club τ M w) (still (raw τ p)) where
  valid := h.valid
  openU := .of_forall isOpen_univ
  sector := h.sector _ hw
  period := ⟨_, zero_lt_one.trans_le h.base_on.one, h.near.period⟩
  cut := ⟨_, h.base_on.reg.pos, h.near.cut⟩
  time := .of_forall rfl
  rates := .of_forall fun _ _ => rfl
  bright := ⟨_, h.rates, h.base_on.reg.bright⟩
  well := h.on.mono fun h _ _ => h.reg.toWell
  central := (h.theatre.and hw).mono fun h _ _ _ hx =>
    lt_of_le_of_lt ((norm_le_rad _).trans (h.1.ki (h.1.sent' h.2 hx))) (by norm_num)
  safe _ _ _ hx := h.safe ((h.theatre.and (hw.and hx)).mono fun h =>
    h.2.2.elim (fun e => h.1.ki (h.1.sent' h.2.1 e)) h.1.axis)
  frame _ _ := h.frame

lemma turf : Ev (
    θ.S - 1 < τ.rates.m ∧ τ.rates.m < θ.S ∧ bass θ = 0.9 * θ.S - 100 ∧
    treble θ = θ.prominence + 50000 ∧ θ.prominence = θ.S + 10 ^ 6 * θ.B ∧
    Global.floor θ = θ.S * 9 / 10 ∧ θ.underfoot = θ.S - 10 * θ.B ∧
    100000000000 * θ.B < θ.S ∧ 1000 < θ.B ∧ 0 < θ.α ∧ θ.α < 0.001) := by
  filter_upwards [h.on] with _ hv
  have hm := hv.reg.bright.m_bounds
  refine ⟨hm.1, hm.2, rfl, rfl, rfl, rfl, rfl, ?_⟩
  upar at h.valid.tower

open Shell

/-- Need just one time derivative to start the playback estimates. -/
lemma glimpse (t : Hy ℝ) : JetAt .base 1 1 τ.tip.view t := by
  have hl : Ev (1 ≤ Global.floor θ) := by upar [h.turf]
  have hq := (h.backdrop.slotJets t).of_le hl
  exact (.prodMk (.const (Budget.bound_base.mpr (limited h.rates))) (hq.prodMk
    (tip_pull (i := τ.tip) hq ((h.backdrop.fieldJets _).of_le hl))))

lemma glimpseD (hz : WInput .base τ M.lo z A) (t : Hy ℝ) :
    JetAt .base 1 (A t) (τ.tip.dview (songTip z)) t := by
  have hl : Ev (1 ≤ Global.floor θ) := by upar [h.turf]
  have hq : JetAt .base 1 1 τ.tip.q t := (h.backdrop.slotJets t).of_le hl
  have hd := ((h.curtain hz).slotJets t).of_le hl
  have he := tip_pull hq (((h.curtain hz).fieldJets _).of_le hl)
  have hf := tip_pull hq (((h.backdrop.fieldJets _).of_le (by upar [h.turf])).fderiv)
  exact (.prodMk (.const (hz.rates t)) (hd.prodMk (he.add
    ((hf.clm_apply (jet_move hd.fst) (.const _)).mono (by simp; exact .rfl)))))

lemma cast : Cast univ (club τ M 2) (still (opening τ)) := by
  have h' := h.loft (mainTape τ) (.of_forall level)
  exact h'.cast fun _ _ => h.glimpse

lemma tab_fits : Ev (θ.B * τ.rates.κ ≤ 0.001) := by
  have hr : Ev (Bright θ τ.rates) := h.on.mono fun h => h.reg.bright
  have hle : Ev (θ.B ≤ 0.001 * τ.rates.κ⁻¹) := by
    upar [h.turf, hr.mono (fun h => h.κ_bounds_inv)]
  filter_upwards [hr, hle] with _ hr hle
  exact (le_div_iff₀ hr.valid.κ_pos).mp (by rwa [div_eq_mul_inv])

lemma fund (w : Hy ℝ) :
    Fund θ .base univ (club τ M w) 1 0 (still (mainTape τ)) :=
  free h.tape

/-- Charge B weights for the song pages. -/
lemma fund_song (w : Hy ℝ) (hz : WInput B τ M.lo z A) :
    Fund θ B univ (club τ M w) A θ.B (still z.tape) :=
  credit (.const _) (.of_forall (Nat.cast_nonneg θ.B)) h.tab_fits hz.tape

variable {x : Hy (V 4)}

lemma inside (hx : Ev (x ∈ gate τ M)) : Ev (‖sp x‖ < 0.6) :=
  (h.theatre.and hx).mono fun h =>
    lt_of_le_of_lt ((norm_le_rad _).trans (h.1.ki h.2)) (by norm_num)

lemma limb (hx : Ev (x ∈ gate τ M)) : Ev (sp (leave τ x) ≠ 0) :=
  (h.theatre.and hx).mono fun h => by rw [leave_sp]; exact h.1.notAxis h.2

lemma loc (hx : Ev (x ∈ gate τ M)) : ‖sp (leave τ x)‖ ≲ 1 :=
  h.cast.inv_limited zero_mem (h.inside hx)

lemma dist (hx : Ev (x ∈ gate τ M)) : ‖x - τ.tip.tip (x 0)‖ ≲ ‖sp (leave τ x)‖ :=
  h.cast.tip_norm zero_mem (h.inside hx)

omit h [Engine] [Gear.Climate] [Tracks] in
lemma descend {r d b : Hy ℝ} (hr : r ≲ 1) (hr' : Ev (0 < r)) (hb : b ≲ 1)
    (hd : d ≲ r) (hd' : Ev (0 < d)) (j k : ℕ) (hle : Ev (↑k ≤ b))
    (a : Hy ℝ) :
    a * r ^ (b - j) ≲[B] a / d ^ (j - k) := by
  simp only [div_eq_mul_inv]
  refine .mul .rfl (B.of_bound ?_)
  refine (power_mono hr hr' (hb.sub (.const _)) (.const (-(↑(j - k : ℕ) : ℝ)))
    (by upar [hle])).trans ?_
  have he : Ev (r ^ (-(↑(j - k : ℕ) : ℝ)) = (r ^ (j - k))⁻¹) :=
    hr'.mono fun h => by rw [Real.rpow_neg h.le, Real.rpow_natCast]
  refine .trans (.of_ev_eq he) ?_
  exact (hd.pow _).inv_rev (hd'.mono fun h => (pow_pos h _).ne')

lemma reach (hx : Ev (x ∈ gate τ M)) :
    ‖sp (leave τ x)‖ ^ (θ.a + 1) ≲ span (stage τ M) (leave τ x) :=
  span_control (h.on.mono fun h => h.reg.bright.valid) (h.limb hx) (h.loc hx)

lemma leading : τ.rates.m ≲ 1 :=
  limited_real (h.rates.map_nhds (Rates.contDiffAt_m (k := 0)
    h.base_on.reg.bright.valid.κ_pos.ne').continuousAt)

variable {d : Hy ℝ}
omit h [Engine] [Gear.Climate] [Tracks] in
lemma bound_scale (hd : Ev (d ∈ Ioc 0 M.d₀)) : d ≲ 1 :=
  .trans (.of_le (hd.mono fun h => h.1.le) (hd.mono fun h => h.2)) (.const _)

lemma in_back (hd : Ev (d ∈ Ioc 0 M.d₀)) (hx : Ev (x ∈ Global.high τ M d))
    (hs : span (stage τ M) (leave τ x) ≺ d) :
    Ev (∀ᶠ y in 𝓝 x, Behind (club τ M 2) (opening τ) y) := by
  have hy := (h.theatre.and hx).mono fun h => h.1.high _ h.2
  have hr := h.reach hy
  simp only [leave_sp] at hr
  have hm := h.built.rad_pos
  have hc := ((hr.trans_strict hs).trans_bound (bound_scale hd)).lt_mul
    (pow_pos hm (θ.a + 1))
  filter_upwards [h.theatre, hd, hx, hc, hs.lt] with _ ht hd hx hc hs
  apply ht.behind hd.1 hx
  · rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _), abs_one, mul_one] at hc
    exact le_of_not_gt fun h => not_lt.mpr (pow_le_pow_left₀ hm.le h.le _) hc
  · rw [abs_of_pos hd.1] at hs
    refine le_trans ?_ (le_trans (le_abs_self _) hs.le)
    unfold span
    rw [leave_sp]
    exact le_max_right ..

/-- Plume (shell estimates) → first smoothing input.
On the dip have either span at least comparable with d (d absorbs all
losses), or a germ of exact vanishing. -/
lemma feather {b : Hy ℝ} {f : Hy Field}
    (hf : Plume .base (club τ M 2) (opening τ) A b f)
    (hb : b ≲ 1) (hle : Ev (↑(Global.floor θ) ≤ b)) :
    Global.Feather τ M A f where
  first := hf.first
  spatial j d hd t x hx := by
    suffices H : SJet .base j (A t / d ^ (j - Global.floor θ)) f t x from ⟨H.jet, H.dt⟩
    by_cases hs : d ≲ span (stage τ M) (leave τ (tx t x))
    · have hy := (h.theatre.and hx).mono fun h => h.1.high _ h.2
      have hr := scale_span h.hall (h.limb hy) (h.loc hy)
      have hi := h.inside hy
      simp only [sp_tx] at hi
      exact (hf.slice t x hi (h.limb hy) j).mono
        (descend hr.limited hr.pos hb hs (hd.mono fun h => h.1) j _ hle _)
    · apply SJet.zero
      filter_upwards [hf.clears, h.in_back hd hx hs] with _ hu hr
      exact hr.mono fun _ h => hu _ h

variable [EmitAPI] [FlashAPI] [TransportAPI]
lemma feather_base : Global.Feather τ M 1 τ.cusp :=
  h.feather (b := τ.rates.m - 1) (h.cast.plume zero_mem h.glimpse (h.fund 2))
    (h.leading.sub (.const _)) (by upar [h.turf])

lemma feather_song (hz : WInput .base τ M.lo z A) :
    Global.Feather τ M A (songCusp τ z) := by
  refine h.feather (b := τ.rates.m - θ.B - 2) ?_
    ((h.leading.sub (.const _)).sub (.const _)) (by upar [h.turf])
  exact h.cast.plume_d (v := still (chorus z)) zero_mem h.glimpse (h.fund 2)
    (h.glimpseD hz) (h.fund_song 2 hz) (.of_forall (Nat.cast_nonneg θ.B))

lemma steps : Global.Steps τ M 1 τ.u τ.cusp (Global.residual τ γ) :=
  h.rider.base h.feather_base

lemma stepsD (hz : WInput .base τ M.lo z A) :
    Global.Steps τ M A z.u (songCusp τ z) (Global.dresidual τ γ z) :=
  h.rider.song h.feather_base hz (h.feather_song hz)

end Concert

/-! ## Geometry in smooth daylight -/

structure Daylight (s : Show θ) (τ : Hy (Take θ)) (M : Mold) (γ : ℕ) : Prop
    extends Concert s τ M γ where
  slots (t : Hy ℝ) : AllJetAt .base 1 τ.slots t

open Shell

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : Hy (V 4)} {f g : Hy (V 4 → E)}

/-- Eulerian field read through the entrance chart. -/
abbrev pull (τ : Take θ) (f : V 4 → E) := f ∘ enter τ

/-- Eulerian, infinitesimally close to the red ray (using aligned coordinates). -/
def Red (τ : Hy (Take θ)) (x : Hy (V 4)) := ‖sp (leave τ x)‖ ≺ 1

/-- All-orders bounds away from the red curve (no tip weight). -/
def Shore (B : Budget) (τ : Hy (Take θ)) (M : Mold) (A : Hy (ℝ → ℝ)) (f : Hy (V 4 → E)) :=
  ∀ x : Hy (V 4), Ev (x ∈ gate τ M) → ¬Red τ x → AllJetAt B (A (x 0)) f x

lemma Concert.catch (h : Concert s τ M γ) (hx : Ev (x ∈ gate τ M)) (hr : Red τ x) :
    Ev (leave τ x ∈ (stage τ M).domain) := by
  filter_upwards [h.theatre, hx, hr.lt_mul h.pos] with _ ht hx he
  rw [abs_norm, abs_one, mul_one, leave_sp] at he
  exact ht.caught hx he.le

namespace Shore

omit [Engine] [Gear.Climate] [Tracks]

lemma add (hf : Shore B τ M A f) (hg : Shore B τ M A g) : Shore B τ M A (f + g) :=
  fun x hx hn => (hf x hx hn).add (hg x hx hn)

lemma sub (hf : Shore B τ M A f) (hg : Shore B τ M A g) : Shore B τ M A (f - g) :=
  fun x hx hn => (hf x hx hn).sub (hg x hx hn)

lemma of_smooth (hf : WSmooth B (gate τ M) A f) : Shore B τ M A f :=
  fun x hx _ => hf x hx

end Shore

namespace Daylight

variable (h : Daylight s τ M γ)
include h

lemma through {a : Slot θ.a × V 3 → V 3} (hx : ‖sp x‖ ≲ 1)
    (ha : ∀ z, z.1.OK → ContDiffAt ℝ ∞ a z) :
    Step B (fun y : V 4 => tx (y 0) (a (τ.frame (y 0), sp y))) x := by
  obtain ⟨_, hw, ho⟩ := h.frame (x 0)
  obtain ⟨_, hv⟩ := limit hx
  have ht : Step B (fun y : V 4 => y 0) x := .apply .id _
  have hf : Step B (fun y : V 4 => (τ.frame (y 0), sp y)) x :=
    (.prod (.of_jet (ht.run ((h.slots _).fst.mono_budget B.base_le))) (.map (spCLM 3) .id))
  exact (ht.prod (.of_jet (hf.run (.of_near (ha _ ho) (hw.prodMk hv))))).map
    (txCLE 3).toContinuousLinearMap

lemma forward (hx : Ev (x ∈ (stage τ M).domain)) : Step B (enter τ) x :=
  h.through (a := fun z => z.1.X z.2) (h.hall.sp_bound hx)
    (fun _ _ => Slot.cd_X contDiffAt_fst contDiffAt_snd)

lemma backward (hx : Ev (x ∈ gate τ M)) : Step B (leave τ) x :=
  h.through (a := fun z => z.1.inv z.2) (.of_le (.of_forall (norm_nonneg _))
    ((h.inside hx).mono fun h => h.le.trans (by norm_num)))
    (fun _ ho => Slot.cd_inv contDiffAt_fst contDiffAt_snd ho)

lemma unpull (hx : Ev (x ∈ gate τ M)) {a : Hy ℝ} {j : ℕ}
    (hf : JetAt B j a (pull τ f) (leave τ x)) :
    JetAt B j a f x :=
  ((h.backward hx).run_jet hf).congr (h.theatre.mono fun h =>
    Eventually.of_forall fun _ => congrArg f (h.back _).symm)

lemma load (hf : WSmooth B (gate τ M) A f) :
    WSmooth B (stage τ M).domain A (pull τ f) :=
  fun _ hx => (h.forward hx).run (hf _ ((h.theatre.and hx).mono fun h => h.1.sent h.2))

end Daylight

/-- Same germ near red. -/
def Shared (τ : Hy (Take θ)) (M : Mold) (f g : Hy (V 4 → E)) :=
  ∀ x : Hy (V 4), Ev (x ∈ gate τ M) → Red τ x → Ev (f =ᶠ[𝓝 x] g)

lemma Daylight.smooth (h : Daylight s τ M γ) (hf : Shore B τ M A f)
    (hg : WSmooth B (stage τ M).domain A (pull τ g)) (he : Shared τ M f g) :
    WSmooth B (gate τ M) A f := by
  intro x hx
  by_cases hr : Red τ x
  · exact fun j => (h.unpull hx (hg _ (h.catch hx hr) j)).congr (he x hx hr)
  · exact hf x hx hr

/-! ## Two notions of wedge regularity (intrinsic and aligned) -/

structure Airwave (B : Budget) (τ : Hy (Take θ)) (M : Mold) (A : Hy (ℝ → ℝ)) (b : Hy ℝ)
    (f : Hy (V 4 → E)) : Prop where
  shore : Shore B τ M A f
  core : WField B (stage τ M) A b (pull τ f)

variable {b : Hy ℝ}

namespace Airwave

omit [Engine] [Gear.Climate] [Tracks]

lemma add (hf : Airwave B τ M A b f) (hg : Airwave B τ M A b g) :
    Airwave B τ M A b (f + g) :=
  ⟨hf.shore.add hg.shore, hf.core.add hg.core⟩

end Airwave

namespace Daylight

variable (h : Daylight s τ M γ)
include h

lemma wave (hf : WSmooth B (gate τ M) A f) : Airwave B τ M A b f :=
  ⟨.of_smooth hf, (h.load hf).field⟩

lemma wave_all (hf : WSmooth B univ A f) : Airwave B τ M A b f :=
  h.wave (hf.restrict (.of_forall (fun _ => trivial)))

lemma mono (hf : Airwave B τ M A b f) {b' : Hy ℝ} (hle : Ev (b' ≤ b)) :
    Airwave B τ M A b' f :=
  ⟨hf.shore, hf.core.mono_b h.hall hle⟩

lemma low (hf : Airwave B τ M A b f) (k : ℕ) (hk : Ev (↑k ≤ b))
    (x : Hy (V 4)) (hx : Ev (x ∈ gate τ M)) :
    JetAt B k (A (x 0)) f x := by
  by_cases hr : Red τ x
  · exact h.unpull hx (hf.core.jet h.hall k hk _ (h.catch hx hr))
  · exact hf.shore x hx hr k

lemma dial (hx : Ev (x ∈ (stage τ M).band)) :
    ‖sp x‖ ^ (θ.a + 1) ≲ (stage τ M).ρ (sp x) := by
  have q := scale_band h.hall hx
  refine (span_control (S := stage τ M) (h.on.mono fun h => h.reg.bright.valid) q.ne
    (h.hall.sp_bound (hx.mono fun h => h.1))).trans ?_
  have hv : |sp x 0| ≲ (stage τ M).ρ (sp x) := by
    have he : Ev (|sp x 0| ≤ (stage τ M).ρ (sp x) * max (M.hi + 2) (-M.lo)) := by
      filter_upwards [h.hall.valid, hx] with _ hs hx
      simpa using! hs.abs_band hx 0
    refine .trans (.of_le (.of_forall (abs_nonneg _)) he) ?_
    simpa using (Bound.refl ((stage τ M).ρ (sp x))).mul (Bound.const (max (M.hi + 2) (-M.lo)))
  refine .trans (.of_le (.of_forall (span_nonneg ..)) ?_) (hv.add .rfl)
  exact q.pos.mono fun h => max_le (le_add_of_nonneg_right h.le)
    (le_add_of_nonneg_left (abs_nonneg _))

/-- Pay high derivative costs at any scale d dominated by radius
(the latter condition only needed on band near red). -/
lemma dial_down (hf : Airwave B τ M A b f) (hx : Ev (x ∈ gate τ M))
    (j k : ℕ) (hk : Ev (↑k ≤ b))
    {d : Hy ℝ} (hd : Ev (0 < d)) (hl : d ≲ 1)
    (hr : Red τ x → Ev (leave τ x ∈ (stage τ M).band) →
      d ≲ (stage τ M).ρ (sp (leave τ x))) :
    JetAt B j (A (x 0) / d ^ (j - k)) f x := by
  have sw : A (x 0) ≲[B] A (x 0) / d ^ (j - k) := by
    simpa using Concert.descend (B := B) .rfl (.of_forall one_pos)
      (.const k) hl hd j k (.of_forall le_rfl) (A (x 0))
  by_cases hn : Red τ x
  · have hy := h.catch hx hn
    apply h.unpull hx
    rcases domain_cases hy with l | r
    · exact (hf.core.lower h.hall _ l j).mono sw
    · have hs := scale_band h.hall r
      obtain ⟨_, hsmooth, hpure⟩ := hf.core.mono_b h.hall hk
      have low := (hsmooth _ hy j).mono sw
      have hi := (hpure.band.jet h.hall j _ r).mono (Concert.descend hs.limited hs.pos
        (.const _) (hr hn r) hd j k (.of_forall le_rfl) _)
      have e := hi.add low
      simpa only [Pi.sub_apply, sub_add_cancel] using! e
  · exact (hf.shore x hx hn j).mono sw

lemma dial_away (hf : Airwave B τ M A b f) (hb : Ev (0 ≤ b)) (j : ℕ)
    (hx : Ev (x ∈ gate τ M))
    {d : Hy ℝ} (hd : Ev (0 < d)) (hle : d ≲ ‖sp (leave τ x)‖) :
    JetAt B j (A (x 0) / d ^ ((θ.a + 1) * j)) f x := by
  simpa only [pow_mul, Nat.sub_zero] using h.dial_down hf hx j 0 (by simpa using hb)
    (hd.mono fun h => pow_pos h (θ.a + 1)) (by simpa using (hle.trans (h.loc hx)).pow (θ.a + 1))
    (fun _ hr => (hle.pow _).trans (h.dial hr))

lemma away (hf : Airwave B τ M A b f) (hb : Ev (0 ≤ b)) : Away B τ M A f where
  coord j x hx := by
    simpa only [leave_sp] using h.dial_away hf hb j hx ((h.limb hx).mono norm_pos_iff.mpr) .rfl
  phys j x hx := h.dial_away hf hb j hx (by
    filter_upwards [h.limb hx, h.theatre] with _ hn ht
    apply norm_pos_iff.mpr
    intro he
    apply hn
    have e : x = enter τ (tx (x 0) 0) := by
      simpa [Input.tip, Slot.pt, enter, chart] using! sub_eq_zero.mp he
    rw [e, ht.out, sp_tx]) (h.dist hx)

/-- In particular d the low dip scale, by `duck`. -/
lemma crude (hf : Airwave B τ M A b f) (j k : ℕ) (hk : Ev (↑k ≤ b))
    (d : Hy ℝ) (hd : Ev (d ∈ Ioc 0 M.d₀)) (x : Hy (V 4)) (hx : Ev (x ∈ Global.low τ M d)) :
    JetAt B j (A (x 0) / d ^ (j - k)) f x := by
  have hxg := (h.theatre.and hx).mono fun h => h.1.high _ (h.1.low _ h.2)
  have hp := hd.mono fun h => h.1
  refine h.dial_down hf hxg j k hk hp (Concert.bound_scale hd) (fun hr hb =>
    .of_le (hp.mono le_of_lt) ?_)
  filter_upwards [h.theatre, hp, hx, hb, hr.lt_mul h.built.rad_pos, hr.lt_mul h.pos]
    with _ ht hp hx hb hm he
  rw [abs_norm, abs_one, mul_one, leave_sp] at hm he
  apply le_of_not_gt
  rw [leave_sp]
  exact fun h => hb.2 (ht.duck hp hx hm.le he.le h.le)

omit h [Engine] [Tracks] [Gear.Climate] in
lemma far_field {c : Hy Capsule} (hs : WValid c.S)
    (hf : WField B c.S A b f) (hb : Ev (0 ≤ b))
    (hx : Ev (x ∈ c.S.domain)) (hn : 1 ≲ ‖sp x‖) :
    AllJetAt B (A (x 0)) f x := by
  rcases domain_cases hx with l | r
  · exact hf.lower hs x l
  · intro j
    have hp := scale_band hs r
    let d : Beat (X := ℝ) .base univ c := ⟨0, x, hs, zero_mem, r⟩
    have hd : 1 ≲ c.S.ρ (sp x) := by
      refine Budget.bound_base.mp (by_contra fun i => near_zero_iff.mp ?_ hn)
      simpa using! (d.near i).norm
    have q := Concert.descend (B := B) hp.limited hp.pos (.const 0) hd
      (.of_forall one_pos) j 0 (by upar) (A (x 0))
    simp only [one_pow, div_one] at q
    exact ((hf.band hs hb).jet hs j x r).mono q

lemma far
    (hf : WField B (stage τ M) A b f) (hb : Ev (0 ≤ b))
    (hx : Ev (x ∈ (stage τ M).domain)) (hn : 1 ≲ ‖sp x‖) :
    AllJetAt B (A (x 0)) f x :=
  far_field h.hall hf hb hx hn

/-- Matching germs near red suffices to transfer core estimate. -/
lemma shares_wave
    (hf : Shore B τ M A f)
    (hg : WField B (stage τ M) A b (pull τ g))
    (hb : Ev (0 ≤ b))
    (he : Shared τ M f g) :
    Airwave B τ M A b f := by
  have hd : WSmooth B (stage τ M).domain A (pull τ f - pull τ g) := by
    intro x hx
    have hy := (h.theatre.and hx).mono fun h => h.1.sent h.2
    by_cases hr : Red τ (enter τ x)
    · refine AllJetAt.congr .zero ?_
      filter_upwards [he _ hy hr, h.theatre] with _ he ht
      exact (ht.enter_c.tendsto _).eventually (he.mono fun _ hg => sub_eq_zero.mpr hg)
    · refine ((h.forward hx).run (hf _ hy hr)).sub (h.far hg hb hx ?_)
      exact Bound.trans (not_not.mp hr) (.of_ev_eq (h.theatre.mono fun h => by rw [h.out]))
  exact ⟨hf, by simpa using hd.field.add hg⟩

/-- Paste a sector-pure field near red, retaining exact vanishing on a low dip. -/
lemma localize (hf : WPure B (stage τ M) A b (pull τ f)) (hb : Ev (0 ≤ b)) :
    ∃ u : Hy (V 4 → E), Shore B τ M A u ∧ Shared τ M u f ∧
      Ev (EqOn u 0 (Global.low τ M M.d₀)) := by
  let e := min h.width (min M.rad (min M.d₀ 1 / 2))
  have ep : 0 < e := lt_min h.pos (lt_min h.built.rad_pos (by
    have := h.built.pos
    positivity))
  obtain ⟨χ, hχ, hoff, hon⟩ := Correct.exists_cutoff e
  refine ⟨fun x => χ (sp (leave τ x)) • f x, ?_, ?_, ?_⟩
  · intro x hx hn
    rcases ev_or.mp (show Ev (e < ‖sp (leave τ x)‖ ∨ ‖sp (leave τ x)‖ ≤ e) from
      .of_forall (lt_or_ge ..)) with hm | hm
    · refine AllJetAt.congr .zero ?_
      filter_upwards [h.theatre, hm] with _ ht hm
      filter_upwards [((continuous_sp.comp ht.leave_c).norm.tendsto _).eventually (lt_mem_nhds hm)]
        with y hy
      simp [hoff _ (show e ≤ ‖sp (leave τ y)‖ from le_of_lt hy)]
    · have hy : Ev (leave τ x ∈ (stage τ M).domain) := by
        filter_upwards [h.theatre, hx, hm] with _ ht hx hm
        rw [leave_sp] at hm
        exact ht.caught hx (le_trans hm (min_le_left ..))
      obtain ⟨_, hw⟩ := limit (h.loc hx)
      have hj := ((h.backward (B := B) hx).map (spCLM 3)).run (.of_near hχ.contDiffAt hw)
      have hv := h.far hf.field hb hy (not_not.mp hn)
      simpa using! hj.smul (show AllJetAt B (A (x 0)) f x from
        fun k => h.unpull hx (hv k))
  · intro x _ hr
    have hx : Near (𝓝 0) (sp (leave τ x)) := by
      apply (Near.const _).trans_dist
      simpa using (near_zero_iff.mpr hr)
    filter_upwards [h.theatre, hx.ev (hon ep).eventuallyEq_nhds] with _ ht hm
    filter_upwards [((continuous_sp.comp ht.leave_c).tendsto x).eventually hm] with y hy
    rw [show χ (sp (leave τ y)) = 1 from hy, one_smul]
  · filter_upwards [h.theatre, hf.lower] with _ ht hl x hx
    rcases le_total e ‖sp (leave τ x)‖ with hr | hr
    · simp [hoff _ hr]
    · obtain ⟨hr, hw, hm⟩ : ‖τ.view.coord x‖ ≤ M.rad ∧ ‖τ.view.coord x‖ ≤ h.width ∧
          2 * ‖sp (leave τ x)‖ ≤ min M.d₀ 1 := by
        simp only [leave_sp, e, le_min_iff, le_div_iff₀' (by norm_num : (0 : ℝ) < 2)] at hr ⊢
        exact ⟨hr.2.1, hr.1, hr.2.2⟩
      have hs := span_small ht.valid.weights
        (by rw [leave_sp]; exact ht.notAxis (ht.high _ (ht.low _ hx)))
        (le_trans hm (min_le_right ..))
      have hlower := ht.duck ht.built.pos hx hr hw
      have hp : τ.view.ρ x ≤ M.d₀ := by
        refine le_trans ?_ (hs.trans (hm.trans (min_le_left ..)))
        unfold span; rw [leave_sp]; exact le_max_right ..
      have he : f (enter τ (leave τ x)) = 0 := hl (hlower hp)
      rw [ht.back] at he
      simp [he]

end Daylight

/-! ## Taking a local song on tour

`u₀` the primer, `ν` playback. The local song is
`u₀ + ν + (pure high tail)`, where we read purity through the core.
From this we build a model by a small sector cutoff. The global estimates
then give the corresponding decomposition of the true song.
-/

/-- Primer and playback estimates. -/
structure Prelude (B : Budget) (τ : Hy (Take θ)) (M : Mold) (A : Hy (ℝ → ℝ)) (b : Hy ℝ)
    (u ν u₀ : Hy Field) : Prop where
  smooth : WSmooth B univ A u₀.uncurry
  primer : Ev (EqOn u.uncurry u₀.uncurry (M.primerRegion τ))
  shore : Shore B τ M A ν.uncurry
  pure : WPure B (stage τ M) A b (pull τ ν.uncurry)
  low : Ev (↑(Global.floor θ) ≤ b)
  below : Ev (b ≤ θ.prominence + 1000)

abbrev tail (τ : Take θ) (u ν u₀ : FF) := pull τ (u - u₀ - ν)

structure Performance (B : Budget) (τ : Hy (Take θ)) (M : Mold) (A : Hy (ℝ → ℝ)) (b : Hy ℝ) (l : ℝ)
    (u ν u₀ : Hy Field) : Prop extends Prelude B τ M A b u ν u₀ where
  high : Ev (θ.prominence + 1000 ≤ l)
  voice : Shore B τ M A u.uncurry
  full : WPure B (stage τ M) A l (tail τ u.uncurry ν.uncurry u₀.uncurry)

variable {u ν u₀ : Hy Field} {l : ℝ}

lemma Prelude.lower (p : Prelude B τ M A b u ν u₀) (h : Concert s τ M γ) :
    Ev (EqOn (pull τ u.uncurry) (pull τ u₀.uncurry) (stage τ M).lower) :=
  (h.theatre.and p.primer).mono fun h _ hx => h.2 (h.1.mount hx)

omit [Engine] [Tracks] [Gear.Climate] in
lemma Prelude.play (p : Prelude B τ M A b u ν u₀) : Airwave B τ M A b ν.uncurry :=
  ⟨p.shore, p.pure.field⟩

lemma Performance.matches_primer (p : Performance B τ M A b l u ν u₀)
    (h : Concert s τ M γ) : PrimerMatch B τ M A u ν u₀ where
  smooth := p.smooth
  lower := (p.lower h).mono fun h => h.symm
  tail :=
    ((p.full.mono_b h.hall p.high).congr h.hall
      (.of_forall fun _ => sub_right_comm ..))

lemma Performance.sounds (p : Performance B τ M A b l u ν u₀)
    (h : Daylight s τ M γ)
    {q : Hy (ℝ → Cusp.Slots θ)} (hq : ∀ t : Hy ℝ, AllJetAt B (A t) q t) :
    Sounds B τ M A b u ν q := by
  have pm := p.matches_primer h.toConcert
  have hw := (pm.tail.field.add (h.wave_all p.smooth).core).congr h.hall
    (f' := pull τ (u.uncurry - ν.uncurry)) (.of_forall fun _ => (sub_add_cancel ..).symm)
  have high := Airwave.mk (p.voice.sub p.shore) hw
  have pos : Ev (0 ≤ b) := by upar [p.low]
  have both : Airwave B τ M A b u.uncurry := by
    simpa using (h.mono high p.below).add p.play
  exact ⟨hq, h.hall, h.away both pos, h.away p.play pos,
    h.low high _ (by upar), p.pure, hw, p.below, h.low p.play⟩

/-- Global regularity from a local song with smooth defect (`hdefect`
asks this already in a form stable under pasting away from red). -/
lemma Daylight.tour (h : Daylight s τ M γ)
    {F : Hy (Field → Field)} (hs : Global.Steps τ M A u ν F)
    (p : Prelude .base τ M A b u ν u₀)
    (hi : Ev (θ.prominence + 1000 ≤ l))
    {localSong : Hy FF}
    (htail : WPure .base (stage τ M) A l (tail τ localSong ν.uncurry u₀.uncurry))
    (hdefect : ∀ m : Hy Field,
      Shore .base τ M A m.uncurry → Shared τ M m.uncurry localSong →
        WSmooth .base (gate τ M) A (F m).uncurry) :
    Performance .base τ M A b l u ν u₀ := by
  have le : Ev (b ≤ l) := by upar [p.below, hi]
  have lag : WPure .base (stage τ M) A b (pull τ (localSong - u₀.uncurry)) :=
    (((htail.mono_b h.hall le).add p.pure).congr h.hall
      (.of_forall fun _ => (sub_add_cancel ..).symm))
  -- Localize the addition; form global model `m`.
  obtain ⟨r, hr, hrl, hr₀⟩ := h.localize lag (by upar [p.low])
  let m : Hy Field := Ground.curry (r + u₀.uncurry)
  have eq [UIdx] : m.uncurry = r + u₀.uncurry := by simp [m]
  have w := h.wave_all (b := l) p.smooth
  have sh : Shore .base τ M A m.uncurry := by
    simp only [eq]; exact hr.add w.shore
  have localEq : Shared τ M m.uncurry localSong := by
    intro x hx hn
    filter_upwards [hrl x hx hn] with _ he
    rw [eq]
    simpa using he.add (EventuallyEq.refl _ u₀.uncurry)
  -- Model tail retains weight `l` by matching near red.
  have pTail : Airwave .base τ M A l (m.uncurry - u₀.uncurry - ν.uncurry) :=
    h.shares_wave ((sh.sub w.shore).sub p.shore) htail.field (by upar [hi])
      (fun x hx hn => (localEq x hx hn).mono fun he => (he.sub .rfl).sub .rfl)
  have rem : Airwave .base τ M A l (m.uncurry - ν.uncurry) := by
    simpa only [sub_right_comm _ _ _, sub_add_cancel] using pTail.add w
  have both : Airwave .base τ M A b m.uncurry := by
    simpa using (h.mono rem le).add p.play
  have model : Global.Model τ M A u ν F m := by
    refine ⟨hdefect m sh localEq, ⟨_, ⟨h.built.pos, le_rfl⟩, ?_⟩, fun j =>
      h.crude both j _ p.low, h.low rem _ (by upar [hi, h.turf])⟩
    filter_upwards [p.primer, hr₀, h.theatre] with _ hp h₀ ht x hx
    simp only [eq, Pi.add_apply, h₀ hx, Pi.zero_apply, zero_add]
    exact hp (ht.low _ hx)
  -- Global step. Modulo smooth terms the true tail thus has the same weight.
  -- Exact purity follows from the vanishing below.
  have gain : Airwave .base τ M A l (u.uncurry - m.uncurry) := h.wave (hs.second model)
  have utail : Airwave .base τ M A l (u.uncurry - u₀.uncurry - ν.uncurry) := by
    simpa only [← add_sub_assoc, sub_add_cancel] using gain.add pTail
  refine ⟨p, hi, by simpa using gain.shore.add sh, utail.core.pure h.hall (.const _) ?_⟩
  filter_upwards [p.lower h.toConcert, p.pure.lower] with _ he hn x hx
  change pull τ u.uncurry x - pull τ u₀.uncurry x - pull τ ν.uncurry x = 0
  rw [he hx, hn hx, sub_self]; exact sub_zero _

/-! ## Recovering song bounds for general budgets

The two main regularization steps are available for the base budget.
For an arbitrary budget, put in the song with an enlarged amplitude;
take the factor larger than the entire budget, then use arbitrariness.
-/

namespace Pullback

omit [Engine] [Tracks] [Gear.Climate]
open SmoothBranching.Ultra.Budget

def Larger (B : Budget) (d : Hy ℝ) := Ev (0 < d) ∧ 1 ≺[B] d

lemma exists_larger (B : Budget) : ∃ d, Larger B d := by
  obtain ⟨d, hp, hd⟩ := B.proper'
  exact ⟨d, hp, fun h => hd (B.bound_one.mp h)⟩

lemma bound {x y : Hy ℝ} (h : ∀ d : Hy ℝ, Larger B d → x ≲[.base] d * y) :
    x ≲[B] y := by
  by_contra hn
  have hx := Budget.StrictBound.nz hn
  obtain ⟨f, hf⟩ := exists_larger B
  have hy := ((h f hf).nz hx).mono fun h => right_ne_zero_of_mul h
  let d : Hy ℝ := Real.sqrt (|x| / |y|)
  have dp := (hx.and hy).mono fun h => Real.sqrt_pos.mpr (div_pos
    (abs_pos.mpr h.1) (abs_pos.mpr h.2))
  have eq : Ev (|x| = |d * (d * y)|) := by
    filter_upwards [hy] with _ hy
    rw [← mul_assoc]
    unfold d
    rw [Real.mul_self_sqrt (by positivity), abs_mul,
      abs_of_nonneg (show 0 ≤ |x| / |y| by positivity), div_mul_cancel₀ _ (abs_ne_zero.mpr hy)]
  have big : 1 ≺[B] d := fun hd => hn (Budget.Bound.trans
    (.of_abs_le (eq.mono le_of_eq)) (hd.mul_left (hd.mul_left .rfl)))
  apply big
  refine Budget.Bound.cancel_right (z := d * y) ?_
    ((dp.and hy).mono fun h => mul_ne_zero h.1.ne' h.2)
  simp only [one_mul]
  exact .trans (.of_abs_le (eq.mono fun h => h.ge)) ((h d ⟨dp, big⟩).mono B.base_le)

lemma jet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : Hy X} {f : Hy (X → E)} {a : Hy ℝ}
    (h : ∀ d : Hy ℝ, Larger B d → AllJetAt .base (d * a) f x) :
    AllJetAt B a f x := by
  intro k
  obtain ⟨d, hd⟩ := exists_larger B
  exact ⟨(h d hd k).cd, bound fun d hd => (h d hd k).bound⟩

abbrev grow (d : ℝ) (A : ℝ → ℝ) := fun t => d * A t

lemma smooth {D : Hy (Set (V 4))}
    (h : ∀ d : Hy ℝ, Larger B d → WSmooth .base D (grow d A) f) :
    WSmooth B D A f :=
  fun x hx => jet fun _ hd => h _ hd x hx

lemma pure {S : Hy Sector}
    (h : ∀ d : Hy ℝ, Larger B d → WPure .base S (grow d A) b f) :
    WPure B S A b f := by
  obtain ⟨d, hd⟩ := exists_larger B
  exact ⟨fun x hx => jet fun _ hd => by simpa only [grow, mul_assoc] using (h _ hd).band x hx,
    (h d hd).lower⟩

lemma shore
    (h : ∀ d : Hy ℝ, Larger B d → Shore .base τ M (grow d A) f) :
    Shore B τ M A f :=
  fun x hx hn => jet fun _ hd => h _ hd x hx hn

lemma performance
    (h : ∀ d : Hy ℝ, Larger B d → Performance .base τ M (grow d A) b l u ν u₀) :
    Performance B τ M A b l u ν u₀ := by
  obtain ⟨d, hd⟩ := exists_larger B
  exact { (h d hd) with
    smooth := smooth fun _ hd => (h _ hd).smooth
    shore := shore fun _ hd => (h _ hd).shore
    pure := pure fun _ hd => (h _ hd).pure
    voice := shore fun _ hd => (h _ hd).voice
    full := pure fun _ hd => (h _ hd).full }

end Pullback

end

/-!
# Smooth coefficients on the lower side

After the first global step (`Concert.steps`) we know smoothness on the dip
used by the primer. Here we:

* finish making the smooth auxiliary backgrounds (`Dressed`); the finite lens
  is untouched since it can be read using only the lower side (`Twin`);
* bootstrap slot smoothness by this substitution; realize the Stagecraft
  hypotheses (`Setup`, `Setup.live`, etc.);
* similarly for variations (`Cue`);
* verify indicial gap via nearness of the lens to that of the reference,
  giving `Anchored`;
* finish the prerequisites for the second global step: `Prelude` bounds;
  matching of model residuals; choice of exponents. This reduces `SoloBase`
  (resp. `SoloPart`) to constructing a local model with smooth `riff` (resp.
  `riffD`).

`Abundance` will express success, meeting `PrimerAPI` and
`RegularityAPI`.
-/

open SmoothBranching.Extensions

open Stagecraft Branching.Stab SmoothBranching.Stab
open scoped Cusp.Fast

variable {θ : Turf}
local notation "FF" => V 4 → Ten ℝ
local notation "Field" => Ground (Ten ℝ)

lemma levels (h : θ.Valid) :
    2 ≤ depth θ ∧ depth θ ≤ focus θ ∧ focus θ + 1 ≤ buffer θ ∧
    buffer θ < Global.floor θ ∧ buffer θ < θ.xt / 20 ∧ Global.floor θ < θ.S - 100 := by
  unfold depth focus buffer N Global.floor Turf.xt
  upar at h.tower

/-- The finite reads are unchanged substituting first for second. -/
structure Twin (i j : Input θ) (a : ℝ → V 4) : Prop where
  valid : θ.Valid
  r : i.r = j.r
  q : i.q = j.q
  jet (t) : EqJet (buffer θ) i.g j.g (a t)

namespace Twin

variable {i j v w : Input θ} (h : Twin i j j.tip) (hv : Twin v w j.tip)
include h

lemma tip : i.tip = j.tip := by unfold Input.tip Input.frame; rw [h.q]

lemma lens {n} (hn : n ≤ focus θ) : i.lens n = j.lens n := by
  funext t
  have := levels h.valid
  unfold Input.lens; rw [h.r, h.q, h.tip, ((h.jet t).of_le (show n ≤ buffer θ by omega)).jar_eq]

lemma view : i.view = j.view := by
  funext t
  rw [← Input.view_lens (n := focus θ), h.lens le_rfl, Input.view_lens]

include hv in
lemma dlens {n} (hn : n ≤ focus θ) : i.dlens v n = j.dlens w n := by
  funext t
  have := levels h.valid
  simp only [Input.dlens, Input.frame, hv.r, hv.q, h.tip,
    ((h.jet t).of_le (show n + 1 ≤ buffer θ by omega)).jar_eq,
    ((hv.jet t).of_le (show n ≤ buffer θ by omega)).jar_eq]

include hv in
lemma dview : i.dview v = j.dview w := by
  funext t
  have := levels h.valid
  have e := (h.jet t).of_le (show focus θ + 1 ≤ buffer θ by omega)
  have f := (hv.jet t).of_le (show focus θ ≤ buffer θ by omega)
  rw [← Input.view_dlens (n := focus θ), h.dlens hv le_rfl, Input.view_dlens e.right f.right]
  · rw [h.tip]; exact e.left
  · rw [h.tip]; exact f.left

variable [Engine] {P cut : ℝ}

lemma play [EmitAPI] : i.play cut P = j.play cut P := by
  refine LinearMap.ext fun _ => ?_
  funext t x
  rw [EmitAPI.play, EmitAPI.play, h.view]

include hv in
lemma dplay [EmitAPI] (hp : 0 < P) (hw : j.Well cut univ) :
    i.dplay v cut P = j.dplay w cut P := by
  funext p dp t x
  rw [EmitAPI.dplay h.valid hp _ _ (by rw [h.view]; exact hw.view trivial),
    EmitAPI.dplay h.valid hp _ _ (hw.view trivial), h.dview hv, h.view]

variable [LocatorAPI]

lemma law (hj : j.Law univ) : i.Law univ := by
  intro t _
  rw [h.q, LocatorAPI.field, h.lens (levels h.valid).2.1, ← LocatorAPI.field]
  exact hj t trivial

include hv in
lemma dlaw (hj : j.DLaw w univ) : i.DLaw v univ := by
  intro t _
  have := levels h.valid
  have e := (hv.jet t).of_le (show depth θ ≤ buffer θ by omega)
  rw [hv.q, LocatorAPI.dfield (by rw [h.tip]; exact e.left),
    h.lens (by omega), h.dlens hv (by omega), ← LocatorAPI.dfield e.right]
  exact hj t trivial

end Twin

lemma enter_tip (τ : Take θ) (t) : enter τ (tx t 0) = τ.tip.tip t := by
  unfold enter chart; rw [sp_tx]; rfl

lemma often_lower {S : Sector} (h : S.Valid) {t : ℝ} (htm : t ∈ S.time) :
    ∃ᶠ y in 𝓝 (tx t (0 : V 3)), y ∈ S.lower := by
  have ht : ContinuousAt (fun d => tx t (tx d (0 : V 2))) 0 :=
    continuousAt_const.tx (continuousAt_id.tx continuousAt_const)
  have hl : Tendsto (fun d => tx t (tx d (0 : V 2))) (𝓝[<] 0) (𝓝 (tx t 0)) := by
    simpa [ContinuousWithinAt] using ht.continuousWithinAt (s := Iio 0)
  intro H
  obtain ⟨x, hx, hx'⟩ := ((hl.eventually H).and (Ioo_mem_nhdsLT h.bot_neg)).exists
  apply hx
  simpa [Sector.lower, Sector.lowerSpace, Sector.ρ, htm] using And.intro h.R_pos hx'

variable [Engine] [Gear.Climate] [Tracks]
variable {s : Show θ} {τ : Hy (Take θ)} {M : Mold} {γ : ℕ}
  {B : Budget} {A : Hy (ℝ → ℝ)} {z : Hy (Song θ)}

section
omit [Gear.Climate] [Tracks]
/-- Agreement below implies agreement of continuous jets on ray;
no high regularity of chart needed. -/
lemma Theatre.twin {τ : Take θ} {ε w : ℝ} (h : Theatre s τ M ε) (hw : |w| ≤ 2)
    {i j : Input θ} (hi : i.Class (buffer θ) univ) (hj : j.Class (buffer θ) univ)
    (hr : i.r = j.r) (hq : i.q = j.q) (hs : i.s = j.s)
    (he : EqOn (pull τ i.u.uncurry) (pull τ j.u.uncurry) (club τ M w).S.lower) :
    Twin i j τ.tip.tip := by
  refine ⟨h.on.valid, hr, hq, fun t => ?_⟩
  have hd : (club τ M w).S.Valid := h.fit.valid hw
  have hl := (hi.s.at (z := τ.tip.tip t) trivial).prodMk (hi.u.at trivial)
  have hr := (hj.s.at (z := τ.tip.tip t) trivial).prodMk (hj.u.at trivial)
  have ht : Tendsto (enter τ) (𝓝 (tx t 0)) (𝓝 (τ.tip.tip t)) :=
    enter_tip τ t ▸ h.enter_c.continuousAt
  refine ⟨hl, hr, fun k hk => ?_⟩
  have hk' : (k : ℕ∞ω) ≤ buffer θ := by exact_mod_cast hk
  apply tendsto_nhds_unique_of_frequently_eq ((hl.continuousAt_iteratedFDeriv hk').tendsto.comp ht)
    ((hr.continuousAt_iteratedFDeriv hk').tendsto.comp ht)
  refine (often_lower hd trivial).mono fun y hy => ?_
  have e : i.g =ᶠ[𝓝 (enter τ y)] j.g := by
    filter_upwards [h.leave_c.continuousAt (hd.isOpen_lower.mem_nhds (by rwa [h.out]))] with z hz
    simpa [Input.g, hs, pull, h.back] using he hz
  exact (e.iteratedFDeriv ℝ k).eq_of_nhds
end

/-! ## Dresses -/

abbrev seed (τ : Take θ) (M : Mold) := M.primer τ
abbrev sprout (τ : Take θ) (M : Mold) (z : Song θ) := M.primerSong τ z
abbrev radius (n : ℕ) := (n + 1 : ℝ)⁻¹

def FitDress (τ : Take θ) (M : Mold) (n : ℕ) :=
  Roomy (radius n) (M.primerRegion τ) ∧
  ∀ x ∈ M.primerRegion τ, Ha.Safe n (τ.u.uncurry x)

structure Costume (s : Show θ) (τ : Take θ) (M : Mold) (ε : ℝ) : Prop
    extends Theatre s τ M ε where
  dress : FitDress τ M (M.primerIndex τ)

omit [Engine] [Tracks] [Gear.Climate] in
lemma dressed (τ : Take θ) (M : Mold) (f : Field) : (M.primerDress τ f).uncurry =
    dress (radius (M.primerIndex τ)) τ.P (M.primerRegion τ) f.uncurry :=
  Ground.uncurry_curry _

namespace Costume

omit [Tracks] [Gear.Climate]
variable {τ : Take θ} {ε : ℝ} (h : Costume s τ M ε)
include h

lemma echo_set : Function.Periodic (· ∈ M.primerRegion τ) (tx τ.P 0) := by
  intro x
  have f : M.f (x + tx τ.P 0) = M.f x := by rw [h.period]; exact h.built.periodic x
  have e : τ.view.coord (x + tx τ.P 0) = τ.view.coord x := by
    simp [Take.view, View.slot, sp_add, h.on.period_slots _]
  simp [Mold.primerRegion, Mold.dip, Mold.region, Mold.cap, View.v, Wedge.View.ρ, e, f]

variable [MoldStencilAPI]

lemma stats : dresser.Stats (radius (M.primerIndex τ)) τ.P (M.primerRegion τ) (Ten ℝ) :=
  h.dress.1.dress_stats (by unfold radius; positivity) h.on.pos

lemma per (f : Field) : (M.primerDress τ f).Per univ := fun t _ => h.stats.per _ t

lemma dress_eqOn (f : Field) :
    EqOn f.uncurry (M.primerDress τ f).uncurry (M.primerRegion τ) := by
  rw [dressed]
  exact (h.stats.eqOn _).symm

lemma echo (f : Field) (t : ℝ) : M.primerDress τ f (t + τ.P) =
    M.primerDress τ (fun z => f (z + τ.P)) t := by
  funext x
  change Wedge.dress _ _ _ _ (tx (t + τ.P) x) = Wedge.dress _ _ _ _ (tx t x)
  rw [show tx (t + τ.P) x = _ from (add_zero x ▸ tx_add t τ.P x 0)]
  refine (h.stats.echo h.echo_set f.uncurry _).trans ?_
  simp [Ground.uncurry, sp_add]
  rfl

lemma periodic : (seed τ M).Periodic τ.P := by
  refine ⟨h.on.periodic.s, fun t => ?_, h.on.periodic.q⟩
  funext x
  change Ha.clipValue _ (M.primerDress τ τ.u _ _) = _
  rw [h.echo, show (fun z => τ.u (z + τ.P)) = τ.u from funext h.on.period]; rfl

lemma base [Ha.ClipAPI] :
    EqOn τ.u.uncurry (seed τ M).u.uncurry (M.primerRegion τ) := by
  intro x hx
  change _ = Ha.clipValue _ ((M.primerDress τ _).uncurry x)
  rw [← h.dress_eqOn τ.u hx]
  exact ((Ha.ClipAPI.clips _).eq _ (h.dress.2 x hx)).symm

lemma ready [Ha.ClipAPI] [EmitAPI] [LocatorAPI]
    (hi : (seed τ M).u.Class (buffer θ) univ) :
    PrimerStats τ M ∧ Twin (seed τ M) τ.tip τ.tip.tip := by
  have hlow : (seed τ M).Class (buffer θ) univ := ⟨h.on.reg.base.s, hi⟩
  have ht := h.twin level hlow h.on.reg.base rfl rfl rfl
    (fun _ hx => (h.base (h.mount hx)).symm)
  have well : (seed τ M).Well τ.cut univ :=
    ⟨⟨h.on.reg.bright, h.on.reg.ok, fun _ _ => (Ha.ClipAPI.clips _).good _⟩,
      h.on.reg.pos, h.on.reg.small⟩
  have reg : (seed τ M).Reg τ.cut univ := ⟨well, hlow⟩
  have := levels h.on.valid
  have motion : (seed τ M).Motion univ :=
    ⟨reg.baseReg, ht.law h.on.law, h.on.slots.of_le (by omega)⟩
  refine ⟨⟨well, motion, h.periodic, ht.lens le_rfl, ht.play, ?_, fun _ => h.per _, h.echo⟩, ht⟩
  exact fun t ht x k => congrArg (Ha.clipValue _) (h.per τ.u t ht x k)

lemma readyD {z : Song θ} (hv : (sprout τ M z).u.Class (buffer θ) univ)
    (hu : z.u.Class (buffer θ) univ) :
    Twin (sprout τ M z) (songTip z) τ.tip.tip :=
  h.twin level ⟨.zero, hv⟩ ⟨.zero, hu⟩ rfl rfl rfl
    (fun _ hx => (h.dress_eqOn z.u (h.mount hx)).symm)

end Costume

namespace Concert

variable (h : Concert s τ M γ)
include h

variable [Ha.ClipAPI]

/-- Uniform room and safety → primer extension index is standard. -/
lemma dressed_up :
    Ev (Costume s τ M h.width) ∧ ∃ n : ℕ, Ev (M.primerIndex τ = n) := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt h.pos
  let n := m + γ
  have hl : radius n ≤ h.width := by
    unfold radius; rw [← one_div]
    refine le_trans (one_div_le_one_div_of_le ?_ ?_) hm.le
    · positivity
    · simp [n]
  have he : Ev (Costume s τ M h.width ∧ M.primerIndex τ ≤ n) := by
    filter_upwards [h.theatre, h.backdrop.safe.2] with _ h safe
    have hf : n ∈ {n : ℕ | FitDress τ M n} :=
      ⟨h.roomyHigh.mono hl, fun _ hx => Ha.ClipAPI.safe_mono
        (safe _ _ (h.ki (h.high M.d₀ hx))) (by omega)⟩
    exact ⟨⟨h, Nat.sInf_mem ⟨n, hf⟩⟩, Nat.sInf_le hf⟩
  exact ⟨he.left, std_zero_iff.mp ((Std.const n).of_le he.right)⟩

lemma costume : Ev (Costume s τ M h.width) := h.dressed_up.1

variable [MoldStencilAPI]

/-- Global smoothing step 1 → smooth primer before safety clip. -/
lemma make {u : Hy Field} (hu : Global.First τ M A u) (ha : Steady A) :
    WSmooth .base univ A (M.primerDress τ u).uncurry := by
  intro x _ k
  obtain ⟨n, hn⟩ := h.dressed_up.2
  have hr : Ev (Roomy (radius n) (M.primerRegion τ)) :=
    (h.costume.and hn).mono fun h => h.2 ▸ h.1.dress.1
  refine (jet_dress (by unfold radius; positivity) zero_lt_one (h.on.mono fun h => h.one)
    hr (f := u.uncurry) ?_).congr ?_
  · intro y hy
    refine (hu M.d₀ ⟨h.built.pos, le_rfl⟩ _ hy.left _).mono
      (Budget.bound_base.mpr <| ha.ratio (y 0) (x 0) ?_)
    exact .of_abs_le (hy.right.mono fun h => by simpa using h.le)
  · filter_upwards [hn] with _ hn
    rw [dressed, hn]

end Concert

structure Dressed (s : Show θ) (τ : Hy (Take θ)) (M : Mold) (γ : ℕ) : Prop
    extends Concert s τ M γ where
  smooth : WSmooth .base univ 1 (seed τ M).u.uncurry
  primer : Ev (EqOn τ.u.uncurry (seed τ M).u.uncurry (M.primerRegion τ))
  stats : Ev (PrimerStats τ M)
  twin : Ev (Twin (seed τ M) τ.tip τ.tip.tip)
  safety : ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ x ∈ K, Reduced.Good x) ∧
    Ev (∀ t x, (seed τ M).u t x ∈ K)

omit [Engine] [Gear.Climate] [Tracks] in
lemma packed {f : Hy FF} (hf : WSmooth .base univ 1 f) :
    ∃ K : Set (Ten ℝ), IsCompact K ∧ Ev (∀ x, f x ∈ K) := by
  obtain ⟨C, hC, _, he⟩ := Budget.base.uniform (fun _ : V 4 => True) (fun x => ‖f x‖) (fun _ => 1)
    (fun x _ => (hf x (.of_forall trivial)).val)
  obtain ⟨R, _, hR⟩ := hC
  refine ⟨_, isCompact_closedBall 0 R, ?_⟩
  filter_upwards [he, hR] with _ h r x
  simpa using ((h x trivial).trans (by simpa using (le_abs_self C).trans (by simpa using r)) : _ ≤ R)

omit [Engine] [Gear.Climate] [Tracks] in
lemma classy {u : Hy Field} (hf : WSmooth B univ A u.uncurry) (k : ℕ) :
    Ev (u.Class k univ) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun _ => ev_forall.mpr fun _ => hf.cd k _ (.of_forall trivial)

/-- Safe smooth auxiliary background, with finite lens properties. -/
lemma Concert.dressed [Ha.ClipAPI] [MoldStencilAPI] [EmitAPI] [TransportAPI] [FlashAPI] [LocatorAPI]
    (h : Concert s τ M γ) : Dressed s τ M γ := by
  have hf := h.make h.steps.first Steady.one
  obtain ⟨K, hK, he⟩ := packed hf
  obtain ⟨n, hn⟩ := h.dressed_up.2
  have clip := Ha.ClipAPI.clips n
  have hu : WSmooth .base univ 1 (seed τ M).u.uncurry := by
    intro x hx
    refine ((hf x hx).comp_left (.of_compact hK (fun _ _ => clip.cd.contDiffAt)
      (he.mono fun h => h _))).congr ?_
    filter_upwards [hn] with _ hn
    rw [← hn]
    exact .rfl
  have hr := (h.costume.and (classy hu (buffer θ))).mono fun h => h.1.ready h.2
  refine ⟨h, hu, h.costume.mono (fun h => h.base), hr.left, hr.right,
    _, hK.image clip.cd.continuous, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact clip.good _
  · filter_upwards [hn, he] with _ hn he t x
    rw [← hn]
    exact mem_image_of_mem _ (by simpa [Ground.uncurry] using he (tx t x))

/-! ## Bootstrapping the slots -/

open Shell
local notation "Pack" => Capsule.Packet θ
local notation "Tape" => ℤ → Page

abbrev host (τ : Take θ) (M : Mold) (p : Tape) : Pack := ⟨seed τ M, p⟩
abbrev part (v : Input θ) (dp : Tape) : Pack := ⟨v, dp⟩
abbrev lead (τ : Take θ) (M : Mold) := host τ M (mainTape τ)

variable {t : Hy ℝ} {k : ℕ}

omit [Engine] [Gear.Climate] [Tracks] in
lemma raise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q g : Hy (ℝ → E)} {a : Hy ℝ}
    (hq : JetAt B k a q t) (hg : JetAt B k a g t) (he : Ev (∀ x, HasDerivAt q (g x) x)) :
    JetAt B (k + 1) a q t :=
  (hg.map (ContinuousLinearMap.smulRightL ℝ ℝ E 1)).of_hasFDerivAt hq.val
    (he.mono fun h => .of_forall fun x => h x)

namespace Dressed

variable (h : Dressed s τ M γ)
include h

lemma loft_seed (p : Hy Tape) {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    Loft univ (club τ M w) (still (host τ M p)) :=
  { h.loft p hw with
    well := h.stats.mono fun h _ _ => h.well
    safe := by
      intro _ _ _ _
      obtain ⟨K, hK, hg, he⟩ := h.safety
      refine (hK.exists_near (he.mono fun h => h _ _)).imp fun _ h => ⟨h.2, hg _ h.1⟩ }

lemma coefficients (y : Hy (V 4)) : AllJetAt .base 1 (seed τ M).g y :=
  (h.backdrop.settings y (.of_forall trivial)).prodMk (h.smooth y (.of_forall trivial))

lemma lens (hq : JetAt .base k 1 τ.slots t) (n : ℕ) :
    JetAt .base k 1 ((seed τ M).lens n) t :=
  lens_jet hq (h.coefficients _) (Budget.bound_base.mpr (limited h.rates)) n

lemma start (t : Hy ℝ) : JetAt .base 0 1 τ.slots t :=
  (h.backdrop.slotJets t).of_le (.of_forall (Nat.zero_le _))

variable [LocatorAPI]

lemma cooking (t : Hy ℝ) : AllJetAt .base 1 cook ((seed τ M).lens (depth θ) t) := by
  obtain ⟨w, hw⟩ := limit <| Budget.bound_base.mp (h.lens (h.start t) (depth θ)).val
  refine .of_near (LocatorAPI.smooth h.valid ?_) hw
  refine (h.loft_seed 0 (.of_forall level)).near_eye zero_mem (t := t) ?_
  apply (hw.map_nhds Lens.viewL.continuous.continuousAt).congr
  exact .of_forall (Input.view_lens _)

/-- Bootstrap slots: RHS uses lens on smooth auxiliary background. -/
lemma sunrise : Daylight s τ M γ :=
  ⟨h.toConcert, fun t k => by
    induction k with
    | zero => exact h.start t
    | succ k ih =>
      refine raise ih ((h.lens ih (depth θ)).comp_left (h.cooking t k) (.const _)) ?_
      exact h.stats.mono fun h x => by rw [← LocatorAPI.field]; exact h.motion.law x trivial⟩

end Dressed

/-- The smooth data with slot estimates and an anchor (verified separately). -/
structure Setup (s : Show θ) (τ : Hy (Take θ)) (M : Mold) (γ : ℕ) : Prop
    extends Dressed s τ M γ, Daylight s τ M γ where
  anchor : Anchored (seed τ M)

namespace Setup

variable (h : Setup s τ M γ)
include h
variable {w : Hy ℝ} {p : Hy Tape}

lemma booth (p : Hy Tape) (hw : Ev (|w| ≤ 2)) :
    Booth univ (club τ M w) (still (host τ M p)) where
  toLoft := h.loft_seed p hw
  stem_j := .of_const h.smooth
  settings := .of_const h.backdrop.settings
  slots _ _ t := jet_const_family _ (h.slots t)

omit h [Engine] [Gear.Climate] [Tracks] in
lemma region : ParamRegion (X := ℝ) B univ := by
  refine ⟨.of_forall isOpen_univ, fun x hx =>
    ⟨hx, fun _ _ _ => ⟨x, ?_, ?_⟩⟩⟩
  · exact .of_abs_le (.of_forall (by simp))
  · exact fun _ _ => .of_forall trivial

/-- Stagecraft applies; smooth background with arbitrary admissible tape. -/
lemma live (hw : Ev (|w| ≤ 2)) (hp : Taped B τ.rates M.lo 1 p) :
    LiveSet B univ (club τ M w) (still (host τ M p)) :=
  ⟨⟨h.booth p hw, region, free hp⟩, h.stats.mono fun h _ _ => h.motion.law⟩

lemma live_lead (B : Budget) (hw : Ev (|w| ≤ 2)) :
    LiveSet B univ (club τ M w) (still (lead τ M)) :=
  h.live hw (h.tape.weaken B.base_le)

lemma house :
    LiveSet .base univ (club τ M 2) (still (lead τ M)) :=
  h.live_lead _ (.of_forall level)

end Setup

/-- A second player prepared to vary the smooth data. -/
structure Cue (B : Budget) (τ : Hy (Take θ)) (M : Mold) (z : Hy (Song θ)) (A : Hy (ℝ → ℝ)) : Prop
    extends WInput B τ M.lo z A where
  smooth : WSmooth B univ A (sprout τ M z).u.uncurry
  slots (t : Hy ℝ) : AllJetAt B (A t) z.slots t
  primer : Ev (EqOn z.u.uncurry (sprout τ M z).u.uncurry (M.primerRegion τ))
  twin : Ev (Twin (sprout τ M z) (songTip z) τ.tip.tip)
  stats : Ev (PrimerSongStats τ M z)

omit [Engine] [Gear.Climate] [Tracks] in
lemma scroll {v : Hy (Input θ)}
    (ha : Steady A)
    (hu : WSmooth B univ A v.u.uncurry) (hs : Ev (v.s = 0))
    (hq : ∀ t : Hy ℝ, AllJetAt B (A t) v.q t)
    (hr : ∀ t : Hy ℝ, ‖v.r‖ ≲[B] A t) (dp : Hy Tape) :
    Scroll B univ A (still (part v dp)) where
  steady := ha
  stem_j := .of_const hu
  settings := hs.mono fun h _ _ => h
  slots _ _ _ := jet_const_family _ (hq _)
  rates _ _ _ := .const (hr _)

omit [Gear.Climate] in
lemma Cue.scroll (hz : Cue B τ M z A) (dp : Hy Tape) :
    Scroll B univ A (still (part (sprout τ M z) dp)) :=
  Recital.scroll hz.breath.toSteady hz.smooth (.of_forall rfl) hz.slots hz.rates dp

abbrev solo (τ : Take θ) (M : Mold) (z : Song θ) := part (sprout τ M z) z.tape

namespace Setup

variable (h : Setup s τ M γ)
include h

lemma live_song (hz : Cue B τ M z A) (w : Hy ℝ) :
    LivePart B univ (club τ M w) A θ.B (still (lead τ M)) (still (solo τ M z)) :=
  ⟨⟨hz.scroll _, h.fund_song w hz.toWInput,
    .of_forall ⟨Nat.cast_nonneg _, le_rfl⟩, .inr (by upar [h.turf])⟩,
    hz.stats.mono fun h _ _ => h.motion.dlaw⟩

variable [LocatorAPI]

lemma sing_slots (hz : WInput .base τ M.lo z A)
    (hu : WSmooth .base univ A (sprout τ M z).u.uncurry)
    (ht : Ev (Twin (sprout τ M z) (songTip z) τ.tip.tip))
    (hd : Ev ((seed τ M).DLaw (sprout τ M z) univ))
    (t : Hy ℝ) :
    AllJetAt .base (A t) z.slots t := by
  have hv : AllJetAt .base (A t) (sprout τ M z).g ((seed τ M).tip t) :=
    AllJetAt.zero.prodMk (hu ((seed τ M).tip t) (.of_forall trivial))
  intro k
  induction k with
  | zero => exact ((h.curtain hz).slotJets t).of_le (.of_forall (Nat.zero_le _))
  | succ k ih =>
    have hq := h.slots t k
    have hdv := dlens_jet hq (h.coefficients _) ih hv (hz.rates t) (depth θ)
    have he := ((h.lens hq (depth θ)).comp_left ((h.cooking t).fderiv k)
      (.const _)).clm_apply hdv (.const _)
    simp only [one_mul] at he
    refine raise ih he ?_
    have := levels h.valid
    filter_upwards [ht, hd] with _ ht hd x
    rw [← LocatorAPI.dfield]
    · exact hd x trivial
    · exact ((ht.jet x).of_le (show depth θ ≤ buffer θ by omega)).left

variable [EmitAPI] [TransportAPI] [FlashAPI] [MoldStencilAPI] [Ha.ClipAPI]

lemma cue_small (hz : WInput .base τ M.lo z A) : Cue .base τ M z A := by
  have hu := h.make (h.stepsD hz).first hz.breath.toSteady
  have hv := h.curtain hz
  have := levels h.valid
  have hl : Ev (z.u.Class (buffer θ) univ) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun _ => ev_forall.mpr fun _ =>
    ((hv.fieldJets _).of_le (.of_forall (by omega))).cd
  have ht : Ev (Twin (sprout τ M z) (songTip z) τ.tip.tip) := by
    filter_upwards [h.costume, classy hu (buffer θ), hl] with _ h hv hl
    exact h.readyD hv hl
  have hd := (h.twin.and (ht.and hv.law)).mono fun h => h.1.dlaw h.2.1 h.2.2
  have hq := h.sing_slots hz hu ht hd
  have hs := scroll (v := sprout τ M z) hz.breath.toSteady hu (.of_forall rfl) hq hz.rates z.tape
  have hm := Booth.dmotion (g := still (lead τ M)) zero_mem hs hd
  refine ⟨hz, hu, hq, h.costume.mono (fun h => h.dress_eqOn _), ht, ?_⟩
  filter_upwards [h.twin, ht, hm, h.on] with _ h ht hm hon
  exact ⟨hm, h.dlens ht le_rfl, h.dplay ht hon.pos hon.reg.toWell⟩

lemma cue (hz : WInput B τ M.lo z A) : Cue B τ M z A := by
  have hu (d) (hd : Pullback.Larger B d) := h.cue_small (hz.enlarge hd.1 hd.2)
  obtain ⟨d, hd⟩ := Pullback.exists_larger B
  have hs := hu d hd
  exact ⟨hz, Pullback.smooth fun d hd => (hu d hd).smooth,
    fun t => Pullback.jet fun d hd => (hu d hd).slots t, hs.primer, hs.twin, hs.stats⟩

end Setup

namespace Concert

variable (h : Concert s τ M γ)
include h

/-! ## Anchor via lens persistence -/

lemma tiny_aux (y : Hy (V 4)) : ∃ c : Hy ℝ, c ≺₀[.base] 1 ∧
    JetAt .base (focus θ) c (τ.tip.g - s.tip.g) y := by
  have := levels h.valid
  obtain ⟨a, ha, hj⟩ := h.near.u_diff.iso_jet_lt_rel (j := focus θ) (.of_forall (by omega))
  have hw := (gbound_pi_iff (.of_forall fun _ => Ground.Iso_valid)).mp h.near.setup.wires 0
  obtain ⟨b, hb, hk⟩ := hw.iso_jet_lt_rel (j := focus θ) (.of_forall (by omega))
  rcases Budget.base.total a b with he | he
  · exact ⟨b, hb, (hk y).fst.prodMk ((hj y).mono he)⟩
  · exact ⟨a, ha, ((hk y).fst.mono he).prodMk (hj y)⟩

omit h [Engine] [Tracks] [Gear.Climate] in
lemma near_zero {E : Type} [NormedAddCommGroup E] {z : Hy E} {c : Hy ℝ} (hc : c ≺₀[.base] 1)
    (hz : ‖z‖ ≲[.base] c) : Near (𝓝 0) z := by
  rw [near_nhds_iff]
  simpa using little_one_iff.mp (Budget.little_base.mp (GRel.pre hz hc))

lemma ref_g (y : V 4) : ContDiffAt ℝ (focus θ) s.tip.g y := by
  have := levels h.valid
  have hj := h.base_on.reg.base.of_le (k' := focus θ) (by omega)
  exact (hj.s.at trivial).prodMk (hj.u.at trivial)

lemma near_jar {x : Hy (V 4)} {y : V 4} (hx : Near (𝓝 y) x) :
    Near (𝓝 (jar (focus θ) s.tip.g y)) (jar (focus θ) τ.tip.g x) := by
  obtain ⟨c, hc, hj⟩ := h.tiny_aux x
  have hk : JetAt .base 0 c (jar (focus θ) (τ.tip.g - s.tip.g)) x := by
    refine .pi fun i => JetAt.pds _ (hj.of_le (.of_forall ?_))
    simpa using Taylor.mem_through.mp i.property
  have hr := hx.map_nhds (Jar.cd (n := focus θ) (m := 0) (by simpa using h.ref_g y)).continuousAt
  have hn := (near_zero hc hk.val).add hr
  rw [zero_add] at hn
  apply hn.congr
  filter_upwards [hj.cd] with _ hj
  rw [← Jar.jar_add hj (h.ref_g x)]
  simp

lemma at_time {y : ℝ} (ht : Near (𝓝 y) t) :
    ‖τ.tip.lens (focus θ) t - s.tip.lens (focus θ) t‖ ≺₀ 1 := by
  have hq := h.base_on.slots y trivial
  have slot : Near (𝓝 (s.slots y)) (s.slots t) := ht.map_nhds hq.continuousAt
  have ns : Near (𝓝 (s.slots y)) (τ.slots t) := by
    have := Take.monitor_levels h.valid
    obtain ⟨a, ha, hj⟩ := h.near.slots_diff.cube_jet_lt_rel (j := 0) (.of_forall (by omega))
    simpa using (near_zero ha (hj t).val).add slot
  have pt : Near (𝓝 (s.tip.tip y)) (τ.tip.tip t) :=
    (ns.fst.prodMk ht).map_nhds
      (Slot.cd_pt (k := 0) contDiffAt_fst contDiffAt_snd).continuousAt
  have ne : Near (𝓝 (s.tip.lens (focus θ) y)) (τ.tip.lens (focus θ) t) :=
    h.rates.prodMk (ns.prodMk (h.near_jar pt))
  have cr : ContinuousAt (s.tip.lens (focus θ)) y :=
    (Input.cd_lens (k := 0) (by simpa using h.ref_g _) (hq.of_le (by simp))).continuousAt
  apply little_one_iff.mpr
  apply near_zero_iff.mp
  simpa only [sub_self, norm_zero] using (ne.sub (ht.map_nhds cr)).norm

end Concert

/-- Lens stays close even for unbounded time, since it's exactly periodic. -/
lemma Dressed.setup [LocatorAPI] (h : Dressed s τ M γ) : Setup s τ M γ := by
  refine { h, h.sunrise with anchor := ?_ }
  have hon := h.base_on
  have := levels h.valid
  refine ⟨s.tip,
    ⟨hon.reg.baseReg, hon.law, hon.slots.of_le (by omega)⟩,
    ⟨_, hon.pos, hon.periodic, hon.damped⟩,
    fun t _ => ?_⟩
  have he : Ev (∃ y ∈ Icc 0 (0 + s.P),
      ‖(seed τ M).lens (focus θ) t - s.tip.lens (focus θ) t‖ =
        ‖τ.tip.lens (focus θ) y - s.tip.lens (focus θ) y‖) := by
    filter_upwards [h.stats, h.on, h.near.period] with _ st on eqn
    have hp := on.periodic.lens (focus θ)
    rw [eqn] at hp
    obtain ⟨y, hy, e⟩ := (hp.sub (hon.periodic.lens _)).exists_mem_Ico hon.pos t 0
    exact ⟨y, Ico_subset_Icc_self hy, by unfold seed; rw [st.lens]; exact congrArg norm e⟩
  obtain ⟨y, hy⟩ := ev_exists.mp he
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_near hy.left
  intro C hC
  filter_upwards [hy.right, h.at_time hx hC] with _ e h using e.symm ▸ h

/-! ## The first pure terms -/

abbrev note (τ : Take θ) (M : Mold) : FF := (club τ M 2).cusp (lead τ M)
abbrev answer (τ : Take θ) (M : Mold) (r : Pack) : FF := (club τ M 2).dcusp (lead τ M) r

omit [Gear.Climate] in
lemma Cue.answer_eq (hz : Cue B τ M z A) :
    Ev (answer τ M (solo τ M z) = (songCusp τ z).uncurry) := by
  filter_upwards [hz.stats] with _ h
  unfold songCusp; rw [← h.dplay]

omit [Engine] [Tracks] [Gear.Climate] in
lemma not_red {x : Hy (V 4)} (hr : ¬Red τ x) :
    1 ≲[B] ‖sp (leave τ x)‖ :=
  (Budget.bound_base.mpr (not_not.mp hr)).mono B.base_le

namespace Setup

variable (h : Setup s τ M γ)
include h

lemma note_eq : Ev (note τ M = τ.cusp.uncurry) := by
  filter_upwards [h.stats] with _ h
  unfold Take.cusp; rw [← h.play]

variable [EmitAPI] [TransportAPI] [FlashAPI]

lemma prelude :
    Prelude .base τ M 1 τ.rates.m τ.u τ.cusp (seed τ M).u where
  smooth := h.smooth
  primer := h.primer
  shore x hx hr := by
    have hj : AllJetAt .base 1 (note τ M) x :=
      jet_slice (h.house.air.away zero_mem (h.inside hx) (not_red hr))
    exact hj.congr (h.note_eq.mono fun e => e.symm.eventuallyEq)
  pure := by
    refine (h.house.sound_pure.slice zero_mem).congr h.hall ?_
    filter_upwards [h.note_eq] with _ e; rw [← e]; exact eqOn_refl _ _
  low := by upar [h.turf]
  below := by upar [h.turf]

lemma heard {l : Hy ℝ} {r : Hy Pack} {a : Hy FF} (he : Ev (answer τ M r = a))
    (hr : Stagecraft.Part B univ (club τ M 2) A l (still r)) :
    Shore B τ M A a ∧ WPure B (stage τ M) A θ.underfoot (pull τ a) := by
  have hg := h.live_lead B (.of_forall level)
  have hl := hr.loss.mono fun h => h.2
  constructor
  · intro x hx hf
    have hj : AllJetAt B (A (x 0)) (answer τ M r) x :=
      jet_slice (hg.air.away_d zero_mem (hg.wind hr) (by upar [hl, h.turf]) (h.inside hx)
        (not_red hf))
    exact hj.congr (he.mono fun e => e.symm.eventuallyEq)
  · have ha : WPure B (stage τ M) A (τ.rates.m - l - 1) (pull τ (answer τ M r)) :=
      (hg.echo_pure hr).slice zero_mem
    refine (ha.mono_b h.hall (by upar [hl, h.turf])).congr h.hall ?_
    filter_upwards [he] with _ e; rw [e]; exact eqOn_refl _ _

lemma prelude_song (hz : Cue B τ M z A) :
    Prelude B τ M A θ.underfoot z.u (songCusp τ z) (sprout τ M z).u := by
  have ha := h.heard hz.answer_eq (h.live_song hz 2).toPart
  exact ⟨hz.smooth, hz.primer, ha.1, ha.2, by upar [h.turf], by upar [h.turf]⟩

end Setup

/-! ## Model residual

Although it's only the *difference* between two fields that matters, the global
step accepts a smooth defect on the full gate. We use the smooth clipped residual
in making a local model and pasting it as in `Daylight.tour`.
-/

abbrev mic (γ : ℕ) := (Ha.clip γ).form.resid
abbrev channel (e : V 4 → Reduced.Param) (u : FF) := fun y => (e y, j2 u y)

def shout (γ : ℕ) (e : V 4 → Reduced.Param) (u : FF) : FF :=
  mic γ ∘ channel e u

def whisper (γ : ℕ) (e de : V 4 → Reduced.Param) (u v : FF) : FF :=
  fun y => fderiv ℝ (mic γ) (channel e u y) (channel de v y)

abbrev dry (γ : ℕ) (τ : Take θ) := shout γ τ.tip.env
abbrev dryD (γ : ℕ) (τ : Take θ) := whisper γ τ.tip.env 0

variable {x : Hy (V 4)} {a : Hy ℝ}
section
omit [Engine] [Gear.Climate] [Tracks]

lemma jetJ2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (hf : AllJetAt B a f x) :
    AllJetAt B a (j2 f) x :=
  jet_slice (Ledger.Full.j2 (f := still f) (jet_const_family (0 : Hy ℝ) hf))

variable {e de : Hy (V 4 → Reduced.Param)} {u v : Hy FF}
variable [Ha.ClipAPI]

lemma jet_mic (he : AllJetAt .base 1 e x) (hu : AllJetAt .base 1 u x) :
    AllJetAt .base 1 (mic γ) (channel e u x) := by
  obtain ⟨w, hw⟩ := limit <| Budget.bound_base.mp (he.prodMk (jetJ2 hu)).val
  exact .of_near (Ha.ClipAPI.resid_cd γ).contDiffAt hw

lemma jet_shout (he : AllJetAt .base 1 e x) (hu : AllJetAt .base 1 u x) :
    AllJetAt .base 1 (shout γ e u) x :=
  (he.prodMk (jetJ2 hu)).comp_left (jet_mic he hu)

lemma jet_whisper (he : AllJetAt .base 1 e x) (hu : AllJetAt .base 1 u x)
    (hd : AllJetAt .base a de x) (hv : AllJetAt .base a v x) :
    AllJetAt .base a (whisper γ e de u v) x := by
  have hh := (he.prodMk (jetJ2 hu)).comp_left (jet_mic (γ := γ) he hu).fderiv
  simpa only [one_mul] using! hh.clm_apply (hd.prodMk (jetJ2 hv))

end

/-- Environment from actual solution, not just tip settings. -/
abbrev wet (τ : Take θ) := (τ.scene.env τ.u).uncurry
abbrev wetD (τ : Take θ) (z : Song θ) := (τ.scene.denv τ.u z.u).uncurry

section
omit [Engine] [Tracks] [Gear.Climate]
variable (τ : Take θ) (z : Song θ) (m : Field)

lemma joint (y : V 4) : m.j2 (y 0) (sp y) = j2 m.uncurry y := by
  simp [Ground.j2, Ground.j1, j2, j1]
  rfl

lemma residual : (Global.residual τ γ m).uncurry = shout γ (wet τ) m.uncurry := by
  funext y; unfold Global.residual Ground.uncurry
  beta_reduce; rw [joint]; rfl

lemma dresidual : (Global.dresidual τ γ z m).uncurry =
    whisper γ (wet τ) (wetD τ z) τ.u.uncurry m.uncurry := by
  funext y; unfold Global.dresidual Ground.uncurry Ha.Scene.state Ha.Doctrine.state
  beta_reduce; rw [joint, joint]; rfl
end

namespace Concert

variable (h : Concert s τ M γ)
include h

lemma env : WSmooth .base univ 1 τ.tip.env := fun y _ =>
  ((jetJ2 (h.backdrop.settings y (.of_forall trivial))).fst).prodMk
    (.const (Budget.base.of_bound (.const _)))

lemma hood (hr : Red τ x) :
    Ev (∀ᶠ y in 𝓝 x, sp y ∈ τ.tip.footprint τ.cut (y 0)) := by
  filter_upwards [h.theatre, h.near.cut,
    (near_zero_iff.mpr hr).ev (gt_mem_nhds h.base_on.reg.pos)]
    with _ h hc hx
  have hs : ContinuousAt (fun y => ‖sp (leave τ y)‖) x := h.leave_c.continuousAt.sp.norm
  filter_upwards [hs.eventually (gt_mem_nhds hx)] with y hy
  exact h.hood (by rw [hc, ← leave_sp]; exact hy.le)

lemma flashed (hr : Red τ x) : Ev (wet τ =ᶠ[𝓝 x] τ.tip.env) := by
  filter_upwards [h.backdrop.footprint, h.hood hr] with _ hf he
  exact he.mono fun y hy => hf y hy

lemma flashedD (hz : WInput .base τ M.lo z A) (hr : Red τ x) : Ev (wetD τ z =ᶠ[𝓝 x] 0) := by
  filter_upwards [(h.curtain hz).footprint, h.hood hr] with _ hf he
  exact he.mono fun y hy => hf y hy

end Concert

namespace Daylight

variable (h : Daylight s τ M γ) [Ha.ClipAPI]
include h

/-- Verify `tour` defect condition given aligned smoothness of defect with tip settings. -/
lemma glue {u : Hy FF}
    (hu : WSmooth .base (stage τ M).domain 1 (pull τ (dry γ τ u)))
    (m : Hy Field) (hm : Shore .base τ M 1 m.uncurry) (he : Shared τ M m.uncurry u) :
    WSmooth .base (gate τ M) 1 (Global.residual τ γ m).uncurry := by
  simp only [residual]
  refine h.smooth (fun x hx hn =>
    jet_shout (h.backdrop.env x (.of_forall trivial)) (hm x hx hn)) hu ?_
  intro x hx hr
  filter_upwards [h.flashed hr, he x hx hr] with _ hf he
  filter_upwards [hf, eventually_eventually_nhds.mpr he] with y hy hm
  exact congrArg (mic γ) (Prod.ext hy (j2_congr hm))

lemma glueD (hz : WInput .base τ M.lo z A) (ht : Shore .base τ M 1 τ.u.uncurry)
    {v : Hy FF} (hv : WSmooth .base (stage τ M).domain A (pull τ (dryD γ τ τ.u.uncurry v)))
    (m : Hy Field) (hm : Shore .base τ M A m.uncurry) (he : Shared τ M m.uncurry v) :
    WSmooth .base (gate τ M) A (Global.dresidual τ γ z m).uncurry := by
  simp only [dresidual]
  refine h.smooth (fun x hx hn =>
    jet_whisper (h.backdrop.env x (.of_forall trivial)) (ht x hx hn)
      ((h.curtain hz).denv _ (.of_forall trivial)) (hm x hx hn)) hv ?_
  intro x hx hr
  filter_upwards [h.flashed hr, h.flashedD hz hr, he x hx hr] with _ hf hd he
  filter_upwards [hf, hd, eventually_eventually_nhds.mpr he] with y hy hd hm
  unfold dryD whisper channel
  rw [hy, hd, j2_congr hm]

end Daylight

abbrev floorSound (τ : Take θ) (M : Mold) : FF := (seed τ M).u.uncurry
/-- Add to stem: playback and aligned tail. -/
abbrev line (τ : Take θ) (g ν f : FF) := g + ν + f ∘ leave τ
abbrev sing (τ : Take θ) (M : Mold) := line τ (floorSound τ M) (note τ M)
abbrev acc (τ : Take θ) (M : Mold) (r : Pack) := line τ r.stem (answer τ M r)

/-- Clipped near-ray base error. -/
def riff (τ : Take θ) (M : Mold) (γ : ℕ) (f : FF) :=
  pull τ (dry γ τ (sing τ M f)) - pull τ (dry γ τ (floorSound τ M))

/-- Clipped near-ray variation error. -/
def riffD (τ : Take θ) (M : Mold) (γ : ℕ) (r : Pack) (f k : FF) :=
  pull τ (dryD γ τ (sing τ M f) (acc τ M r k)) -
    pull τ (dryD γ τ (floorSound τ M) r.stem)

namespace Theatre

omit [Tracks] [Gear.Climate]
variable {τ : Take θ} {ε : ℝ} (h : Theatre s τ M ε)
include h

lemma strip (g ν f : FF) : tail τ (line τ g ν f) ν g = f := by
  funext x
  simp only [tail, pull, line, Function.comp_apply, Pi.sub_apply, Pi.add_apply, h.out]
  abel

lemma put (u ν g : FF) : line τ g ν (tail τ u ν g) = u := by
  funext y
  simp only [tail, pull, line, Function.comp_apply, Pi.sub_apply, Pi.add_apply, h.back]
  abel

end Theatre

namespace Setup

variable (h : Setup s τ M γ)
include h

lemma load_all {u : Hy FF} (hu : WSmooth B univ A u)
    {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    WSmooth B (club τ M w).S.domain A (pull τ u) := by
  have hs := h.load (fun x _ => hu x (.of_forall trivial))
  intro x hx
  refine hs x ?_
  filter_upwards [hx, hw, h.theatre] with _ hx hw h
  exact M.core_subset h.valid.weights (le_trans (le_abs_self _) hw) hx

variable [Ha.ClipAPI]
lemma floor_low :
    WSmooth .base (stage τ M).domain 1 (pull τ (dry γ τ (floorSound τ M))) :=
  h.load_all (fun x hx => jet_shout (h.env _ hx) (h.smooth x hx)) (.of_forall level)

lemma floor_lowD {u : Hy FF} (hu : WSmooth .base univ A u)
    {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    WSmooth .base (club τ M w).S.domain A (pull τ (dryD γ τ (floorSound τ M) u)) :=
  h.load_all (fun x hx => jet_whisper (h.env _ hx) (h.smooth x hx) .zero (hu _ hx)) hw

end Setup

/-- Saved weights. Leave headroom at the base to seed the variation step. -/
abbrev high (θ : Turf) : ℝ := θ.prominence + 10000
abbrev mid (θ : Turf) : ℝ := θ.prominence + 2000
abbrev changeStep (θ : Turf) : ℝ := 0.44 * θ.α

abbrev SoloBase (τ : Hy (Take θ)) (M : Mold) :=
  Performance .base τ M 1 τ.rates.m (high θ) τ.u τ.cusp (seed τ M).u
abbrev SoloPart (B : Budget) (τ : Hy (Take θ)) (M : Mold) (z : Hy (Song θ)) (A : Hy (ℝ → ℝ)) :=
  Performance B τ M A θ.underfoot (mid θ) z.u (songCusp τ z) (sprout τ M z).u

/-- High-weight base tail of the actual field. -/
abbrev encore (τ : Take θ) (M : Mold) :=
  tail τ τ.u.uncurry τ.cusp.uncurry (floorSound τ M)

namespace Setup

variable (h : Setup s τ M γ)
include h

lemma play_encore : Ev (sing τ M (encore τ M) = τ.u.uncurry) := by
  filter_upwards [h.theatre, h.note_eq] with _ h he
  unfold sing encore
  rw [he, h.put]

variable [EmitAPI] [FlashAPI] [TransportAPI] [Ha.ClipAPI]

/-- Station regularity from tail with smooth residual. -/
lemma from_local {f : Hy FF}
    (hf : WPure .base (stage τ M) 1 (high θ) f)
    (hn : WSmooth .base (stage τ M).domain 1 (riff τ M γ f)) :
    SoloBase τ M := by
  have hu := hn.add h.floor_low
  unfold riff at hu
  simp only [sub_add_cancel] at hu
  refine h.tour h.steps h.prelude (by unfold high; upar) (hf.congr h.hall ?_) (h.glue hu)
  filter_upwards [h.theatre, h.note_eq] with _ h he
  unfold sing; rw [he, h.strip]
  exact eqOn_refl _ _

/-- Song: same, linearizing at *actual* base field. -/
lemma from_local_song (hb : SoloBase τ M) (hz : Cue .base τ M z A)
    {k : Hy FF}
    (hk : WPure .base (stage τ M) A (mid θ) k)
    (hn : WSmooth .base (stage τ M).domain A (riffD τ M γ (solo τ M z) (encore τ M) k)) :
    SoloPart .base τ M z A := by
  have hu := hn.add (h.floor_lowD (u := (solo τ M z).stem) hz.smooth (.of_forall level))
  unfold riffD at hu
  simp only [sub_add_cancel] at hu
  refine h.tour (h.stepsD hz.toWInput) (h.prelude_song hz) (by unfold mid; upar)
    (hk.congr h.hall ?_) (h.glueD hz.toWInput hb.voice (v := acc τ M (solo τ M z) k) ?_)
  · filter_upwards [h.theatre, hz.answer_eq] with _ h he
    unfold acc
    rw [he, h.strip]
    exact eqOn_refl _ _
  · intro x hx
    exact (hu x hx).congr (h.play_encore.mono fun e => by rw [e])

end Setup

namespace Setup

variable (h : Setup s τ M γ)
include h

variable [LocatorAPI] [AlignAPI]

lemma growth [TransportAPI] [LiftAPI] {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    Growth (club τ M w).S τ.rates.m (seed τ M).alc :=
  (h.live_lead .base hw).growth zero_mem h.anchor

variable [Reduced.ReducedAPI] [RollAPI]

lemma zoom {w : Hy ℝ} (hw : Ev (|w| ≤ 2)) :
    Zoom .base (club τ M w).S 1 (changeStep θ) (seed τ M).alc :=
  ((h.live_lead .base hw).good.out h.valid (h.sector w hw)).slice _ zero_mem

lemma gap [TransportAPI] [LiftAPI] [ZoomAPI] (ha : Breath τ.rates.κ A)
    {b : ℝ} (hb : (θ.S : ℝ) + 1 ≤ b) :
    InverseGap .base (stage τ M) (changeStep θ) (seed τ M).alc A b :=
  (h.growth (.of_forall level)).gap (h.zoom (.of_forall level)) (.of_forall rfl)
    ha.toSteady (.const b) ha.past (e := 0.1) (by norm_num)
    (by upar [h.turf, Ev.of_forall hb])

end Setup

/-- Regularity of station and songs. -/
structure Showcase (s : Show θ) (τ : Hy (Take θ)) (M : Mold) (γ : ℕ) : Prop
    extends Setup s τ M γ where
  solo : SoloBase τ M
  part {B : Budget} {z : Hy (Song θ)} {A : Hy (ℝ → ℝ)} :
    WInput B τ M.lo z A → Cue B τ M z A ∧ SoloPart B τ M z A

lemma Setup.showcase [EmitAPI] [TransportAPI] [FlashAPI] [MoldStencilAPI] [Ha.ClipAPI] [LocatorAPI]
    (h : Setup s τ M γ) (hb : SoloBase τ M)
    (hp : ∀ {z A}, Cue .base τ M z A → SoloPart .base τ M z A) :
    Showcase s τ M γ :=
  ⟨h, hb, fun hz => ⟨h.cue hz, Pullback.performance fun _ hd => hp (h.cue (hz.enlarge hd.1 hd.2))⟩⟩

def Abundance : Prop :=
  ∀ {θ : Turf} {s : Show θ} {τ : Hy (Take θ)} {M : Mold},
    Vocal s τ M → ∃ γ, Showcase s τ M γ

lemma Abundance.primer (ha : Abundance) : PrimerAPI where
  primed hv := by
    obtain ⟨_, h⟩ := ha hv
    refine ⟨h.stats, h.safety, h.solo.matches_primer h.toConcert, fun hz => ?_⟩
    obtain ⟨c, p⟩ := h.part hz
    exact ⟨c.stats, p.matches_primer h.toConcert⟩

lemma Abundance.regularity [Global.BaseAPI] (ha : Abundance) : RegularityAPI where
  sounds hv := by
    obtain ⟨_, h⟩ := ha hv
    exact h.solo.sounds h.toDaylight h.slots
  sounds_song hv _ _ _ hz := by
    obtain ⟨_, h⟩ := ha hv
    obtain ⟨c, p⟩ := h.part hz
    exact p.sounds h.toDaylight c.slots
  shift_slice := Global.BaseAPI.shift_slice
  env hv := by
    obtain ⟨_, h⟩ := ha hv
    exact h.backdrop.env
  denv hv _ _ _ hz := by
    obtain ⟨_, h⟩ := ha hv
    exact Pullback.smooth fun _ hd => (h.curtain (hz.enlarge hd.1 hd.2)).denv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Recital
