module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Channel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Beams
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelVolume
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.GateAlgebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.HorizontalLocalOperators
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.Integer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The program console

A shared preliminary to station slicing and pulse compilation.
Decision geometry, program rates, terminal taper and channel
wiring. The station-sliced channel is still a circuit: same
instantaneous transmissions, but situated in cleared geometry
and with a masking factor *at sending*, on all transmissions and
on all deliveries.

To relate it later to the smooth channel, we will compare along
chains of these operators across geometries.

-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

section DecisionGrid
/-! ## Decision clusters

Active: privileged neighborhood of decision times; the short
pulse slots will fit here in a strip with room for a guard.
-/

variable [p : Params]

variable {s t : 𝓡}

lemma Decision.sep (hs : Decision s) (ht : Decision t) (ne : s ≠ t) :
    ‖mesh‖ ≤ ‖s - t‖ := by
  obtain ⟨_, i, hi, _, rfl⟩ := hs
  obtain ⟨_, j, hj, _, rfl⟩ := ht
  rw [center, center, sub_sub_sub_cancel_left, ← mul_sub, add_sub_add_right_eq_sub, norm_mul]
  refine le_mul_of_one_le_right (norm_nonneg _) ?_
  exact one_le_norm_int (sub_mem hj hi) (sub_ne_zero.mpr fun e => ne (congrArg _ e.symm))

namespace Pulse

abbrev strip := Icc (hand 16) (finish - gap 611)

lemma strip_span : strip ⊆ span :=
  Icc_subset_Icc (hand_mono (by norm_num)) (sub_le_self _ (cpowN_pos _).le)

end Pulse

variable [HarmonicTransfer.FarApart]

lemma Decision.cluster (hs : Decision s) (h : ‖t - s‖ ≤ peak (-0.991)) :
    t ∈ Pulse.strip := by
  have l := col_lt margin_pos.le ((norm_sub_rev s t).trans_lt (h.trans_lt (by
    rw [norm_cpowN]
    tfast)))
  refine ⟨?_, ?_⟩
  · have e := hs.1
    rw [hand] at *
    linarith only [l, margin_pos, e]
  obtain ⟨_, i, _, hi, m⟩ := hs
  have d : 0 ≤ mesh / 6 := div_nonneg mesh_pos.le (by norm_num)
  have a : t - s < mesh / 6 := col_lt d (h.trans_lt (by
    rw [norm_div, norm_mesh, norm_ofNat_col]
    tfast))
  have b : gap 611 < mesh / 6 := col_lt d (by
    rw [norm_div, norm_mesh, norm_ofNat_col, norm_cpowN]
    tfast)
  rw [m, center] at a
  linarith only [a, b, mul_le_mul_of_nonneg_left (show 1 / 3 ≤ i + phase from
    phase_band.1.trans (le_add_of_nonneg_left hi)) mesh_pos.le]

lemma Decision.span (hs : Decision s) : s ∈ span :=
  Pulse.strip_span (hs.cluster (by rw [sub_self, norm_zero]; exact (Real.exp_pos _).le))

lemma Decision.active (hs : Decision s) (h : ‖t - s‖ ≤ peak (-0.991)) :
    Active t := by
  refine ⟨(hand_mono (by norm_num)).trans (hs.cluster h).1, ?_⟩
  obtain ⟨_, i, a, b, rfl⟩ := hs
  exact ⟨i, a, b, h⟩

namespace Pulse

lemma strip_timing : strip ⊆ Icc (hand 16) (finish - gap 612) :=
  Icc_subset_Icc_right (sub_le_sub_left
    (col_lt (cpowN_pos _).le (by rw [norm_cpowN, norm_cpowN]; tfast)).le _)

lemma strip_tail (hs : s ∈ strip) : s < finish - gap 680.9 :=
  hs.2.trans_lt (sub_lt_sub_left
    (col_lt (cpowN_pos _).le (by rw [norm_cpowN, norm_cpowN]; tfast)) _)

end Pulse
end DecisionGrid

lemma Channel.OK.gate_runs [Params] [Projection] [HarmonicTransfer.FarApart]
    {ι κ σ : Type} [Index ι] [Index κ] [Index σ] {C : Channel ι κ σ}
    {v : Venue} {w : View} (h : C.OK v) (hv : v.OK) (g : w.g.OK v.b)
    (dir : ∀ i, RegularOn (w.dir i) v.b.Ω) (i) :
    Kernel.Runs (w.g.shot (C.time i)) v.b.Ω (w.dir (C.src i)) (w.dir (C.dst i))
      (C.pre i) (C.post i) (C.axis i) (C.degree i) :=
  (g.shot (hv.span (h.decision i).span)).runs hv.board.openΩ (dir _) (dir _)
    ⟨(h.bill_pre.tab i).reg, v.Q, hv.law, hv.cover.trans hv.workspace, h.pre_support i⟩
    ⟨(h.bill_post.tab i).reg, v.Q, hv.law, hv.cover.trans hv.workspace, h.post_support i⟩ _ _

/-! ## Design rates -/

namespace Pulse

variable [Params]

/-- Pulse design rate. Horizontal bookkeeping here is cheaper than
on the final panel: it stays cheap even for the very short pulses,
since their slot times don't depend on space. -/
abbrev printRate (v : Venue) :=
  v.pose (cost 674) (cost 800.4) finalPace

/-- Program rate outside pulses. Same spatial fee as pulse rate,
temporal through graph pace. -/
abbrev baseRate (v : Venue) := v.pose (cost 674) (cost 800.4) graphPace

namespace Rates
variable [HarmonicTransfer.FarApart] {v : Venue}

lemma base : Channel.spec.Gives (baseRate v) :=
  Drum.Gives.design_pose le_rfl (by tfast) (fun _ => Subset.rfl)

lemma cloudy_base : (cloudy v).Gives (baseRate v) :=
  Drum.Gives.pose (by tfast) (by tfast) (fun _ => graphPace_subset)

lemma to_print : (baseRate v).Gives (printRate v) :=
  Drum.Gives.pose le_rfl le_rfl (fun _ => finalPace_subset)

lemma cloudy_print : (cloudy v).Gives (printRate v) :=
  Drum.Gives.pose (by tfast) (by tfast) (fun _ => finalPace_subset.trans graphPace_subset)

end Rates

lemma Rates.panel [HarmonicTransfer.FarApart] {v : Venue} :
    (printRate v).Gives (Panel.spec v) :=
  Drum.Gives.pose (by tfast) le_rfl (fun _ => Subset.rfl)

end Pulse

open Pulse

variable [Params] {v : Venue} {w : View} {r : Cut}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]
variable {T : FieldOn E → FieldOn F} {f : FieldOn E} {p : Event}

/-- Temporal support of a program implies a guard on any
retarded operator applied to it. -/
lemma Natural.because {a} (n : Natural v.b a T) (ha : a ∈ wide)
    (h : v.OK) (hp : p ∈ v.b.slab wide) (ne : T f p ≠ 0) :
    ∃ t ∈ uIcc a p.1, (t, p.2) ∈ v.b.slab wide ∧ f (t, p.2) ≠ 0 := by
  by_contra! w
  exact ne (n.zero_at (h.wide hp.1) hp.2 (fun _ ht =>
    w _ ht ⟨ordConnected_Icc.uIcc_subset ha hp.1 ht, hp.2⟩))

lemma after_start {x t s} (hx : start ≤ x) (hs : s ∈ uIcc start t) (e : x < s) :
    x < t :=
  (lt_max_iff.mp (e.trans_le hs.2)).resolve_left hx.not_gt

end

/-! ### Programming -/

section Programs
variable {d : Drum}

variable {ι κ σ : Type} [Index ι] [Index κ] [Index σ] {a : 𝓡} {M : ℝ}
  {j : ι → Station}

namespace ClearDay

variable [HarmonicTransfer.FarApart] (h : ClearDay v r)
include h

omit [HarmonicTransfer.FarApart] in
lemma board : v.b.OK := h.venue.board

omit [HarmonicTransfer.FarApart] in
lemma cmd (ha : a ∈ PressureLaw.wide) (e) :
    Natural v.b a (r.v.g.L.cmd a (r.v.dir e)) :=
  Performs.cmd.natural (z := (r.v.g.L, r.v.dir e)) h.venue.board (h.venue.wide ha) (h.basic e).reg

lemma script (ha : a ∈ PressureLaw.wide) (e) :
    Natural v.b a (r.v.g.L.script a (r.v.dir e)) :=
  Performs.script.natural (z := (r.v.g.L, r.v.dir e)) h.venue.board (h.venue.wide ha) (h.scene e).reg

lemma cmdTF (ha : a ∈ PressureLaw.wide) (e) :
    Natural v.b a (r.v.g.L.cmdTF a (r.v.dir e)) :=
  Performs.cmdTF.natural (z := (r.v.g.L, r.v.dir e)) h.venue.board (h.venue.wide ha) (h.scene e).reg

section

omit [HarmonicTransfer.FarApart]

lemma unscript (ha : a ∈ PressureLaw.wide) (e)
    {f} (p : RegularOn f v.b.dom) :
    EqOn (r.v.g.L.cmdTF a (r.v.dir e) (r.v.g.L.script a (r.v.dir e) f))
      (r.v.g.L.cmd a (r.v.dir e) f) v.b.dom :=
  h.vie.cmdTF_script h.venue.board (h.venue.wide ha) (h.tab_dir e).reg
    (fun _ hx => h.dir_ne e hx) p

lemma script_plane {p} (hp : p ∈ v.b.slab wide) (a e f) :
    let S := r.v.g.L.script a (r.v.dir e) f p
    STF S ∧ S *ᵥ r.v.g.L.direction (r.v.dir e) p = 0 :=
  Lantern.script_plane (h.vie.spot p ⟨h.venue.wide hp.1, hp.2⟩).lamp
    (h.horizontal e _ hp.2) (h.dir_ne e hp.2) a f

lemma bill_cmd (hd : d.OK v.b) (g : (cloudy v).Gives d)
    (ha : a ∈ d.span) (hj : Select j) {f} (p : Bill (d.box v.b) f M) :
    Bill (d.box v.b) (fun i => r.v.g.L.cmd a (r.v.dir (j i)) (f i))
      (cost 545 ^ 23 * M) :=
  Performs.cmd.bill (z := fun i => (r.v.g.L, r.v.dir (j i))) h.venue.board hd ha
    (one_le_cost _) ((hj.bill (fun e => Bill.const (h.basic e))).restrict g.box) p

end

lemma bill_script (hd : d.OK v.b) (g : (cloudy v).Gives d)
    (ha : a ∈ d.span) (hj : Select j) {f} (p : Bill (d.box v.b) f M) :
    Bill (d.box v.b) (fun i => r.v.g.L.script a (r.v.dir (j i)) (f i))
      (cost 545.1 ^ 16 * M) :=
  Performs.script.bill (z := fun i => (r.v.g.L, r.v.dir (j i))) h.venue.board hd ha
    (one_le_cost _) ((hj.bill (fun e => Bill.const (h.scene e))).restrict g.box) p

lemma bill_cmdTF (ha : a ∈ PressureLaw.wide) (hj : Select j)
    {f} (p : Bill ((baseRate v).box v.b) f M) :
    Bill ((baseRate v).box v.b) (fun i => r.v.g.L.cmdTF a (r.v.dir (j i)) (f i))
      (cost 545.1 ^ 12 * M) :=
  Performs.cmdTF.bill (z := fun i => (r.v.g.L, r.v.dir (j i))) h.venue.board h.venue.pose ha
    (one_le_cost _) ((hj.bill (fun e => Bill.const (h.scene e))).restrict Rates.cloudy_base.box) p

end ClearDay

namespace Channel
variable (C : Channel ι κ σ)

/-- Sending-end instrument. -/
def instrument (w : View) (i) :=
  w.g.L.cmd finish (w.dir (C.src i)) (C.sense i)

/-- Destination of the wire tapping to delivery k. -/
abbrev endStation (k) := C.dst (C.taps k)

namespace OK
variable {C} (ok : C.OK v) (h : ClearDay v r)
include ok

lemma end_var : Select C.endStation :=
  ok.dst_var.pull ok.taps_var

include h

lemma holds_deliver (k) : v.b.Holds v.R (C.deliver r.v k) :=
  (h.cmd start_wide (C.endStation k)).holds (ok.act_support k)

lemma reader_off {i} (hi : ¬ C.lower i ≤ 3) :
    EqOn (C.instrument r.v i) 0 (v.b.slab wide) :=
  fun _ hp => by
    by_contra ne
    obtain ⟨_, _, z, w⟩ := (h.cmd finish_wide _).because finish_wide h.venue hp ne
    exact hi (ok.reads i _ z w).1

lemma deliver_off {k} (hk : ¬ 5 ≤ C.upper (C.taps k)) :
    EqOn (C.deliver r.v k) 0 (v.b.slab wide) :=
  fun _ hp => by
    by_contra ne
    obtain ⟨_, _, z, w⟩ := (h.cmd start_wide _).because start_wide h.venue hp ne
    exact hk (ok.plays k _ z w).1

variable [HarmonicTransfer.FarApart]

lemma bill_instrument :
    Bill ((baseRate v).box v.b) (C.instrument r.v) (cost 674.1) :=
  (h.bill_cmd h.venue.pose Rates.cloudy_base finish_wide ok.src_var
    (ok.bill_sense.restrict Rates.base.box)).mono (by tfast)

lemma bill_deliver :
    Bill ((baseRate v).box v.b) (C.deliver r.v) (cost 674.1) :=
  (h.bill_cmd h.venue.pose Rates.cloudy_base start_wide ok.end_var
    (ok.bill_act.restrict Rates.base.box)).mono (by tfast)

end OK
end Channel
end Programs

/-! ## Taper

A very short terminal cutoff so actor supports end in time.
We taper at the plane-program level, then command reduction
continues; this distinction matters for actual guard intervals.
-/

namespace Taper

abbrev step := gap 680.9
def edge := finish - 2 * step
def cut (t) := 1 - cramp edge step t

lemma step_pos : 0 < step := cpowN_pos _

lemma full {t} (h : t ≤ edge) : cut t = 1 := by
  rw [cut, cramp.left step_pos h, sub_zero]

lemma early {t} (h : cut t ≠ 0) : t < finish - step := by
  by_contra! l
  rw [cut, cramp.right step_pos, sub_self] at h
  · exact h rfl
  rwa [edge, two_mul, ← sub_sub, sub_add_cancel]

lemma edge_left : edge < finish :=
  sub_lt_self _ (mul_pos zero_lt_two step_pos)

private lemma edge_hand : hand 14 < edge := by
  have b := (hand_bounds (x := 14) (by rw [norm_ofNat_col])).2
  have u : 2 * step < 1 / 2 := col_lt (by norm_num) (by
    rw [norm_mul, norm_div, norm_one, norm_ofNat_col, one_mul, div_one, norm_cpowN]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Params.B_pos _ _)))
  exact ((add_lt_add b u).trans
    (lt_trans (by norm_num) HarmonicTransfer.Slot.one_lt_last)) |> lt_sub_iff_add_lt.mpr

lemma starts : start < edge :=
  lt_trans (hand_strictMono (by norm_num)) edge_hand

lemma span : edge ∈ PressureLaw.span := ⟨starts.le, edge_left.le⟩

variable [HarmonicTransfer.FarApart]

lemma tab {v : Venue} :
    Tab ((baseRate v).box v.b) (fun p => cut p.1) 1 := by
  have a : finish - gap 611 < edge :=
    sub_lt_sub_left (col_lt (cpowN_pos _).le (by
      rw [norm_mul, norm_ofNat_col, one_mul, norm_cpowN, norm_cpowN]
      tfast)) _
  apply Tab.temporal ((RegularOn.const 1).sub
    ((cramp.reg edge step).mono (subset_univ _))) zero_le_one
  intro t _ _
  rcases lt_or_ge t edge with h | h
  · exact ((JetBound.const 1).mono norm_one.le).congr ((gt_mem_nhds h).mono (fun _ hw => full hw.le))
  have b : graphPace t ⊆ {x | ‖x‖ ≤ ‖step‖} := by
    rintro x (r | r | r)
    · exact False.elim (edge_hand.not_ge (h.trans r.1))
    · exact False.elim (a.not_ge (h.trans r.1))
    · exact le_trans r.2 (by rw [norm_cpowN]; tfast)
  exact ((JetBound.const 1).sub ((cramp.jetNorm le_rfl).mono_set b)).mono (max_le norm_one.le le_rfl)

end Taper

namespace Channel

variable {ι κ σ : Type} (C : Channel ι κ σ)

/-- Delivery-end script followed by a scalar temporal taper. -/
def finalScript (r : Cut) (k) (p : Event) :=
  Taper.cut p.1 • r.v.g.L.script start (r.v.dir (C.endStation k)) (C.act k) p

/-- Actual corresponding delivery tensor. -/
def tapered (r : Cut) (k) :=
  r.v.g.L.cmdTF start (r.v.dir (C.endStation k)) (C.finalScript r k)

namespace OK

variable [HarmonicTransfer.FarApart] [Index ι] [Index κ] [Index σ] {C}
  (ok : C.OK v) (h : ClearDay v r)
include ok h

lemma final_guard {k p} (hp : p ∈ v.b.slab wide) (ne : C.finalScript r k p ≠ 0) :
    5 ≤ C.upper (C.taps k) ∧ C.time (C.taps k) + gap 686 < p.1 ∧
      p.1 < finish - gap 680.9 := by
  rw [finalScript, smul_ne_zero_iff] at ne
  obtain ⟨s, hs, z, w⟩ := (h.script start_wide _).because start_wide h.venue hp ne.2
  obtain ⟨l, g⟩ := ok.plays k (s, p.2) z w
  exact ⟨l, after_start (le_add_of_le_of_nonneg (ok.decision _).span.1 (cpowN_pos _).le)
    hs g, Taper.early ne.1⟩

lemma tapered_off {k} (hk : ¬ 5 ≤ C.upper (C.taps k)) :
    EqOn (C.tapered r k) 0 (v.b.slab wide) := by
  intro p hp
  by_contra ne
  obtain ⟨_, _, z, w⟩ := (h.cmdTF start_wide _).because start_wide h.venue hp ne
  exact hk (ok.final_guard h z w).1

lemma tapered_early {t} (ht : t ∈ v.b.U) (le : t ≤ Taper.edge) {x}
    (hx : x ∈ v.b.Ω) (k) :
    C.tapered r k (t, x) = C.deliver r.v k (t, x) := by
  refine Eq.trans ?_ (h.unscript start_wide (C.endStation k) (ok.bill_act.tab k).reg ⟨ht, hx⟩)
  refine (h.cmdTF start_wide _).eq ht hx (fun s hs => ?_)
  rw [finalScript, Taper.full (hs.2.trans (max_le Taper.starts.le le)), one_smul]

lemma holds_final (k) : v.b.Holds v.R (C.finalScript r k) :=
  ((h.script start_wide (C.endStation k)).holds (ok.act_support k)).smul (fun p => Taper.cut p.1)

lemma holds_tapered (k) : v.b.Holds v.R (C.tapered r k) :=
  (h.cmdTF start_wide (C.endStation k)).holds (ok.holds_final h k)

lemma bill_final : Bill ((baseRate v).box v.b) (C.finalScript r) (cost 674.1) := by
  have w := h.bill_script h.venue.pose Rates.cloudy_base start_wide ok.end_var
    (ok.bill_act.restrict Rates.base.box)
  exact ((Bill.const Taper.tab).smul w).mono (by tfast)

lemma bill_tapered : Bill ((baseRate v).box v.b) (C.tapered r) (cost 674.2) :=
  (h.bill_cmdTF start_wide ok.end_var
    (ok.bill_final h)).mono (by tfast)

end OK
end Channel

/-! ## Routing in the cleared channel -/

variable {ι κ σ : Type} [Index ι] [Index κ] [Index σ] {y : FieldOn AsymptoticVector3}

/-! ### Readings -/

namespace Vie

/-- At finish: the sensor reading. -/
def monitor (g : Vie) (y : FieldOn AsymptoticVector3) (W : FieldOn AsymptoticMatrix3) :=
  integrate start (g.watch W y)

namespace OK

variable {g : Vie} (h : g.OK v.b) (hv : v.OK)
include h hv

lemma monitor (hy : RegularOn y v.b.dom) :
    Duct v.b (g.monitor y) :=
  (natural_integrate hv.board (hv.wide start_wide)).duct.comp
    (h.duct_watch_left hv.board hy)

lemma monitor_scale {W} (hy : RegularOn y v.b.dom)
    (hW : RegularOn W v.b.dom) (c : AsymptoticVector3 → 𝓡) :
    EqOn (g.monitor y (fun p => c p.2 • W p)) (fun p => c p.2 • g.monitor y W p) v.b.dom := by
  have e : g.watch (fun p => c p.2 • W p) y = fun p => c p.2 • g.watch W y p := by
    funext p
    have col (a : 𝓡) (M : AsymptoticMatrix3) (i) : (a • M).col i = a • M.col i := rfl
    simp only [Vie.watch, Shot.watch, slice, Matrix.smul_mul, col, smul_dotProduct, smul_add]
  unfold Vie.monitor
  rw [e]
  exact (natural_integrate hv.board (hv.wide start_wide)).scale
    ((h.duct_watch_left hv.board hy).reg hW) _

lemma store_listen {W : ι → FieldOn AsymptoticMatrix3}
    (hy : RegularOn y v.b.dom) (hW : Store v.b.dom W) :
    Store v.b.Ω (fun i => g.listen start finish (W i) y) :=
  ((h.monitor hv hy).store hW).atTime (.const finish) (fun _ => hv.wide finish_wide)

lemma listen_split {W} (hW : RegularOn W v.b.dom)
    {y' z : FieldOn AsymptoticVector3} (hy' : RegularOn y' v.b.dom) (hz : RegularOn z v.b.dom)
    (e : EqOn y (y' + z) v.b.dom) :
    EqOn (g.listen start finish W y)
      (g.listen start finish W y' + g.listen start finish W z) v.b.Ω := by
  have d := (natural_integrate hv.board (hv.wide start_wide)).duct.comp (h.duct_watch hv.board hW)
  intro x hx
  exact (d.congr e).trans (d.add hy' hz) (x := (finish, x)) ⟨hv.wide finish_wide, hx⟩

end OK
end Vie

namespace Channel

variable (C : Channel ι κ σ)

/-- Summands in the source's mixing total. -/
def splice (ret : ι → AsymptoticVector3 → 𝓡) (i j) (x) := C.mix i j x * ret j x

/-- Summands in the stress. -/
def sendOut (W : κ → FieldOn AsymptoticMatrix3) (ret : ι → AsymptoticVector3 → 𝓡) (k) (p : Event) :=
  ret (C.taps k) p.2 • W k p

/-- In the sliced channel:
actor masked at its station and tapered to get the tail guard. -/
def endDelivery (r : Cut) (k) (p : Event) :=
  r.mask (C.endStation k) p.2 • C.tapered r k p

def sliced (r : Cut) (ret : ι → AsymptoticVector3 → 𝓡) (p : Event) :=
  total fun k => C.sendOut (C.endDelivery r) ret k p

/-- Station mask on wire i's outgoing transmission. -/
def mask (r : Cut) (z : ι → AsymptoticVector3 → 𝓡) (i) (x) :=
  r.mask (C.src i) x * z i x

namespace OK

variable {C} (ok : C.OK v) {ret : ι → AsymptoticVector3 → 𝓡} {c : Contest σ}
include ok

lemma splice (hr : Store v.b.Ω ret) :
    Store v.b.Ω (Function.uncurry (C.splice ret)) :=
  ok.bill_mix.store.mul (hr.pull Change.id.snd)

lemma bill_external (hv : v.OK) (hc : c.OK) :
    Bill (spec.spatial v.b.Ω) (C.external c)
      (‖Index.size σ‖ * (cost 674 * (cost 675 * c.size))) :=
  (ok.bill_pin.mul ((Bill.varies hc.varies hc.signal).pull Change.id.snd)).total
    hv.board.openΩ.isOpen

lemma store_source (hv : v.OK) (hg : w.g.OK v.b) (hi : Store v.b.dom (C.instrument w))
    (hc : c.OK) (hy : RegularOn y v.b.dom) (hr : Store v.b.Ω ret) :
    Store v.b.Ω (C.source w c y ret) :=
  ((hg.store_listen hv hy hi).add (ok.bill_external hv hc).store).add
    ((ok.splice hr).total hv.board.openΩ.isOpen)

lemma store_sendOut {W} (hW : Store v.b.dom W) (hr : Store v.b.Ω ret) :
    Store v.b.dom (C.sendOut W ret) :=
  (hr.pull ok.taps_var).static.smul hW

variable (h : ClearDay v r)
include h

lemma store_mask {z} (hz : Store v.b.Ω z) : Store v.b.Ω (C.mask r z) :=
  (ok.src_var.store (fun i => Store.const (h.mask i).bill.reg)).mul hz

variable [HarmonicTransfer.FarApart]

lemma bill_end : Bill ((baseRate v).box v.b) (C.endDelivery r) (cost 674.3) :=
  (((ok.end_var.bill fun i => Bill.const (h.mask i).bill).static.restrict
    Rates.cloudy_base.box).smul (ok.bill_tapered h)).mono (by tfast)

lemma holds_sliced : v.b.Holds v.R (C.sliced r ret) :=
  .total (fun k => ((ok.holds_tapered h k).smul
    (fun p => r.mask (C.endStation k) p.2)).smul (fun p => ret (C.taps k) p.2))

end OK
end Channel

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
