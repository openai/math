module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNVSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact

/-!
# Virtual seam calculus

Go between virtual cut coordinates and actual ray data, or through a period or part of
one. In both directions. Availability of all flights and chart positivity are part of
the hypotheses (`Based`, `Facing`, `Turns`, `Hops` etc.).

We prove smoothness, contact, inversion, bridge transport and convergence properties.

## Notation and use

Section `c`, background metric `g`, actual metric `G`, period `p`, hinge time `τ`.

* `bwd` identifies actual data at time 0 from virtual data at τ; `fwd` vice versa.
  Both using background flow.
* `state` gives actual data from virtual direction in cut coords, normalized with
  virtual frequency one. `seam` additionally normalizes for unit actual momentum.
  Use when the virtual direction is `Based` (bwd works).
* `chart` gives virtual cut coords from actual data. `omega` gives virtual frequency.
  Use when the actual state is `Facing` (fwd works, lands in cut).
* `go s t` and `pass s t` read an actual step (from s to t) in virtual data and virtual
  direction respectively, identifying data at s and t literally with data at 0.
  Use for `Goes`, `Passes`. `freq s t` is the target virtual frequency when passing from
  virtual frequency one.
* `turn` and `hop` are the s = 0, t = p cases; `reverse`, `back` the s = p, t = 0 cases.
  `Turns`, `Reverses` convert to `Goes` via `.goes`; `Hops` to `Passes`
  via `.passes`; `Backs` is just `Passes`. Thus if an identity or regularity lemma is
  missing for these versions see the general step.
* `Hops.atBridge` for a unit fixed direction of hop with basis. `atBridge_of_flight`
  for an actual period flight starting at hinge.
* `central` reads a cell's axis virtually; properties for general cells (possibly
  nonzero detuning).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.VSeam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Bichar Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable (c : VSeam) (g G : Met)

/-- Actual state (not normalized) at virtual direction, virtual frequency 1. -/
def state (d : Hb.Phase) : Phase := c.bwd g (c.cut.ofChart d)

def Based (d : Hb.Phase) : Prop := Through g c.U c.τ (c.cut.ofChart d) 0

def omega (e : Phase) : ℝ := c.cut.omega (c.fwd g e)

structure Facing (e : Phase) : Prop where
  fwd : Through g c.U 0 e c.τ
  valid : c.cut.Valid (c.fwd g e)

variable (s t : ℝ)

/-- A flight of the actual metric, read at both ends in the virtual description. -/
def go (e : Phase) : Phase := c.fwd g (ray G s (c.bwd g e) t)

structure Goes (e : Phase) : Prop where
  bwd : Through g c.U c.τ e 0
  step : Through G c.U s (c.bwd g e) t
  fwd : Through g c.U 0 (ray G s (c.bwd g e) t) c.τ

def pass (d : Hb.Phase) : Hb.Phase := c.chart g (ray G s (c.state g d) t)

structure Passes (d : Hb.Phase) : Prop where
  based : c.Based g d
  step : Through G c.U s (c.state g d) t
  facing : c.Facing g (ray G s (c.state g d) t)

abbrev back := c.pass g G c.p 0

abbrev Backs := c.Passes g G c.p 0

variable {c g G s t}
variable {d : Hb.Phase} {e : Phase} {r : ℝ}

/-! ## Virtual coordinates and actual states -/

lemma fwd_rescale (hr : 0 < r) :
    c.fwd g (rescale r e) = rescale r (c.fwd g e) := ray_rescale hr

lemma bwd_rescale (hr : 0 < r) :
    c.bwd g (rescale r e) = rescale r (c.bwd g e) := ray_rescale hr

lemma fwd_bwd (h : Through g c.U c.τ e 0) :
    c.fwd g (c.bwd g e) = e := h.lives.back

lemma bwd_fwd (h : Through g c.U 0 e c.τ) :
    c.bwd g (c.fwd g e) = e := h.lives.back

lemma omega_rescale (hr : 0 < r) :
    c.omega g (rescale r e) = r * c.omega g e := by
  rw [omega, fwd_rescale hr, Cut.omega_rescale, omega]

lemma chart_rescale (hr : 0 < r) :
    c.chart g (rescale r e) = c.chart g e := by
  rw [chart, fwd_rescale hr, Cut.chart_rescale _ hr.ne', chart]

@[simp] lemma chart_normed (c : VSeam) (g : Met) (e : Phase) :
    c.chart g (normed e) = c.chart g e := by
  obtain ⟨r, hr, h⟩ := exists_rescale e
  rw [h, chart_rescale hr]

lemma facing_rescale (hr : 0 < r) :
    c.Facing g (rescale r e) ↔ c.Facing g e := by
  have v : c.cut.Valid (c.fwd g (rescale r e)) ↔ c.cut.Valid (c.fwd g e) := by
    rw [fwd_rescale hr, Cut.valid_rescale hr]
  exact ⟨fun h => ⟨(through_rescale hr).mp h.fwd, v.mp h.valid⟩,
    fun h => ⟨(through_rescale hr).mpr h.fwd, v.mpr h.valid⟩⟩

@[simp] lemma facing_normed : c.Facing g (normed e) ↔ c.Facing g e := by
  obtain ⟨r, hr, h⟩ := exists_rescale e
  rw [h, facing_rescale hr]

namespace Facing

variable (h : c.Facing g e)
include h

lemma omega_pos : 0 < c.omega g e := h.valid.pos

lemma based : c.Based g (c.chart g e) := by
  rw [Based, chart, h.valid.ofChart, through_rescale (inv_pos.mpr h.valid.pos)]
  exact h.fwd.rev

lemma state_chart : c.state g (c.chart g e) = rescale (c.omega g e)⁻¹ e := by
  rw [state, chart, h.valid.ofChart, bwd_rescale (inv_pos.mpr h.valid.pos), bwd_fwd h.fwd, omega]

lemma rescale_state : rescale (c.omega g e) (c.state g (c.chart g e)) = e := by
  rw [h.state_chart, ← rescale_mul, mul_inv_cancel₀ h.omega_pos.ne', rescale_one]

lemma seam_chart : c.seam g (c.chart g e) = normed e := by
  change normed (c.state g _) = _
  rw [h.state_chart, normed_rescale (inv_pos.mpr h.omega_pos)]

end Facing

lemma seam_eq (c : VSeam) (g : Met) (d : Hb.Phase) : c.seam g d = normed (c.state g d) := rfl

namespace Based

variable (h : c.Based g d)
include h

lemma bwd : Through g c.U c.τ (c.cut.ofChart d) 0 := h

lemma ne : (c.state g d).2 ≠ 0 := h.bwd.lives.finish.2

lemma unit : rad (c.seam g d).2 = 1 := rad_normed h.ne

lemma fwd_state : c.fwd g (c.state g d) = c.cut.ofChart d := fwd_bwd h

variable (hc : c.Good)
include hc

lemma facing : c.Facing g (c.state g d) := by
  refine ⟨h.bwd.rev, ?_⟩
  rw [h.fwd_state]
  exact (hc.cut.there _).valid

lemma chart_state : c.chart g (c.state g d) = d := by
  rw [chart, h.fwd_state]
  exact (hc.cut.there _).chart

lemma omega_state : c.omega g (c.state g d) = 1 := by
  rw [omega, h.fwd_state]
  exact (hc.cut.there _).omega

lemma facing_seam : c.Facing g (c.seam g d) := facing_normed.mpr (h.facing hc)

lemma chart_seam : c.chart g (c.seam g d) = d := by rw [seam_eq, chart_normed, h.chart_state hc]

end Based

/-! ## Go and return -/

lemma go_rescale (hr : 0 < r) :
    c.go g G s t (rescale r e) = rescale r (c.go g G s t e) := by
  rw [go, bwd_rescale hr, ray_rescale hr, fwd_rescale hr, go]

lemma goes_rescale (hr : 0 < r) :
    c.Goes g G s t (rescale r e) ↔ c.Goes g G s t e := by
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> constructor <;>
    simp only [bwd_rescale hr, ray_rescale hr, through_rescale hr] at * <;> assumption

lemma Goes.bwd_go (h : c.Goes g G s t e) :
    c.bwd g (c.go g G s t e) = ray G s (c.bwd g e) t := bwd_fwd h.fwd

lemma Goes.rev (h : c.Goes g G s t e) :
    c.Goes g G t s (c.go g G s t e) := by
  refine ⟨h.fwd.rev, ?_, ?_⟩
  · rw [h.bwd_go]; exact h.step.rev
  · rw [h.bwd_go, h.step.lives.back]; exact h.bwd.rev

lemma Goes.go_go (h : c.Goes g G s t e) : c.go g G t s (c.go g G s t e) = e := by
  rw [go, h.bwd_go, h.step.lives.back, fwd_bwd h.bwd]

lemma Facing.passes (h : c.Facing g e) (hs : Through G c.U s e t)
    (ht : c.Facing g (ray G s e t)) :
    c.Passes g G s t (c.chart g e) ∧
    c.pass g G s t (c.chart g e) = c.chart g (ray G s e t) := by
  have hp := inv_pos.mpr h.omega_pos
  refine ⟨⟨h.based, ?_, ?_⟩, ?_⟩
  · rwa [h.state_chart, through_rescale hp]
  · rwa [h.state_chart, ray_rescale hp, facing_rescale hp]
  · rw [pass, h.state_chart, ray_rescale hp, chart_rescale hp]

namespace Passes

variable (h : c.Passes g G s t d)
include h

lemma goes : c.Goes g G s t (c.cut.ofChart d) := ⟨h.based, h.step, h.facing.fwd⟩

lemma valid : c.cut.Valid (c.go g G s t (c.cut.ofChart d)) := h.facing.valid

lemma based_end : c.Based g (c.pass g G s t d) := h.facing.based

lemma seam_pass : c.seam g (c.pass g G s t d) = pRay G s (c.seam g d) t := by
  rw [seam_eq c g d, pRay_normed]
  exact h.facing.seam_chart

lemma seam_step : Through G c.U s (c.seam g d) t := through_normed.mpr h.step

lemma rev (hc : c.Good) : c.Passes g G t s (c.pass g G s t d) :=
  (h.facing.passes h.step.rev (by rw [h.step.lives.back]; exact h.based.facing hc)).1

lemma pass_pass (hc : c.Good) : c.pass g G t s (c.pass g G s t d) = d := by
  have v := h.facing.passes h.step.rev (by rw [h.step.lives.back]; exact h.based.facing hc)
  exact v.2.trans (by rw [h.step.lives.back, h.based.chart_state hc])

end Passes

/-! ### The one-period versions -/

lemma Turns.goes (h : c.Turns g G e) : c.Goes g G 0 c.p e := ⟨h.bwd, h.step, h.fwd⟩

lemma Reverses.goes (h : c.Reverses g G e) : c.Goes g G c.p 0 e := ⟨h.bwd, h.step, h.fwd⟩

lemma Goes.turns (h : c.Goes g G 0 c.p e) : c.Turns g G e := ⟨h.bwd, h.step, h.fwd⟩

lemma Goes.reverses (h : c.Goes g G c.p 0 e) : c.Reverses g G e := ⟨h.bwd, h.step, h.fwd⟩

lemma Hops.passes (h : c.Hops g G d) : c.Passes g G 0 c.p d :=
  ⟨h.turns.bwd, h.turns.step, h.turns.fwd, h.valid⟩

lemma Passes.hops (h : c.Passes g G 0 c.p d) : c.Hops g G d := ⟨h.goes.turns, h.valid⟩

lemma Turns.rev (h : c.Turns g G e) : c.Reverses g G (c.turn g G e) := h.goes.rev.reverses

lemma Reverses.rev (h : c.Reverses g G e) : c.Turns g G (c.reverse g G e) := h.goes.rev.turns

lemma Turns.reverse_turn (h : c.Turns g G e) : c.reverse g G (c.turn g G e) = e := h.goes.go_go
lemma Reverses.turn_reverse (h : c.Reverses g G e) : c.turn g G (c.reverse g G e) = e := h.goes.go_go

lemma Hops.backs (h : c.Hops g G d) (hc : c.Good) : c.Backs g G (c.hop g G d) := h.passes.rev hc
lemma Hops.back_hop (h : c.Hops g G d) (hc : c.Good) : c.back g G (c.hop g G d) = d :=
  h.passes.pass_pass hc

lemma Backs.hops (h : c.Backs g G d) (hc : c.Good) : c.Hops g G (c.back g G d) := (h.rev hc).hops
lemma Backs.hop_back (h : c.Backs g G d) (hc : c.Good) : c.hop g G (c.back g G d) = d :=
  h.pass_pass hc

lemma Hops.based (h : c.Hops g G d) : c.Based g d := h.passes.based

lemma Hops.seam_hop (h : c.Hops g G d) : c.seam g (c.hop g G d) = pRay G 0 (c.seam g d) c.p :=
  h.passes.seam_pass

/-! ## Smoothness -/

structure Smooth (c : VSeam) (k : ℕ∞ω) (g : Met) : Prop where
  bound : k ≤ ∞
  ray {s : ℝ} {e : Phase} {t : ℝ} : Through g c.U s e t → ContDiffAt ℝ k (fun x => ray g s x t) e

lemma smooth_one : c.Smooth 1 g := ⟨by decide, fun h => cd_phase h.lives.cd1⟩

variable {k : ℕ∞ω}

lemma smooth (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (h : ∀ x ∈ c.U, ContDiffAt ℝ (k + 1) g x) : c.Smooth k g := by
  have : k ≠ ω := (hk'.trans_lt (by simp)).ne
  exact ⟨hk', fun ht => cd_phase (ht.lives.cd hk this (fun u hu => h _ (ht.mem u hu)))⟩

variable (hc : c.Good) (hg : c.Smooth k g) (hG : c.Smooth k G)

private lemma cd_chart_aux {a : Cut}
    (ha : ContDiff ℝ (k + 1) a.coord) (hs : ContDiff ℝ (k + 1) a.space) (hv : a.Valid e) :
    ContDiffAt ℝ k a.chart e := by
  have ht := Cut.tends_fixed (l := pure ()) (a := (0 : ℝ)) (x := e.1) ha.contDiffAt hs.contDiffAt
  exact (Cut.Tends.chart ht hv.pos.ne').contDiffAt.comp e
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

private lemma cd_ofChart_aux {a : Cut}
    (ha : ContDiff ℝ (k + 1) a.coord) (hs : ContDiff ℝ (k + 1) a.space) (hd : a.There d.1) :
    ContDiffAt ℝ k a.ofChart d := by
  have ht := Cut.tends_fixed (l := pure ()) (a := (0 : ℝ)) (x := a.space d.1)
    ha.contDiffAt hs.contDiffAt
  exact (Cut.Tends.ofChart ht hd).contDiffAt.comp d
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

section
include hc hg

lemma Based.cd_state (h : c.Based g d) : ContDiffAt ℝ k (c.state g) d := by
  have hk : k + 1 ≤ ∞ := (add_le_add_left hg.bound 1).trans (by simp)
  exact (hg.ray h).comp d (cd_ofChart_aux (hc.coord.of_le hk) (hc.space.of_le hk) (hc.cut.there _))

lemma Facing.cd_chart (h : c.Facing g e) : ContDiffAt ℝ k (c.chart g) e := by
  have hk : k + 1 ≤ ∞ := (add_le_add_left hg.bound 1).trans (by simp)
  exact (cd_chart_aux (hc.coord.of_le hk) (hc.space.of_le hk) h.valid).comp e (hg.ray h.fwd)

lemma Based.cd_seam (h : c.Based g d) : ContDiffAt ℝ k (c.seam g) d :=
  (cd_normed h.ne).comp d (h.cd_state hc hg)

include hG

omit hc in
lemma Goes.cd_go (h : c.Goes g G s t e) : ContDiffAt ℝ k (c.go g G s t) e :=
  (hg.ray h.fwd).comp e ((hG.ray h.step).comp e (hg.ray h.bwd))

lemma Passes.cd_pass (h : c.Passes g G s t d) : ContDiffAt ℝ k (c.pass g G s t) d :=
  (h.facing.cd_chart hc hg).comp d ((hG.ray h.step).comp d (h.based.cd_state hc hg))

lemma Hops.cd_hop (h : c.Hops g G d) : ContDiffAt ℝ k (c.hop g G) d :=
  h.passes.cd_pass hc hg hG

end

/-! ## Continuity under Lite convergence -/

section
variable {ι : Type*} {l : Filter ι} {gi Gi : ι → Met}
variable {ei : ι → Phase} {di : ι → Hb.Phase}

def Follows (c : VSeam) (l : Filter ι) (gi : ι → Met) (g : Met) : Prop :=
  ∀ {s e t} {ei : ι → Phase}, Through g c.U s e t → Tendsto ei l (𝓝 e) →
    Tendsto (fun i => ray (gi i) s (ei i) t) l (𝓝 (ray g s e t)) ∧
      ∀ᶠ i in l, Through (gi i) c.U s (ei i) t

lemma follows (h : Lite l gi g c.U) : c.Follows l gi g := by
  intro s e t ei hs he
  have hx : Tendsto (fun i => (s, ei i, t)) l (𝓝 (s, e, t)) :=
    tendsto_const_nhds.prodMk_nhds (he.prodMk_nhds tendsto_const_nhds)
  refine ⟨(h.flow _ hs).tendsto_apply hx, ?_⟩
  refine eventually_through (g := g) (e := e) tendsto_const_nhds tendsto_const_nhds
    ((tendsto_id.prodMk hx).eventually (h.lives _ hs)) ?_ ?_
  · intro u hu
    exact (h.flow _ (hs.sub hu)).tendsto.comp (tendsto_fst.prodMk
      (tendsto_const_nhds.prodMk_nhds ((he.comp tendsto_fst).prodMk_nhds tendsto_snd)))
  · exact fun u hu => tendsto_snd.eventually (h.op.eventually_mem (hs.mem u hu))

include hc

lemma follows_fixed : c.Follows l (fun _ => g) g := by
  intro s e t ei hs he
  exact ⟨(smooth_one.ray hs).continuousAt.tendsto.comp he,
    (tendsto_const_nhds.prodMk_nhds (he.prodMk_nhds tendsto_const_nhds)).eventually
      (hs.eventually hc.op)⟩

variable (fg : c.Follows l gi g) (fG : c.Follows l Gi G)
include fg

lemma Based.tends_state (h : c.Based g d) (hd : Tendsto di l (𝓝 d)) :
    Tendsto (fun i => c.state (gi i) (di i)) l (𝓝 (c.state g d)) ∧
    ∀ᶠ i in l, c.Based (gi i) (di i) :=
  fg h ((hc.cut.there _).cd_ofChart.continuousAt.tendsto.comp hd)

lemma Based.tends_seam (h : c.Based g d) (hd : Tendsto di l (𝓝 d)) :
    Tendsto (fun i => c.seam (gi i) (di i)) l (𝓝 (c.seam g d)) :=
  (cd_normed (n := 1) h.ne).continuousAt.tendsto.comp (h.tends_state hc fg hd).1

omit hc in
lemma Facing.tends_chart (h : c.Facing g e) (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i => c.chart (gi i) (ei i)) l (𝓝 (c.chart g e)) ∧
    ∀ᶠ i in l, c.Facing (gi i) (ei i) :=
  let ⟨hf, h₁⟩ := fg h.fwd he
  ⟨h.valid.cd_chart.continuousAt.tendsto.comp hf,
   h₁.mp ((hf.eventually h.valid.eventually).mono fun _ hv hs => ⟨hs, hv⟩)⟩

include fG

omit hc in
lemma Goes.tends_go (h : c.Goes g G s t e) (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i => c.go (gi i) (Gi i) s t (ei i)) l (𝓝 (c.go g G s t e)) ∧
    ∀ᶠ i in l, c.Goes (gi i) (Gi i) s t (ei i) :=
  let ⟨ha, h₁⟩ := fg h.bwd he
  let ⟨hb, h₂⟩ := fG h.step ha
  let ⟨hk, h₃⟩ := fg h.fwd hb
  ⟨hk, (h₁.and (h₂.and h₃)).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma Passes.tends_pass (h : c.Passes g G s t d) (hd : Tendsto di l (𝓝 d)) :
    Tendsto (fun i => c.pass (gi i) (Gi i) s t (di i)) l (𝓝 (c.pass g G s t d)) ∧
    ∀ᶠ i in l, c.Passes (gi i) (Gi i) s t (di i) :=
  let ⟨ha, h₁⟩ := h.based.tends_state hc fg hd
  let ⟨hb, h₂⟩ := fG h.step ha
  let ⟨hk, h₃⟩ := h.facing.tends_chart fg hb
  ⟨hk, (h₁.and (h₂.and h₃)).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩⟩

omit hc in
lemma Turns.tends_turn (h : c.Turns g G e) (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i => c.turn (gi i) (Gi i) (ei i)) l (𝓝 (c.turn g G e)) ∧
    ∀ᶠ i in l, c.Turns (gi i) (Gi i) (ei i) :=
  let ⟨a, b⟩ := h.goes.tends_go fg fG he
  ⟨a, b.mono fun _ => Goes.turns⟩

lemma Hops.tends_hop (h : c.Hops g G d) (hd : Tendsto di l (𝓝 d)) :
    Tendsto (fun i => c.hop (gi i) (Gi i) (di i)) l (𝓝 (c.hop g G d)) ∧
    ∀ᶠ i in l, c.Hops (gi i) (Gi i) (di i) :=
  let ⟨a, b⟩ := h.passes.tends_pass hc fg fG hd
  ⟨a, b.mono fun _ => Passes.hops⟩

end

include hc

lemma Based.eventually (h : c.Based g d) : ∀ᶠ z in 𝓝 d, c.Based g z :=
  (h.tends_state hc (follows_fixed hc) tendsto_id).2

lemma Facing.eventually (h : c.Facing g e) : ∀ᶠ z in 𝓝 e, c.Facing g z :=
  (h.tends_chart (follows_fixed hc) tendsto_id).2

lemma Goes.eventually (h : c.Goes g G s t e) : ∀ᶠ z in 𝓝 e, c.Goes g G s t z :=
  (h.tends_go (follows_fixed hc) (follows_fixed hc) tendsto_id).2

lemma Passes.eventually (h : c.Passes g G s t d) : ∀ᶠ z in 𝓝 d, c.Passes g G s t z :=
  (h.tends_pass hc (follows_fixed hc) (follows_fixed hc) tendsto_id).2

lemma Turns.eventually (h : c.Turns g G e) : ∀ᶠ z in 𝓝 e, c.Turns g G z :=
  (h.goes.eventually hc).mono fun _ => Goes.turns

lemma Hops.eventually (h : c.Hops g G d) : ∀ᶠ z in 𝓝 d, c.Hops g G z :=
  (h.passes.eventually hc).mono fun _ => Passes.hops

/-! ## Contact and frequency -/

omit hc in
private lemma diff_ray (h : Through g c.U s e t) :
    DifferentiableAt ℝ (fun x => ray g s x t) e :=
  (smooth_one.ray h).differentiableAt (by decide)

lemma Based.contact_state (h : c.Based g d) (v : Hb.Phase) :
    taut (c.state g d) (fderiv ℝ (c.state g) d v) = Hb.pair d v := by
  have hd := hc.cut.there d.1
  unfold state VSeam.bwd
  rw [fderiv_fun_comp _ (diff_ray h) (hd.cd_ofChart.differentiableAt (by decide))]
  exact (h.bwd.lives.taut_ray _).trans (hd.contact v)

lemma Based.contact_seam (h : c.Based g d) (v : Hb.Phase) :
    taut (c.seam g d) (fderiv ℝ (c.seam g) d v) =
      (rad (c.state g d).2)⁻¹ * Hb.pair d v := by
  change taut _ (fderiv ℝ (normed ∘ c.state g) _ v) = _
  rw [fderiv_comp _ (diff_normed h.ne) ((h.cd_state hc smooth_one).differentiableAt (by decide))]
  exact (taut_normed h.ne _).trans (congrArg (_ * ·) (h.contact_state hc v))

omit hc in
lemma Facing.contact_chart (h : c.Facing g e) (v : Phase) :
    c.omega g e * Hb.pair (c.chart g e) (fderiv ℝ (c.chart g) e v) = taut e v := by
  have h₀ : DifferentiableAt ℝ (c.fwd g) e := diff_ray h.fwd
  unfold chart
  rw [fderiv_fun_comp _ (h.valid.cd_chart.differentiableAt (by decide)) h₀]
  exact (h.valid.contact _).trans (h.fwd.lives.taut_ray v)

omit hc in
/-- Final virtual frequency from unit virtual frequency. -/
def freq (c : VSeam) := fun g G s t d => c.omega g (ray G s (c.state g d) t)

namespace Passes

variable (h : c.Passes g G s t d)
include h

omit hc in
lemma freq_pos : 0 < c.freq g G s t d := h.facing.omega_pos

omit hc in
lemma actual :
    ray G s (c.state g d) t =
      rescale (c.freq g G s t d) (c.state g (c.pass g G s t d)) :=
  h.facing.rescale_state.symm

omit hc in
lemma virtual :
    c.go g G s t (c.cut.ofChart d) =
      rescale (c.freq g G s t d) (c.cut.ofChart (c.pass g G s t d)) := by
  change _ = rescale (c.cut.omega (c.go g G s t (c.cut.ofChart d)))
    (c.cut.ofChart (c.cut.chart (c.go g G s t (c.cut.ofChart d))))
  rw [h.valid.ofChart, ← rescale_mul, mul_inv_cancel₀ h.valid.pos.ne', rescale_one]

lemma contact (v : Hb.Phase) :
    c.freq g G s t d *
      Hb.pair (c.pass g G s t d) (fderiv ℝ (c.pass g G s t) d v) = Hb.pair d v := by
  have h₁ := diff_ray h.step
  have h₂ := (h.based.cd_state hc smooth_one).differentiableAt (by decide)
  have h₃ := (h.facing.cd_chart hc smooth_one).differentiableAt (by decide)
  have h₄ : DifferentiableAt ℝ (c.chart g) (((fun x => ray G s x t) ∘ c.state g) d) := h₃
  change _ * Hb.pair _ (fderiv ℝ (c.chart g ∘ (fun x => ray G s x t) ∘ c.state g) _ v) = _
  rw [fderiv_comp _ h₄ (h₁.comp _ h₂), fderiv_comp _ h₁ h₂]
  exact (h.facing.contact_chart _).trans ((h.step.lives.taut_ray _).trans (h.based.contact_state hc v))

lemma contactAt : Hb.ContactAt (c.pass g G s t) d :=
  ⟨(h.cd_pass hc smooth_one smooth_one).differentiableAt (by decide),
    _, inv_pos.mpr h.freq_pos, fun v => by
      rw [← h.contact hc v, inv_mul_cancel_left₀ h.freq_pos.ne']⟩

lemma rev_freq :
    c.freq g G t s (c.pass g G s t d) = (c.freq g G s t d)⁻¹ := by
  have h₁ := congrArg c.cut.omega h.goes.go_go
  rw [h.virtual, go_rescale h.freq_pos, c.cut.omega_rescale, (hc.cut.there _).omega] at h₁
  exact (eq_inv_of_mul_eq_one_right h₁)

lemma unitFixed_iff :
    Hb.UnitFixed (c.pass g G s t) d ↔ ray G s (c.state g d) t = c.state g d := by
  constructor
  · intro hfix
    rw [h.actual, hfix.1]
    have hc₁ := h.contact hc ((1, 0), 0)
    rw [hfix.1, hfix.2] at hc₁
    simp [Hb.pair] at hc₁
    rw [hc₁, rescale_one]
  · intro ha
    have hf : c.pass g G s t d = d := by rw [pass, ha, h.based.chart_state hc]
    have hn : c.freq g G s t d = 1 := by rw [freq, ha, h.based.omega_state hc]
    refine ⟨hf, fun v => ?_⟩
    have hc₁ := h.contact hc v
    rwa [hn, one_mul, hf] at hc₁

lemma seam_fixed (hf : Hb.UnitFixed (c.pass g G s t) d) :
    ray G s (c.seam g d) t = c.seam g d := by
  obtain ⟨r, hr, he⟩ := exists_rescale (c.state g d)
  rw [seam_eq, he, ray_rescale hr, (h.unitFixed_iff hc).mp hf]

end Passes

lemma Hops.contactAt (h : c.Hops g G d) : Hb.ContactAt (c.hop g G) d :=
  h.passes.contactAt hc

namespace Hops

variable {L : Hb.Ends → ℝ} {q : Hb.Ends} (h : c.Hops g G (Hb.launch L q))
  (hl : Hb.LegAt (c.hop g G) L q)
include h hl

lemma freq_lu : c.freq g G 0 c.p (Hb.launch L q) = (Hb.lu L q)⁻¹ := by
  have hc₁ : c.freq g G 0 c.p (Hb.launch L q) * Hb.lu L q = 1 := by
    let v : Hb.Phase := ((1, 0), 0)
    have hv := h.passes.contact hc v
    change _ * Hb.pair (c.hop g G _) (fderiv ℝ (c.hop g G) _ v) = _ at hv
    rw [hl.pair] at hv
    simpa only [Hb.pair, v, dotProduct_zero, sub_zero, mul_one] using hv
  exact eq_inv_of_mul_eq_one_left hc₁

lemma reverse_land :
    c.reverse g G (c.cut.ofChart (Hb.land L q)) =
      rescale (Hb.lu L q) (c.cut.ofChart (Hb.launch L q)) := by
  rw [← hl.eq]
  exact (h.passes.rev hc).virtual.trans (by rw [h.passes.rev_freq hc, h.freq_lu hc hl,
    inv_inv, h.passes.pass_pass hc])

lemma omega_reverse_land : c.cut.omega (c.reverse g G (c.cut.ofChart (Hb.land L q))) = Hb.lu L q := by
  rw [h.reverse_land hc hl, Cut.omega_rescale, (hc.cut.there _).omega, mul_one]

end Hops

variable {L : Hb.Ends → ℝ} {q : Hb.Ends}

omit hc in
lemma leg_unitFixed (hl : Hb.LegAt (c.hop g G) L q)
    (hf : Hb.land L q = Hb.launch L q) (hu : Hb.lu L q = 1) :
    Hb.UnitFixed (c.hop g G) (Hb.launch L q) :=
  ⟨hl.eq.trans hf, fun v => by simpa only [hl.eq, hf, hu, one_mul] using hl.pair v⟩

/-! ## Transport bridge frames to actual seam -/

omit hc in
private lemma cut_step {a : Cut} (h : c.Hops g G d) (ha : a.Valid (c.state g d)) :
    a.chart (c.state g (c.hop g G d)) = Hb.hop a c.p G (a.chart (c.state g d)) := by
  rw [Hb.hop, ha.ofChart, ray_rescale (inv_pos.mpr ha.pos), h.passes.actual,
    a.chart_rescale (inv_pos.mpr ha.pos).ne', a.chart_rescale h.passes.freq_pos.ne']
  rfl

private lemma cut_contact {a : Cut} (h : c.Based g d) (ha : a.Valid (c.state g d)) :
    Hb.ContactAt (a.chart ∘ c.state g) d := by
  have h₁ := (h.cd_state hc smooth_one).differentiableAt (by decide)
  have h₂ := ha.cd_chart.differentiableAt (by decide)
  refine ⟨h₂.comp _ h₁, _, inv_pos.mpr ha.pos, fun v => ?_⟩
  rw [fderiv_comp _ h₂ h₁, ← h.contact_state hc v, ← ha.contact, inv_mul_cancel_left₀ ha.pos.ne']
  rfl

private lemma cut_bijective {a : Cut} (h : c.Based g d) (ha : a.Valid (c.state g d)) :
    Function.Bijective (fderiv ℝ (a.chart ∘ c.state g) d) := by
  let H := a.chart ∘ c.state g
  let I := c.chart g ∘ a.ofChart
  have dhi : DifferentiableAt ℝ I (H d) := by
    have ht : a.There (H d).1 := ha.here.there
    have hf : c.Facing g (a.ofChart (H d)) := by
      rw [show H d = a.chart (c.state g d) from rfl, ha.ofChart, facing_rescale (inv_pos.mpr ha.pos)]
      exact h.facing hc
    exact ((hf.cd_chart hc smooth_one).differentiableAt (by decide)).comp _
      (ht.cd_ofChart.differentiableAt (by decide))
  have dh : DifferentiableAt ℝ H d := (cut_contact hc h ha).1
  have he : I ∘ H =ᶠ[𝓝 d] id := by
    filter_upwards [h.eventually hc, (h.cd_state hc smooth_one).continuousAt.eventually ha.eventually]
      with y hy hv
    exact show c.chart _ (a.ofChart (a.chart (c.state g y))) = y by
      rw [hv.ofChart, chart_rescale (inv_pos.mpr hv.pos), hy.chart_state hc]
  have ht := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ dhi dh, fderiv_id] at ht
  have hi : Function.Injective (fderiv ℝ H d).toLinearMap :=
    Function.LeftInverse.injective (g := fderiv ℝ I (H d)) (DFunLike.congr_fun ht)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- A frame calculated at the virtual section certifies a bridge. -/
lemma Hops.atBridge [Hb.BridgeAPI] {l b} (h : c.Hops g G d)
    (hg : c.Smooth 2 g) (hG : c.Smooth 2 G)
    (hf : Hb.UnitFixed (c.hop g G) d) (hb : Hb.IsBasis (c.hop g G) d l b) :
    Hb.AtBridge c.p G (c.seam g d) b := by
  have hf' := (h.passes.unitFixed_iff hc).mp hf
  obtain ⟨i, n, ha⟩ := Cut.exists_valid_front 0 h.based.ne
  let a := Cut.affine (Cut.front i n) 0
  change a.Valid _ at ha
  let H := a.chart ∘ c.state g
  have ca : ContDiff ℝ 3 a.coord := Cut.affine_coord ..
  have sa : ContDiff ℝ 3 a.space := Cut.affine_space ..
  have v : a.Valid (c.seam g d) ∧ H d = a.chart (c.seam g d) := by
    obtain ⟨r, hr, he⟩ := exists_rescale (c.state g d)
    rw [seam_eq, he, Cut.valid_rescale hr, a.chart_rescale hr.ne']
    exact ⟨ha, rfl⟩
  refine ⟨hc.pos, h.based.unit, h.passes.seam_step.lives, h.passes.seam_fixed hc hf,
    hG.ray h.passes.seam_step, a, v.1, ca.contDiffAt, sa.contDiffAt, ?_⟩
  rw [← v.2]
  have dH : ContDiffAt ℝ 2 H d :=
    (cd_chart_aux ca sa ha).comp d (h.based.cd_state hc hg)
  have hco : H ∘ c.hop g G =ᶠ[𝓝 d] Hb.hop a c.p G ∘ H :=
    ((h.eventually hc).and ((h.based.cd_state hc hg).continuousAt.eventually ha.eventually)).mono
      fun _ hh => cut_step hh.1 hh.2
  have dstep : ContDiffAt ℝ 2 (Hb.hop a c.p G) (H d) := by
    have hp := inv_pos.mpr ha.pos
    have he : H d = a.chart (c.state g d) := rfl
    have h₁ : Through G c.U 0 (a.ofChart (H d)) c.p := by
      rw [he, ha.ofChart, through_rescale hp]
      exact h.passes.step
    have h₂ : a.Valid (ray G 0 (a.ofChart (H d)) c.p) := by
      rwa [he, ha.ofChart, ray_rescale hp, hf', Cut.valid_rescale hp]
    exact ((cd_chart_aux ca sa h₂).comp (a.ofChart (H d)) (f := fun y => ray G 0 y c.p)
      (hG.ray h₁)).comp (H d)
      (cd_ofChart_aux ca sa (show a.There (H d).1 from ha.here.there))
  obtain ⟨_, L, hL, _⟩ := hb.transport hf (h.cd_hop hc hg hG)
    (cut_contact hc h.based ha) (cut_bijective hc h.based ha) dH dstep hco
  exact ⟨L, hL⟩

/-! ## Center motion in virtual coordinates -/

def central (c : VSeam) (g : Met) (m : Hb.Cell) (x : ℝ) : Hb.Phase :=
  c.chart g (m.dir (Hb.axis x))

section

variable [Hb.CellAPI] {m : Hb.Cell} {x : ℝ}
variable (hm : m.Valid c.p G) (hx : |x| ≤ m.win.r) (hv : c.Facing g (m.dir (Hb.axis x)))
include hm hx hv

omit hc in
lemma central_step : c.hop g G (c.central g m x) = c.central g m (m.chart.f x) := by
  change c.pass g G 0 c.p (c.chart g _) = c.chart g _
  have ha : ‖Hb.axis x‖ ≤ m.win.r := (Hb.norm_axis x).trans_le hx
  have hp := inv_pos.mpr hv.omega_pos
  rw [pass, hv.state_chart, ray_rescale hp, chart_rescale hp,
    ← hm.chart.step_axis hx, ← hm.facts.step ha, pRay, chart_normed]

lemma cd_central : ContDiffAt ℝ 1 (c.central g m) x :=
  (hv.cd_chart hc smooth_one).comp x (f := m.dir ∘ Hb.axisL)
    (((hm.facts.cd_dir ((Hb.norm_axis x).trans_le (hx.trans hm.chart.larger.le))).of_le
       (by decide)).comp x Hb.axisL.contDiff.contDiffAt)

lemma central_pitch :
    c.omega g (m.dir (Hb.axis x)) *
      Hb.pair (c.central g m x) (fderiv ℝ (c.central g m) x 1) =
    m.pitch (Hb.axis x) := by
  have hd := hm.facts.cd_dir ((Hb.norm_axis x).trans_le (hx.trans hm.chart.larger.le))
  have hd₁ := (hd.differentiableAt (by decide)).hasFDerivAt.comp x Hb.axisL.hasFDerivAt
  have hd₂ := (hv.cd_chart hc smooth_one).differentiableAt (by decide)
  have h₀ := hd₂.hasFDerivAt.comp x (f := m.dir ∘ Hb.axisL) hd₁
  change HasFDerivAt (c.central g m) _ x at h₀
  rw [h₀.fderiv]
  exact hv.contact_chart _

lemma central_pos : 0 < Hb.pair (c.central g m x) (fderiv ℝ (c.central g m) x 1) := by
  rw [← mul_pos_iff_of_pos_left hv.omega_pos, central_pitch hc hm hx hv]
  exact hm.facts.pitch_pos ((Hb.norm_axis x).trans_le hx)

omit hx hv in
lemma central_germ (hv : c.Facing g (m.dir 0)) :
    c.hop g G ∘ c.central g m =ᶠ[𝓝 0] c.central g m ∘ m.chart.f := by
  have hd := hm.facts.cd_dir (u := 0) (by simpa using (hm.chart.pos.trans hm.chart.larger).le)
  have hh : ContinuousAt (m.dir ∘ Hb.axisL) 0 :=
    hd.continuousAt.comp (f := Hb.axisL) (x := 0) Hb.axisL.continuous.continuousAt
  have h : c.Facing g ((m.dir ∘ Hb.axisL) 0) := hv
  filter_upwards [hh.eventually (h.eventually hc), Metric.ball_mem_nhds 0 hm.chart.pos] with y hy hb
  rw [Metric.mem_ball, dist_zero_right] at hb
  exact central_step hm hb.le hy

end

/-! ## High convergence for the backgrounds -/

section
open SmoothBranching.Extensions
variable {ι : Type*} {l : Filter ι} {gi Gi : ι → Met}

structure High (c : VSeam) (k : ℕ∞ω) (l : Filter ι) (gi : ι → Met) (g : Met) : Prop where
  bound : k ≤ ∞
  ray {s : ℝ} {e : Phase} {t : ℝ} : Through g c.U s e t →
    TendsCAt k l (fun i x => ray (gi i) s x t) (fun x => ray g s x t) e

lemma high (hk : 1 ≤ k) (hk' : k ≤ ∞)
    (ht : TendsCOn (k + 1) l gi g c.U)
    (hr : ∀ᶠ i in l, ∀ x ∈ c.U, Regular (gi i) x) : c.High k l gi g := by
  refine ⟨hk', fun {s e t} h => ?_⟩
  have : k ≠ ω := (hk'.trans_lt (by simp)).ne
  have hc₁ : Along g s e t (fun z => ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2) :=
    fun u hu => ((tendsto_fst.eventually hr).and (tendsto_snd.eventually
      (hc.op.eventually_mem (h.mem u hu)))).mono fun _ hh => hh.1 _ hh.2
  have hp : ContDiffAt ℝ k (fun x => (s, x, t)) e :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  exact hp.tendsCAt.andThen (h.lives.tends hk this (fun u hu => ht _ (h.mem u hu)) hc₁).1

variable (tg : c.High k l gi g) (tG : c.High k l Gi G)
include tg

lemma Based.high_state (h : c.Based g d) :
    TendsCAt k l (fun i => c.state (gi i)) (c.state g) d := by
  have hk : k + 1 ≤ ∞ := (add_le_add_left tg.bound 1).trans (by simp)
  have hca : ContDiffAt ℝ k c.cut.ofChart d :=
    cd_ofChart_aux (hc.coord.of_le hk) (hc.space.of_le hk) (hc.cut.there _)
  exact hca.tendsCAt.andThen (tg.ray h)

lemma Facing.high_chart (h : c.Facing g e) :
    TendsCAt k l (fun i => c.chart (gi i)) (c.chart g) e := by
  have hk : k + 1 ≤ ∞ := (add_le_add_left tg.bound 1).trans (by simp)
  exact (tg.ray h.fwd).andThen (cd_chart_aux (hc.coord.of_le hk) (hc.space.of_le hk) h.valid).tendsCAt

lemma high_central {m : Hb.Cell} {mi : ι → Hb.Cell}
    (h : c.Facing g (m.dir 0)) (ht : TendsCAt k l (fun i => (mi i).dir) m.dir 0) :
    TendsCAt k l (fun i => c.central (gi i) (mi i)) (c.central g m) 0 := by
  have ha : ContDiffAt ℝ k Hb.axis 0 := Hb.axisL.contDiff.contDiffAt
  exact (ha.tendsCAt.andThen ht).andThen (h.high_chart hc tg)

include tG

omit hc in
lemma Goes.high_go (h : c.Goes g G s t e) :
    TendsCAt k l (fun i => c.go (gi i) (Gi i) s t) (c.go g G s t) e :=
  ((tg.ray h.bwd).andThen (tG.ray h.step)).andThen (tg.ray h.fwd)

lemma Passes.high_pass (h : c.Passes g G s t d) :
    TendsCAt k l (fun i => c.pass (gi i) (Gi i) s t) (c.pass g G s t) d :=
  ((h.based.high_state hc tg).andThen (tG.ray h.step)).andThen (h.facing.high_chart hc tg)
end

/-! ## Comparison with physical return at the hinge -/

lemma Turns.period (h : c.Turns g g e) (hp : Function.Periodic g (tx c.p 0)) :
    Through g c.U c.τ e (c.τ + c.p) ∧
      ray g c.τ e (c.τ + c.p) = c.turn g g e := by
  let z := c.bwd g e
  let y := ray g 0 z c.p
  have he : shift c.p g = g := funext hp
  have ht : Through g c.U (0+c.p) y (c.τ+c.p) :=
    (through_shift c.p (fun x => (hc.echo x).symm)).mp (by rw [he]; exact h.fwd)
  rw [zero_add] at ht
  have hr := ray_shift c.p g 0 y c.τ
  rw [he, zero_add] at hr
  have hu := h.step.trans ht
  have hw := h.bwd.trans hu
  exact ⟨hw, ((hr.trans (h.step.lives.comp hu.lives)).trans (h.bwd.lives.comp hw.lives)).symm⟩

lemma Hops.flight (h : c.Hops g g d) (hp : Function.Periodic g (tx c.p 0)) :
    Cut.flight g c.τ (c.τ + c.p) c.cut c.cut =ᶠ[𝓝 d] c.hop g g :=
  (h.eventually hc).mono fun _ hy => congrArg c.cut.chart (hy.turns.period hc hp).2

lemma Hops.leg (h : c.Hops g g (Hb.launch L q)) (hp : Function.Periodic g (tx c.p 0))
    (hl : Hb.LegAt (Cut.flight g c.τ (c.τ + c.p) c.cut c.cut) L q) :
    Hb.LegAt (c.hop g g) L q := by
  have he := h.flight hc hp
  refine ⟨hl.cd, hl.cd_launch, hl.cd_map.congr_of_eventuallyEq he.symm, hl.pos, ?_⟩
  exact ((hl.cd_launch.continuousAt.eventually he).and hl.germ).mono fun _ h => h.1.symm.trans h.2

/-- An actual fixed ray gives a unit fixed virtual direction. -/
lemma Facing.fixed (h : c.Facing g e) (ht : Through G c.U 0 e c.p)
    (hf : ray G 0 e c.p = e) :
    c.Hops g G (c.chart g e) ∧ Hb.UnitFixed (c.hop g G) (c.chart g e) := by
  have hv := (h.passes ht (by rwa [hf])).1
  refine ⟨hv.hops, (hv.unitFixed_iff hc).mpr ?_⟩
  rw [h.state_chart, ray_rescale (inv_pos.mpr h.omega_pos), hf]

omit hc in
private lemma echo_cd4 {P : ℝ} (hp : Function.Periodic g (tx P 0)) (x : V 4) :
    ContDiffAt ℝ 4 g (x + tx P 0) ↔ ContDiffAt ℝ 4 g x := by
  constructor
  · intro h
    have := h.comp x (f := fun x => x + tx P 0) (contDiffAt_id.add contDiffAt_const)
    rwa [show g ∘ (fun x => x + tx P 0) = g from funext hp] at this
  · intro h
    have h' : ContDiffAt ℝ 4 g (x + tx P 0 + -tx P 0) := by simpa using h
    have := h'.comp _ (f := fun x => x + -tx P 0) (contDiffAt_id.add contDiffAt_const)
    rwa [show g ∘ (fun x => x + -tx P 0) = g from funext hp.neg] at this

omit hc in
private lemma basis_congr {f f' : Hb.Phase → Hb.Phase} {l b}
    (h : Hb.IsBasis f d l b) (he : f =ᶠ[𝓝 d] f') : Hb.IsBasis f' d l b := by
  refine ⟨h.hyper, ?_, h.positive, ?_⟩
  · rw [← he.fderiv_eq]
    exact h.step
  · rw [← he.fderiv (𝕜 := ℝ) |>.fderiv_eq]
    exact h.neg

omit hc in
/-- Certify a bridge using a frame for the actual return computed at the hinge. -/
lemma atBridge_of_flight [Hb.BridgeAPI] {P τ : ℝ} {a : Cut} {l b}
    (ht : Through g {z | ContDiffAt ℝ 4 g z} 0 e P)
    (hf : ray g 0 e P = e) (hp : Function.Periodic g (tx P 0)) (he : rad e.2 = 1)
    (hτ : τ ∈ Ioo 0 P) (ha : a.Global)
    (hc : ContDiff ℝ ∞ a.coord) (hs : ContDiff ℝ ∞ a.space) (hv : a.Valid (ray g 0 e τ))
    (hb : Hb.IsBasis (Cut.flight g τ (τ + P) a a) (a.chart (ray g 0 e τ)) l b) :
    Hb.AtBridge P g e b := by
  let u : VSeam := ⟨a, τ, P, {z | ContDiffAt ℝ 4 g z}⟩
  have hu : u.Good :=
    ⟨isOpen_iff_mem_nhds.mpr (fun _ h => ContDiffAt.eventually (n := 4) h (by decide)),
      echo_cd4 hp, ha, hc, hs, hτ.1.trans hτ.2⟩
  have hg : u.Smooth 2 g :=
    smooth (by decide) (by decide) fun _ h => ContDiffAt.of_le (n := 4) h (by decide)
  have hv' : u.Facing g e := ⟨ht.sub (Icc_subset_uIcc ⟨hτ.1.le, hτ.2.le⟩), hv⟩
  obtain ⟨hh, hf'⟩ := hv'.fixed hu ht hf
  have := hh.atBridge hu hg hg hf' (basis_congr hb (hh.flight hu hp))
  rwa [hv'.seam_chart, normed_eq he] at this

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.VSeam
