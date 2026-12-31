module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.RouterAndNodalStability
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.Nodal.Replay
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Leakage

/-!
# Stability of the nodal strategy, Part 2

Continues `Replay`: a priori bounds and the output-test estimate.
Still working in `[Bout]`, with the bootstrap size `M`. Think of

* `dust` as a scale cheap compared to `M`,
* `load` as a slightly more generous budget (allowing also the
  enhanced incident size `d`),
* factors up to around [550] as very cheap by comparison.

We do need this distinction: to win the output test in the sharp
case, merely estimating at the bulk scale (`load` plus such factors)
would not suffice. The actuator must actually track its aims
modulo translation with error at the `dust` scale.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw.Spool
namespace Nodal
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale] [Params] [Loom] [Bout]
open Loom Bout

open Matrix

/-!
## Continuous dynamics estimates

* Budget displacement from state, using its retarded equation in
  vacuum coordinates.
* Rewrite momentum to separate the feedback on state needed to
  estimate its impulse.
* Budget early state without the initial bootstrap bound.

In each equation we subtract off a multiple of the primitive of the
incident flow. This allows an absolute price on the remaining
sources other than the kicks.
-/

variable {t : 𝓡}
section
variable {u : 𝓡} {p : Event}

lemma z_source (ht : t ∈ span) : Source Ω (slice z t) := z_payload.source (venue.span ht)

abbrev prim := integrate start s.Q

lemma prim_reg : RegularOn prim b.dom :=
  reg_integrate board trial.reg start_mem

lemma prim_deriv (hp : p ∈ b.dom) : HasRegularDerivAlongAt p (1, 0) prim (s.Q p) :=
  D_integrate board trial.reg start_mem hp

lemma prim_price (ht : t ∈ span) : Tab space (slice prim t) (cost 548 * d) :=
  trial.integral _ ht

lemma prim_short (hu : u ∈ span) (ht : t ∈ span) (h : ‖t - u‖ ≤ ‖mesh‖) :
    Tab space (slice prim t - slice prim u) ((cost 608)⁻¹ * c.size) := by
  refine (trial.small _ hu _ ht h).congr op fun _ hx =>
    (interval_eq_sub board prim_reg (venue.span hu) (venue.span ht) hx
      (fun _ hr => (prim_deriv (dom (between_span hu ht hr) hx)).eqn)).symm

/-! ## Displacement -/

lemma behind_deriv (hp : p ∈ b.slab span) :
    HasRegularDerivAlongAt p (1, 0) (y - prim) (g.Av p *ᵥ y p + g.tr Ω z p) := by
  have h := Loom.sub hp
  refine ((board.dot_at run.displacement h).sub (prim_deriv h)).of_eq ?_
  rw [run.kinematics p hp, Vie.vo, Pi.add_apply]
  abel

/-- Adjusted displacement in the dual vacuum frame. -/
abbrev lag : FieldOn AsymptoticVector3 := fun p => (G p)ᵀ *ᵥ (y p - prim p)

lemma lag_reg : RegularOn lag b.dom :=
  vie.regG.transpose.mulVec (run.displacement.sub prim_reg)

lemma lag_deriv (hp : p ∈ b.slab span) :
    dot lag p = (G p)ᵀ *ᵥ (g.Av p *ᵥ prim p + g.tr Ω z p) := by
  refine (vie.D_pull_dual board (Loom.sub hp) ((behind_deriv hp).of_eq ?_)).eqn
  rw [Pi.sub_apply, mulVec_sub]
  abel

variable [HarmonicTransfer.FarApart]

omit [Bout] in
lemma steady (ht : t ∈ span) :
    Steady Ω (∅ ∪ PressureLaw.width) (g.shot t).Y :=
  day.move.steady (span_wide ht) (by
    rw [empty_union]
    exact hor_ball.trans (ball_subset (by trop)))

variable [Projection]

omit [Bout] in
lemma transfer (ht : t ∈ span) {f : Profile} {A} (hf : Source Ω f) (h : Tab space f A) :
    Tab space ((g.shot t).tr Ω f) A :=
  ((photo ht).tr_shot openΩ).tab (steady ht) hf.tucked h

/-- Given a bound on state over the preceding interval, integrate
in the vacuum frame to estimate displacement. -/
lemma y_price (ht : t ∈ span) {A}
    (hz : ∀ r ∈ uIcc start t, Tab space (slice z r) A) :
    Tab space (slice y t) (cost 549 * (A ⊔ d)) := by
  have p := increment lag_reg start_span ht fun r hr =>
    have h := between_span start_span ht hr
    ((atG h).transpose.mulVec (((atAv h).mulVec (prim_price h)).add
      (transfer h (z_source h) (hz r hr)))).congr op (fun x hx =>
        lag_deriv (p := (r, x)) ⟨h, hx⟩)
  have q := ((atV ht).mulVec p).add (prim_price ht)
  refine (q.mono (by trop [d_nn, span_small ht, span_small start_span])).congr op fun x hx => ?_
  have init : slice lag start x = 0 := by
    rw [slice, lag, prim, integrate_same, (run.initial x hx).2, sub_self, mulVec_zero]
  have e : g.V (t, x) * (G (t, x))ᵀ = 1 := (vie.spot _ (dom ht hx)).lamp.VG
  beta_reduce
  rw [Pi.sub_apply, init, sub_zero]
  unfold slice lag
  rw [mulVec_mulVec, e, one_mulVec, sub_add_cancel]

lemma y_base (ht : t ∈ span) : Tab space (slice y t) (cost 549.1 * M) :=
  (y_price ht (fun _ hr => z_base (between_span start_span ht hr))).mono
    (by trop [trial.sizes.2, M_nn, size_M])

/-- Even at bootstrap prices, the listen pulse will be accurate:
displacement increments are cheap on mesh-size intervals. -/
lemma y_short (hu : u ∈ span) (ht : t ∈ span) (h : ‖t - u‖ ≤ ‖mesh‖) :
    Tab space (slice y t - slice y u) ((cost 607)⁻¹ * M) := by
  have p := increment (f := y - prim) (run.displacement.sub prim_reg) hu ht fun r hr =>
    have w := between_span hu ht hr
    (((atAv w).mulVec (y_base w)).add (transfer w (z_source w) (z_base w))).congr op
      (fun x hx => (behind_deriv (p := (r, x)) ⟨w, hx⟩).eqn)
  refine ((p.add (prim_short hu ht h)).mono (by trop [h, size_M, M_nn])).congr op ?_
  intro x _
  simp only [Pi.sub_apply, slice]
  rw [sub_sub_sub_comm, sub_add_cancel]

end

/-! ## Renormalized momentum equation -/

section

abbrev feedback (t : 𝓡) (f : Profile) : Profile :=
  fun x => g.Av (t, x) *ᵥ f x - g.B (t, x) *ᵥ (g.shot t).tr Ω f x

abbrev relief : FieldOn AsymptoticVector3 := fun p => g.B p *ᵥ prim p

/-- Remove the contribution of the primitive of the incident. -/
def adjusted := z - relief

omit [Bout] in
lemma B_payload : b.Payload g.B :=
  payload vie.regB day.support

lemma adjusted_payload : b.Payload adjusted :=
  z_payload.sub (B_payload.map (vie.regB.mulVec prim_reg)
    (fun _ _ h => by rw [relief, h, zero_mulVec]))

lemma adjusted_start {x} (hx : x ∈ Ω) :
    slice adjusted start x = 0 := by
  rw [slice, adjusted, Pi.sub_apply, relief, prim, integrate_same, (run.initial x hx).1,
    mulVec_zero, sub_self]

variable [HarmonicTransfer.FarApart]

lemma relief_price (ht : t ∈ span) :
    Tab space (slice relief t) (cost 549 * load) :=
  ((atB ht).mulVec (prim_price ht)).mono (by trop [d_le, load_nn])

/-- Apart from feedback and kicks, a low-cost force. -/
lemma natural_price (ht : t ∈ span) :
    Tab space (slice (dot adjusted) t - slice kicks t + feedback t (slice z t))
      (cost 549 * load) := by
  have p := (at_time err_price ht).sub ((dotB ht).mulVec (prim_price ht))
  refine (p.mono (by trop [err_M, M_nn, dust_le, d_le])).congr op fun x hx => ?_
  have w := dom ht hx
  have h := ((board.dot_at run.state w).sub
    ((board.dot_at vie.regB w).mulVec (prim_deriv w))).eqn
  change dot adjusted (t, x) = _ at h
  beta_reduce
  simp only [Pi.add_apply, Pi.sub_apply, feedback, slice, h]
  rw [eq_sub_of_add_eq (momentum (p := (t, x)) ⟨ht, hx⟩),
    Vie.vo, Pi.add_apply, Vie.tr, mulVec_add]
  abel

variable [Projection]

omit [Bout]
variable {f j : Profile}

lemma feedback_source (ht : t ∈ span) (hf : Source Ω f) :
    Source Ω (feedback t f) := by
  have h := B_payload.source (venue.span ht)
  exact (hf.map ((atAv ht).reg.mulVec hf.reg) (fun _ _ e => by rw [e, mulVec_zero])).sub
    (h.map (h.reg.mulVec (((photo ht).tr_shot openΩ).reg hf)) (fun _ _ e => by rw [e, zero_mulVec]))

lemma feedback_diff (ht : t ∈ span) (hf : Source Ω f) (hj : Source Ω j)
    {A} (h : Tab space (f - j) A) :
    Tab space (feedback t f - feedback t j) (cost 545 * A) := by
  refine ((((atAv ht).mulVec h).sub ((atB ht).mulVec (transfer (f := f - j) ht (hf.sub hj) h))).mono
    (max_le le_rfl le_rfl)).congr op fun x hx => ?_
  beta_reduce
  rw [((photo ht).tr_shot openΩ).sub hf hj hx, Pi.sub_apply, Pi.sub_apply]
  simp only [Pi.sub_apply, mulVec_sub]
  exact sub_sub_sub_comm ..

end

/-! ## Early absorption -/

section
variable [HarmonicTransfer.FarApart] [Projection]

/-- To get the good startup price, write in terms of the actual,
not vacuum, geometry. -/
lemma feedback_dawn (ht : t ∈ dawnSpan) {A} (hz : Tab space (slice z t) A) :
    Tab space (feedback t (slice z t)) (startup * A) := by
  have ts := dawn_sub ht
  have hd : t ∈ dawn.span :=
    ⟨(hand_mono (by norm_num)).trans ht.1, ht.2.trans (first_short.le.trans
      (hand_mono (by norm_num)))⟩
  have hs : (sunny.spatial Ω).Gives space :=
    Drum.Gives.sunny_plain.spatial
  have p := (day.dawn_A.slice (venue.span ts) hd).restrict hs
  have q : Tab space (slice g.B t) startup := (p.transpose.sub p).mono (max_le le_rfl le_rfl)
  have u := ((photo ts).leray_shot openΩ).tab (steady ts) (z_source ts).tucked hz
  refine (((p.transpose.mulVec hz).sub (q.mulVec u)).mono
    (max_le le_rfl le_rfl)).congr op fun x hx => ?_
  have h : (slice g.A t x)ᵀ - g.Av (t, x) = g.B (t, x) * ((g.shot t) x).L.proj :=
    (vie.spot _ (dom ts hx)).vac_diff
  beta_reduce
  rw [feedback, Shot.tr, mulVec_sub, mulVec_mulVec, ← h, sub_mulVec]
  unfold slice
  abel

/-- Until the first node we can improve the state budget directly:
integrate the adjusted momentum equation (no kicks), then absorb
using the startup price of the endogenous term. -/
lemma z_early (ht : t ∈ dawnSpan) :
    Tab space (slice z t) (cost 549 * load) := by
  let S := {A : ℝ | ∀ r ∈ dawnSpan, Tab space (slice z r) A}
  let Z := sInf S
  have ne : S.Nonempty := ⟨M, fun _ h => z_base (dawn_sub h)⟩
  have lo : BddBelow S := ⟨0, fun _ h => (h _ ht).nonneg⟩
  have hz : Z ∈ S := fun _ h => Tab.sInf ne (fun _ hh => hh _ h)
  have nn := (hz _ ht).nonneg
  have sharpen (r) (hr : r ∈ dawnSpan) :
      Tab space (slice (dot adjusted) r) (cost 549 * load ⊔ startup * Z) := by
    have p := natural_price (dawn_sub hr)
    rw [silent hr, sub_zero] at p
    exact (p.sub (feedback_dawn hr (hz _ hr))).congr op (fun _ _ => (add_sub_cancel_right ..).symm)
  have bound : Z ≤ cost 549 * load ⊔ ‖margin‖ * (startup * Z) := by
    refine csInf_le lo (fun r hr => ?_)
    have sub := dawn_ord.uIcc_subset (left_mem_Icc.mpr first_in.1) hr
    have p := increment adjusted_payload.reg start_span (dawn_sub hr) (fun _ h => sharpen _ (sub h))
    refine ((p.add (relief_price (dawn_sub hr))).mono
      (by trop [dawn_short hr, load_nn, nn])).congr op ?_
    intro x hx
    beta_reduce
    rw [Pi.sub_apply, adjusted_start hx, sub_zero]
    exact (sub_add_cancel ..).symm
  exact (hz _ ht).mono (by trop [bound, load_nn])

end

/-!
## The translation remainder

* Interpolation. The memory replay of the state, together with the
  recording formula, estimates the state modulo lifts.
* Impulse estimate. The remaining apparent degree of freedom is in
  fact controlled by integrating the impulse in the translation gauge.
-/
section

variable {i : Node}

omit [Bout] in
lemma pay {f j : Profile} {A B}
    (h : Tab space (f - j) A) (hj : Tab space j B) : Tab space f (A ⊔ B) :=
  sub_add_cancel f j ▸ h.add hj

/-- Rotational part of state. -/
abbrev spin (t : 𝓡) : Profile := fun x => g.B (t, x) *ᵥ y (t, x)

/-- Cost modulo translation lifts. -/
def Modulo t (f : Profile) A :=
  ∃ w, Tab space (f - inlay t w) A

omit [Bout] in
lemma modulo {f : Profile} {A} (h : Tab space f A) : Modulo t f A :=
  ⟨0, h.congr op (by intro x _; rw [Pi.sub_apply, inlay, mulVec_zero, sub_zero])⟩

omit [Bout] [Loom] in
lemma diagonal (x y u : Profile) :
    blend i t (x + u) (y + u) = blend i t x y + u := by
  rw [← sub_neg_eq_add, ← sub_neg_eq_add y, blend_sub, blend_same, sub_neg_eq_add]

omit [Bout] in
lemma combine (x y : AsymptoticVector3) :
    blend i t (inlay t x) (inlay t y) = inlay t (blend i t x y) := by
  funext v
  simp only [inlay, blend, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]

variable [HarmonicTransfer.FarApart]

/-- Replay: once both memories are accurate (after adding
back `spin`), state tracks a blend. -/
lemma interpolate (ht : t ∈ tile i) {f j : Profile} {A B}
    (l : Modulo t (m i + spin t - f) A)
    (r : Modulo t (prior i + spin t - j) A)
    (h : cost 546 * dust ⊔ A ≤ B) :
    Modulo t (slice z t - blend i t f j) B := by
  obtain ⟨x, hx⟩ := l
  obtain ⟨u, hu⟩ := r
  have p := blend_price i t hx hu
  rw [blend_sub, blend_sub, diagonal, combine] at p
  refine ⟨blend i t x u, (((replay ht).add p).mono h).congr op ?_⟩
  intro x _
  simp only [Pi.sub_apply, Pi.add_apply, slice, remnant, spin]
  abel

variable [Projection]

/-- The listen pulse estimates the spin at any nearby time. -/
lemma observed (ht : t ∈ span) (h : ‖t - time i‖ ≤ ‖mesh‖) :
    Tab space (obs i - spin t) dust := by
  have p := pulse_estimate start_span finish_span run.displacement (y_base ht).reg
    (earlier i) (A := (cost 607)⁻¹ * M) (by trop [M_nn]) fun r _ ne => by
      have hr := pulse_support ne
      refine y_short ht (listen_fits i hr) ?_
      exact um_trans' (listen_short ne) h
  rw [listen_mass, one_smul] at p

  have q := increment vie.regB (time_span i) ht fun _ hr =>
    dotB (between_span (time_span i) ht hr)
  refine ((((atB (time_span i)).mulVec p).sub (q.mulVec (y_base ht))).mono
    (by trop [h, M_nn])).congr op fun x _ => ?_
  beta_reduce
  simp only [Pi.sub_apply, mulVec_sub, sub_mulVec, sub_sub_sub_cancel_right]
  rfl

lemma credit_price (i) : ‖credit i‖ ≤ cost 549.2 * M := by
  have ht := time_span i
  have p := observed (i := i) ht (by simp)
  have o := norm_vol ht (obs_source i) (pay p ((atB ht).mulVec (y_base ht)))
  have w := norm_vol ht (inc_source i) (incoming_bill.tab i)
  unfold credit μ
  trop [M_nn, o, w]

/-- Accuracy of memory. This is the memory formula
(`slip_price`), allowing for listening error and moving
the lift to a nearby time. -/
lemma accurate (ht : t ∈ span) (h : ‖t - time i‖ ≤ ‖mesh‖) :
    Modulo t (m i + spin t - intended i) dust := by
  have p := increment game.price.reg (time_span i) ht fun _ hr =>
    at_time (game.slope.restrict plan_plain.box) (between_span (time_span i) ht hr)
  have q := ((slip_price i).sub (observed ht h)).sub (p.mulVec (Tab.const (credit i)))
  refine ⟨credit i, (q.mono (by trop [h, credit_price i, M_nn, err_M])).congr op ?_⟩
  intro x _
  simp only [slip, Pi.add_apply, Pi.sub_apply, inlay, sub_mulVec, slice]
  abel

/-- After the first tile, state tracks a blend of the last
two aims modulo lifts. This sharp estimate is what will let us
win the contest in case of a `Lock`. -/
theorem two_aims (ht : t ∈ tile i) (hi : i ≠ first) :
    Modulo t (slice z t - blend i t (intended i) (intended (prev i))) (cost 546 * dust) := by
  have ts := tile_sub i ht
  refine interpolate ht (accurate ts (near ht)) ?_ (by trop [M_nn])
  rw [prior, ite_eq_right hi]
  exact accurate ts (near_prev ht hi)

lemma rough (ht : t ∈ span) (h : ‖t - time i‖ ≤ ‖mesh‖) :
    Modulo t (m i + spin t - 0) (cost 549.1 * load) := by
  obtain ⟨w, p⟩ := accurate ht h
  rw [sub_right_comm] at p
  rw [sub_zero]
  exact ⟨w, (pay p (trial.aims i)).mono (by trop [d_le, dust_le, load_nn])⟩

/-- At the bulk scale, we can cover even the missing memory
on the first tile by using early estimates on state. -/
lemma dummy (ht : t ∈ tile first) : Tab space (spin t) (cost 549.1 * load) := by
  have ts := tile_sub _ ht
  have hs := time_span first
  have p := y_price hs (fun _ hr => z_early
    (dawn_ord.uIcc_subset (left_mem_Icc.mpr first_in.1) first_in hr))
  have q := pay (y_short hs ts (near ht)) p
  exact ((atB ts).mulVec q).mono (by trop [d_le, dust_le, M_nn])

/-- At the bulk scale, state is tracked modulo lifts by zero. -/
theorem near_lift (ht : t ∈ span) : Modulo t (slice z t) (cost 549.1 * load) := by
  rcases cover ht with h | ⟨i, h⟩
  · exact modulo ((z_early h).mono (by trop [load_nn]))
  rw [← show slice z t - blend i t 0 0 = slice z t by rw [blend_same, sub_zero]]
  refine interpolate h (rough ht (near h)) ?_ (by trop [dust_le, load_nn])
  unfold prior
  split
  · subst i
    rw [zero_add, sub_zero]
    exact modulo (dummy h)
  · exact rough ht (near_prev h ‹_›)

end

/-! ## Impulse -/

section

/-- Adjusted impulse. -/
def J := g.volume Ω adjusted

lemma J_reg : RegularOn J b.U := vie.reg_volume board adjusted_payload

variable [HarmonicTransfer.FarApart] [Projection]

/-- Choose a canonical lift tracking state: the one
corresponding to the *adjusted* impulse. -/
lemma residual (ht : t ∈ span) :
    Tab space (slice z t - inlay t (J t)) (cost 549.2 * load) := by
  obtain ⟨w, h⟩ := near_lift ht
  have p : Tab space (slice adjusted t - inlay t w) _ :=
    (h.sub (relief_price ht)).congr op (fun _ _ => sub_right_comm ..)
  have hs : Source Ω (slice adjusted t) := adjusted_payload.source (venue.span ht)
  have hw := inlay_source ht w
  have eq : μ t (slice adjusted t - inlay t w) = J t - w := by
    rw [μ_sub ht hs hw, μ_inlay ht]
    rfl
  have small := (congrArg norm eq.symm).trans_le (norm_vol ht (hs.sub hw) p)
  refine ((h.sub (tab_inlay ht (J t - w))).mono (by trop [small, load_nn])).congr op ?_
  intro x _
  simp only [inlay, mulVec_sub, Pi.sub_apply, sub_sub_sub_cancel_right]

/-- Integrate momentum in space and replace state by the lift:
a finite-dimensional ODE up to errors. No kicks, as they balance. -/
lemma J_ode (ht : t ∈ span) :
    ‖dirDerivWithin univ 1 J t + effect (g.shot t) Ω (inlay t (J t))‖ ≤ cost 549.3 * load := by
  let f := slice (dot adjusted) t
  have hf : Source Ω f :=
    (adjusted_payload.deriv board.openU.isOpen op (1, 0)).source (venue.span ht)
  obtain ⟨hk, zero⟩ := kicks_free ht
  have hw := inlay_source ht (J t)
  let j := feedback t (inlay t (J t))
  have hj : Source Ω j := feedback_source ht hw
  have hs : Source Ω (f - slice kicks t) := hf.sub hk
  have eq : μ t (f - slice kicks t + j) = dirDerivWithin univ 1 J t +
    effect (g.shot t) Ω (inlay t (J t)) := by
    rw [μ_add ht hs hj, μ_sub ht hf hk, zero, sub_zero, J,
      vie.dirDerivWithin_volume board adjusted_payload (venue.span ht)]
    rfl
  have p : Tab space (f - slice kicks t + j) _ :=
    ((natural_price ht).sub (feedback_diff ht (z_source ht) hw (residual ht))).congr op
      (fun _ _ => by simp only [Pi.add_apply, Pi.sub_apply, add_sub_assoc, sub_sub_cancel]; rfl)
  rw [← eq]
  exact (norm_vol ht (hs.add hj) p).trans (by trop [load_nn])

open Topology

/-- Go into the frame of the fundamental solution `U` for the
impulse ODE. Now we have an absolute derivative bound and can
estimate by the MVT. -/
theorem J_price (ht : t ∈ span) :
    ‖J t‖ ≤ cost 549.5 * load := by
  obtain ⟨U, V, k⟩ := game.gauge
  let H r := V r *ᵥ J r
  have reg : RegularOn H b.U := k.vprice.reg.mulVec J_reg
  have rep : EqOn J (fun x => U x *ᵥ H x) span := by
    intro r hr
    dsimp [H]
    rw [mulVec_mulVec, k.id r hr, one_mulVec]
  have sub := between_span start_span ht
  have mid := uIoo_subset_uIcc_self.trans sub
  have opn r (hr : r ∈ uIoo start t) : b.U ∈ 𝓝 r :=
    board.openU.isOpen.mem_nhds (venue.span (mid hr))
  have price r (hr : r ∈ uIoo start t) : ‖dirDerivWithin univ 1 H r‖ ≤ cost 549.4 * load := by
    have hs := mid hr
    have dJ := (dirDerivWithin_congr_open isOpen_Ioo hr (rep.mono mid) 1).trans
      ((k.u.reg.regAt (opn r hr)).cdr.dirDerivWithin_mulVec (reg.regAt (opn r hr)).cdr 1)
    have km := k.ode r hs (H r)
    have d : ‖U r *ᵥ dirDerivWithin univ 1 H r‖ ≤ cost 549.3 * load := by
      have h := J_ode hs
      unfold inlay at h
      rw [rep hs, dJ, add_right_comm, km, zero_add] at h
      exact h
    rw [← one_mulVec (dirDerivWithin univ 1 H r), ← mul_eq_one_comm.mp (k.id r hs), ← mulVec_mulVec]
    exact (norm_mulVec_le ..).trans (by
      trop [d, k.vprice.norm (venue.span hs) (span_wide hs), load_nn])
  have dt := (reg.ni.mono (sub.trans venue.span)).norm_sub_le
    (fun r hr => ((reg.regAt (opn r hr)).cdat 1).hasDerivAt) price
  have init : J start = 0 :=
    ((g.shot start).vol_congr (g := 0) (fun _ hx => adjusted_start hx)).trans (μ_zero start)
  rw [show H start = 0 by unfold H; rw [init, mulVec_zero], sub_zero] at dt
  rw [rep ht]
  exact (norm_mulVec_le ..).trans (by
    have h := k.u.norm (venue.span ht) (span_wide ht)
    trop [span_small ht, span_small start_span, dt, h, load_nn])

/-! ## Close the bootstrap -/

theorem z_price (ht : t ∈ span) : Tab space (slice z t) (cost 549.6 * load) :=
  (pay (residual ht) (tab_inlay ht (J t))).mono (by trop [J_price ht, load_nn])

lemma y_final (ht : t ∈ span) : Tab space (slice y t) (cost 549.7 * load) :=
  (y_price ht (fun _ hr => z_price (between_span start_span ht hr))).mono
    (by trop [load_nn, d_le])

/-- Read the memory back from state and displacement
using `replay` at the tile endpoint. -/
lemma memory_final (i) : Tab space (m i) (cost 549.8 * load) := by
  have ht := tile_sub i (right_mem i)
  have p := replay (right_mem i)
  rw [blend, weight_end, one_smul, sub_self, zero_smul, add_zero] at p
  exact ((((z_price ht).sub ((atB ht).mulVec (y_final ht))).sub p).mono
    (by trop [load_nn, dust_le])).congr op (fun _ _ => (sub_sub_cancel ..).symm)

/-- The sharp scale in `load` contracts: size never needed
to exceed the bulk price of inputs and error. -/
theorem absorb : M ≤ cost 550 * c.size ⊔ cost 623 * e := by
  have h : M ≤ floor ⊔ cost 549.8 * load :=
    lowest ⟨le_sup_left, fun i => (memory_final i).mono le_sup_right, fun _ ht =>
      (z_price ht).mono ((by trop [load_nn] : _ ≤ cost 549.8 * load).trans le_sup_right)⟩
  unfold floor load at h
  trop [h, trial.contest.nonneg, trial.sizes.2]

end

/-! ## Read the contest score from interpolation. -/

local notation "observe" => test v s

variable {f h : Profile}

lemma observe_smul (hf : Source Ω f) (r : 𝓡) :
    observe (r • f) = r • observe f :=
  Eq.trans (labelIntegral_congr (fun x _ => dotProduct_smul r (s.probe x) (f x)))
    (labelIntegral_smul openΩ (hf.dot_left trial.probe.reg) r)

lemma observe_price {A} (hf : Source Ω f) (p : Tab space f A) :
    ‖observe f‖ ≤ cost 540 ^ 3 * (cost 548 * A) :=
  venue.norm_test trial.probe hf p.nonneg fun _ hx => p.norm hx trivial

lemma observe_blend (i t) (hf : Source Ω f) (hh : Source Ω h)
    {w : 𝓡} {A} (hf' : ‖observe f - w‖ ≤ A) (hh' : ‖observe h - w‖ ≤ A) :
    Source Ω (blend i t f h) ∧ ‖observe (blend i t f h) - w‖ ≤ A := by
  have x : Source Ω (weight i t • f) := hf.smul_left (.const _)
  have y : Source Ω ((1 - weight i t) • h) := hh.smul_left (.const _)
  refine ⟨x.add y, ?_⟩
  rw [blend, venue.test_add trial.probe.reg x y, observe_smul hf, observe_smul hh]
  change ‖blend i t _ _ - w‖ ≤ _
  rw [← blend_same (i := i) (t := t) w, ← blend_sub]
  unfold blend
  trop [hf', hh', weight_price i t, other_price i t]

variable [HarmonicTransfer.FarApart] [Projection]

/-- Either even the bulk price wins, or the contest has a
`Lock`: at the scoring instant (a late time), both aims in
`two_aims` already score and the lift is invisible. -/
lemma win : c.Win v s z (cost 666 * e) := by
  have ht := trial.contest.instant
  have sz := z_source ht
  change ‖observe (slice z c.instant) - c.target‖ ≤ c.tol ⊔ _
  rcases trial.forecast with ⟨target, cheap⟩ | lock
  · have p := observe_price sz (z_price ht)
    unfold load at p
    trop [p, target, cheap, trial.contest.tol, trial.contest.nonneg, run.nonneg, absorb]
  obtain ⟨i, hi, h⟩ := late_cover ht lock.late
  obtain ⟨w, p⟩ := two_aims h hi
  let u := blend i c.instant (intended i) (intended (prev i))
  obtain ⟨su, on_target⟩ : Source Ω u ∧ ‖observe u - c.target‖ ≤ c.tol :=
    observe_blend _ _ (aim_mean i).1 (aim_mean (prev i)).1
      (lock.close i (near h)) (lock.close _ (near_prev h hi))
  have sw := inlay_source ht w
  have sd : Source Ω (slice z c.instant - u) := sz.sub su
  have sx : Source Ω (slice z c.instant - u - inlay c.instant w) := sd.sub sw
  have small := observe_price sx p
  rw [venue.test_sub trial.probe.reg sd sw, show observe (inlay c.instant w) = 0 from lock.blind w,
    sub_zero, venue.test_sub trial.probe.reg sz su] at small
  rw [← sub_add_sub_cancel _ (observe u)]
  trop [small, on_target, trial.contest.tol, trial.contest.nonneg, absorb]

theorem bounds : Latch.Bounds c s m z y e := by
  have lim : M ≤ cost 666 * (c.size ⊔ e) := by trop [absorb, trial.contest.nonneg]
  have nn := M_nn.trans lim
  have lim' : cost 549.7 * load ≤ cost 666 * (c.size ⊔ e) := by
    unfold load
    trop [absorb, trial.contest.nonneg, trial.sizes.2]
  exact {
    memory := fun i => (m_base i).mono lim
    state := Tab.of_slice board run.state nn (fun _ _ => rfl)
      (fun _ ht _ => (z_base ht).mono lim)
    displacement := Tab.of_slice board run.displacement nn (fun _ _ => rfl)
      (fun _ ht _ => (y_final ht).mono lim')
    score := win
  }

end Nodal

public theorem makeLatches [Projection] :
    WStep (HarmonicTransfer.FarApart) (: Latches) := by
  filter_upwards with p
  intros
  constructor
  intro loom
  refine ⟨Nodal.K, Nodal.valid, ?_⟩
  intro c s d trial m z y e run
  let : Nodal.Bout := ⟨c, s, d, trial, m, z, y, e, run⟩
  exact Nodal.bounds

end PressureFeedback.PressureLaw.Spool

end

end OAI.MathematicalPhysics.NavierStokes
