module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicHopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI

/-!
# Relay propagation (Part 1)

Operations for master drives and relays on the tuned layout. Rough estimates,
nonlinear flow, linear-through-strong-pumps operation at the fundamental.
See also `Sharp` for the sharper split estimates and central operator.
This file works from bare contracts (class `Kit`) on shots, drives,
scatter estimates etc.; instantiation via `Logic.Link`. See
`Circuit.Active` (`send`, `transfer`; `flow`, `via` along a prefix).
As there, we call transfer "linear" as shorthand: it is so modulo
negligible, on its domain, for moderate scalars.

* Apply the step pricing rules through full nonlinear chain,
  from both the rough cap and finer caps (twist); budgets.
  `Stocked.transport` gives also plot preservation and
  associated Lipschitz bound.
* Through a step apply the linearization rules for the single
  signal (at any allowed tone). When that trace is close
  to fundamental, this gets compared to fundamental-only
  transfer. This high precision approximation persists through
  the line (`Stocked.approx`).
* Finer-cap linear transfer, with a footprint bound and
  covariance (in the plot sense) under translation, by composing along
  the screen pulls.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay

set_option autoImplicit false

open Ep (K Feed RefTime)
open Scale
variable [Epoch]

open scoped EvRW Price

/-! ## Hop timing and comparison -/

variable {d : ℝ} {f f' : ℋ LF}
variable {τ : RefTime}
variable {h : ℋ Hop}
variable {u u' : ℋ HTrace} {c : ℝ}

namespace ActiveHop
variable (H : ActiveHop h) (k : ℋ ℤ)
include H

variable [Kit]

theorem sync
    (hf : Light topCap f) (hf' : Light topCap f') (he : τ.Agrees Ep.lfView f f')
    (hk : τ.has (Ep.mark (k + h.ticks))) (hu : K.TrSimilar u u')
    (a : ℋ Addr) (ha : Ev (a ∈ h.gate.ins)) :
    K.TrSimilar (h.feed f k u a) (h.feed f' (k + τ.epochs) u' a) := by
  rcases leaf_cases ha with e | ⟨i, e⟩
  · evrw [e]
    exact hu
  · evrw [e]
    simp only [Hop.feed_leg]
    exact (H.pump i).sync hf.bank hf'.bank τ (bank_agrees hf hf' he) k (H.input_time hk)

variable [Ladder]

omit [Kit] in
theorem data_zero (hd : FineWidth d) (hf : Light d f) :
    StepData (d + Ep.a) (-1) h.gate f (h.feed f k 0) :=
  H.data k hd hf .zero (by price) le_rfl

omit [Kit] in
theorem data_step (hf : Light topCap f) (hu : Ep.Safe topCap (-stepBudget) u) :
    StepData 0.051 (-stepBudget) h.gate f (h.feed f k u) :=
  data_top (H.data k top_fin hf hu le_rfl (by price))

omit [Kit] in
theorem data_ready (hf : Light topCap f) :
    StepData 0.051 (-1) h.gate f (h.feed f k 0) :=
  data_top (H.data_zero k top_fin hf)

/-! ## Nonlinear relay -/

theorem send_safe (hd : FineWidth d) (hf : Light d f)
    (hr : 1.1 * Ep.z ≤ d + Ep.a ∨ Ev h.output.zone.Supply)
    (hu : Ep.Safe d c u) (hs : -stepBudget ≤ c) (hc : c ≤ -rowSlack) :
    Ep.Safe d (8 * c) (h.send f k u) := by
  have x := cap_step (H.data k hd hf hu hs (hc.trans (by price)))
    ⟨le_add_of_nonneg_left hd.1, hr⟩ (H.glide _) k (hlink h) hc
  rwa [add_sub_cancel_right] at x

omit [Ladder] in
theorem rule : StepRule h.gate k row.out :=
  Pricing.step H.gate k (hlink h)

theorem send_real (hf : Light topCap f) (hu : Ep.Safe topCap (-stepBudget) u) (hr : K.TrReal u) :
    K.TrReal (h.send f k u) := by
  apply (H.rule k).real (H.data_step k hf hu)
  intro a ha
  rcases leaf_cases ha with e | ⟨i, e⟩
  · evrw [e]
    exact hr
  · evrw [e]
    simp only [Hop.feed_leg]
    exact (H.fit_fuel k top_fin hf i).real

theorem send_zero (hf : Light topCap f) (hu : Ep.Safe topCap (-stepBudget) u) (hz : K.TrVanish u) :
    K.TrVanish (h.send f k u) := by
  apply PriceCells.step_null (H.data_step k hf hu) k (hlink h) (fun a => a = leaf 0)
  · evt []
    simp only [Hop.keys, Finset.mem_singleton, forall_eq, Hop.row_eq]
    exact fun _ => ⟨(0 : Fin 3), rfl⟩
  · intro a _ e
    evrw [e]
    exact hz

theorem send_plot {m : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Light topCap (f t))
    (hp : Ep.lfView.Plot m f)
    {u : ℋ (ℝ → HTrace)}
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Ep.Safe topCap (-stepBudget) (u t))
    (hpu : K.TrPlots m u) :
    K.TrPlots m (fun t => h.send (f t) k (u t)) :=
  (H.rule k).plot (fun t ht => H.data_step k (hf t ht) (hu t ht)) hp (H.plots k hf hp hpu)

theorem send_sync (hf : Light topCap f) (hf' : Light topCap f')
    (hu : Ep.Safe topCap (-stepBudget) u) (hu' : Ep.Safe topCap (-stepBudget) u')
    (he : τ.Agrees Ep.lfView f f') (hk : τ.has (Ep.mark (k + h.ticks)))
    (hes : K.TrSimilar u u') :
    K.TrSimilar (h.send f k u) (h.send f' (k + τ.epochs) u') :=
  (H.rule k).sync (H.data_step k hf hu) (H.data_step _ hf' hu') (root_agrees he _ _) hk
    (H.sync k hf hf' he hk hes)

omit [Ladder] in
theorem live : Live h.input := by
  simpa only [Hop.consumes_zero] using H.gate.consumes (leaf_in h 0)

omit [Ladder] in
theorem pump_live (i : Bool) : Live (h.pump i) := by
  simpa only [Hop.consumes_leg] using H.gate.consumes (leaf_in h (leg i))

omit [Ladder] in
theorem input_eq {r : ℋ Run} (hr : HasBank h.layout h.program r)
    (he : K.TrSimilar (r.take h.input k) u) (a : ℋ Addr) (ha : Ev (a ∈ h.gate.ins)) :
    K.TrSimilar (r.input h.gate k a) (h.feed r.lf k u a) := by
  rcases leaf_cases ha with e | ⟨i, e⟩
  · evrw [e]
    exact he
  · evrw [e]
    simp only [Run.input, Hop.consumes_leg, Hop.feed_leg]
    refine (hr.exec.join (H.pump_live i) ?_ k).trans ((H.pump i).delivers (H.has hr i) k)
    evt []
    rintro (he | ⟨he, _⟩) <;> cases he

end ActiveHop

theorem exec_step [Ladder] [Kit] {r : ℋ Run} (hr : Exec 0.051 r)
    {g : ℋ Gate} {v : ℋ Feed} (S : StepData 0.051 (-stepBudget) g r.lf v) (k : ℋ ℤ)
    (h : ∀ a : ℋ Addr, Ev (a ∈ g.ins) → K.TrSimilar (r.input g k a) (v a))
    {a : ℋ Addr} (ha : Ev (a ∈ g.links)) :
    K.TrSimilar (r.output g k a) (g.step r.lf k v a) := by
  have d : StepData 0.051 (-stepBudget) g r.lf (r.input g k) :=
    ⟨S.gate, le_rfl, le_rfl, hr.good, fun ha =>
      (hr.take (S.gate.consumes ha) k).safe.mono le_rfl (by price)⟩
  have he := (Pricing.step S.gate k ha).sync d S (root_agrees here_agrees _ _)
    (by simp [Ep.RefTime.here_has]) h
  simp only [Ep.RefTime.here, add_zero] at he
  exact (hr.eqn S.gate k ha).trans he

theorem ActiveHop.output_eq [Ladder] [Kit] (H : ActiveHop h) (k : ℋ ℤ)
    {r : ℋ Run} (hr : HasBank h.layout h.program r)
    (hu : Ep.Safe topCap (-stepBudget) u)
    (he : K.TrSimilar (r.take h.input k) u) :
    K.TrSimilar (r.give h.output (k + h.ticks)) (h.send r.lf k u) :=
  exec_step hr.exec (H.data_step k (light_bank hr.good) hu) k (H.input_eq k hr he) (hlink h)

/-! ## Nonlinear flow through a line

Get a coarse size estimate even on the whole disk (`Allowed`):
we can afford a factor 8 on the loss per step before even
approaching `stepBudget`. Then use the slack to compose all
the other step properties.
-/

namespace Stocked
variable [Ladder] [Kit] {L : ℋ Line} (P : Stocked L) (k : ℋ ℤ)
include P

private def bill (j : ℕ) := 8 ^ j * gainBudget

omit [Ladder] in
private theorem budget {j : ℕ} (hj : Index L j) : bill j ≤ lineBudget :=
  le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (P.index_le hj)) (Epoch.big_pos _).le) Kit.budget

omit P [Kit] in
private theorem slack (j : ℕ) : rowSlack ≤ bill j :=
  le_trans (show rowSlack ≤ gainBudget by price)
    (le_mul_of_one_le_left (by price) (one_le_pow₀ (by norm_num)))

private theorem safe_aux (hd : FineWidth d)
    (hr : 1.1 * Ep.z ≤ d + Ep.a ∨ Ev L.output.zone.Supply)
    (hf : Light d f) (hu : Allowed d u) {j : ℕ} (hj : Index L j) :
    Ep.Safe d (-(bill j)) (L.flow f k u j) := by
  induction j with
  | zero =>
    simpa only [Line.flow, bill, pow_zero, one_mul] using hu
  | succ j ih =>
    rw [show -(bill (j+1)) = 8 * -(bill j) by rw [bill, bill, pow_succ]; ring]
    simp only [Line.flow]
    apply (P.hop hj.lt).send_safe _ hd hf _ (ih hj.pred)
    · exact neg_le_neg ((P.budget hj.pred).trans (by price))
    · exact neg_le_neg (slack j)
    · refine hr.imp_right fun h => ?_
      evt [h]
      change (L.station j.succ).zone.Supply
      rwa [Line.station_zone _ (Nat.succ_pos j)]

theorem safe (hd : FineWidth d)
    (hr : 1.1 * Ep.z ≤ d + Ep.a ∨ Ev L.output.zone.Supply)
    (hf : Light d f) (hu : Allowed d u) {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    Ep.Safe d (-lineBudget) (L.flow f k u j) := by
  obtain ⟨i, e, hi⟩ := P.index hj
  evrw [e]
  exact (P.safe_aux k hd hr hf hu hi).mono le_rfl (neg_le_neg (P.budget hi))

theorem safe_top (hf : Light topCap f) (hu : Allowed topCap u)
    {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    Ep.Safe topCap (-lineBudget) (L.flow f k u j) :=
  P.safe k top_fin (Or.inl (by price)) hf hu hj

theorem safe_hop (hf : Light topCap f) (hu : Allowed topCap u)
    {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    Ep.Safe topCap (-stepBudget) (L.flow f k u j) :=
  (P.safe_top k hf hu hj).mono le_rfl (by price)

omit [Ladder] in
/-- Induction through stations. We can induct up to any `j ≤ count`,
for any property invariant under eventual equality. -/
private theorem along {M : (ℋ ℕ) → Prop} (zero : M 0)
    (step : ∀ i : ℕ, ActiveHop (L.hop i) → Index L i → M i → M (i+1))
    (congr : ∀ u v : ℋ ℕ, Ev (u = v) → M u → M v := by intro x y e; evrw [← e]; exact id) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → M @j := by
  intro j hj
  obtain ⟨i, e, hi⟩ := P.index hj
  apply congr _ _ (e.mono Eq.symm)
  clear e
  induction i with
  | zero => exact zero
  | succ i ih => exact step _ (P.hop hi.lt) hi.pred (ih hi.pred)

theorem real (hf : Light topCap f) (hu : Allowed topCap u) (hr : K.TrReal u) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → K.TrReal (L.flow f k u j) :=
  P.along hr (fun _ H hi ih => H.send_real _ hf (P.safe_hop k hf hu hi) ih)

theorem zero (hf : Light topCap f) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → K.TrVanish (L.flow f k 0 j) :=
  P.along TrVanish.zero (fun _ H hi ih => H.send_zero _ hf (P.safe_hop k hf Ep.Safe.zero hi) ih)

theorem plot {m : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Light topCap (f t))
    (hp : Ep.lfView.Plot m f)
    {u : ℋ (ℝ → HTrace)}
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Allowed topCap (u t))
    (h : K.TrPlots m u) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → K.TrPlots m (fun t => L.flow (f t) k (u t) j) :=
  P.along h (fun _ H hi ih =>
    H.send_plot _ hf hp (fun t ht => P.safe_hop k (hf t ht) (hu t ht) hi) ih)

end Stocked

theorem Line.plus [Cur] (L : Line) (k : ℤ) (i : ℕ) :
    k + L.elapsed i + (L.hop i).ticks = k + L.elapsed (i+1) := by
  simp only [hop]
  abel

namespace Stocked
variable [Ladder] [Kit] {L : ℋ Line} (P : Stocked L) (k : ℋ ℤ)
include P

theorem sync (hf : Light topCap f) (hf' : Light topCap f')
    (hu : Allowed topCap u) (hu' : Allowed topCap u')
    (he : τ.Agrees Ep.lfView f f') (hes : K.TrSimilar u u') :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → τ.has (Ep.mark (k + L.elapsed j)) →
      K.TrSimilar (L.flow f k u j) (L.flow f' (k + τ.epochs) u' j) := by
  refine P.along (fun _ => hes) (fun i H hi ih => ?_)
  simp only [Line.flow, ← Line.plus]
  intro hk
  have x := H.send_sync (k + L.elapsed i) hf hf'
    (P.safe_hop k hf hu hi) (P.safe_hop _ hf' hu' hi)
    he hk (ih (H.input_time hk))
  simpa only [add_right_comm] using x

variable {r : ℋ Run} (hr : HasBank L.layout L.program r)
include hr

theorem input_allowed : Allowed topCap (r.take L.input k) :=
  (hr.exec.take (P.hop P.count).live k).safe.mono le_rfl (by price)

omit [Ladder] in
theorem has_hop {i : ℋ ℕ} (hi : Ev (i < L.count)) :
    HasBank (L.hop i).layout (L.hop i).program r :=
  hr.sub (hop_le hi) (P.stores hi)

private theorem through {i : ℕ} (hi : Index L (i+1))
    (he : K.TrSimilar (r.take (L.station i) (k + L.elapsed i))
      (L.flow r.lf k (r.take L.input k) i)) :
    K.TrSimilar (r.give (L.station (i+1)) (k + L.elapsed (i+1)))
      (L.flow r.lf k (r.take L.input k) (i+1)) := by
  simp only [← Line.plus]
  exact (P.hop hi.lt).output_eq _ (P.has_hop hr hi.lt)
    (P.safe_hop k (light_bank hr.good) (P.input_allowed k hr) hi.pred) he

omit hr [Ladder] in
private theorem internal {i : ℕ} (hi : Index L ((i+1)+1)) :
    Ev (¬ (L.station (i+1)).Open) := by
  evt [(P.hop hi.lt).gate.recv (leaf_in _ 0), hi.lt] with e hi
  change Ep.layout.recv (L.station (i+1)) = _ at e
  rintro (hc | ⟨hz, hg⟩)
  · exact Bool.false_ne_true ((L.station_ne_cut (Nat.succ_pos _) hi).symm.trans hc)
  · rw [e] at hg
    change (L.station (i+1+1)).zone = _ at hg
    rw [Line.station_zone _ (by omega)] at hz hg
    cases hz.symm.trans hg

private theorem arrived {i : ℕ} (hi : Index L (i+1)) :
    K.TrSimilar (r.take (L.station i) (k + L.elapsed i))
      (L.flow r.lf k (r.take L.input k) i) := by
  induction i with
  | zero =>
    simp only [Line.station_zero, Line.elapsed_zero, add_zero, Line.flow]
    exact .refl
  | succ i ih =>
    exact (hr.exec.join (P.hop hi.lt).live (P.internal hi) _).trans
      (P.through k hr hi.pred (ih hi.pred))

/-- With bank stocking in effect, `send` describes the actual given trace. -/
theorem sent : K.TrSimilar (r.give L.output (k + L.ticks))
    (L.send r.lf k (r.take L.input k)) := by
  obtain ⟨i, e, hi⟩ := P.last
  have h := P.through k hr hi (P.arrived k hr hi)
  evrw [← e, P.output, P.elapsed] at h
  exact h

/-- Likewise for all relay inputs including the interior of a line. -/
theorem transit {j : ℋ ℕ} (hj : Ev (j < L.count))
    {a : ℋ Addr} (ha : Ev (a ∈ (L.hop j).gate.ins)) :
    K.TrSimilar (r.input (L.hop j).gate (k + L.elapsed j) a)
      ((L.hop j).feed r.lf (k + L.elapsed j) (L.flow r.lf k (r.take L.input k) j) a) := by
  refine (P.hop hj).input_eq _ (P.has_hop hr hj) ?_ a ha
  obtain ⟨i, e, -⟩ := P.index (hj.mono fun h => h.le)
  evrw [e] at hj
  evrw [e]
  exact P.arrived k hr hj

end Stocked

/-! ## Lipschitz estimate

By probing plot preservation along a magnified line in the inputs.
-/

open Ep.Zoom in
theorem Stocked.lip [Ladder] [Kit] {L : ℋ Line} (P : Stocked L) (k : ℋ ℤ)
    (hf : Light topCap f) (hf' : Light topCap f')
    (hu : Allowed topCap u) (hu' : Allowed topCap u')
    (hg : Ep.lfView.Bd (-c) (f-f')) (hc : K.TrPays c (u-u'))
    {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    K.TrPays (c-lineLoss) (L.flow f k u j - L.flow f' k u' j) := by
  have low (t : ℋ ℝ) (ht : UnitArg t) : Light topCap (line (c-2) f f' t) :=
    line_lf hf hf' (hg.mono (by price)) ht
  have high (t : ℋ ℝ) (ht : UnitArg t) : Allowed topCap (line (c-2) u u' t) :=
    line_safe hu hu' (hc.mono (by price)) ht
  have plot := P.plot k (m := .arc) low (plot_lf hf hf' _) high (plot_trace hu hu' _) _ hj
  have d := difference_trace (z := c-2) plot
    (fun t ht => (P.safe_top k (low t ht) (high t ht) hj).pays)
  simp only [line_zero, line_tiny] at d
  exact d.mono (by price)

/-! ## Linear transfer (rough estimates, nonlinear comparison) -/

variable {v w : ℋ Profile} {c' p : ℝ} {z : ℋ ℂ}

omit [Epoch] in
theorem plus_rapid (hv : K.Rapid d c v) (hw : K.Rapid d c' w) :
    K.Rapid d (min c c') (v+w) :=
  (hv.mono le_rfl (min_le_left ..)).add (hw.mono le_rfl (min_le_right ..))

omit [Epoch] in
theorem tone_zero (n : ℤ) : row.tone n (leaf 0) = n := by
  change (∑ i : Fin 3, if leaf i = leaf 0 then Far.sign i * n else 0) = _
  rw [Fin.sum_univ_three]
  change 1*n + 0 + 0 = _
  simp

namespace ActiveHop
variable (H : ActiveHop h) (k : ℋ ℤ) [Kit]
include H

theorem relayRule {n : ℋ ℤ} (hn : Ep.Tone n) :
    RelayRule h.gate k [] (leaf 0) n :=
  Pricing.relay H.gate k H.link hn

theorem twists : Ep.RelayLaws h.gate [] (leaf 0) k :=
  Ep.RelayTwist.relay H.gate H.link k

variable [Ladder]

theorem rapid (hd : FineWidth d) (hf : Light d f)
    (hv : K.Rapid d c v) :
    K.Rapid d (c-stepLoss) (h.transfer f k v) := by
  have S := H.data_zero k hd hf
  have hr := (H.relayRule k .one).rapid (data_top S) top_work (hv.mono hd.2 le_rfl)
  have e := add_sub_cancel_right d Ep.a
  have x := (H.twists k).cap (le_add_of_nonneg_left hd.1)
    (H.screen _).glideRow S (hv.mono e.ge le_rfl) hr
  rwa [e] at x

theorem add (hf : Light topCap f) (hv : K.Rapid topCap c v) (hw : K.Rapid topCap c' w) :
    K.Similar (h.transfer f k (v+w)) (h.transfer f k v + h.transfer f k w) :=
  (H.relayRule k .one).add (H.data_ready k hf) hv hw

theorem smul (hf : Light topCap f) (hv : K.Rapid topCap c v) (hz : K.Modt z) :
    K.Similar (h.transfer f k (z • v)) (z • h.transfer f k v) := by
  obtain ⟨_, hz⟩ := hz
  exact (H.relayRule k .one).smul (H.data_ready k hf) hv hz

theorem transfer_sync (hf : Light topCap f) (hf' : Light topCap f')
    (hv : K.Rapid topCap c v) (hw : K.Rapid topCap c' w)
    (he : τ.Agrees Ep.lfView f f') (hk : τ.has (Ep.mark (k + h.ticks)))
    (hes : K.Similar v w) :
    K.Similar (h.transfer f k v) (h.transfer f' (k + τ.epochs) w) :=
  (H.relayRule k .one).sync (H.data_ready k hf) (H.data_ready _ hf')
    hv hw he hk (fun a ha _ => H.sync k hf hf' he hk .refl a ha) hes

theorem respects (hf : Light topCap f) (hv : K.Rapid topCap c v)
    (hw : K.Rapid topCap c' w) (he : K.Similar v w) :
    K.Similar (h.transfer f k v) (h.transfer f k w) := by
  simpa only [Ep.RefTime.here, add_zero] using
    H.transfer_sync k hf hf hv hw here_agrees (by simp [Ep.RefTime.here_has]) he

theorem plot {m : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Light topCap (f t))
    (hp : Ep.lfView.Plot m f)
    {v : ℋ (ℝ → Profile)}
    (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid topCap c (v t))
    (hpv : K.Plots m v) :
    K.Plots m (fun t => h.transfer (f t) k (v t)) :=
  (H.relayRule k .one).plot (fun t ht => H.data_ready k (hf t ht)) hv hp
    (fun a ha _ => H.plots k hf hp .zero a ha) hpv

end ActiveHop

omit [Epoch] in
theorem via_diff {T : ℋ (Profile → Profile)}
    (h : K.Similar (T ((v-w)+w)) (T (v-w) + T w)) :
    K.Similar (T (v-w)) (T v - T w) := by
  simpa only [sub_add_cancel, add_sub_cancel_right] using
    h.symm.sub (Similar.refl (f := T w))

namespace ActiveHop
variable (H : ActiveHop h) (k : ℋ ℤ) [Kit] [Ladder]
include H

theorem diff (hf : Light topCap f) (hv : K.Rapid topCap c v)
    (hw : K.Rapid topCap c' w) (hp : K.Pays p (v-w)) :
    K.Pays (p-stepLoss) (h.transfer f k v - h.transfer f k w) := by
  have hd : K.Rapid topCap p (v-w) :=
    ((hv.mono le_rfl (min_le_left ..)).sub (hw.mono le_rfl (min_le_right ..))).renew hp
  exact (H.rapid k top_fin hf hd).pays.of_similar
    (via_diff (T := h.transfer f k) (H.add k hf hd hw))

/-- The full priced relay can also take feeds with a nonzero signal
(since that slot is ignored). -/
private theorem any_signal (hf : Light topCap f)
    (hu : Ep.Safe topCap (-stepBudget) u)
    (hv : K.Rapid topCap c v) :
    K.Similar (h.gate.pricedRelay f k [] (leaf 0) 1 (h.feed f k u) v)
      (h.transfer f k v) := by
  have e := (H.relayRule k .one).sync (H.data_step k hf hu)
    (H.data_step k hf Ep.Safe.zero) hv hv here_agrees (by simp [Ep.RefTime.here_has])
  simp only [Ep.RefTime.here, add_zero] at e
  refine e ?_ .refl
  intro a ha hn
  obtain ⟨i, hi⟩ := (leaf_cases ha).resolve_left (Ev.not_iff.mp hn)
  evrw [hi]
  simp only [Hop.feed_leg]
  exact .refl

private theorem step (hf : Light topCap f) (hu : Ep.Safe topCap (-stepBudget) u)
    (hi : Ev (p ≤ h.input.price)) (ho : Ev (p ≤ h.output.price))
    {n : ℋ ℤ} (hn : Ep.Tone n) :
    K.Pays (p-stepLoss)
      (h.send f k u n - h.gate.pricedRelay f k [] (leaf 0) n (h.feed f k u) (u n)) := by
  have e := (H.relayRule k hn).step (H.data_step k hf hu) hi ho
  simpa only [Hop.row_eq, Far.Row.read, Hop.feed_zero, tone_zero, Hop.send] using e

/-- On price `p` data near fundamental, the comparison with
linear transfer is accurate nearly to price `p`. Indeed, use the
step linearization estimate: at 1 it just leaves a propagation
of the input error; at all high harmonics we can afford the
whole linear term. No purity assumption for the pumps! -/
theorem approx (hf : Light topCap f) (hu : Ep.Safe topCap (-stepBudget) u)
    (hr : K.TrReal u) (hv : K.Rapid topCap c v)
    (hi : Ev (p ≤ h.input.price)) (ho : Ev (p ≤ h.output.price))
    (near : K.TrPays p (u - fundamental v)) :
    K.TrPays (p-stepLoss) (h.send f k u - fundamental (h.transfer f k v)) := by
  have S := H.data_step k hf hu
  apply near_fund ((H.rule k).safe S top_work (by price)) (H.send_real k hf hu hr)
  · have hs := (H.step k hf hu hi ho .one).of_similar
      (Similar.refl.sub (H.any_signal k hf hu (hu.rapid 1)))
    simpa only [sub_add_sub_cancel] using! hs.add (H.diff k hf (hu.rapid 1) hv (pays_fund near))
  · intro n hn hp hm
    have h := (H.relayRule k hn).rapid S top_work ((hu.rapid n).renew (pays_high near hp hm))
    have hb := (H.step k hf hu hi ho hn).add h.pays
    simp only [sub_add_cancel] at hb
    exact hb

end ActiveHop

namespace Stocked

variable [Kit] [Ladder] {L : ℋ Line} (P : Stocked L) (k : ℋ ℤ)
include P

omit [Kit] in
theorem loss {i : ℕ} (hi : Index L i) : i * stepLoss ≤ lineLoss :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (P.index_le hi)) (by price)).trans (by price)

private theorem rapid_aux (hd : FineWidth d) (hf : Light d f) (hv : K.Rapid d c v)
    {i : ℕ} (hi : Index L i) :
    K.Rapid d (c-i*stepLoss) (L.via f k v i) := by
  induction i with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, sub_zero, Line.via] using hv
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact (P.hop hi.lt).rapid _ hd hf (ih hi.pred)

theorem rapid (hd : FineWidth d) (hf : Light d f) (hv : K.Rapid d c v)
    {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    K.Rapid d (c-lineLoss) (L.via f k v j) := by
  obtain ⟨i, e, hi⟩ := P.index hj
  evrw [e]
  exact (P.rapid_aux k hd hf hv hi).mono le_rfl (sub_le_sub_left (P.loss hi) _)

theorem add (hf : Light topCap f) (hv : K.Rapid topCap c v) (hw : K.Rapid topCap c' w) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) →
      K.Similar (L.via f k (v+w) j) (L.via f k v j + L.via f k w j) := by
  refine P.along .refl (fun i H hi ih => ?_)
  have a := P.rapid k top_fin hf hv hi
  have b := P.rapid k top_fin hf hw hi
  have ab := P.rapid k top_fin hf (plus_rapid hv hw) hi
  exact (H.respects _ hf ab (plus_rapid a b) ih).trans (H.add _ hf a b)

theorem smul (hf : Light topCap f) (hv : K.Rapid topCap c v) (hz : K.Modt z) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) →
      K.Similar (L.via f k (z • v) j) (z • L.via f k v j) := by
  obtain ⟨_, hz⟩ := hz
  refine P.along .refl (fun i H hi ih => ?_)
  have a := P.rapid k top_fin hf hv hi
  have ab := P.rapid k top_fin hf (hv.smul hz) hi
  exact (H.respects _ hf ab (a.smul hz) ih).trans (H.smul _ hf a hz.modt)

theorem via_plot {m : PlotKind} {f : ℋ (ℝ → LF)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Light topCap (f t))
    (hp : Ep.lfView.Plot m f)
    {v : ℋ (ℝ → Profile)}
    (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid topCap c (v t))
    (hpv : K.Plots m v) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → K.Plots m (fun t => L.via (f t) k (v t) j) :=
  P.along hpv (fun _ H hi ih =>
    H.plot _ hf hp (fun t h => P.rapid k top_fin (hf t h) (hv t h) hi) ih)

theorem via_sync (hf : Light topCap f) (hf' : Light topCap f')
    (hv : K.Rapid topCap c v) (hw : K.Rapid topCap c' w)
    (he : τ.Agrees Ep.lfView f f') (hes : K.Similar v w) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → τ.has (Ep.mark (k + L.elapsed j)) →
      K.Similar (L.via f k v j) (L.via f' (k + τ.epochs) w j) := by
  refine P.along (fun _ => hes) (fun i H hi ih => ?_)
  simp only [Line.via, ← Line.plus]
  intro hk
  have x := H.transfer_sync (k + L.elapsed i) hf hf' (P.rapid k top_fin hf hv hi)
    (P.rapid _ top_fin hf' hw hi) he hk (ih (H.input_time hk))
  simpa only [add_right_comm] using x

omit [Kit] [Ladder] in
private theorem station_price (h₁ : Ev (p ≤ L.input.price)) (h₂ : Ev (p ≤ L.output.price))
    {i : ℕ} (hi : Index L i) : Ev (p ≤ (L.station i).price) := by
  evt [h₁, h₂, hi, P.pass.prices] with h₁ h₂ hi pr
  exact (le_min h₁ h₂).trans (pr i hi).1

/-- Compare throughout, losing just the sum of the step losses;
in particular, we don't have to scatter the accumulated error
through the nonlinear chain. -/
theorem approx (hf : Light topCap f) (hu : Allowed topCap u) (hr : K.TrReal u)
    (hv : K.Rapid topCap c v) (h₁ : Ev (p ≤ L.input.price)) (h₂ : Ev (p ≤ L.output.price))
    (near : K.TrPays p (u - fundamental v))
    {j : ℋ ℕ} (hj : Ev (j ≤ L.count)) :
    K.TrPays (p-lineLoss) (L.flow f k u j - fundamental (L.via f k v j)) := by
  obtain ⟨i, e, hi⟩ := P.index hj
  evrw [e]
  clear e
  refine TrPays.mono ?_ (sub_le_sub_left (P.loss hi) _)
  induction i with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, sub_zero, Line.flow, Line.via] using near
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    have le : p-i*stepLoss ≤ p :=
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (by price))
    exact (P.hop hi.lt).approx _ hf (P.safe_hop k hf hu hi.pred) (P.real k hf hu hr _ hi.pred)
      (P.rapid k top_fin hf hv hi.pred)
      ((P.station_price h₁ h₂ hi.pred).mono fun h => le.trans h)
      ((P.station_price h₁ h₂ hi).mono fun h => le.trans h) (ih hi.pred)

/-- Nonlinear relay line estimates. -/
theorem transport : Transport L k where
  safe hd hle hr _ hf _ hu _ hj := P.safe k ⟨hd, hle⟩ hr hf hu hj
  real hf _ hu hr _ hj := P.real k hf hu hr _ hj
  zero hf _ hj := P.zero k hf _ hj
  lip hf hf' _ _ hu hu' _ hg hc _ hj := P.lip k hf hf' hu hu' hg hc hj
  plot hf hp _ hu h _ hj := P.plot k hf hp hu h _ hj
  sync hf hf' _ he _ _ hu hu' hes _ hj := P.sync k hf hf' hu hu' he hes _ hj
  approx hf _ hu hr _ _ hv _ hi ho near := P.approx k hf hu hr hv hi ho near (Ev.all le_rfl)

end Stocked

/-! ## Pull geometry -/

/-- Regular label coordinate map. -/
structure Chart (A : ℋ (Mat 3)) : Prop where
  bd : K.Bd 0 A
  det : K.Lo 0 A.det

namespace Chart
omit [Epoch]
variable {A B : ℋ (Mat 3)}

theorem one : Chart (Mat.one 3) := by
  refine ⟨K.const_bd _, ?_⟩
  simp only [Mat.det_one]
  exact (K.const_mag one_ne_zero).lo

theorem nonzero (h : Chart A) : Ev (A.det ≠ 0) :=
  h.det.ne_zero

theorem inv (h : Chart A) : Chart A.inv := by
  refine ⟨h.bd.mat_inv₀ h.det, ?_⟩
  have hd : K.Mag 0 A.det := ⟨h.bd.det₀, h.det⟩
  simp only [Mat.det_inv]
  simpa only [neg_zero] using hd.inv.lo

theorem mm (h : Chart A) (h' : Chart B) : Chart (A.mm B) := by
  refine ⟨h.bd.mm₀ h'.bd, ?_⟩
  simp only [Mat.det_mm]
  simpa only [zero_add] using h.det.mul h'.det

end Chart

omit [Epoch] in
theorem ray_mag {l : ℋ Label} (hl : Label.Reg K l) {e : ℋ (X 4)}
    (hb : K.Bd 0 e) (hg : K.Lo 0 (e ⬝ᵥ l.ray)) :
    K.Mag 0 (e ⬝ᵥ l.ray) :=
  ⟨(hb.dot hl.ray.bd).mono (zero_add _).le, hg⟩

omit [Epoch] in
theorem screen_chart {l r : ℋ Label} (hl : Label.Reg K l) (hr : Label.Reg K r)
    {e : ℋ (X 4)} (hb : K.Bd 0 e)
    (hl' : K.Lo 0 (e ⬝ᵥ l.ray)) (hr' : K.Lo 0 (e ⬝ᵥ r.ray)) :
    Chart (r.proj.mm (l.screen e)) := by
  refine ⟨hr.proj.mm₀ (hl.screen_bd hb hl'), ?_⟩
  have d : K.Lo 0 ((e ⬝ᵥ r.ray) / (e ⬝ᵥ l.ray)) := by
    simpa only [sub_zero] using ((ray_mag hr hb hr').div (ray_mag hl hb hl')).lo
  apply d.congr
  evt [hl.ok, hr.ok, hl'.ne_zero] with hl hr he
  exact (hl.det_proj_screen hr he).symm

omit [Epoch] in
theorem tx_chart {m : ℋ Tx} (hm : TxValid m) : Chart m.A :=
  ⟨hm.linear, hm.inverse.det_lo (hm.ok.mono fun h => h.2.1.ne')⟩

namespace ActiveHop
variable (H : ActiveHop h)
include H

theorem input_reg (j : Fin 3) : Label.Reg K (h.cfg.P.leaf j) := by
  have ha : Ev (leaf j ∈ h.gate.ports) :=
    (leaf_in h j).mono fun h => Finset.mem_union_left _ h
  simpa only [Hop.label, Config.label_leaf] using H.pass.gate.clear.label ha

theorem output_reg : Label.Reg K h.cfg.P.out := by
  have ho : Ev (row.out ∈ h.gate.ports) := by
    evt []
    exact Finset.mem_union_right _ (by rw [Hop.outs]; exact Finset.mem_singleton_self _)
  exact H.pass.gate.clear.label ho

theorem chart (j : Fin 3) : Chart (h.cfg.pullSlot j) := by
  simp only [Config.pullSlot, ← Mat.mm_assoc]
  have v := H.pass.cfg
  exact (screen_chart H.output_reg (H.input_reg j) v.τ (v.gap none) (v.gap (some j))).mm
    (tx_chart v.tx).inv

theorem pull : Chart h.cfg.pull := H.chart 0

end ActiveHop

theorem Stocked.chart [Kit] {L : ℋ Line} (P : Stocked L)
    {i : ℕ} (hi : Index L i) :
    Chart (L.pulls i) := by
  induction i with
  | zero => exact Chart.one
  | succ i ih => exact (ih hi.pred).mm (P.hop hi.lt).pull

/-! ## Translation and screen locality -/

namespace ActiveHop
variable (H : ActiveHop h)
include H

private theorem lift {z : ℋ (X 3)} (hz : K.Fine d z) :
    ∃ e : ℋ (X 4), K.Fine d e ∧ Ev (h.cfg.τ ⬝ᵥ e = 0) ∧
      Ev ((h.gate.tx row.out).A.mv ((h.gate.label row.out).proj.mv e) = z) ∧
      Ev ((h.gate.label (leaf 0)).proj.mv e = h.cfg.pull.mv z) := by
  have cfg := H.pass.cfg
  have hg : K.Lo 0 (h.cfg.τ ⬝ᵥ h.cfg.P.out.ray) := cfg.gap none
  refine ⟨_, (H.output_reg.screen_bd cfg.τ hg).mvFine (cfg.tx.inverse.mvFine hz), ?_, ?_, ?_⟩
  · evt [hg.ne_zero] with hn
    exact Label.dot_screen hn _
  · evt [H.output_reg.ok, (tx_chart cfg.tx).nonzero] with hc hm
    rw [Hop.tx, Hop.label, Config.label_out, hc.proj_screen, Mat.mv_inv_mv hm]
  · evt []
    rw [Config.pull, Config.pullSlot, Hop.label, Config.label_leaf, Mat.mm_mv, Mat.mm_mv]

variable [Ladder] [Kit]

theorem twist (k : ℋ ℤ) (hd : FineWidth d)
    {f : ℋ (ℝ → LF)} (hf : ∀ t : ℋ ℝ, K.Bd 0 t → Light d (f t))
    (hp : Ep.lfView.Plot .arc f)
    {v : ℋ (ℝ → Profile)} (hv : ∀ t : ℋ ℝ, K.Bd 0 t → K.Rapid topCap c (v t))
    {z : ℋ (X 3)} (hz : K.Fine d z) (ht : K.Twists (h.cfg.pull.mv z) 0 v) :
    K.Twists z 0 (fun t => h.transfer (f t) k (v t)) := by
  obtain ⟨e, he, het, eo, ei⟩ := H.lift hz
  have hl : K.Fine (d + Ep.a - Ep.a) e := by rwa [add_sub_cancel_right]
  evrw [← eo]
  refine (H.twists k).twist ⟨le_add_of_nonneg_left hd.1, hd.cap⟩
    (fun t ht => ⟨_, data_top (H.data_zero k hd (hf t ht))⟩)
    (fun t ht => (hf t ht).mono le_rfl le_rfl (by norm_num)) hp hl
    ((H.screen d).glideRow.shift he het)
    ?_ (fun t ht => ⟨_, hv t ht⟩) ?_
  · intro a ha _
    have hb : Ev (a ∈ h.gate.ports) := ha.mono fun h => Finset.mem_union_left _ h
    exact Ep.trTwists_of_safe (fun t ht => (H.data_zero k hd (hf t ht)).input ha)
      (H.plots k (m := .arc) (fun t ht => (hf t ht).weaken hd.2) hp .zero _ ha)
      (by rw [add_sub_cancel_right]; exact hd.1)
      ((H.pass.gate.clear.label hb).proj.mvFine hl)
  · evrw [ei]
    apply ht.freq
    evt []
    funext y
    simp only [Ep.leafFreq, ite_true, Pi.zero_apply, mul_zero]

open Ep (χ)

/-- Use contrapositive locality to track the footprint through a line. -/
theorem footprint (k : ℋ ℤ) (hf : Light (χ/4) f)
    (hv : K.Rapid (χ/4) c v)
    {x : ℋ (X 3)} (hx : ¬ K.Negl (h.transfer f k v x)) :
    ∃ y : ℋ (X 3),
      K.Bd (-(χ/8)) (y - h.cfg.pull.mv x) ∧ ¬ K.Negl (v y) := by
  have S := H.data_zero k ⟨by price, by price⟩ hf
  rw [add_comm] at S
  obtain ⟨y, hy, n⟩ := (H.twists k).screen (H.screen _) S hv hx
  refine ⟨y, hy.congr ?_, n⟩
  evt [H.pass.cfg.center] with he
  rw [Hop.row_eq, Hop.tx, Hop.label, Config.label_leaf, Config.label_out,
    Tx.back, he, sub_zero, Config.pull, Config.pullSlot, Mat.mm_mv, Mat.mm_mv]

end ActiveHop

namespace Stocked
variable [Kit] [Ladder] {L : ℋ Line} (P : Stocked L) (k : ℋ ℤ)
include P

theorem twist (hd : FineWidth d)
    {f : ℋ (ℝ → LF)} (hf : ∀ t : ℋ ℝ, K.Bd 0 t → Light d (f t))
    (hp : Ep.lfView.Plot .arc f)
    {v : ℋ (ℝ → Profile)} (hv : ∀ t : ℋ ℝ, K.Bd 0 t → K.Rapid topCap c (v t)) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → ∀ z : ℋ (X 3), K.Fine d z →
      K.Twists ((L.pulls j).mv z) 0 v →
      K.Twists z 0 (fun t => L.via (f t) k (v t) j) := by
  refine P.along ?_ ?_
  · intro z _
    simp only [Line.pulls, Mat.one_mv, Line.via]
    exact id
  · intro i H hi ih z hz
    simp only [Line.pulls, Mat.mm_mv, Line.via]
    intro ht
    exact H.twist _ hd hf hp
      (fun t h => P.rapid k top_fin ((hf t h).weaken hd.2) (hv t h) hi)
      hz (ih _ (H.pull.bd.mvFine hz) ht)

open Ep (χ)

theorem footprint (hf : Light (χ/4) f) (hv : K.Rapid (χ/4) c v) :
    ∀ j : ℋ ℕ, Ev (j ≤ L.count) → ∀ x : ℋ (X 3), ¬ K.Negl (L.via f k v j x) →
      ∃ y : ℋ (X 3), K.Bd (-(χ/8)) (y - (L.pulls j).mv x) ∧ ¬ K.Negl (v y) := by
  refine P.along ?_ ?_
  · intro x hx
    refine ⟨x, ?_, hx⟩
    simp only [Line.pulls, Mat.one_mv, sub_self]
    exact Bd.zero
  · intro i H hi ih x
    simp only [Line.pulls, Mat.mm_mv, Line.via]
    intro hx
    obtain ⟨y, hy, n⟩ := H.footprint _ hf
      (P.rapid k ⟨by price, by price⟩ hf hv hi) hx
    obtain ⟨z, hz, n'⟩ := ih _ n
    refine ⟨z, (hz.add ((P.chart hi).bd.mv₀ hy)).congr ?_, n'⟩
    evt []
    rw [Mat.mv_sub, sub_add_sub_cancel]
    rfl

end Stocked

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay
