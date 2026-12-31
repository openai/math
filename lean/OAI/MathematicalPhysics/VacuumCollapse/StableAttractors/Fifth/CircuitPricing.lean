module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitPriceCellsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamLP -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitPageCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular

-- internal

/-!
# Circuit-step pricing

Proof of `pricing`, `priceCells`, `exportPricing`. Uses the Beam LP.

## LP for a quoted output price

Raw estimates from the beam LP give a powerful form of price
conversion: we may choose the **receipt** price whenever each
producing row can afford it *and* the transit loss; we recover
bounds at launch, through the leg and at receipt, and accurate
bare and relay approximations. We allow a sharper upper bound
on row gains when needed.

Also, "killing" rows (setting at least one used input trace of
each row to zero in powers) gives zero output in powers even for
the nonlinear step, by exploiting unbounded feasible prices.

## Step solver on priced data

The LP supplies launch bounds on any long leg. Thus all solves are
on disk. We derive the low-only outputs' power-level bounds, using
that on short durations they vanish for pump-only input. We zoom
to prove Lipschitz bounds.

## Bare and relay normalization

Rescaling a row independently on each leaf and through the final
leg. Applying this to the LP approximation yields the priced step
rule. For a relay we price out a single LP channel which is the
linear response in the signal (all orders in the other inputs).
To estimate this response sharply, we inject a normalized
monochromatic signal. This also lets us compare to bare, and bound
the launch cost corresponding to a receipt price: in particular,
sharp provenance on a long leg.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

noncomputable section
open scoped EvRW Price
set_option autoImplicit false

-- begin internal

section
namespace Market
open Ep
open scoped CircuitArithmetic

/-! ## Preliminary standard parts -/

variable {q : ℋ ℝ} {p : ℝ}

theorem limit_lower (h : Cv q (stdPart q)) (l : Ev (p ≤ q)) : p ≤ stdPart q :=
  le_of_tendsto_of_tendsto cv_const h l

variable [Epoch] {g : ℋ Gate} {i j : ℋ Addr} {ep : ℋ ℤ}

/-- A quote on an installed output. -/
structure Bid (g : ℋ Gate) (i : ℋ Addr) (q : ℋ ℝ) : Prop extends Quoted g i q where
  gate : OnBoard g

namespace Bid

theorem cv (h : Bid g i q) : Cv q (stdPart q) :=
  cv_stdPart h.range

theorem bd (h : Bid g i q) : K.Bd (stdPart q) (K.val ^ q) :=
  (h.cv.mag_rpow K).1

theorem baseline (h : Bid g i q) : b ≤ stdPart q :=
  (stdPart_mem h.range).1

variable [BeamOK]

theorem link (hg : OnBoard g) (hi : Ev (i ∈ g.links)) :
    Bid g i (g.sends i).price where
  gate := hg
  slot := hi.mono fun h => (Gate.mem_links.mp h).1
  range := (hg.sends hi).emit.mono fun h => ⟨h.lower, h.upper⟩
  rows := by evt [hi, hg.discipline] with h d; exact fun k hk => d.price k hk _ h

end Bid

omit [Epoch] in
theorem arity {g : Gate} {r : Far.Row} (wf : r.WF g.ins g.outs) :
    (r.n : ℝ) ≤ 4 := by
  exact_mod_cast (by rcases wf.arity with h | h <;> omega : r.n ≤ 4)

theorem input_range [BeamOK] (hg : OnBoard g) (hj : Ev (j ∈ g.ins)) :
    Ev (b ≤ (g.consumes j).price ∧ (g.consumes j).price ≤ s^2) :=
  (hg.consumes hj).emit.mono fun h => ⟨h.lower, h.upper⟩

theorem input_cv [BeamOK] (hg : OnBoard g) (hj : Ev (j ∈ g.ins)) :
    Cv (g.consumes j).price (stdPart (g.consumes j).price) :=
  cv_stdPart (input_range hg hj)

/-- Internal inequalities for feasibility. -/
theorem feasible [BeamOK] {A : ℋ (Addr → ℝ)} {target : ℋ ℝ} {M R : ℝ}
    (hg : OnBoard g) (hi : Ev (i ∈ g.outs))
    (m : 2000 ≤ M) (t : Cv target (M + legGain g ep i))
    (R0 : 0 ≤ R)
    (bound : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → Ev (2000 ≤ A j ∧ A j ≤ R))
    (test : Ev (∀ k ∈ g.recipe.keys, (g.recipe.row k).out = i →
      target ≤ ∑ j, A ((g.recipe.row k).leaf j))) :
    Feasible g ep i A M where
  slot := hi
  finite _ hj := (cv_stdPart (bound _ hj)).dom
  floor _ hj := (stdPart_mem (bound _ hj)).1
  target := m
  rows r hr := by
    have bd : Ev (∀ j ∈ g.ins, 2000 ≤ A j ∧ A j ≤ R) :=
      Ev.forall_iff.mpr fun j => Ev.imp_iff.mpr (bound j)
    have interval : Ev (0 ≤ ∑ j, A (r.leaf j) ∧ ∑ j, A (r.leaf j) ≤ 4*R) := by
      evt [hr, bd, hg.valid.clear.wf] with hr bd wf
      have row : r.WF g.ins g.outs := by
        obtain ⟨k, hk, e⟩ := hr.1
        exact e ▸ wf.row _ hk
      constructor
      · exact Finset.sum_nonneg fun j _ =>
          le_trans (by norm_num) (bd _ (row.in_mem j)).1
      · refine le_trans (Finset.sum_le_sum fun j _ => (bd _ (row.in_mem j)).2) ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (arity row) R0
    refine le_of_tendsto_of_tendsto t (cv_stdPart interval) ?_
    evt [test, hr]
    obtain ⟨k, hk, e⟩ := hr.1
    rw [← e]
    exact test _ hk (e.symm ▸ hr.2)

/-! ## Launch and step at a quoted price -/

/-- Costs of raw inputs if costing c in circuit prices. -/
def rates (g : Gate) (c : ℝ) (j : Addr) : ℝ := (g.consumes j).price + c

variable {x c G : ℝ} {f : ℋ LF} {u : ℋ Feed} [BeamOK]

theorem rate (hg : OnBoard g) (hj : Ev (j ∈ g.ins)) (c : ℝ) :
    stdPart (rates g c j) = stdPart (g.consumes j).price + c :=
  Cv.stdPart_eq ((input_cv hg hj).add cv_const)

namespace Bid
variable (h : Bid g i q)
include h

/-- LP at a given upper bound G (≤ rowSlack) on price deficit for producing rows.
On inputs costing c (nonpositive), target for the raw step corresponds to
cost `-G + 4c` in circuit prices, since the row has at most four
leaves (the bounds themselves allow for order-one losses). With
G taken simply rowSlack this gives the `8c` coarse estimate
(for `c ≤ -rowSlack`) and ample costs in raw units. -/
theorem sharp (ep : ℋ ℤ)
    (d : StepData x c g f u) (hx : WorkCap x) (hc : c ≤ 0)
    (g₁ : G ≤ rowSlack)
    (g₂ : Ev (∀ k ∈ g.recipe.keys, (g.recipe.row k).out = i →
      q + delay (g.shift i) ≤ g.rowInputs k + G)) :
    LP g ep i (rates g c) (stdPart q - G + 4*c) x f (g.unprice u) := by
  refine Ep.lp d.gate ?_ (d.core_lf hx) ?_
  · refine feasible (R := s^2) (target := q - G + 4*c + delay (g.shift i))
      d.gate h.slot (by shop [d.size, h.baseline, g₁])
      (((h.cv.sub cv_const).add cv_const).add (h.gate.flight_cv h.slot ep))
      (sq_nonneg _) ?_ ?_
    · intro j hj
      evt [input_range d.gate hj] with bd
      unfold rates
      constructor
      · shop [d.size, bd.1]
      · price only [hc, bd.2]
    · evt [g₂, d.gate.valid.clear.wf] with upper wf
      intro k hk out
      simp only [rates, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change _ ≤ g.rowInputs k + _
      have hn := mul_le_mul_of_nonpos_right (arity (wf.row _ hk)) hc
      price only [hn, upper k hk out]
  · intro j hj
    rw [rate d.gate hj]
    have mag := Cv.mag_rpow K (input_cv d.gate hj).neg
    exact ((d.input hj).smul mag.1).mono le_rfl (by price only)

theorem lp (ep : ℋ ℤ) (d : StepData x c g f u) (hx : WorkCap x) (hc : c ≤ 0) :
    LP g ep i (rates g c) (stdPart q - rowSlack + 4*c) x f (g.unprice u) :=
  h.sharp ep d hx hc le_rfl h.rows

theorem base (ep : ℋ ℤ) (d : StepData x c g f u) (hx : WorkCap x) :
    LP g ep i (rates g (-stepBudget))
      (stdPart q - rowSlack + 4*(-stepBudget)) x f (g.unprice u) :=
  h.lp ep d.core_base hx (by shop)

theorem safe (ep : ℋ ℤ) (d : StepData x c g f u) (hx : WorkCap x)
    (hc : c ≤ -rowSlack) :
    Safe (x - a) (8 * c) (g.expLetter q f ep u i) :=
  ((h.lp ep d hx (by shop [hc])).step_safe.smul h.bd).mono le_rfl (by shop [hc])

theorem over (ep : ℋ ℤ) : OverGate (.flight (g.port i) ep) g :=
  over_flight h.gate h.slot ep

theorem rich (ep : ℋ ℤ) (d : StepData x c g f u) (hx : WorkCap x) :
    Cell.Rich (.flight (g.port i) ep) x (stdPart q - 8*stepBudget) f (g.unprice u) := by
  have lp := h.base ep d hx
  refine ⟨d.core_mounted (h.over ep) hx, by shop [h.baseline], ?_, ?_⟩
  all_goals
    intro j hj
    evrw [Cell.flight_input_eq hj]
  · exact lp.launch_safe.mono le_rfl (by unfold legGain; beta_reduce; shop)
  · exact lp.cmp_safe.mono le_rfl (by unfold legGain; beta_reduce; shop)

theorem running (ep : ℋ ℤ) (d : StepData x c g f u) :
    Cell.Running (.flight (g.port i) ep) 0.051 f (g.unprice u) :=
  (h.rich ep d.core_top core_cap).running

theorem real (ep : ℋ ℤ) (d : StepData x c g f u) (hu : FedReal g.ins u) :
    K.TrReal (g.expLetter q f ep u i) := by
  have k := (h.running ep d).output_real (by
    evrw [(h.over ep).inputs]; exact h.gate.core_real hu) _ Cell.flight_slot
  exact k.smul h.bd.modt

theorem plot (ep : ℋ ℤ) {m : PlotKind} {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
    (d : ∀ t : ℋ ℝ, K.PlotDom m t → StepData x c g (f t) (u t))
    (hf : lfView.Plot m f) (hu : FedPlots g.ins m u) :
    K.TrPlots m (fun t => g.expLetter q (f t) ep (u t) i) := by
  have k := Cell.out_plots (u := fun t => g.unprice (u t))
    (h.over ep).ok (fun t ht => h.running ep (d t ht)) hf (by
      evrw [(h.over ep).inputs]; exact h.gate.core_plots hu) _ Cell.flight_slot
  exact k.smul (.const_bd h.bd)

theorem sync (ep : ℋ ℤ) {f' : ℋ LF} {u' : ℋ Feed}
    (d : StepData x c g f u) (d' : StepData x c g f' u')
    {τ : RefTime} (he : τ.Agrees (rootView (.gate g.addr) ep) f f')
    (hi : τ.has (mark (ep + g.shift i))) (hu : FedEq g.ins u u') :
    K.TrSimilar (g.expLetter q f ep u i) (g.expLetter q f' (ep + τ.epochs) u' i) := by
  have k := (h.running ep d).output_eq (τ := τ) he (fun _ => by
      evrw [(h.over ep).inputs]; exact h.gate.core_sim hu)
    (h.running (ep + τ.epochs) d') (by evrw [h.gate.flight_end i ep]; exact hi) _ Cell.flight_slot
  exact k.smul h.bd.modt

end Bid

/-! ## Killing rows -/

theorem kill (hg : OnBoard g) (ep : ℋ ℤ) (hi : Ev (i ∈ g.outs))
    (hf : BeamLF x f) (base : Fed g.ins x 2000 u)
    (w : ℋ (Addr → Prop))
    (hr : Ev (∀ k ∈ g.recipe.keys, (g.recipe.row k).out = i →
      ∃ j, w ((g.recipe.row k).leaf j)))
    (hu : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → Ev (w j) → K.TrVanish (u j)) :
    K.TrVanish (step f g ep u i) ∧
    K.TrVanish ((Cell.flight (g.port i) ep).useCmp f u i) := by
  classical
  have dual (p : ℝ) :
      K.TrPays p (step f g ep u i) ∧
      K.TrPays p ((Cell.flight (g.port i) ep).useCmp f u i) := by
    let m := max p 2000 + 500
    let target := m + legGain g ep i
    have hleg : 0 ≤ legGain g ep i := Cell.duration_nonneg (over_flight hg hi ep).ok
    have hm : 2000 ≤ m := by unfold m; price only
    have ht : 2000 ≤ target := by unfold target; price only [hm, hleg]
    -- Raise the input prices on w (where the signals vanish in powers).
    let A : ℋ (Addr → ℝ) := fun j => if w j then target else 2000
    have ok : Feasible g ep i A m := by
      refine feasible hg hi hm cv_const (R := target) ?_ ?_ ?_
      · price only [ht]
      · intro j _
        exact Ev.all (by
          intro
          dsimp only [A]
          split
          · exact ⟨ht, le_rfl⟩
          · exact ⟨le_rfl, ht⟩)
      · evt [hr]
        intro k hk out
        obtain ⟨j, hj⟩ := hr k hk out
        refine le_trans ?_ (Finset.single_le_sum ?_ (Finset.mem_univ j))
        · change target ≤ if _ then _ else _
          rw [ite_eq_left hj]
        · intro j _
          dsimp only [A]
          split <;> price only [ht]
    have input : PricedIn g A x u := by
      intro j hj
      by_cases e : Ev (w j)
      · exact (base _ hj).renew ((hu _ hj e).pays _)
      have eA : stdPart (A j) = 2000 :=
        (stdPart_congr ((Ev.not_iff.mpr e).mono fun h => ite_eq_right h)).trans (stdPart_const _)
      rw [eA]
      exact base _ hj
    have k := lp hg ok hf input
    exact ⟨k.step_safe.pays.mono (by unfold m; price only),
      k.cmp_safe.pays.mono (by unfold m; price only [hleg])⟩
  exact ⟨.of_pays (fun p => (dual p).1), .of_pays (fun p => (dual p).2)⟩

theorem feed_base (d : StepData x c g f u) : Fed g.ins x 2000 (g.unprice u) :=
  fun _ hj => ((d.input hj).smul (d.gate.consumes hj).core_raw).mono le_rfl (by shop [d.size])

theorem step_null (d : StepData x c g f u) (ep : ℋ ℤ)
    (hi : Ev (i ∈ g.links)) (w : ℋ (Addr → Prop))
    (hr : Ev (∀ k ∈ g.recipe.keys, (g.recipe.row k).out = i →
      ∃ j, w ((g.recipe.row k).leaf j)))
    (hu : ∀ j : ℋ Addr, Ev (j ∈ g.ins) → Ev (w j) → K.TrVanish (u j)) :
    K.TrVanish (g.step f ep u i) :=
  let h := Bid.link d.gate hi
  (kill d.gate ep h.slot (d.core_top.core_lf core_cap) (feed_base d.core_top) w hr
    (fun j hj e => (hu j hj e).smul (d.gate.consumes hj).core_raw.modt)).1.smul h.bd.modt

omit [BeamOK] in
theorem useCmp_pumps [Cur] (c : Cell) (u : Feed) (f : LF) :
    c.useCmp f (c.pumps u) = c.useCmp f u := by
  have e : c.pumps (c.pumps u) = c.pumps u := by
    funext j
    unfold Cell.pumps
    split <;> rfl
  unfold Cell.useCmp
  rw [Cell.start_cmp, Cell.start_cmp, e]

theorem cmp_null (d : StepData x c g f u) (hz : Ev (g.zone ≠ .bank))
    (ep : ℋ ℤ) (hi : Ev (i ∈ g.outs)) :
    K.TrVanish ((Cell.flight (g.port i) ep).useCmp f (g.unprice u) i) := by
  let cell : ℋ Cell := .flight (g.port i) ep
  let w : ℋ (Addr → Prop) := fun j => (g.consumes j).strong = false
  have k := kill d.gate ep hi (d.core_top.core_lf core_cap)
    (CellOps.pumps_fed cell (feed_base d.core_top)) w
  have e : Ev ((Cell.flight (g.port i) ep).useCmp f (cell.pumps (g.unprice u)) =
      (Cell.flight (g.port i) ep).useCmp f (g.unprice u)) :=
    Ev.all (by intro; exact useCmp_pumps ..)
  evrw [← e]
  refine (k ?_ ?_).2
  · evt [hz, d.gate.discipline] with hz hd
    exact fun k hk _ => hd.row_weak hz k hk
  · intro j hj hw
    have h : OverGate cell g := over_flight d.gate hi ep
    evrw [h.weak_zero (i := j) hw (g.unprice u)]
    exact .zero

/-! ## Low-only fields -/

open Ep.CellOps
variable {C : ℋ Cell} {tag : FieldTag}

omit [BeamOK] in
theorem rich_congr {D : ℋ Cell} (e : Ev (C = D))
    (t : Cell.Rich D x p f u) : Cell.Rich C x p f u := by
  have r : Cell.duration C = Cell.duration D :=
    stdPart_congr (by evt [e]; rw [e])
  refine ⟨?_, t.high, ?_, ?_⟩
  · evrw [e]
    exact t.toMounted
  · rw [r]
    evrw [e]
    exact t.actual
  · rw [r]
    evrw [e]
    exact t.comparison

theorem rich (h : OverGate C g) (d : StepData x c g f u) (hx : WorkCap x) :
    Cell.Rich C x (b - stepLoss) f (g.unprice u) := by
  by_cases hd : Cell.duration C = 0
  · exact Cell.rich_short h.ok (d.core_lf hx) hd (by shop)
      (fed_mono (d.core_fed_base h) (by shop))
  obtain ⟨i, hi, e⟩ := h.flight hd
  refine rich_congr e ?_
  have k := Bid.link h.gate hi
  exact (k.rich _ d hx).mono (by shop [k.baseline]) (by shop)

theorem low (t : Cell.Rich C x p f u) (tag : FieldTag) :
    (Cell.view C).Band 0 x (10 - 2*p) (C.run f u tag).low :=
  (t.solution.bounds.at_field tag).low.restrict (Cell.view_sub_sq C)

theorem low_diag (t : Cell.Rich C x p f u) (ht : tag.lowOnly)
    (e : FedEq C.root.inputs u (C.pumps u)) (v : ℝ) :
    (Cell.view C).Bd v (C.run f u tag).low :=
  ((t.running.diagonal e).2 tag ht _ (Cell.view_carrier C).low_mem).bd _

open Ep.Zoom

/-- On a short cell, zoom in raw units away from pump-only inputs. -/
theorem low_zoom (hc : Ev C.Ok) (hd : Cell.duration C = 0)
    (hf : BeamLF x f) (hu : Fed C.root.inputs x 25 u)
    (z : ℝ) (diff : ∀ i : ℋ Addr, Ev (i ∈ C.root.inputs) →
      K.TrPays (25 + z) (u i - C.pumps u i)) (ht : tag.lowOnly) :
    (Cell.view C).Bd (-z) (C.run f u tag).low := by
  let v : ℋ Feed := C.pumps u
  have hv := pumps_fed C hu
  have short {w : ℋ Feed} (h : Fed C.root.inputs x 25 w) :
      Cell.Rich C x 20 f w :=
    Cell.rich_short hc hf hd le_rfl (fed_mono h (by norm_num))
  have arc (t : ℋ ℝ) (t0 : UnitArg t) : Cell.Rich C x 20 f (line z u v t) :=
    short fun i hi => line_safe (hu i hi) (hv i hi) (diff i hi) t0
  have plot : (Cell.view C).Plot .arc (fun t => (C.run f (line z u v t) tag).low) :=
    Cell.run_plots (m := .arc) (f := fun _ => f) (u := line z u v) hc
      (fun _ t0 => (arc _ t0).running)
      (fun y hy => .const_bd ((View.bd_bare (d := lfView)).mp
        (View.Band.bd hf.2) y hy))
      (fun i hi => plot_trace (hu i hi) (hv i hi) z)
      tag _ (Cell.view_carrier C).low_mem
  have k := difference_view _ (z := z) plot (fun t t0 => (low (arc t t0) tag).bd)
  simp only [line_zero, line_tiny] at k
  have diag : FedEq C.root.inputs v (C.pumps v) := by
    have e : Ev (C.pumps v = v) :=
      Ev.all (by intro; funext j; unfold v Cell.pumps; split <;> rfl)
    evrw [e]
    exact fed_refl
  have q : (Cell.view C).Bd (-z) (C.run f v tag).low :=
    low_diag (short hv) ht diag _
  apply (View.bd_bare (d := Cell.view C)).mpr
  intro y hy
  have h := ((View.bd_bare.mp k y hy).mono (by price only)).add
    ((View.bd_bare (d := Cell.view C)).mp q y hy)
  simpa only [Pi.sub_apply, sub_add_cancel] using h

/-- PowerLevel implies the low-only fields pay p (minus losses):
* short with weak input prices ≥ p: linear gain by zooming off
  the diagonal;
* short with *all* inputs paying p/2, or long with output paying
  p/2: quadratic bound directly;
* long in bank: diagonal again. -/
theorem low_bd (h : OverGate C g) (d : StepData x c g f u) (hx : WorkCap x)
    (hp : PowerLevel p g C) (ht : tag.lowOnly) :
    (Cell.view C).Bd (20*stepBudget - p) (C.run f (g.unprice u) tag).low := by
  by_cases hd : Cell.duration C = 0
  · rcases hp.short hd with weak | all
    · refine (low_zoom h.ok hd (d.core_lf hx)
        (fed_mono (d.core_fed_base h) (by shop)) (p - 2*stepBudget) ?_ ht).mono (by shop)
      evrw [h.inputs]
      intro i hi
      rcases socket_strength_cases (g.consumes i) with s | w
      · evrw [h.strong_keep s (g.unprice u)]
        simp only [sub_self]
        exact .zero
      · have lo : Ev (p ≤ (g.consumes i).price) := by
          evt [w, weak, hi]; exact weak _ hi w
        evrw [h.weak_zero w (g.unprice u)]
        simp only [sub_zero]
        exact (d.core_raw_cost hi lo).pays.mono (by shop [d.size])
    · have feed := d.core_fed h all
      by_cases l : 20 ≤ p/2 - 2*stepBudget
      · have t := Cell.rich_short h.ok (d.core_lf hx) hd l
          (fed_mono feed (by shop [d.size]))
        exact (low t tag).bd.mono (by shop)
      · exact (low (rich h d hx) tag).bd.mono (by shop [not_le.mp l])
  · by_cases hz : Ev (g.zone = .bank)
    · exact low_diag (rich h d hx) ht (h.bank_pumps hz) _
    · obtain ⟨i, hi, e⟩ := h.flight hd
      have k := Bid.link h.gate hi
      have m := limit_lower k.cv (hp.long hd i hi e (Ev.not_iff.mpr hz))
      exact (low (rich_congr e (k.rich _ d hx)) tag).bd.mono (by shop [m])

theorem cell_plot (h : OverGate C g) {m : PlotKind}
    {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
    (d : ∀ t : ℋ ℝ, K.PlotDom m t → StepData x c g (f t) (u t))
    (hf : lfView.Plot m f) (hu : FedPlots g.ins m u)
    (tag : FieldTag) :
    EntryPlots (Cell.view C) m (fun t => C.run (f t) (g.unprice (u t)) tag) :=
  Cell.run_plots (u := fun t => g.unprice (u t)) h.ok
    (fun t ht => (rich h (d t ht).core_top core_cap).running) hf
    (by evrw [h.inputs]; exact h.gate.core_plots hu) tag

/-! ## Lipschitz -/

section
variable {f' : ℋ LF} {u' : ℋ Feed} {z : ℝ}
    (d : StepData x c g f u) (d' : StepData x c g f' u')
    (hf : lfView.Bd (-z) (f - f'))
    (hu : ∀ i : ℋ Addr, Ev (i ∈ g.ins) → K.TrPays z (u i - u' i))

omit [BeamOK] in
theorem input_plot (d : StepData x c g f u) (d' : StepData x c g f' u')
    (w : ℝ) : FedPlots g.ins .arc (line w u u') :=
  fun _ hi => plot_trace (d.input hi) (d'.input hi) w

include d d' hf hu

omit [BeamOK] in
theorem arc [Ladder] [LFReg] (t : ℋ ℝ) (ht : UnitArg t) :
    StepData 0.051 (-stepBudget) g (line (z-2) f f' t) (line (z-2) u u' t) where
  gate := d.gate
  size := le_rfl
  cap := le_rfl
  lf := line_lf d.core_top.lf d'.core_top.lf (hf.mono (by price only)) ht
  input hi := line_safe (d.core_top.core_base.input hi)
    (d'.core_top.core_base.input hi) ((hu _ hi).mono (by price only)) ht

theorem cell_lip (h : OverGate C g)
    (hp : PowerLevel p g C) (ht : tag.lowOnly) :
    (Cell.view C).Bd (stepLoss - p - z)
      ((C.run f (g.unprice u) tag).low - (C.run f' (g.unprice u') tag).low) := by
  have k := arc d d' hf hu
  have plot := cell_plot h (m := .arc) (u := line (z-2) u u') k
    (plot_lf d.lf d'.lf _) (input_plot d d' _) tag
  have diff := difference_view _ (z := z-2) (plot _ (Cell.view_carrier C).low_mem)
    (fun t t0 => low_bd h (k t t0) core_cap hp ht)
  simp only [line_zero, line_tiny] at diff
  exact diff.mono (by shop)

theorem Bid.lip (h : Bid g i q) (ep : ℋ ℤ) :
    K.TrPays (z - stepLoss)
      (g.expLetter q f ep u i - g.expLetter q f' ep u' i) := by
  have k := arc d d' hf hu
  have plot := h.plot ep (m := .arc) (u := line (z-2) u u') k
    (plot_lf d.lf d'.lf _) (input_plot d d' _)
  have diff := difference_trace (z := z-2) plot
    (fun t t0 => (h.safe ep (k t t0) core_cap (by shop)).pays)
  simp only [line_zero, line_tiny] at diff
  exact diff.mono (by shop)

end

theorem cell_rule (h : OverGate C g) : StepCellRule g C where
  useAct d hx := (rich h d hx).actual
  useCmp d hx := (rich h d hx).comparison
  diskAct d hx := (rich h d hx).running.act
  diskCmp d hx := (rich h d hx).running.cmp
  band d hx _ hp _ ht := ((Cell.view_reg C).mono (by shop [hx.1])).renew_bd
    (low (rich h d hx) _).cap ((low_bd h d hx hp ht).mono (by shop))
  bd d _ hp _ ht := (low_bd h d.core_top core_cap hp ht).mono (by shop)
  lip d d' hf hu _ hp _ ht := cell_lip d d' hf hu h hp ht
  plot d hf hu := cell_plot h d hf hu

end Market
end

section
namespace Market
open Ep
open scoped CircuitArithmetic

/-! ## Linear conversions through a leg -/

variable {x p p' : ℝ} {v w : ℋ Profile}

theorem cast_price {z : ℋ ℝ} (hz : K.Modt z) : K.Modt (Complex.ofReal z) := by
  obtain ⟨p, hp⟩ := hz
  exact ⟨p, fun _ l => by simpa using hp _ l⟩

theorem scale {L : ℋ (Profile → Profile)} (h : ProfileLinear x L)
    (hv : K.Rapid x p v) {z : ℋ ℝ} (hz : K.Modt z) :
    K.Similar (L (z • v)) (z • L v) := by
  simpa only [Complex.coe_smul] using h.smul hv (cast_price hz)

theorem rapid_add (hv : K.Rapid x p v) (hw : K.Rapid x p' w) :
    K.Rapid x (min p p') (v + w) :=
  (hv.mono le_rfl (min_le_left ..)).add (hw.mono le_rfl (min_le_right ..))

variable [Epoch] {g : ℋ Gate} {f : ℋ LF} {u : ℋ Feed} {C : ℋ Cell}
    {ep n : ℋ ℤ} {i j k : ℋ Addr}

theorem through (pass : Cell.PassLaw C i n x)
    (hf : BeamLF x f) (hv : K.Rapid (x-a) p v) (hw : K.Rapid (x-a) p' w)
    (e : K.Similar v w) :
    K.Similar (C.pass f i n v) (C.pass f i n w) := by
  have self : RefTime.here.Agrees (Cell.view C) f f :=
    RefTime.here_agrees.mpr fun _ _ => by simp only [sub_self]; exact .zero
  simpa only [RefTime.here, Cell.shift_zero] using pass.sync hf hf hv hw
    (RefTime.here_has _) self e

theorem through_scale (pass : Cell.PassLaw C i n x)
    (hf : BeamLF x f) (hv : K.Rapid (x-a) p v) (hw : K.Rapid (x-a) p' w)
    {z : ℋ ℝ} (hz : K.Modt z) (e : K.Similar v (z • w)) :
    K.Similar (C.pass f i n v) (z • C.pass f i n w) := by
  obtain ⟨_, h⟩ := hz
  exact (through pass hf hv (hw.smul h) e).trans (scale (pass.linear hf) hw h.modt)

/-! ## Bare normalization -/

/-- An installed row and a tone. -/
structure Key (g : ℋ Gate) (k : ℋ Addr) (n : ℋ ℤ) : Prop where
  gate : OnBoard g
  member : Ev (k ∈ g.recipe.keys)
  tone : Tone n

-- shorthand for the row of a gate at a key

abbrev r (g : Gate) (k : Addr) := g.recipe.row k

variable [BeamOK] {c : ℝ} {q : ℋ ℝ}

namespace Key
variable (h : Key g k n)
include h

theorem wf : Ev ((r g k).WF g.ins g.outs) := by
  evt [h.gate.valid.clear.wf, h.member] with h hk
  exact h.row k hk

theorem input (hj : Ev (j ∈ (r g k).inputs)) : Ev (j ∈ g.ins) := by
  evt [hj, h.wf] with hj wf
  obtain ⟨l, e⟩ := ((r g k).mem_inputs _).mp hj
  exact e ▸ wf.in_mem l

theorem law (ep : ℋ ℤ) (x : ℝ) : RowLaw g ep (r g k) n x :=
  rowLaw h.gate ep (h.member.mono fun hk => ⟨_, hk, rfl⟩) h.tone x

theorem pass (ep : ℋ ℤ) (x : ℝ) :
    Cell.PassLaw (.flight (g.port (r g k).out) ep) (r g k).out n x :=
  Cell.passLaw (over_flight h.gate (h.wf.mono fun wf => wf.out_mem) ep).ok
    Cell.flight_slot h.tone x

/-- Rescale a bare step on each leaf. -/
theorem rescale (ep : ℋ ℤ) (hf : BeamLF x f)
    {a a' : ℋ (Addr → Profile)} (ha : Ripe (r g k) x p a)
    (ha' : Ripe (r g k) x p' a')
    (z : ℋ (Addr → ℝ))
    (hz : ∀ j : ℋ Addr, Ev (j ∈ (r g k).inputs) → K.Modt (z j))
    (inScale : Ev (a' = fun i => z i • a i))
    {Z : ℋ ℝ} (hZ : K.Modt Z)
    (prod : Ev (∏ j ∈ (r g k).inputs, z j = Z)) :
    K.Similar (rowStep f g ep (r g k) n a') (Z • rowStep f g ep (r g k) n a) := by
  have law := h.law ep x
  refine through_scale (h.pass ep x) hf (law.rapid hf ha') (law.rapid hf ha) hZ ?_
  have e := law.smul hf ha (z := fun j => z j) (fun j hj => cast_price (hz _ hj))
  simp only [← Complex.ofReal_prod, Complex.coe_smul] at e
  evrw [inScale, ← prod]
  exact e

theorem read (d : StepData x c g f u) :
    Ripe (r g k) x c ((r g k).read n u) :=
  fun _ hj => (d.input (h.input hj)).rapid _

theorem rowInputs : Ev (0 ≤ g.rowInputs k) := by
  have hp : Ev (∀ j ∈ g.ins, b ≤ (g.consumes j).price) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hj =>
      (input_range h.gate hj).mono fun h => h.1
  evt [hp, h.wf] with hp wf
  exact Finset.sum_nonneg fun l _ => (show 0 ≤ b by shop).trans (hp _ (wf.in_mem l))

theorem rawScale (ep : ℋ ℤ) (d : StepData 0.051 c g f u) :
    K.Similar (rowStep f g ep (r g k) n ((r g k).read n (g.unprice u)))
      (K.val ^ (-g.rowInputs k) • rowStep f g ep (r g k) n ((r g k).read n u)) := by
  have bd : K.Bd 0 (K.val ^ (-g.rowInputs k)) :=
    circuit_rate (h.rowInputs.mono fun h => neg_nonpos_of_nonneg h)
  refine h.rescale ep (d.core_lf core_cap) (h.read d)
    (fun j hj => (feed_base d _ (h.input hj)).rapid _)
    (fun j => K.val ^ (-(g.consumes j).price))
    (fun _ hj => (h.gate.consumes (h.input hj)).core_raw.modt)
    (Ev.all rfl) bd.modt ?_
  evt [h.wf] with wf
  rw [Far.Row.inputs, Finset.prod_image wf.inj.injOn]
  rw [← Real.rpow_sum_of_pos K.pos, Finset.sum_neg_distrib]
  rfl

end Key

omit [BeamOK] in
/-- Combine exponent factors, including the one in rawBare. -/
theorem norm_bare [Cur] (g : Gate) (k : Addr) (q : ℝ)
    (f : LF) (ep n : ℤ) (a : Addr → Profile) :
    g.expGain q k • g.rawBare f ep k n a =
      K.val ^ q • K.val ^ (-g.rowInputs k) • rowStep f g ep (r g k) n a := by
  simp only [Gate.expGain, Gate.rawBare, smul_smul, ← Real.rpow_add K.pos]
  congr 2
  ring

namespace Bid
variable (h : Bid g i q)
include h

omit [BeamOK] in
theorem gain [Ladder] (hk : Ev (k ∈ g.recipe.keys)) (out : Ev ((r g k).out = i)) :
    K.Bd (rowSlack + 1) (g.expGain q k) := by
  refine circuit_rate ?_
  evt [hk, out, h.rows] with hk out rows
  unfold r at out
  rw [out]
  shop [rows k hk out]

theorem count : K.Bd 0 (Nat.cast (R := ℝ) (g.rowsFor i).card) := by
  intro c hc
  evt [h.gate.valid.keys c hc] with h
  simp only [Real.norm_eq_abs, Nat.abs_cast] at h ⊢
  exact le_trans (by exact_mod_cast Finset.card_filter_le ..) h

theorem sum (ep : ℋ ℤ) (d : StepData 0.051 c g f u) (hn : Tone n) :
    K.Similar
      (K.val ^ q • ∑ k ∈ g.rowsFor i,
        rowStep f g ep (r g k) n ((r g k).read n (g.unprice u)))
      (g.expSum q f ep u i n) := by
  simp only [Gate.expSum, Finset.smul_sum, norm_bare]
  apply Scale.Similar.hsum h.count.modt
  intro k hk
  have key : Key g k n := ⟨h.gate, hk.mono fun hk => (Finset.mem_filter.mp hk).1, hn⟩
  exact (key.rawScale ep d).smul h.bd.modt

theorem base_rate (hj : Ev (j ∈ g.ins)) (lo : Ev (p ≤ (g.consumes j).price)) :
    p - stepBudget ≤ stdPart (rates g (-stepBudget) j) := by
  rw [rate h.gate hj]
  exact add_le_add_left (limit_lower (input_cv h.gate hj) lo) _

theorem payout (ho : Ev (p ≤ q)) {l : ℝ} (hl : p - stepBudget ≤ l)
    (hv : K.Pays (stdPart q - rowSlack + 4*(-stepBudget) - 500 +
      min (stdPart q - rowSlack + 4*(-stepBudget)) l) v) :
    K.Pays (p - stepLoss) (K.val ^ q • v) :=
  (hv.smul h.bd).mono (by shop [hl, limit_lower h.cv ho])

/-- LP bare error through receipt, converting each row to priced units
(`sum`, using `rawScale`). -/
theorem bare (ep : ℋ ℤ) (d : StepData x c g f u)
    (hi : Ev (∀ j ∈ g.ins, p ≤ (g.consumes j).price)) (ho : Ev (p ≤ q)) (hn : Tone n) :
    K.Pays (p - stepLoss) (g.expLetter q f ep u i n - g.expSum q f ep u i n) := by
  have lp := h.base ep d.core_top core_cap
  have z := h.payout ho le_rfl (lp.step_bare hn
    (fun j hj => h.base_rate hj (by evt [hi, hj]; exact hi _ hj)))
  simp only [smul_sub] at z
  exact z.of_similar (.sub .refl (h.sum ep d.core_top hn))

theorem rule (ep : ℋ ℤ) : ExportRule g ep i q where
  safe := h.safe ep
  real := h.real ep
  sync d d' := h.sync ep d d'
  plot := h.plot ep
  lip d d' hf hu := h.lip d d' hf hu ep
  bare d _ hi ho _ hn := h.bare ep d hi ho hn

end Bid

theorem exports : ExportPricing where
  rule hg ep _ _ hq := Bid.rule ⟨hq, hg⟩ ep
  gain hg _ hk _ _ hq := Bid.gain ⟨hq, hg⟩ hk

omit [BeamOK] in
theorem expSum_link [Cur] (g : Gate) (i : Addr) (f : LF) (ep : ℤ) (u : Feed) (n : ℤ) :
    g.expSum (g.sends i).price f ep u i n = g.bareSum f ep u i n := by
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have e := (Finset.mem_filter.mp hk).2
  rw [← e]
  rfl

theorem step_rule (hg : OnBoard g) (ep : ℋ ℤ) (hi : Ev (i ∈ g.links)) :
    StepRule g ep i :=
  let h := (Bid.link hg hi).rule ep
  { safe := h.safe
    real := h.real
    sync d d' := h.sync d d'
    plot := h.plot
    lip := h.lip
    bare d _ hi ho _ hn := by simpa only [expSum_link] using! h.bare d hi ho hn }

/-! ## Relay pricing

We reason both at launch and at receipt. The factor `boost` converts
the linear relay on priced signal inputs to receipt units. It's
constant, independent of the operating point; though this multiplier
has potentially large growth in isolation, we'll recover the sharp
bound by the LP.
-/

/-- One relay and tone. -/
structure Line (g : ℋ Gate) (k j : ℋ Addr) (n : ℋ ℤ) : Prop
    extends RelayLink g k j where
  gate : OnBoard g
  tone : Tone n

section
variable [Cur] (g : Gate) (k j : Addr)

abbrev dest := (r g k).out
abbrev quoteOut := (g.sends (dest g k)).price
def boost := K.val ^ (quoteOut g k - (g.consumes j).price)

abbrev raw (f : LF) (ep n : ℤ) (u : Feed) (v : Profile) :=
  relayOp f g ep (r g k) j n (g.unprice u) v

/-- Linear response at launch in receipt units. Its passage through
the leg gives `pricedRelay` (`Line.pass`). -/
def liftOff (f : LF) (ep n : ℤ) (u : Feed) (v : Profile) :=
  boost g k j • raw g k j f ep n u v

end

namespace Line
variable (h : Line g k j n)
include h

omit [BeamOK] in
theorem row : Key g k n := ⟨h.gate, h.key, h.tone⟩

theorem bid : Bid g (dest g k) (quoteOut g k) :=
  Bid.link h.gate h.link

omit [BeamOK] in
theorem signal : Ev (j ∈ (r g k).inputs) := h.relay.mono fun h => h.signal

theorem input : Ev (j ∈ g.ins) := h.row.input h.signal

theorem boost_bd : K.Bd (s^2) (boost g k j) := by
  refine circuit_rate ?_
  evt [h.bid.range, input_range h.gate h.input] with r s
  shop [r.2, s.1]

theorem law (ep : ℋ ℤ) (x : ℝ) : RelayLaw g ep (r g k) j n x :=
  relayLaw h.gate ep h.relay h.tone x

omit h in
theorem pump (d : StepData x c g f u) :
    Fed (g.ins.erase j) x 20 (g.unprice u) :=
  CellOps.fed_less (CellOps.fed_mono (feed_base d) (by norm_num))
    (Ev.all (by intro; exact Finset.erase_subset ..))

section
variable (ep : ℋ ℤ) (d : StepData x c g f u) (hx : WorkCap x)
include d hx

theorem fuel (hv : K.Rapid (x-a) p v) :
    K.Rapid (x-a) (p-10) (raw g k j f ep n u v) :=
  (h.law ep x).rapid (d.core_lf hx) (pump d) hv

theorem linear : ProfileLinear (x-a) (raw g k j f ep n u) :=
  (h.law ep x).linear (d.core_lf hx) (pump d)

theorem relay_linear :
    ProfileLinear (x-a) (relayStep f g ep (r g k) j n (g.unprice u)) := by
  have pass := h.row.pass ep x
  have lf := d.core_lf hx
  have lin := h.linear ep d hx
  constructor
  · intro _ _ _ _ hv hw
    have tv := h.fuel ep d hx hv
    have tw := h.fuel ep d hx hw
    exact (through pass lf (h.fuel ep d hx (rapid_add hv hw))
      (rapid_add tv tw) (lin.add hv hw)).trans ((pass.linear lf).add tv tw)
  · intro _ _ hv z hz
    obtain ⟨_, hz⟩ := hz
    have tv := h.fuel ep d hx hv
    exact (through pass lf (h.fuel ep d hx (hv.smul hz))
      (tv.smul hz) (lin.smul hv hz.modt)).trans ((pass.linear lf).smul tv hz.modt)

omit h d hx [BeamOK] [Epoch] in
theorem linear_boost {L : ℋ (Profile → Profile)} (lin : ProfileLinear x L)
    {b : ℋ ℝ} (hb : K.Modt b) : ProfileLinear x (fun v => b • L v) where
  add hv hw := by simpa only [smul_add] using (lin.add hv hw).smul hb
  smul hv z hz := ((lin.smul hv hz).smul hb).trans (.of_eq (Ev.all (by
    intro; exact smul_comm _ _ _)))

theorem receipt_linear : ProfileLinear (x-a) (g.pricedRelay f ep k j n u) :=
  linear_boost (h.relay_linear ep d hx) h.boost_bd.modt

theorem pass (hv : K.Rapid (x-a) p v) :
    K.Similar
      ((Cell.flight (g.port (dest g k)) ep).pass f (dest g k) n
        (liftOff g k j f ep n u v))
      (g.pricedRelay f ep k j n u v) :=
  scale ((h.row.pass ep x).linear (d.core_lf hx)) (h.fuel ep d hx hv) h.boost_bd.modt

omit hx in
/-- Read one harmonic as the signal argument, and normalize. -/
theorem reading {L : ℋ (Profile → Profile)} (lin : ProfileLinear (x-a) L) :
    K.Similar
      (K.val ^ quoteOut g k • L ((r g k).read n (g.unprice u) j))
      (boost g k j • L ((r g k).read n u j)) := by
  have e := scale lin (h.row.read d j h.signal) (h.gate.consumes h.input).core_raw.modt
  refine (e.smul h.bid.bd.modt).trans (.of_eq (Ev.all ?_))
  intro
  rw [boost, smul_smul, sub_eq_add_neg, Real.rpow_add K.pos]

end

theorem sync (ep : ℋ ℤ) {f' : ℋ LF} {u' : ℋ Feed}
    (d : StepData 0.051 c g f u) (d' : StepData 0.051 c g f' u')
    (hv : K.Rapid (0.051-a) p v) (hw : K.Rapid (0.051-a) p' w)
    {τ : RefTime} (he : τ.Agrees lfView f f')
    (hi : τ.has (mark (ep + g.shift (dest g k))))
    (hu : ∀ b : ℋ Addr, Ev (b ∈ g.ins) → Ev (b ≠ j) → K.TrSimilar (u b) (u' b))
    (e : K.Similar v w) :
    K.Similar (g.pricedRelay f ep k j n u v)
      (g.pricedRelay f' (ep + τ.epochs) k j n u' w) := by
  evrw [← h.gate.flight_end (dest g k) ep] at hi
  have at_ep : τ.has (mark ep) := Cell.earlier_epoch (h.bid.over ep).ok τ hi
  have feed : FedEq (g.ins.erase j) (g.unprice u) (g.unprice u') := by
    intro b hb
    obtain ⟨ne, hb⟩ := Ev.and_iff.mp (hb.mono fun h => Finset.mem_erase.mp h)
    exact (h.gate.consumes hb).core_sim_raw (hu b hb ne)
  have lf := d.core_lf core_cap
  have lf' := d'.core_lf core_cap
  have z := (h.law ep _).sync lf lf' (pump d) (pump d') hv hw at_ep
    (fun x hx => he x (Cell.view_sub _ _ hx).1) feed e
  exact ((h.row.pass ep _).sync lf lf' (h.fuel ep d core_cap hv)
    (h.fuel _ d' core_cap hw) hi (fun x hx => he x (Cell.view_sub _ _ hx).1) z).smul h.boost_bd.modt

theorem plot (ep : ℋ ℤ) {m : PlotKind}
    {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)} {v : ℋ (ℝ → Profile)}
    (d : ∀ t : ℋ ℝ, K.PlotDom m t → StepData x c g (f t) (u t))
    (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid (0.051-a) p (v t))
    (hf : lfView.Plot m f)
    (hu : ∀ b : ℋ Addr, Ev (b ∈ g.ins) → Ev (b ≠ j) →
      K.TrPlots m (fun t => u t b))
    (pv : K.Plots m v) :
    K.Plots m (fun t => g.pricedRelay (f t) ep k j n (u t) (v t)) := by
  have lf := fun t ht => (d t ht).core_top.core_lf core_cap
  have feed : FedPlots (g.ins.erase j) m (fun t => g.unprice (u t)) := by
    intro b hb
    obtain ⟨ne, hb⟩ := Ev.and_iff.mp (hb.mono fun h => Finset.mem_erase.mp h)
    exact (hu b hb ne).smul (.const_bd (h.gate.consumes hb).core_raw)
  have z := (h.law ep _).plot (f := f) lf (fun t ht => pump (d t ht).core_top)
    hv (fun x hx => hf x (Cell.view_sub _ _ hx).1) feed pv
  exact ((h.row.pass ep _).plot (f := f) lf
    (fun t ht => h.fuel ep (d t ht).core_top core_cap (hv t ht))
    (fun x hx => hf x (Cell.view_sub _ _ hx).1) z).smul (.const_bd h.boost_bd)

omit [BeamOK] in
theorem relay_out :
    Ev (g.IsRelay (r g k) j ∧ (r g k).out = dest g k) :=
  h.relay.mono fun h => ⟨h, rfl⟩

theorem error (ep : ℋ ℤ) (d : StepData x c g f u)
    (hi : Ev (p ≤ (g.consumes j).price)) (ho : Ev (p ≤ quoteOut g k)) :
    K.Pays (p - stepLoss)
      (g.step f ep u (dest g k) n -
        g.pricedRelay f ep k j n u ((r g k).read n u j)) := by
  have z := h.bid.payout ho (h.bid.base_rate h.input hi)
    ((h.bid.base ep d.core_top core_cap).step_relay h.tone h.relay_out)
  simp only [smul_sub] at z
  exact z.of_similar (.sub .refl
    (h.reading d.core_top (h.relay_linear ep d.core_top core_cap)))

variable {G : ℝ}

/-- For a relay all producing rows give the same constraint. -/
def upper (g : ℋ Gate) (k : ℋ Addr) (G : ℝ) :=
  Ev (quoteOut g k + delay (g.shift (dest g k)) ≤ g.rowInputs k + G)

theorem upper_slack : upper g k rowSlack := by
  evt [h.bid.rows, h.key] with rows hk
  exact rows k hk rfl

/-- Sharp launch estimate on read signals. Both the launch itself
and its error to linear response have good costs, by LP. -/
theorem sharp_read (ep : ℋ ℤ) (d : StepData x c g f u) (hx : WorkCap x) (hc : c ≤ 0)
    (g₁ : G ≤ rowSlack) (g₂ : upper g k G) :
    K.Pays (legGain g ep (dest g k) - G + 4*c - 500)
      (liftOff g k j f ep n u ((r g k).read n u j)) := by
  have lp := h.bid.sharp ep d hx hc g₁ (by
    evt [g₂, h.relay] with up hl
    intro l hyl _
    have e : g.rowInputs l = g.rowInputs k := by
      unfold Gate.rowInputs
      rw [hl.only _ ⟨l, hyl, rfl⟩]
    rw [e]
    exact up)
  have launch := lp.launch_safe.pays n
  have approx := lp.launch_relay h.tone h.relay_out
  have rate_pos : 0 ≤ stdPart (rates g c j) := by
    rw [rate h.gate h.input]
    shop [(stdPart_mem (input_range h.gate h.input)).1, d.size]
  let price := stdPart (quoteOut g k) - G + 4*c + legGain g ep (dest g k) - 500
  have z := (launch.mono (c' := price) (by unfold price; price only)).sub
    (approx.mono (by unfold price; price only [rate_pos]))
  simp only [sub_sub_cancel] at z
  exact ((z.smul h.bid.bd).mono (by unfold price; price only)).of_similar
    (h.reading d (h.linear ep d hx))

/-! ## Injecting a monochromatic signal -/

theorem tone_read : Tone ((r g k).tone n j) := by
  have disj : Ev (n = (r g k).tone n j ∨ -n = (r g k).tone n j) := by
    evt [h.signal, h.row.wf] with hj wf
    exact (wf.tone_cases hj n).imp Eq.symm Eq.symm
  exact (Ev.or_iff.mp disj).elim h.tone.congr h.tone.neg.congr

theorem inject (d : StepData x c g f u) (hv : K.Rapid (x-a) c v) :
    StepData x c g f ((r g k).signal j n u v) where
  gate := d.gate
  size := d.size
  lf := d.lf
  cap := d.cap
  input := by
    intro i hi
    unfold Far.Row.signal
    by_cases e : Ev (i = j)
    · evrw [e]
      simp only [Function.update_self]
      exact safe_pulse h.tone_read hv
    · refine (d.input hi).congr ?_
      evt [Ev.not_iff.mpr e] with ne
      rw [Function.update_of_ne ne]

section
omit h [BeamOK]
variable [Cur] (g : Gate) (k j : Addr) (n : ℤ) (u : Feed) (v : Profile)

omit [Epoch] [Cur] in
theorem read_inject :
    (r g k).read n ((r g k).signal j n u v) =
      Function.update ((r g k).read n u) j v := by
  funext i
  unfold Far.Row.signal Far.Row.read
  by_cases e : i = j
  · simp [e, pulse]
  · simp [e]

theorem raw_inject (f : LF) (ep : ℤ) :
    raw g k j f ep n ((r g k).signal j n u v) v =
      raw g k j f ep n u v := by
  have e (z : Profile) :
      (r g k).signal j n (g.unprice ((r g k).signal j n u v)) z =
        (r g k).signal j n (g.unprice u) z := by
    funext i
    unfold Far.Row.signal Gate.unprice
    by_cases eq : i = j <;> simp [eq]
  simp only [raw, relayOp, e]

theorem lift_inject (f : LF) (ep : ℤ) :
    liftOff g k j f ep n ((r g k).signal j n u v) v =
      liftOff g k j f ep n u v :=
  congrArg _ (raw_inject ..)

theorem receipt_inject (f : LF) (ep : ℤ) :
    g.pricedRelay f ep k j n ((r g k).signal j n u v) v =
      g.pricedRelay f ep k j n u v :=
  congrArg (fun w => boost g k j • legOp f (g.port (dest g k)) ep n w) (raw_inject ..)

end

omit h [BeamOK] [Epoch] in
/-- Recover a price after injecting at a normalized scale. -/
theorem unscale {z : ℝ} (hw : K.Pays p w)
    (e : K.Similar w (K.val ^ z • v)) (hp : p' ≤ p + z) :
    K.Pays p' v := by
  have k := (hw.of_similar e).smul (K.pow_mag (-z)).1
  simp only [circuit_cancel] at k
  exact k.mono (by price only [hp])

/-- Arbitrary signal: inject normalized, then unscale. -/
theorem sharp_launch (ep : ℋ ℤ) (d : StepData x c g f u)
    (hx : WorkCap x) (hc : c ≤ 0)
    (g₁ : G ≤ rowSlack) (g₂ : upper g k G)
    (hv : K.Rapid (x-a) p v) :
    K.Rapid (x-a) (legGain g ep (dest g k) - G + 4*c - 500 + p)
      (liftOff g k j f ep n u v) := by
  have sc := (K.pow_mag p).1
  have z := h.sharp_read ep (h.inject d ((hv.smul sc).mono le_rfl (by price only [hc])))
    hx hc g₁ g₂
  simp only [read_inject, Function.update_self, lift_inject] at z
  have lin := linear_boost (h.linear ep d hx) h.boost_bd.modt
  refine ((h.fuel ep d hx hv).smul h.boost_bd).renew ?_
  exact unscale z (scale lin hv sc.modt) le_rfl

theorem rapid (ep : ℋ ℤ) (d : StepData x c g f u)
    (hx : WorkCap x) (hv : K.Rapid (x-a) p v) :
    K.Rapid (x-a) (p-stepLoss) (g.pricedRelay f ep k j n u v) := by
  have h1 := h.sharp_launch ep d.core_base hx (by shop) le_rfl h.upper_slack hv
  have law := h.row.pass ep x
  have lf := d.core_lf hx
  have receipt := law.rapid lf h1
  have cheap := (law.rapid lf (h.fuel ep d hx hv)).smul h.boost_bd
  exact (receipt.of_similar cheap (h.pass ep d hx hv)).mono le_rfl (by
    unfold legGain dest; beta_reduce; shop)

/-! ## Bare comparison for a relay -/

/- Compare priced relay to priced bare transfer on this row.
`small_offer`: inject and use both errors to nonlinear step (only
one bare row). `bare`: sharpen for arbitrary signal by injecting
normalized (`principal_scale` to undo normalization on bare). -/

theorem singleton : Ev (g.rowsFor (dest g k) = {k}) := by
  evt [h.key, h.relay, h.gate.valid.clear.wf] with hk hr wf
  ext l
  rw [Gate.rowsFor, Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hl, e⟩ => ?_, fun eq => by rw [eq]; exact ⟨hk, rfl⟩⟩
  cases b : g.recipe.isSum
  · exact wf.splitOut b _ hl _ hk e
  · have eq := hr.only _ ⟨l, hl, rfl⟩
    have ls : j ∈ (g.recipe.row l).inputs := by rw [eq]; exact hr.signal
    obtain ⟨a, ha⟩ := (Far.Row.mem_inputs _ _).mp ls
    obtain ⟨b', hb⟩ := (Far.Row.mem_inputs _ _).mp hr.signal
    exact wf.sumIn b _ hl _ hk a b' (ha.trans hb.symm)

def principal [Cur] (g : Gate) (k j : Addr) (f : LF) (ep n : ℤ)
    (u : Feed) (v : Profile) : Profile :=
  g.gain k • g.rawBare f ep k n (Function.update ((r g k).read n u) j v)

theorem small_offer (ep : ℋ ℤ) (d : StepData x c g f u) (hv : K.Rapid (x-a) c v) :
    K.Pays (b-stepLoss)
      (g.pricedRelay f ep k j n u v - principal g k j f ep n u v) := by
  have test := h.inject d hv
  have lo (i : ℋ Addr) (hi : Ev (i ∈ g.ins)) : Ev (b ≤ (g.consumes i).price) :=
    (input_range h.gate hi).mono fun h => h.1
  have out := h.bid.range.mono fun h => h.1
  have er := h.error ep test (lo j h.input) out
  simp only [read_inject, Function.update_self, receipt_inject] at er
  have eb := h.bid.bare ep test
    (Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr (lo i)) out h.tone
  simp only [Gate.expSum] at eb
  evrw [h.singleton] at eb
  simp only [Finset.sum_singleton] at eb
  change K.Pays _ (g.step _ _ _ _ _ - _ • g.rawBare _ _ _ _ ((r g k).read _ _)) at eb
  simp only [read_inject] at eb
  simpa only [sub_sub_sub_cancel_left] using! eb.sub er

theorem ripe (d : StepData x c g f u) (hv : K.Rapid (x-a) p v) :
    Ripe (r g k) x (min c p) (Function.update ((r g k).read n u) j v) := by
  intro i hi
  by_cases e : Ev (i = j)
  · evrw [e]
    simp only [Function.update_self]
    exact hv.mono le_rfl (min_le_right ..)
  · refine ((h.row.read d i hi).mono le_rfl (min_le_left ..)).congr ?_
    evt [Ev.not_iff.mpr e] with ne
    rw [Function.update_of_ne ne]

omit h [BeamOK] in
theorem principal_eq [Cur] (g : Gate) (k j : Addr) (f : LF) (ep n : ℤ)
    (u : Feed) (v : Profile) :
    principal g k j f ep n u v =
      K.val ^ quoteOut g k • K.val ^ (-g.rowInputs k) •
        rowStep f g ep (r g k) n (Function.update ((r g k).read n u) j v) :=
  norm_bare ..

theorem principal_scale (ep : ℋ ℤ) (d : StepData x c g f u) (hx : WorkCap x)
    (hv : K.Rapid (x-a) p v) {z : ℋ ℝ} (hz : K.Bd p' z) :
    K.Similar (principal g k j f ep n u (z • v)) (z • principal g k j f ep n u v) := by
  have e := h.row.rescale ep (d.core_lf hx)
    (h.ripe d hv) (h.ripe d (hv.smul hz))
    (fun i => if i = j then z else 1)
    (by
      intro i _
      by_cases eq : Ev (i = j)
      · evrw [eq]
        simpa using hz.modt
      · evrw [show Ev ((if i = j then z else 1) = 1) from
          (Ev.not_iff.mpr eq).mono fun h => ite_eq_right h]
        exact (K.const_bd _).modt)
    (Ev.all (by
      intro; funext i
      by_cases e : i = j <;> simp [e]))
    hz.modt
    (by
      evt [h.signal] with hj
      rw [Finset.prod_eq_single_of_mem _ hj (fun _ _ ne => ite_eq_right ne), ite_eq_left rfl])
  have bd : K.Bd 0 (K.val ^ (-g.rowInputs k)) :=
    circuit_rate (h.row.rowInputs.mono fun h => neg_nonpos_of_nonneg h)
  simp only [principal_eq]
  refine ((e.smul bd.modt).smul h.bid.bd.modt).trans (.of_eq (Ev.all ?_))
  intro
  rw [smul_comm z, smul_comm z]

theorem bare (ep : ℋ ℤ) (d : StepData x c g f u) (hv : K.Rapid (0.051-a) p v) :
    K.Pays (p+b-stepLoss)
      (g.pricedRelay f ep k j n u v - principal g k j f ep n u v) := by
  have sc := (K.pow_mag p).1
  have y := h.small_offer ep d.core_top.core_base ((hv.smul sc).mono le_rfl (by shop))
  refine unscale (z := p) y ?_ (by price only)
  simp only [smul_sub]
  exact (scale (h.receipt_linear ep d.core_top core_cap) hv sc.modt).sub
    (h.principal_scale ep d.core_top core_cap hv sc)

theorem rule (ep : ℋ ℤ) : RelayRule g ep k j n where
  step d _ := h.error ep d
  bare d _ := h.bare ep d
  rapid d hx _ := h.rapid ep d hx
  add d _ _ hv hw := (h.receipt_linear ep d.core_top core_cap).add hv hw
  smul d _ hv _ hz := (h.receipt_linear ep d.core_top core_cap).smul hv hz.modt
  sync d d' _ _ hv hw _ := h.sync ep d.core_top d'.core_top hv hw
  plot d _ := h.plot ep d

end Line

/-! ## Conclusion -/

theorem prices : Pricing where
  step hg ep _ := step_rule hg ep
  relay hg ep _ _ hl _ hn := Line.rule ⟨hl, hg, hn⟩ ep
  gain hg _ hk hi := (Bid.link hg hi).gain hk (Ev.all rfl)

theorem cells : PriceCells where
  cell hg _ hc hv := cell_rule ⟨hc, hg, hv⟩
  cmp_null d hz ep _ hi := cmp_null d hz ep hi
  step_null d ep _ hi := step_null d ep hi
  bank hg hb := {
    short := fun _ => .inl (by
      evt [hg.discipline, hb] with v hb
      intro i hi e
      have z := (v.input i hi).bank hb
      rw [e] at z; contradiction)
    long := fun _ _ _ _ ne => (Ev.not_iff.mp ne hb).elim
  }
  floor hg _ hp := {
    short := fun _ => .inl (by
      evt [hg.discipline, hp] with v hp
      exact fun i hi e => hp.trans ((v.input i hi).floor e))
    long := by
      intro _ i hi _ hz
      evt [hg.discipline, hp, hi, hz] with v hp hi hz
      have out := v.output i hi
      shop [hp.trans (out.floor (by simpa using mt out.strong hz)), out.lower]
  }
  leg := by
    intro g gate ep k j hl f u d c p v hv hg lag
    have h : Line g k j 1 := ⟨hl, gate, Tone.one⟩
    -- Gain exponent hypothesis sharpens price deficit, hence launch cost.
    let G := min rowSlack (c+1-p)
    have g₁ : G ≤ rowSlack := min_le_left ..
    have g₂ : Line.upper g k G := by
      evt [h.upper_slack, hg] with up hg
      change p + (1-a + quoteOut g k + delay (g.shift (dest g k)) - g.rowInputs k) ≤ _ at hg
      unfold G; rw [add_min]
      exact le_min up (by shop [hg])
    have launch := h.sharp_launch ep d core_cap (by norm_num) g₁ g₂ hv
    have duration : 2.02*b ≤ legGain g ep (dest g k) :=
      le_of_tendsto_of_tendsto cv_const (h.gate.flight_cv h.bid.slot ep) lag
    intro g' hg' i hi wire
    have edge := edge_link h.gate h.link hg' hi (wire.mono fun e => e.symm) ep
    intro C
    have prev : Ev (C = .flight (g.port (dest g k)) ep) := edge.mono fun h => h.prev
    have slot : Ev ((Cell.gate g' (ep + g.shift (dest g k))).prevSlot i = dest g k) :=
      edge.mono fun h => h.prevSlot
    have gain : Cell.duration C = legGain g ep (dest g k) := stdPart_congr (by
      evt [prev]
      rw [prev])
    rw [gain]
    refine ⟨duration, _, launch.mono le_rfl (by unfold G; price only), ?_⟩
    evrw [prev, slot]
    exact h.pass ep d core_cap hv

end Market
end

-- end internal

/-- Step price estimates. -/
public theorem pricing : Usually Pricing := /-impl-/
  Ep.beamOK.mono fun _ => Market.prices

/-- Field estimates and long-leg provenance. -/
public theorem priceCells : Usually PriceCells := /-impl-/
  Ep.beamOK.mono fun _ => Market.cells

/-- Step pricing at arbitrary output prices. -/
public theorem exportPricing : Usually ExportPricing := /-impl-/
  Ep.beamOK.mono fun _ => Market.exports

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
