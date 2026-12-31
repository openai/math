module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox.ThirdRibbonTubeScript

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber

/-!
# Planner iteration

Given a one-step estimate (`Rebate`, proved later), iteration gives

* estimates throughout (`Season`),
* near fixed point (`Fixed`) at the last iterate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate
open scoped Dominance Price

open Ribbon DraftPlan Set Filter Function Topology

variable [Epoch] {n : ℕ} {P : Saltbox n} {S : Plot n}

/-! ## Inputs -/

/-- Valid planner input (including plot parameter derivatives). -/
structure Accept (P : Saltbox n) : Prop where
  ok : Ev P.i.Ok
  req : P.D.Request P.i P.b

/-- Also tuning state as a plot, with J-estimate of size ℓ^0.02
at all labels. Propagated by `Rebate` and cutoff in the iteration. -/
structure Season (P : Saltbox n) (S : Plot n) : Prop extends P.Accept where
  state (u : ℋ ℝ) : P.T.J P.p S u 0 (fun _ => P.R) (P.ℓ ^ (0.02 : ℝ))

lemma Accept.cap (h : P.Accept) : Ev (RI ≤ P.R ∧ P.R ≤ RX) := h.req.cap

/-! ## Constant data replot

Freeze the input data and expose one dummy parameter to vary only the
iterates. All spatial hypotheses are preserved on slicing; we don't
need any parameter derivatives of input data in this operation.
-/

omit [Epoch] in
lemma freeze {I E F : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X n × E → F)}
    {x : ℋ E} {p a : ℋ (X n)} {c : ℋ (I → ℝ)} {s : ℋ ℝ}
    (hf : K.g.Sym ⊤ f (p, x) (Sum.elim a c) s Mask.simple.left)
    {q b : ℋ (X 1)} :
    K.g.Sym ⊤ (fun z => f (p, z.2)) (q, x) (Sum.elim b c) s Mask.simple.left :=
  hf.onFiber.comp (x := (q, x)) (f := Prod.snd) .snd_proj

omit [Epoch] in
lemma freeze_topo {E : Type} [TopologicalSpace E]
    {f : ℋ (X n × E → Prop)}
    {x : ℋ E} {p : ℋ (X n)}
    (hf : Ev (∀ᶠ z in 𝓝 (p, x), f z)) {q : ℋ (X 1)} :
    Ev (∀ᶠ z in 𝓝 (q, x), f (p, z.2)) := by
  evt [hf]
  exact ((tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto (q, x))).eventually hf :)

/-- All input data held fixed; a single new parameter with assigned cost. -/
@[expose] def pin (P : Saltbox n) (q : ℋ (X 1)) (w : ℋ ℝ) : Saltbox 1 where
  D := {
    L := fun _ => P.D.L P.p
    p := q
    R := P.R
    pc := fun _ _ => w }
  i := P.i
  b := fun _ => P.b P.p

lemma Accept.pin (h : P.Accept) (q : ℋ (X 1)) {w : ℋ ℝ} (hw : Ev (0 < w)) :
    (P.pin q w).Accept := by
  have freeze_fixed {x : ℋ (X 4)} (hf : P.D.Fixed x) :
      (P.pin q w).D.Fixed x :=
    ⟨freeze hf.small, hf.base, freeze_topo hf.pot⟩
  have hi : (P.pin q w).D.Inner P.A := by
    refine ⟨⟨by decide, h.cap, fun _ => ⟨⟨hw.mono fun a _ => a, fun _ => .refl⟩, fun _ => .refl⟩⟩,
      fun t ht => ?_⟩
    obtain ⟨hc, hb⟩ := h.req.reads t ht
    constructor
    · intro hf x hx
      have g := hc hf x hx
      refine ⟨freeze g.pose, freeze_fixed g.fixed, ?_⟩
      obtain ⟨B, he, hz, hj⟩ := g.seam
      exact ⟨fun _ => B P.p, freeze_topo he, fun _ hy => freeze (hz _ hy), freeze hj⟩
    · intro hf x hx
      have g := hb hf x hx
      exact ⟨freeze g.pose, freeze_fixed g.fixed, freeze g.metric⟩
  exact ⟨h.ok, {
    toInner := hi
    uniform := Ev.all (fun _ => rfl)
    grounded := fun x hx => freeze_topo (h.req.grounded x hx)
    lanes := le_rfl
    bid := h.req.bid
    icon := .const h.req.icon.val
    label := .const ((P.b P.p).2.1)
    lift := Gauge.Sym.const h.req.lift.val }⟩

/-! ## Shrinking parameter prices -/

omit [Epoch] in
/-- Shrink parameter cost, spending some of the size gain;
valid since our mask allows only one parameter derivative. -/
lemma shrink {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X n × ℝ → F)} {p a b : ℋ (X n)} {u s t R : ℋ ℝ}
    (hn : n ≤ 1)
    (hf : K.g.Sym ⊤ f (p, u) (Sum.elim a (fun _ => R)) s Mask.simple.left)
    (hs : K.g.Dom s t) (hc : ∀ i, K.g.Dom (s * a i) (t * b i)) :
    K.g.Sym ⊤ f (p, u) (Sum.elim b (fun _ => R)) t Mask.simple.left := by
  refine Gauge.sym_of_slices hf.uc fun w hw => (hf.slice_left w hw).mono ?_
  have hl : w.length ≤ 1 :=
    (show w.Nodup from hw).length_le_card.trans <| by rwa [Fintype.card_fin]
  match w with
  | [] => simpa
  | [i] => simpa using hc i
  | _ :: _ :: _ => simp at hl

/-! ## The iteration -/

variable {u : ℋ ℝ}

/-- The input to contraction: modest improvement in state radius.
Later this is obtained by deriving the `Well` package and applying `refit`. -/
@[expose] def Rebate : Prop :=
  ∀ {n} {P : Saltbox n} {S : Plot n}, P.Season S → ∀ u, P.T.Label u →
    P.T.J P.p (P.update S) u 0 (fun _ => P.R) (P.ℓ ^ (0.04 : ℝ))

lemma Accept.zeroSeason (h : P.Accept) : P.Season (fun _ _ => 0) :=
  ⟨h, fun _ => Gauge.Sym.const .zero⟩

lemma less (P : Saltbox n) :
    K.g.Dom (P.ℓ ^ (0.04 : ℝ)) (P.ℓ ^ (0.02 : ℝ)) := by
  dominance only [P.waist_pos, P.charge]

/-- Pulling back to the unnormalized shutter. -/
lemma shutter_fit {p pc : ℋ (X n)} {c d : ℋ ℝ} {k : ℕ∞} (hd : K.g.Dom (c / shutter) d) :
    K.g.Fits k (fun z => z.2 / shutter) (p, u) (Sum.elim pc (fun _ => d))
      (fun _ => c) Mask.simple.left := by
  let L : ℋ (X n × ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.mul ℝ ℝ).flip (shutter⁻¹) |>.comp (.snd ..)
  refine Gauge.Fits.of_linear L ?_
  rintro (_|_) j
  · change K.g.Dom (c * (0 * shutter⁻¹)) _
    dominance only
  change K.g.Dom (c * (1 * shutter⁻¹)) d
  dominance only [hd]

variable [Ladder]

lemma Accept.normal_rate (h : P.Accept) : K.g.Dom (1 / shutter) P.R := by
  dominance only [h.cap.mono (·.1)]

lemma Accept.stepMask (h : P.Accept) (hu : P.T.Label u) :
    P.T.J P.p (fun _ => Context.stepMask) u 0 (fun _ => P.R) 1 := by
  let f := fun x : ℝ => Real.smoothTransition (62 - x ^ 2)
  have hz : Ev (u / shutter ∈ Icc (-8) 8) :=
    (show Ev (|u| ≤ 8 * shutter) from hu).mono fun hu => by price only [hu, shutter_pos]
  have hf : K.g.Sym ⊤ f (u / shutter) 1 1 :=
    (Gauge.Safe.of_compact isCompact_Icc hz).sym fun x _ => by unfold CAt f; fun_prop
  exact hf.comp (f := fun z => z.2 / shutter) (x := (P.p, u)) (shutter_fit h.normal_rate)

/-- After the cutoff: gain estimate on the whole line. -/
lemma Season.faded (hr : Rebate) (h : P.Season S) (u : ℋ ℝ) :
    P.T.J P.p (P.step S) u 0 (fun _ => P.R) (P.ℓ ^ (0.04 : ℝ)) := by
  by_cases he : P.T.Label u
  · exact ((h.stepMask he).smul (hr h u he)).mono (by dominance only)
  have hn : Ev (¬ |u| ≤ 8 * shutter) := Ev.not_iff.mpr he
  refine Gauge.Sym.congr (.const .zero) ?_
  evt [hn]
  filter_upwards [((continuous_snd.tendsto (P.p, u)).abs).eventually (lt_mem_nhds (not_le.mp hn))]
    with z hz
  simp only [step, Context.step, Context.stepMask]
  change 8 * shutter < |z.2| at hz
  have hh : 62 - (z.2 / shutter) ^ 2 ≤ 0 := by
    have hb : 8 < |z.2 / shutter| := by price only [hz, shutter_pos]
    price only [hb]
  rw [Real.smoothTransition.zero_of_nonpos hh, zero_smul]

lemma Season.next (hr : Rebate) (h : P.Season S) : P.Season (P.step S) :=
  ⟨h.toAccept, fun u => (h.faded hr u).mono P.less⟩

lemma Accept.finalSeason (hr : Rebate) (h : P.Accept) : P.Season P.last := by
  change P.Season (fun q => (P.C q).step^[Context.count] 0)
  induction Context.count with
  | zero => exact h.zeroSeason
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.next hr

/-! ## Fixed point via replay

* Consider the path (segment, or its extension) between zero state and
  its first step. Trace it through iteration. The state retains its
  estimates, with the path parameter cost shrinking by ℓ^0.02 each time!
  Just apply `Rebate` (with one parameter) and `shrink`.
* Thus by MVT after k iterations the step is of size ℓ^(0.02(k+1)).
* At final iterate this gives fixed point precision for update
  (on the active band where the cutoff is one).
-/

/-- Path parameter cost after k iterations. -/
@[expose] def credit (P : Saltbox n) (k : ℕ) : ℋ ℝ := (P.ℓ ^ (0.02 : ℝ)) ^ k

/-- Replay the step k times from a point of the initial interpolation. -/
@[expose] def replay (P : Saltbox n) (k : ℕ) : Plot 1 :=
  fun q => (P.C P.p).step^[k] (q 0 • (P.C P.p).step 0)

omit [Ladder] in
lemma cash (P : Saltbox n) (k : ℕ) : Ev (0 < P.credit k) :=
  P.waist_pos.mono fun hh => by unfold credit; positivity

lemma Accept.initial (hr : Rebate) (h : P.Accept) {q : ℋ (X 1)} (hq : K.g.Dom q 1) :
    (P.pin q 1).Season (P.replay 0) := by
  let F := P.pin q 1
  have hf : F.Accept := h.pin q (Ev.all zero_lt_one)
  refine ⟨hf, fun u => ?_⟩
  have hs : F.T.J F.p (fun q (_ : ℝ) => q 0) u 0 (fun _ => F.R) 1 := by
    refine (Gauge.Drift.coord_self (Sum.inl 0 : Fin 1 ⊕ Unit) ?_).sym (hq.clm (.proj 0))
    change K.g.Dom (1 : ℋ ℝ) (1 * 1)
    dominance only
  exact (hs.smul ((hf.zeroSeason.next hr).state u)).mono (by simp only [one_mul]; exact .refl)

/-- State estimates after k iterations at shrinking parameter cost. -/
lemma Accept.replay (hr : Rebate) (h : P.Accept) {q : ℋ (X 1)} (hq : K.g.Dom q 1) (k : ℕ) :
    (P.pin q (P.credit k)).Season (P.replay k) := by
  induction k with
  | zero => simpa only [credit, pow_zero] using h.initial hr hq
  | succ k ih =>
    refine ⟨h.pin q (P.cash _), fun u => ?_⟩
    unfold Saltbox.replay
    simp only [iterate_succ_apply']
    refine shrink (by decide) (ih.faded hr u) P.less (fun _ => ?_)
    change K.g.Dom (P.ℓ ^ (0.04 : ℝ) * P.credit k) (P.ℓ ^ (0.02 : ℝ) * P.credit (k + 1))
    simp only [credit, pow_succ]
    dominance only [P.waist_pos]

lemma Accept.gain (hr : Rebate) (h : P.Accept) (u : ℋ ℝ) (k : ℕ) :
    K.g.Dom (P.replay k 1 u - P.replay k 0 u) (P.ℓ ^ (0.02 : ℝ) * P.credit k) := by
  refine Gauge.dom_segment_coord (f := fun q => P.replay k q u) (x := 0) (y := 1) fun q hq => ?_
  have hb : K.g.Dom q 1 := .of_le <| hq.mono fun h => by
    simpa using segment_subset_closedBall_left _ _ h
  have hf := ((h.replay hr hb k).state u).onBase
  refine ⟨hf.uc.diff le_top, fun i => ?_⟩
  change K.g.Dom ((1 - 0 : ℝ) • _) _
  simpa using! hf.bound [i] le_top (List.nodup_singleton _)

lemma cash_out (P : Saltbox n) :
    K.g.Dom (P.ℓ ^ (0.02 : ℝ) * P.credit Context.count) speck := by
  refine .of_le ?_
  evt [P.price, P.waist_pos] with hp hpos
  change |waist P.h ^ (0.02 : ℝ) * ((waist P.h) ^ (0.02 : ℝ)) ^ Epoch.num 110000100| ≤
    |H.val ^ (-10 : ℝ)|
  rw [← Real.rpow_mul_natCast (show 0 ≤ waist P.h from hpos.le)]
  price +logs only [hp, H.one_lt]

omit [Ladder] in
lemma payout [Cur] (P : Saltbox n) (u : ℝ) (hu : |u| ≤ 7.7 * shutter) :
    P.update P.last P.p u - P.last P.p u =
      P.replay Context.count 1 u - P.replay Context.count 0 u := by
  simp only [Saltbox.replay, Pi.one_apply, one_smul, Pi.zero_apply, zero_smul]
  rw [← iterate_succ_apply, iterate_succ_apply']
  change _ = (Real.smoothTransition _ • _) - _
  rw [Real.smoothTransition.one_of_one_le (by price only [hu, shutter_pos]), one_smul]
  rfl

/-- Fixed point precision at final iterate. -/
lemma Accept.fixed (hr : Rebate) (h : P.Accept) : P.Fixed P.last := by
  intro u hu
  exact ((h.gain hr u Context.count).trans P.cash_out).congr
    (hu.mono fun hu => (payout P u hu).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox
