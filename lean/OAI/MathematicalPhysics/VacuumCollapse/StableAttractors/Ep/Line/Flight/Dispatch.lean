module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Clip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FastComplex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Helm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Load
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Dispatch along the positive branch

Connects the mail and wave operations with propagated profiles and
proves their estimates (PostAPI, except for the cue symbol). Also
packages the record-versus-journey comparison needed by Seal.

Under the low field for a posting:

* `post_like`: we can read off the post from *any* solution.
  In particular, restriction and restarting produces the same post
  from propagated launch data (`posted`).
* `peer`: we can estimate the post even with an approximate solution.
  See `Covered` for the crucial possibility of lower accuracy in gauge
  matching at launch than in the slot!
* `against`: compare to a given wave with known accuracy. Gives
  comparison to the nominal emission (`nominal`).
* `Tariff.lip`: stability under input changes along the flight,
  with no need to control differences in the future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

public section
noncomputable section

open scoped Dominance Price
open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise
open Gauge Scale Set

variable [Epoch] [Fitted] {i : ℋ BID} (hi : Born i)
    {t : ℋ ℝ} {l : ℋ LF} {f : ℋ Script} {r : ℝ}
    {I : ℋ (Set ℝ)} {y : ℋ (X 4)} {q : ℋ State}

include hi

/-! ## Slot support and cost -/

/-- Observation point in slot. -/
@[expose] def AtSlot (i : ℋ BID) (y : ℋ (X 4)) : Prop :=
  Here (birth i) (window (birth i)) y

private theorem slot_here (ht : Start i t) (hy : AtSlot i y) : Here (birth i) (stage (birth i) t) y :=
  Here.mono hy (window_stage hi ht)

omit hi in
theorem supp :
    Ev (∀ i t l f y, post i t l f y ≠ 0 → y 0 ∈ window (birth i)) := by
  evt [blink_supp] with h
  simp only [post_eq]
  exact fun _ _ _ _ _ => h _ _ _ _

private theorem mail_out {v : ℋ CLight} (hv : Mail i r v)
    (hs : Ev (∀ y, v y ≠ 0 → y 0 ∈ window (birth i)))
    (hy : ¬ AtSlot i y) : Ev (v y = 0) := by
  by_contra hn
  apply hy
  have hn := Ev.not_iff.mpr hn
  refine ⟨by evt [hs, hn]; exact hs y hn, ?_⟩
  evt [hv.supp, hn, (sea_seg hi).shape.cage_box] with hf hn hc
  exact interior_subset (hc (hf _ hn).1)

omit hi [Fitted] in
private theorem bill_budget {v : ℋ CLight} (h : Budget (birth i) I (Source.m rates - 1) r v)
    (hy : Here (birth i) I y) : K.Bd r (bill i y • v y) := by
  have hp : Ev (0 < (birth i).d (y 0)) := .all (Birth.d_positive ..)
  unfold bill
  dominance! only [hp, h y hy]

/-- A slot-supported piece of mail has the corresponding value bound. -/
theorem charge {v : ℋ CLight} (hv : Mail i r v)
    (hs : Ev (∀ y, v y ≠ 0 → y 0 ∈ window (birth i))) : Charge i r v := by
  intro y
  by_cases hy : AtSlot i y
  case neg =>
    apply Bd.zero.congr
    evt [mail_out hi hv hs hy] with h
    rw [h, smul_zero]
  have hd : Ev (|Real.exp ((birth i).slot - y 0)| ≤ 1) := by
    evt [hy.time] with h
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr h.1)
  have h := (hv.roll (y 0)).slice.val hy.box
  simp only [X.cons_tail, Birth.damp] at h
  unfold bill
  have hp : Ev (0 < (birth i).d (y 0)) := .all (Birth.d_positive ..)
  dominance! only [h, hd, hp]

private theorem blink_out (hy : ¬ AtSlot i y) :
    Ev (∀ l q, blink (birth i) l q y = 0) := by
  refine Ev.forall_iff.mpr fun l => Ev.forall_iff.mpr fun q => ?_
  by_contra h
  have hn := Ev.not_iff.mpr h
  apply hy
  exact ⟨by evt [hn, blink_supp] with hn hs; exact hs _ _ _ _ hn,
    by evt [hn, blink_box hi] with hn hb; exact hb _ _ _ hn⟩

private theorem post_out (hy : ¬ AtSlot i y) :
    Ev (∀ t l f, post i t l f y = 0) := by
  simp only [post_eq]
  evt [blink_out hi hy] with h
  exact fun _ _ _ => h _ _

/-! ## Identifying the post given any solution -/

omit hi in
private theorem blink_sub :
    Ev (∀ b l q q', blink b l (q - q') = blink b l q - blink b l q') := by
  evt [blink_add] with h
  intro b l q q'
  rw [eq_sub_iff_add_eq, ← h, sub_add_cancel]

private theorem same_blink {q' : ℋ State}
    (hs : Reach (birth i) I t) (hl : Bearing I l)
    (h : Cruise (birth i) I t l f q) (h' : Cruise (birth i) I t l f q')
    (hy : Here (birth i) I y) :
    K.Negl (blink (birth i) l q y - blink (birth i) l q' y) := by
  have hw : Absent (birth i) I (blink (birth i) l (q - q')) := by
    apply (absent_iff_budget hs.toSea (Source.m rates - 1)).mpr
    intro r
    exact (blink_budget hi hs.toSea hl (h.roll.sub h'.roll hs.toSea)
      (absent_iff.mp (hs.unique hl h h') (r-5*nine))).mono (by price only)
  apply (hw y hy).congr
  evt [blink_sub] with hb
  rewrite [hb]
  rfl

private theorem launched (ht : Start i t) (hl : Quiet i l) (hf : Initial i f) :
    Cruise (birth i) (stage (birth i) t) t l f (journey i t l f) :=
  ((reach hi ht).solution (bearing_stage hi ht hl) le_rfl hf).1

private theorem post_like (ht : Start i t) (hl : Quiet i l) (hf : Initial i f)
    (h : Cruise (birth i) (stage (birth i) t) t l f q)
    (y : ℋ (X 4)) : K.Negl (post i t l f y - blink (birth i) l q y) := by
  simp only [post_eq]
  by_cases hy : AtSlot i y
  · exact same_blink hi (reach hi ht) (bearing_stage hi ht hl) (launched hi ht hl hf) h
      (slot_here hi ht hy)
  apply Negl.zero.congr
  evt [blink_out hi hy] with h
  rw [h, h, sub_self]

/-! ## Continuing and combining solutions -/

private theorem next_in {u : ℋ ℝ} (hu : Start i u) (htu : Ev (t ≤ u)) :
    Ev (u ∈ stage (birth i) t) := by
  evt [(reach hi hu).mem, htu] with hx htu
  exact ⟨by price only [htu], hx.2⟩

/-- In particular, restarting at `u` with propagated launch data
gives the same post: restrict the solution and use `post_like`. -/
theorem posted (ht : Start i t) (hl : Quiet i l) (hr : r ≤ 1e8)
    (hf : Packed (birth i).parcel f (K.val ^ r)) :
    Posted i t l f r := by
  obtain ⟨hd, hs, hrl, hp⟩ := dock hi ht hl hr hf
  let q : ℋ State := journey i t l f
  obtain ⟨hc, roll⟩ := (reach hi ht).solution (bearing_stage hi ht hl) hr hf
  refine ⟨hd, hs, hrl, hp, ?_, ?_⟩
  · intro u hu htu
    simp only [step_eq]
    exact (roll (next_in hi hu htu)).slice
  intro u hu htu y
  have ic : Initial i (berth u q) :=
    (roll (next_in hi hu htu)).slice.mono (by dominance only [hr])
  have hs : Ev (stage (birth i) u ⊆ stage (birth i) t) := by
    evt [htu]
    exact Icc_subset_Icc (by price only [htu]) le_rfl
  simp only [step_eq]
  apply (post_like hi hu hl ic ((hc.restrict hs).restart u) y).neg.congr
  evt []
  rewrite [neg_sub, post_eq i t]
  rfl

theorem post_add (ht : Start i t) (hl : Quiet i l) {g : ℋ Script}
    (hf : Initial i f) (hg : Initial i g) (y : ℋ (X 4)) :
    K.Negl (post i t l (f + g) y - (post i t l f y + post i t l g y)) := by
  have e := (launched hi ht hl hf).add (launched hi ht hl hg) (reach hi ht).toSea
  apply (post_like hi ht hl (hf.add hg) e y).congr
  evt [blink_add] with ha
  simp only [ha, post_eq, Pi.add_apply]
  rfl

theorem post_smul (ht : Start i t) (hl : Quiet i l) (hf : Initial i f)
    {c : ℋ ℝ} (hc : K.Bd 0 c) (y : ℋ (X 4)) :
    K.Negl (post i t l (c • f) y - c • post i t l f y) := by
  have e := (launched hi ht hl hf).smul (reach hi ht).toSea hc
  have hf' : Initial i (c • f) := by
    have h : K.g.Dom (fun [_] => (c : ℂ)) 1 := by dominance only [hc]
    simpa only [Complex.coe_smul, one_mul] using! hf.smul h
  apply (post_like hi ht hl hf' e y).congr
  evt [blink_smul] with hb
  simp only [hb, post_eq, Pi.smul_apply]

/-! ## Forgetting the gauge -/

omit hi [Fitted] in
private theorem tail_upper {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → BIndex) (d : κ → BIndex) (hd : ∀ i j, a i ≠ d j)
    (w : ℋ Z4) (ha : Ev ((axisMatrix (w.1 0)).submatrix a d = 0))
    (h : K.Bd r ((pScope.gen (glass l) 1 w).submatrix a d)) :
    K.Bd r ((tailSym l w).submatrix a d) := by
  apply h.congr
  evt [ha]
  ext i j
  have h0 : axisMatrix (w.1 0) (a i) (d j) = 0 :=
    Matrix.ext_iff.mpr ha i j
  simp [tailSym, cx, hd, h0]

omit hi in
/-- Cleanness controls leakage, by branch symbol leakage on modes. -/
theorem clean_baffles {b : ℋ Birth} (hs : Sea b I) (hl : Bearing I l)
    (hc : EulerClean 20 r l) : Baffles b I l (r + 100*p) := by
  intro t ht x hx k hk
  obtain ⟨P, hz, hp, _⟩ := (hs.sail ht).tip hx hk
  have : Ladder := inferInstance -- make available locally to price
  have hpos : 0 < 100*p := by price only
  have hf := (FlightFilm.axis_content (hl ht) hpos).fits hp.axis
  have he := FlightFilm.axis_clean hp.axis (hl ht) hpos hc
  -- Evaluate at P.z rather than mode b ... k.
  have hm := congrArg (fun w : ℋ Z4 => fun [Cur] => tailSym l w) hz
  rw [← hm]
  obtain ⟨h1, h2, h3⟩ := axis_triangle (P.z.1 0)
  exact ⟨tail_upper _ _ (by simp [BIndex.c, BIndex.y]) _ h1 (hf.leak_cy he),
    tail_upper _ _ (by simp [BIndex.c, BIndex.x]) _ h2 (hf.leak_cx he),
    tail_upper _ _ (by simp [BIndex.y, BIndex.x]) _ h3 (hf.leak_yx he)⟩

omit hi in
private theorem past_dies {u : ℋ ℝ} (hu : Ev (0.5 * slotLag ≤ u - t)) :
    Ev (t ≤ u) ∧ K.Bd (-DP) (Real.exp (-90 * (u - t))) := by
  refine ⟨by evt [hu, lag] with hu hl; price only [hu, hl], ?_⟩
  apply Bd.of_dom
  apply Dom.of_le
  evt [hu, lag] with hu hl
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos K.pos,
    abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  unfold slotLag at hu hl
  price only [hu, hl]

omit hi in
private theorem delay (ht : Start i t) (hy : AtSlot i y) :
    Ev (t ≤ y 0) ∧ K.Bd (-DP) (Real.exp (-90 * (y 0 - t))) := by
  apply past_dies
  evt [ht, hy.time, lag] with ht hy hl
  unfold times at ht
  unfold window Birth.slot at hy
  price only [ht, hy, hl]

omit hi [Fitted] in
private theorem launch_block (h : Attempt (birth i) I t l f q r)
    {ι : Type} [Fintype ι] (a : ι → BIndex) {s : ℝ}
    (h₀ : Margin i s (fun x => f x ∘ a))
    (x : ℋ (X 3)) (hx : Ev (x ∈ (birth i).parcel.box)) : K.Bd s (berth t q x ∘ a) := by
  apply ((Bd.of_dom (dom_pick (h.start x hx s).dom a)).add (h₀ x hx)).congr
  evt []
  funext j
  exact sub_add_cancel _ _

/-- Conditions on launch error. Either simply control all blocks;
or control just C,Y to target accuracy `r`, allowing overall cost
`s ≥ r` when there's enough flight time and suppression of leakage. -/
inductive Covered (i : ℋ BID) (t : ℋ ℝ) (l : ℋ LF) (r : ℝ) (f : ℋ Script) : Prop where
  | all : Margin i r f → Covered i t l r f
  | damping {s m : ℝ} : Margin i r (test f) → Margin i r (phy f) →
      Margin i s f → Baffles (birth i) (stage (birth i) t) l m →
      r ≤ s → s - DP ≤ r → s + m + nine ≤ r → Covered i t l r f

private theorem afford (ht : Start i t) (hl : Quiet i l)
    (h : Attempt (birth i) (stage (birth i) t) t l f q r)
    (hf : Covered i t l r f) : Charge i (r + 5*nine) (blink (birth i) l q) := by
  have hs := reach hi ht
  have hb := bearing_stage hi ht hl
  have sub := window_stage hi ht
  have sb : Sized (birth i) (window (birth i)) r q := by
    cases hf with
    | all hf => exact (h.propagate hs hb le_rfl hf).restrict sub
    | damping hc hy hf leak hrs time cost =>
      have coarse := h.propagate hs hb hrs hf
      intro y hslot
      obtain ⟨hty, hd⟩ := delay ht hslot
      have damp := hs.damp hb h.roll coarse h.err leak cost
        (launch_block h _ hc) (launch_block h _ hy)
        y (hslot.mono sub) hty
      dominance only [damp, hd, time]
  -- Restricted to the slot, blink is now affordable.
  intro y
  by_cases hy : AtSlot i y
  · exact bill_budget (blink_budget hi
      (hs.toSea.restrict sub (thick (.all le_rfl)))
      (hb.restrict sub) (h.roll.restrict sub) sb) hy
  · apply Bd.zero.congr
    evt [blink_out hi hy] with h
    rw [h, smul_zero]

/-- Compare the post with another signal under the same low field,
when launch mismatch is covered. -/
private theorem peer (ht : Start i t) (hl : Quiet i l) (hf : Initial i f)
    {g : ℋ Script} (h : Attempt (birth i) (stage (birth i) t) t l g q r)
    (hc : Covered i t l r (f - g)) :
    Charge i (r + 5*nine) (post i t l f - blink (birth i) l q) := by
  have cruise := (launched hi ht hl hf).attempt r
  have cmp := afford hi ht hl (cruise.sub h (reach hi ht).toSea) hc
  intro y
  apply (cmp y).congr
  evt [blink_sub] with hb
  rw [hb, post_eq]

theorem damp (ht : Start i t) {g : ℋ Script}
    (hl : Quiet i l) (he : EulerClean 20 (-1.80*b) l)
    (hf : Initial i f) (hg : Initial i g)
    (hr : -1.75*b ≤ r)
    (hc : Margin i r (test (f - g))) (hp : Margin i r (phy (f - g))) :
    Charge i (r + 10*p) (post i t l f - post i t l g) := by
  have : Ladder := inferInstance
  have hq := (launched hi ht hl hg).attempt r
  have coarse : Margin i (max 1e8 r) (f - g) := fun x hx =>
    ((Bd.of_dom (hf.val hx)).sub (Bd.of_dom (hg.val hx))).mono (le_max_left ..)
  have leak := clean_baffles (reach hi ht).toSea (bearing_stage hi ht hl) he
  have compare := peer hi ht hl hf hq
    (.damping hc hp coarse leak (le_max_right ..) (by price only [hr]) (by price only [hr]))
  intro y
  simp only [post_eq] at compare ⊢
  exact (compare y).mono (by price only)

theorem step_c (ht : Start i t) {u : ℋ ℝ}
    (hc : Calm) (hf : Initial i f) (h0 : Margin i (-10*b) (test f))
    (hu : Start i u) (htu : Ev (t ≤ u)) :
    Margin i (-9*b) (test (step i t 0 f u)) := by
  have : Ladder := inferInstance
  have h := reach hi ht
  have hl := bearing_stage hi ht (quiet_zero i)
  obtain ⟨hq, roll⟩ := h.solution hl le_rfl hf
  have hb := clean_baffles h.toSea hl hc
  have hq := hq.attempt (-10*b)
  intro x hx
  have hy := Here.cons (next_in hi hu htu) hx
  have damp := h.damp_c hl hq.roll roll.sized hq.err hb (by price only)
    (launch_block hq _ h0) _ hy (by simpa only [X.cons_zero] using htu)
  apply Bd.of_dom
  simp only [step_eq]
  simp only [X.cons_zero] at damp
  exact damp.trans (by dominance only [decay_le htu])

/-! ## Comparing to the nominal clipped beam -/

omit hi in
theorem early_in (i : ℋ BID) : Ev ((birth i).early ∈ seg (birth i)) := by
  evt [lag] with h
  unfold seg Birth.slot
  price only [h]

theorem home_sharp : Packed (birth i).parcel (home i) (K.val ^ (2*nine)) := by
  have h := known hi (quiet_zero i) (Dock.beam hi) (Dock.known hi)
  simp only [home_eq, two_mul]
  exact (h.1 (early_in i)).slice

/-- Small constraint via preflight: start damping on the nominal beam
a whole slot lag before the early launch time. -/
theorem home_c (hc : Calm) : Margin i (-10*b) (test (home i)) := by
  have : Ladder := inferInstance
  let t : ℋ ℝ := (birth i).early - slotLag
  have h : Reach (birth i) (seg (birth i)) t := by
    refine ⟨sea_seg hi, ?_, ?_⟩
    · evt [lag] with h; unfold seg t Birth.slot; price only [h]
    · evt [lag] with h; unfold seg t Birth.slot; intro u hu; price only [h, hu]
  have hl := bearing_seg (quiet_zero i)
  obtain ⟨roll, eqn, _⟩ := known hi (quiet_zero i) (Dock.beam hi) (Dock.known hi)
  intro x hx
  have hy := Here.cons (early_in i) hx
  obtain ⟨ht, hd⟩ := past_dies (t := t) (u := (birth i).early)
    (by evt [lag] with h; unfold t; price only [h])
  have damp := h.damp_c hl ⟨_, roll⟩ roll.sized eqn (clean_baffles h.toSea hl hc)
    (by price only)
    (fun x hx => Bd.of_dom (dom_pick (roll.sized _ (.cons h.mem hx)).dom _))
    _ hy (by simpa only [X.cons_zero] using ht)
  simp only [X.cons_zero] at damp
  simp only [home_eq]
  exact Bd.of_dom (damp.trans (by dominance only [hd]))

/-- Cost at a single slot point for comparison to Known. -/
theorem against (ht : Start i t) (hl : Quiet i l) (hf : Initial i f)
    {r₀ r₁ : ℝ} {u v : ℋ CLight} (hu : OnBoard (birth i) u r₀)
    (hk : Known (birth i) l u v r₁) (he : r₁ + 2*p ≤ r)
    (hic : Covered i t l r (f - berth t (record (birth i) l u)))
    (hy : AtSlot i y) :
    K.Bd (r + 5*nine) (bill i y • (post i t l f y - v y)) := by
  have : Ladder := inferInstance
  obtain ⟨roll, eqn, bud⟩ := known hi hl hu hk
  have hs := stage_seg hi ht
  have cmp := peer hi ht hl hf
    ⟨⟨_, roll.restrict hs⟩, (eqn.mono he).restrict hs,
      fun _ _ => by simp only [sub_self]; exact Negl.zero⟩ hic y
  have hb := bill_budget bud ((slot_here hi ht hy).mono hs)
  simpa only [Pi.sub_apply, ← smul_add, sub_add_sub_cancel] using
    cmp.add (hb.mono (by price only [he]))

theorem nominal (hf : Initial i f)
    (hc : ∀ x : ℋ (X 3), Ev (x ∈ (birth i).parcel.box) → K.Negl (f x - home i x)) :
    Charge i (-9*theta) (post i (birth i).early 0 f - spark i) := by
  have : Ladder := inferInstance
  intro y
  by_cases hy : AtSlot i y
  · have h := against hi (start hi) (quiet_zero i) hf (Dock.beam hi) (Dock.known hi)
      le_rfl (.all (fun x hx => by
        simpa only [home_eq, Pi.sub_apply] using hc x hx (-10*theta + 2*p))) hy
    exact h.mono (by price only)
  apply Bd.zero.congr
  evt [post_out hi hy, mail_out hi (Dock.flash hi) (Dock.slot hi) hy] with ho hn
  simp [ho, hn]

/-! ## Regularity on a prefix

To prove Lipschitz bounds up to an observation time, interpolate on
data that needn't meet the requirements in the future. So solve on
a shortened interval, using restriction uniqueness at endpoints.
-/

omit hi [Fitted] in
/-- Comparing two inputs using Lipschitz along arcs. If output with
cost `e` preserves plots on this class, differences at `r` give output
differences at `e + (r + 100*p)`. -/
theorem input_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : ℝ} (out : ℋ (LF → FVec → E))
    (bd : ∀ (l : ℋ LF) (F : ℋ FVec), Bearing I l → K.Bd (-100*p) F → K.Bd e (out l F))
    (plot : ∀ (l : ℋ (ℝ → LF)) (F : ℋ (ℝ → FVec)), Trade I l →
      (∀ s : ℋ ℝ, K.Bd 0 s → K.Bd (-100*p) (F s)) → K.Plot .arc F →
      K.Plot .arc (fun s => out (l s) (F s)))
    {l' : ℋ LF} {F F' : ℋ FVec}
    (hl : Bearing I l) (hF : K.Bd (-100*p) F)
    (hl' : Bearing I l') (hF' : K.Bd (-100*p) F')
    (hd : ∀ u : ℋ ℝ, Ev (u ∈ I) → ∀ x : ℋ (X 4), AxisBox u x → K.Sym z r (l - l') (chart x))
    (hD : K.Bd r (F - F')) :
    K.Bd (e + (r + 100*p)) (out l F - out l' F') := by
  rcases le_total 0 (r + 100*p) with hr | hr
  · exact ((bd _ _ hl hF).sub (bd _ _ hl' hF')).mono (by price only [hr])
  -- Interpolate with endpoints at 0 and c (small).
  let c : ℋ ℝ := K.val ^ (r + 100*p)
  let L : ℋ (ℝ → LF) := fun s => l' + (s*c⁻¹) • (l - l')
  let G : ℋ (ℝ → FVec) := fun s => F' + (s*c⁻¹) • (F - F')
  have pp : K.Plot .arc (fun s => s*c⁻¹) :=
    (K.plot_id _).mul (.const (by unfold c; dominance only))
  have hL : Trade I L := by
    constructor
    · intro s hs u hu x hx
      have hd0 : K.g.Dom (s*c⁻¹) (K.val ^ (-(r+100*p))) := by unfold c; dominance only [hs]
      exact (hl' hu x hx).add (((Sym.const hd0).smul (hd _ hu x hx)).mono (by dominance only))
    intro u hu x hx
    exact (Plot.const (Bd.of_dom (hl' hu x hx).val).modt).add
      (pp.smul (.const (Bd.of_dom (hd _ hu x hx).val).modt))
  have hG (s : ℋ ℝ) (hs : K.Bd 0 s) : K.Bd (-100*p) (G s) := by
    unfold G c
    dominance only [hF', hs, hD]
  have pg : K.Plot .arc G := (Plot.const hF'.modt).add (pp.smul (.const hD.modt))
  have hc : K.Bd 0 c := by unfold c; dominance only [hr]
  apply ((plot _ _ hL hG pg).lip
    (fun _ ha => bd _ _ (hL.bearing _ ha) (hG _ ha)) hc Bd.zero (by dominance only)).congr
  evt []
  have hc' : c ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'
  unfold c at hc'
  simp [L, G, c, hc']

/-- Launch-data prescription depending on low input and a frame.
Needs low-field control just at t; preserves plots there. -/
structure Tariff (i : ℋ BID) (t : ℋ ℝ) (f : ℋ (LF → FVec → Script)) (d : ℝ) : Prop where
  le : d ≤ 1e8
  packed {l : ℋ LF} {F : ℋ FVec} :
    Soft t l → K.Bd (-100*p) F → Packed (birth i).parcel (f l F) (K.val ^ d)
  plots {l : ℋ (ℝ → LF)} {F : ℋ (ℝ → FVec)} :
    (∀ s : ℋ ℝ, K.Bd 0 s → Soft t (l s)) →
    (∀ s : ℋ ℝ, K.Bd 0 s → K.Bd (-100*p) (F s)) →
    (∀ x : ℋ (X 4), AxisBox t x → K.Plot .arc (fun s => l s (chart x))) → K.Plot .arc F →
    ∀ x : ℋ (X 3), Ev (x ∈ (birth i).parcel.box) → K.Plot .arc (fun s => f (l s) (F s) x)

namespace Tariff

variable {f : ℋ (LF → FVec → Script)} {d : ℝ} {F : ℋ FVec} (hf : Tariff i t f d)
include hf

omit hi [Fitted] in
private theorem initial (hl : Soft t l) (hF : K.Bd (-100*p) F) : Initial i (f l F) :=
  (hf.packed hl hF).mono (by dominance only [hf.le])

/-- Version of post using solver on an arbitrary interval. -/
private def reply [Cur] (i : BID) (t : ℝ) (I : Set ℝ) (f : LF → FVec → Script)
    (l : LF) (F : FVec) : CLight :=
  blink (birth i) l (solve (birth i) I t l (f l F))

private theorem reply_bd (hs : Reach (birth i) I t)
    (hl : Bearing I l) (hF : K.Bd (-100*p) F)
    (hy : Here (birth i) I y) :
    K.Bd (d+5*nine) (bill i y • reply i t I f l F y) := by
  obtain ⟨hc, hr⟩ := hs.solution hl hf.le (hf.packed (hl hs.mem) hF)
  exact bill_budget (blink_budget hi hs.toSea hl hc.roll hr.sized) hy

private theorem reply_post (ht : Start i t)
    (hs : Reach (birth i) I t) (hsub : Ev (I ⊆ stage (birth i) t))
    (hl : Quiet i l) (hF : K.Bd (-100*p) F)
    (hy : Here (birth i) I y) (hb : K.Modt (bill i y)) :
    K.Negl (bill i y • post i t l (f l F) y - bill i y • reply i t I f l F y) := by
  have hbear := (bearing_stage hi ht hl).restrict hsub
  have ic := hf.initial (hbear hs.mem) hF
  have h : K.Negl (post i t l (f l F) y - reply i t I f l F y) := by
    simp only [post_eq]
    exact same_blink hi hs hbear ((launched hi ht hl ic).restrict hsub)
      (hs.solution hbear le_rfl ic).1 hy
  simp only [← smul_sub]
  dominance only [h, hb]

private theorem reply_plot (hs : Reach (birth i) I t)
    {l : ℋ (ℝ → LF)} {F : ℋ (ℝ → FVec)} (hl : Trade I l)
    (hF : ∀ s : ℋ ℝ, K.Bd 0 s → K.Bd (-100*p) (F s)) (hp : K.Plot .arc F)
    (hy : Here (birth i) I y) :
    K.Plot .arc (fun s => reply i t I f (l s) (F s) y) := by
  unfold reply
  exact blink_plot hi hs.toSea hl
    (hs.solve_plot hl (fun _ ha => hf.initial (hl.bearing _ ha hs.mem) (hF _ ha))
      (hf.plots (fun _ ha => hl.bearing _ ha hs.mem) hF (hl.plots _ hs.mem) hp))
    _ hy

theorem plot (ht : Start i t)
    {l : ℋ (ℝ → LF)} {F : ℋ (ℝ → FVec)}
    (ha : ∀ s : ℋ ℝ, K.Bd 0 s → Paid i (l s) (F s))
    (hl : LFPlots i l) (hp : K.Plot .arc F)
    (y : ℋ (X 4)) :
    K.Plot .arc (fun s => post i t (l s) (f (l s) (F s)) y) := by
  by_cases hy : AtSlot i y
  · simp only [post_eq]
    -- Use reply on the full stage, equal by definition.
    apply hf.reply_plot hi (reach hi ht) _
      (fun _ hs => (ha _ hs).frame) hp (slot_here hi ht hy)
    exact ⟨fun _ hs => bearing_stage hi ht (ha _ hs).quiet,
      fun _ hu => hl _ (by evt [hu, stage_seg hi ht] with hu h; exact h hu)⟩
  apply (Plot.const (x := fun [_] => (0 : Ten ℂ)) ⟨0, Bd.zero⟩).congr
  intro s _
  evt [post_out hi hy] with h
  exact (h ..).symm

/-- Retarded comparison of posts: no control of input differences is
needed after the observation. -/
theorem lip (ht : Start i t)
    {l' : ℋ LF} {F' : ℋ FVec}
    (hp : Paid i l F) (hp' : Paid i l' F')
    (hd : ∀ u : ℋ ℝ, Ev (u ∈ seg (birth i)) → Ev (u ≤ y 0) →
      ∀ x : ℋ (X 4), AxisBox u x → K.Sym z r (l - l') (chart x))
    (hD : K.Bd r (F - F')) :
    K.Bd (d + 5*nine + (r + 100*p))
      (bill i y • (post i t l (f l F) y - post i t l' (f l' F') y)) := by
  by_cases hy : AtSlot i y
  case neg =>
    apply Bd.zero.congr
    evt [post_out hi hy] with h
    rw [h, h, sub_self, smul_zero]
  have ty := (delay ht hy).1
  -- Restrict interval.
  let J : ℋ (Set ℝ) := Icc (t-3) (y 0)
  have sub : Ev (J ⊆ stage (birth i) t) := by
    evt [(slot_here hi ht hy).time] with h
    exact Icc_subset_Icc le_rfl h.2
  have hs : Reach (birth i) J t :=
    (reach hi ht).restrict sub (thick (by evt [ty]; price only [ty]))
      (by evt [ty]; exact ⟨by price only, ty⟩)
  have hy' : Here (birth i) J y :=
    ⟨by evt [ty]; exact ⟨by price only [ty], le_rfl⟩, hy.box⟩
  have hb : K.Modt (bill i y) := by
    obtain ⟨_, ha⟩ := hs.weight (1-Source.m rates)
    exact (ha hy'.time).1.modt
  -- Estimate reply on that interval.
  have est := input_lip (I := J) (fun l F => bill i y • reply i t J f l F y)
    (fun _ _ hl hF => hf.reply_bd hi hs hl hF hy')
    (fun _ _ hl hF pg => (Plot.const hb).smul (hf.reply_plot hi hs hl hF pg hy'))
    ((bearing_stage hi ht hp.quiet).restrict sub) hp.frame
    ((bearing_stage hi ht hp'.quiet).restrict sub) hp'.frame
    (fun _ hu => hd _
      (by evt [hu, sub, stage_seg hi ht] with hu sub h; exact h (sub hu))
      (by evt [hu]; exact hu.2))
    hD
  -- Agreement with actual post by uniqueness in powers.
  have h := hf.reply_post hi ht hs sub hp.quiet hp.frame hy' hb
  have h' := hf.reply_post hi ht hs sub hp'.quiet hp'.frame hy' hb
  simp only [smul_sub]
  simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using
    ((h _).add est).sub (h' _)

end Tariff

theorem post_lip (ht : Start i t) {l' : ℋ LF}
    (hl : Quiet i l) (hl' : Quiet i l') (hd : RangeLF i r (l - l'))
    (hf : Initial i f) : Charge i (r + 1e9) (post i t l f - post i t l' f) := by
  have : Ladder := inferInstance
  have h : Tariff i t (fun _ _ => f) 1e8 :=
    ⟨le_rfl, fun _ _ => hf, fun _ _ _ _ _ hx => .const (Bd.of_dom (hf.val hx)).modt⟩
  intro y
  exact (h.lip hi ht ⟨hl, Bd.zero⟩ ⟨hl', Bd.zero⟩
    (fun u hu _ => hd u hu) (by simp only [sub_self]; exact Bd.zero)).mono (by price only)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
