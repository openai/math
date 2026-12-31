module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Four.Real

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Streams

open Filter Set Topology

noncomputable section

variable {o : Oracle}

/-- Stage after which the level stays strictly higher. -/
def Permanent (l : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ u, t < u → l t < l u

/-- Levels tending to infinity by steps of at most one (regress allowed). -/
structure Stair (l : ℕ → ℕ) : Prop where
  start : l 0 = 0
  step : ∀ t, l (t+1) ≤ l t + 1
  tendsto : Tendsto l atTop atTop

namespace Stair
variable {l : ℕ → ℕ}

lemma le (h : Stair l) (t : ℕ) : l t ≤ t := by
  induction t with
  | zero => exact le_of_eq h.start
  | succ t ih => exact (h.step t).trans (Nat.succ_le_succ ih)

lemma permanent (h : Stair l) (i : ℕ) : ∃ t, Permanent l t ∧ l t = i := by
  classical
  have H := eventually_atTop.1 (h.tendsto.eventually (eventually_gt_atTop i))
  change ∃ n, ∀ u ≥ n, i < l u at H
  have hne : Nat.find H ≠ 0 := fun he => (h.le 0).not_gt
    ((Nat.zero_le _).trans_lt <| Nat.find_spec H _ he.le)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have later : ∀ u, t.succ ≤ u → i < l u := ht ▸ Nat.find_spec H
  have le : l t ≤ i := le_of_not_gt fun gt =>
    Nat.find_min H (show t < Nat.find H by rw [ht]; exact t.lt_succ_self)
      fun u hu => (eq_or_lt_of_le hu).elim (fun e => e ▸ gt) (later u)
  exact ⟨t, fun u hu => le.trans_lt (later u hu),
    le.antisymm (Nat.le_of_lt_succ <| (later _ t.lt_succ_self).trans_le (h.step t))⟩

private lemma frequently (h : Stair l) {p : ℕ → Prop} (hp : ∃ᶠ i in atTop, p i) :
    ∃ᶠ t in atTop, Permanent l t ∧ p (l t) := by
  refine frequently_atTop.mpr fun n => ?_
  obtain ⟨i, hi, hpi⟩ := frequently_atTop.mp hp n
  obtain ⟨t, ht, rfl⟩ := h.permanent i
  exact ⟨t, hi.trans (h.le _), ht, hpi⟩

end Stair

namespace Priority

variable {α : Type}
open Classical

/-- Level at each stage, given the approximation `h t i` of word `i` at stage `t`. -/
def level (h : ℕ → ℕ → α) : ℕ → ℕ :=
  Nat.rec 0 fun t l => Nat.find (show ∃ i, l < i ∨ h (t+1) i ≠ h t i from
    ⟨l+1, Or.inl l.lt_succ_self⟩)

lemma level_comp [Rep α] [Disc α] : Comp o (@level α) := by
  unfold level
  effective

variable {h : ℕ → ℕ → α} {t i : ℕ}

private lemma step_same (hi : i < level h (t+1)) : h (t+1) i = h t i :=
  of_not_not fun ne => Nat.find_min _ hi (.inr ne)

private lemma step_ge :
    level h t < level h (t+1) ∨
      h (t+1) (level h (t+1)) ≠ h t (level h (t+1)) :=
  Nat.find_spec (p := fun i => level h t < i ∨ h (t+1) i ≠ h t i) _

-- If all approximations through i are stable starting at u,
-- the level will be (at least) i by u+i and ever after.
lemma high_by {x : ℕ → α} {u : ℕ} (hu : ∀ s ≥ u, ∀ j ≤ i, h s j = x j)
    (ht : u + i ≤ t) : i ≤ level h t := by
  induction i generalizing t with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rcases t with _|t
    · exact (Nat.not_lt_zero _ ht).elim
    have prev := ih (fun s hs j hj => hu s hs j hj.step) (Nat.le_of_succ_le_succ ht)
    have ut := (Nat.le_add_right ..).trans (Nat.le_of_succ_le_succ ht)
    by_contra! hlo
    exact step_ge.elim (not_lt.mpr ((Nat.le_of_lt_succ hlo).trans prev))
      (fun ne => ne ((hu _ ut.step _ hlo.le).trans (hu _ ut _ hlo.le).symm))

/-- Pointwise stabilization of the approximants. -/
def Stable (h : ℕ → ℕ → α) (x : ℕ → α) : Prop :=
  ∀ i, ∀ᶠ t in atTop, h t i = x i

namespace Stable
variable {x : ℕ → α}

private lemma through (hs : Stable h x) (i : ℕ) :
    ∀ᶠ t in atTop, ∀ j ≤ i, h t j = x j :=
  (eventually_all_finite (finite_Iic i)).mpr fun j _ => hs j

private lemma high (hs : Stable h x) (i : ℕ) : ∀ᶠ t in atTop, i ≤ level h t := by
  obtain ⟨u, hu⟩ := eventually_atTop.1 (hs.through i)
  exact eventually_atTop.2 ⟨u+i, fun _ => high_by hu⟩

private lemma stair (hs : Stable h x) : Stair (level h) :=
  ⟨rfl, fun _ => Nat.find_min' _ (.inl (Nat.lt_succ_self _)),
    tendsto_atTop.2 hs.high⟩

lemma correct_of_high (hs : Stable h x) (hp : ∀ u > t, i < level h u) :
    h t i = x i := by
  have hn : ∀ u ≥ t, h u i = h t i := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => rfl
    | succ u hu ih => exact (step_same (hp _ (Nat.lt_succ_of_le hu))).trans ih
  obtain ⟨u, hu, hx⟩ := ((eventually_ge_atTop t).and (hs i)).exists
  exact (hn u hu).symm.trans hx

private lemma correct (hs : Stable h x) (hp : Permanent (level h) t)
    (hi : i ≤ level h t) : h t i = x i :=
  hs.correct_of_high fun _ hu => hi.trans_lt (hp _ hu)

end Stable
end Priority

open Priority
attribute [local effective] Priority.level_comp

/-! ## The one-sided limit lemma, in simultaneous form -/

/-- A bounded sequence with liminf `l` and limsup `r`, returning all the way
to the bounds (or beyond) infinitely often. -/
structure Span (a b l r : ℝ) (y : ℕ → ℝ) : Prop where
  mem : ∀ i, y i ∈ Icc a b
  lower : ∀ c < l, ∀ᶠ i in atTop, c ≤ y i
  upper : ∀ c > r, ∀ᶠ i in atTop, y i ≤ c
  low : ∃ᶠ i in atTop, y i ≤ l
  high : ∃ᶠ i in atTop, r ≤ y i

namespace Cut

/-- Fold candidate rational bounds, starting with interval `[a,b]`,
clipping subsequent updates to stay within all previous intervals. -/
private def refine (a b : ℚ) (x : ℕ → ℚ × ℚ) : ℕ → ℚ × ℚ :=
  Nat.rec (a, b) fun i old =>
    let L := max old.1 (min old.2 (x i).1)
    (L, min old.2 (max L (x i).2))

@[local effective] private lemma refine_comp : Comp o refine := by
  unfold refine
  effective

variable {a b : ℚ} {x : ℕ → ℚ × ℚ} {i j : ℕ}

private lemma nest_left (h : i ≤ j) : (refine a b x i).1 ≤ (refine a b x j).1 := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ _ _ ih => exact ih.trans (le_max_left _ _)

private lemma nest_right (h : i ≤ j) : (refine a b x j).2 ≤ (refine a b x i).2 := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ _ _ ih => exact (min_le_left _ _).trans ih

private lemma valid (hab : a ≤ b) : (refine a b x i).1 ≤ (refine a b x i).2 := by
  induction i with
  | zero => exact hab
  | succ _ ih => exact le_min (max_le ih (min_le_left _ _)) (le_max_left _ _)

-- If the bounds read so far are all valid (outer), the current
-- interval is valid. Also, the effect of such a prefix can
-- never be undone: however many more updates, we retain each
-- bound from that prefix.
section TruePrefix
variable {l r : ℝ}
variable (ha : a ≤ l) (hb : r ≤ b)

include ha hb

private lemma contains (h : ∀ j < i, (x j).1 ≤ l ∧ r ≤ (x j).2) :
    (refine a b x i).1 ≤ l ∧ r ≤ (refine a b x i).2 := by
  induction i with
  | zero => exact ⟨ha, hb⟩
  | succ i ih =>
    obtain ⟨hl, hr⟩ := h _ i.lt_succ_self
    obtain ⟨ihl, ihr⟩ := ih (fun j hj => h _ (Nat.lt_succ_of_lt hj))
    constructor
    · change ((max _ (min _ _) : ℚ) : ℝ) ≤ l
      rw [Rat.cast_max, Rat.cast_min]
      exact max_le ihl ((min_le_right _ _).trans hl)
    · change r ≤ ((min _ (max _ _) : ℚ) : ℝ)
      rw [Rat.cast_min, Rat.cast_max]
      exact le_min ihr (hr.trans (le_max_right _ _))

private lemma inside (hlr : l ≤ r) (h : ∀ j ≤ i, (x j).1 ≤ l ∧ r ≤ (x j).2)
    (hij : i < j) :
    (x i).1 ≤ (refine a b x j).1 ∧ (refine a b x j).2 ≤ (x i).2 := by
  obtain ⟨hl, hr⟩ := h _ le_rfl
  obtain ⟨low, high⟩ := contains ha hb (x := x) (i := i+1) (fun _ h' => h _ (Nat.le_of_lt_succ h'))
  constructor
  · refine le_trans ?_ (nest_left hij)
    have : (x i).1 ≤ (refine a b x i).2 :=
      (Rat.cast_le.mp <| (hl.trans hlr).trans high).trans (nest_right i.le_succ)
    exact (le_min this le_rfl).trans (le_max_right _ _)
  · refine le_trans (nest_right hij) ?_
    have : (refine a b x (i+1)).1 ≤ (x i).2 :=
      Rat.cast_le.mp <| (low.trans hlr).trans hr
    exact (min_le_right _ _).trans (max_le this le_rfl)

end TruePrefix

variable {h : ℕ → ℕ → ℚ × ℚ}

/-- Print an endpoint according to level parity. -/
private def output (a b : ℚ) (h : ℕ → ℕ → ℚ × ℚ) (k : ℕ) : ℚ :=
  let p := refine a b (h k) (level h k + 1)
  if level h k % 2 = 0 then p.1 else p.2

private lemma output_comp : Comp o output := by
  unfold output
  effective

private lemma between (hab : a ≤ b) (k : ℕ) :
    let p := refine a b (h k) (level h k + 1)
    p.1 ≤ output a b h k ∧ output a b h k ≤ p.2 := by
  dsimp only [output]
  split
  · exact ⟨le_rfl, valid hab⟩
  · exact ⟨valid hab, le_rfl⟩

private lemma span {l r : ℝ} (ha : a ≤ l) (hb : r ≤ b) (hlr : l ≤ r)
    (hs : Stable h x) (hx : ∀ i, (x i).1 ≤ l ∧ r ≤ (x i).2)
    (tl : Tendsto (fun i => ((x i).1 : ℝ)) atTop (𝓝 l))
    (tr : Tendsto (fun i => ((x i).2 : ℝ)) atTop (𝓝 r)) :
    Span a b l r (fun k => output a b h k) := by
  have hab : a ≤ b := Rat.cast_le.mp ((ha.trans hlr).trans hb)
  -- Any fixed initial segment eventually applies.
  have tail (i : ℕ) : ∀ᶠ k in atTop, (x i).1 ≤ output a b h k ∧ output a b h k ≤ (x i).2 := by
    filter_upwards [hs.high i, hs.through i] with k hli hp
    rw [← hp i le_rfl]
    obtain ⟨lo, hi⟩ := inside ha hb hlr (x := h k)
      (fun j hj => hp j hj ▸ hx j) (Nat.lt_succ_of_le hli)
    exact ⟨lo.trans (between hab k).1, (between hab k).2.trans hi⟩
  -- At permanent stages all the bounds used are valid.
  have often {t} (hp : Permanent (level h) t) :=
    contains ha hb (x := h t) fun j hj => hs.correct hp (Nat.le_of_lt_succ hj) ▸ hx j
  constructor
  · intro k
    obtain ⟨lo, hi⟩ := between (h := h) hab k
    exact ⟨Rat.cast_le.mpr ((nest_left (Nat.zero_le _)).trans lo),
      Rat.cast_le.mpr (hi.trans (nest_right (Nat.zero_le _)))⟩
  · intro c hc
    obtain ⟨i, hi⟩ := (tl.eventually (lt_mem_nhds hc)).exists
    exact (tail i).mono fun _ h => hi.le.trans (Rat.cast_le.mpr h.1)
  · intro c hc
    obtain ⟨i, hi⟩ := (tr.eventually (gt_mem_nhds hc)).exists
    exact (tail i).mono fun _ h => (Rat.cast_le.mpr h.2).trans hi.le
  · have he : ∃ᶠ n : ℕ in atTop, n % 2 = 0 :=
      frequently_atTop.mpr fun n => ⟨2*n, by omega⟩
    exact (hs.stair.frequently he).mono fun t ht => by
      simpa only [output, ite_eq_left ht.2] using (often ht.1).1
  · have ho : ∃ᶠ n : ℕ in atTop, n % 2 ≠ 0 :=
      frequently_atTop.mpr fun n => ⟨2*n+1, by omega⟩
    exact (hs.stair.frequently ho).mono fun t ht => by
      simpa only [output, ite_eq_right ht.2] using (often ht.1).2

end Cut

variable {α β : Type} [Rep α] [Rep β]

private lemma flatten_jump [Sharp α] [Disc β] [Nonempty β] {f : α → ℕ → β}
    (hf : Comp (jump o) f) :
    ∃ h : α → ℕ → ℕ → β, Comp o h ∧ ∀ x, Stable (h x) (f x) := by
  obtain ⟨h, ch, hh⟩ := hf.uncurry.limit_jump
  exact ⟨fun x t i => h (x, i) t, by effective, fun x i => hh (x, i)⟩

attribute [local effective] Cut.output_comp

/-- The simultaneous one-sided limit lemma. -/
theorem exists_stream [Sharp α] {a b : ℚ} {l r : α → ℝ}
    (cl : Comp (jump o) (fun x => lower (l x)))
    (cr : Comp (jump o) (fun x => upper (r x)))
    (h : ∀ x, a ≤ l x ∧ r x ≤ b ∧ l x ≤ r x) :
    ∃ z : α → ℕ → ℚ, Comp o z ∧
      ∀ x, Span a b (l x) (r x) (fun i => z x i) := by
  obtain ⟨lo, clo, -, hlo, tlo⟩ := cl.approx_lower
  obtain ⟨hi, chi, -, hhi, thi⟩ := (EffReal.lower_neg cr).approx_lower
  obtain ⟨s, cs, hs⟩ := flatten_jump (o := o)
    (f := fun x i => (lo x i, -hi x i)) (by effective)
  refine ⟨fun x => Cut.output a b (s x), by effective, fun x => ?_⟩
  refine Cut.span (h x).1 (h x).2.1 (h x).2.2 (hs x) (fun i => ⟨(hlo x i).le, ?_⟩) (tlo x) ?_
  · simpa only [Rat.cast_neg, neg_neg] using neg_le_neg (hhi x i).le
  · simpa only [Rat.cast_neg, neg_neg] using (thi x).neg

/-! ## Revisable words -/

/-- A stream whose entries may be withdrawn. Only the permanent ones
count towards the limsup. Entry `t` carries its level `l t`. -/
structure Revisions (a b r : ℝ) (l : ℕ → ℕ) (y : ℕ → ℝ) : Prop extends Stair l where
  mem : ∀ t, y t ∈ Icc a b
  upper : ∀ c > r, ∀ᶠ t in atTop, Permanent l t → y t ≤ c
  high : ∃ᶠ t in atTop, Permanent l t ∧ r ≤ y t

/-- Apply the true-stage construction to words that, read numerically,
would give a limsup stream. At each stage output the current approximation
to just one word (with clipping), at the current level. Then among the
permanent stages we retain the limsup of the stream. -/
lemma Priority.Stable.revisions {γ : Type} {h : ℕ → ℕ → γ} {x : ℕ → γ}
    (hs : Stable h x) (val : γ → ℚ) {a b : ℚ} {u r : ℝ}
    (hz : Span a b u r (fun i => val (x i))) :
    Revisions a b r (level h)
      (fun t => (max a (min b (val (h t (level h t)))) : ℚ)) := by
  let y (t) := max a (min b (val (h t (level h t))))
  have correct {t} (ht : Permanent (level h) t) : (y t : ℝ) = val (x (level h t)) := by
    obtain ⟨lo, hi⟩ := hz.mem (level h t)
    dsimp only [y]
    rw [hs.correct ht le_rfl, Rat.cast_max, Rat.cast_min, min_eq_right hi, max_eq_right lo]
  refine ⟨hs.stair, fun t => ?_, fun c hc => ?_, ?_⟩
  · rw [Rat.cast_max, Rat.cast_min]
    exact ⟨le_max_left .., max_le ((hz.mem t).1.trans (hz.mem t).2) (min_le_left ..)⟩
  · exact (hs.stair.tendsto.eventually (hz.upper c hc)).mono fun t h ht =>
      (correct ht).trans_le h
  · exact (hs.stair.frequently hz.high).mono fun t h => ⟨h.1, h.2.trans_eq (correct h.1).symm⟩

/-- With one more jump, a stream is available in the jump; use the
true-stage construction again to turn it into a sequence of revisable words. -/
theorem exists_revisions [Sharp α] {a b : ℚ} {r : α → ℝ}
    (cr : Comp (jump (jump o)) (fun x => upper (r x)))
    (hr : ∀ x, r x ∈ Icc (a : ℝ) b) :
    ∃ (l : α → ℕ → ℕ) (y : α → ℕ → ℚ), Comp o l ∧ Comp o y ∧
      ∀ x, Revisions a b (r x) (l x) (fun t => y x t) := by
  obtain ⟨z, cz, hz⟩ := exists_stream (a := a) (b := b) (l := fun _ => a)
    (by effective) cr (fun x => ⟨le_rfl, (hr x).2, (hr x).1⟩)
  obtain ⟨h, ch, hs⟩ := flatten_jump cz
  exact ⟨fun x => level (h x), _, by effective, by effective,
    fun x => (hs x).revisions id (hz x)⟩

/-! ## Stack interpretation -/

/-- At stage `t` insert the current word. If the next level does not
increase, also pop the stack through (and including) the word at that
level to make room for the next insertion. `target l t` is the insertion
stage of that last word popped, or `t+1` if not popping. -/
def target (l : ℕ → ℕ) (t : ℕ) : ℕ :=
  if l t < l (t+1) then t+1
  else Nat.findGreatest (fun i => l i = l (t+1)) t

variable {l : ℕ → ℕ} {s t : ℕ}

lemma target_drop (hd : l (t+1) ≤ l t) : target l t ≤ t := by
  rw [target, ite_eq_right (not_lt.mpr hd)]
  exact Nat.findGreatest_le _

lemma target_rise (hr : l t < l (t+1)) : target l t = t+1 :=
  ite_eq_left hr

lemma target_le : target l t ≤ t + 1 := by
  rcases lt_or_ge (l t) (l (t+1)) with h | h
  · exact le_of_eq (target_rise h)
  · exact (target_drop h).step

lemma le_target (hs : s ≤ t) (he : l s = l (t+1)) : s ≤ target l t := by
  unfold target
  split
  · exact hs.step
  · exact Nat.le_findGreatest hs he

namespace Stair

private lemma crosses (h : Stair l) (hst : s ≤ t) {i : ℕ} (hs : l s ≤ i) (ht : i ≤ l t) :
    ∃ u, s ≤ u ∧ u ≤ t ∧ l u = i := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨_, le_rfl, le_rfl, hs.antisymm ht⟩
  | succ t _ ih =>
    rcases ht.eq_or_lt with he | lt
    · exact ⟨_, by omega, le_rfl, he.symm⟩
    · obtain ⟨u, hu, hu', he⟩ := ih (Nat.le_of_lt_succ <| lt.trans_le (h.step t))
      exact ⟨u, hu, hu'.step, he⟩

lemma target_level (h : Stair l) (t : ℕ) : l (target l t) = l (t+1) := by
  unfold target
  split
  · rfl
  next hn =>
    obtain ⟨u, -, hu, he⟩ := h.crosses (Nat.zero_le t) (by rw [h.start]; exact Nat.zero_le _)
      (not_lt.mp hn)
    exact Nat.findGreatest_spec (P := fun i => l i = l (t+1)) hu he

/-- Withdrawals target distinct insertions. -/
lemma target_inj (h : Stair l) :
    InjOn (target l) {s | target l s ≤ s} := by
  have aux {s t} (hs : target l s ≤ s) (he : target l s = target l t) (hlt : s < t) :
      False := by
    have : s+1 ≤ target l t := le_target hlt (by rw [← h.target_level s, he, h.target_level])
    exact Nat.not_lt_of_ge (he ▸ hs) this
  intro s hs t ht he
  exact le_antisymm (not_lt.mp (aux ht he.symm)) (not_lt.mp (aux hs he))

-- High levels persist once withdrawals cannot reach behind them.
lemma persist (h : Stair l) {i u v : ℕ} (huv : u ≤ v)
    (high : ∀ t, u ≤ t → t ≤ v → i ≤ l t)
    (far : ∀ t ≥ v, u ≤ target l t)
    (s) (hs : u ≤ s) : i ≤ l s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases le_or_gt s v with le | lt
    · exact high _ hs le
    rcases s with _|t
    · exact (Nat.not_lt_zero _ lt).elim
    have ht := Nat.le_of_lt_succ lt
    rcases le_or_gt (l (t+1)) (l t) with le | lt
    · rw [← h.target_level]
      exact ih _ (Nat.lt_succ_of_le (target_drop le)) (far t ht)
    · exact (ih _ t.lt_succ_self (huv.trans ht)).trans lt.le

/-- A word is permanent iff no withdrawal (at insertion time
or later) targets it or any earlier word. -/
lemma permanent_iff (h : Stair l) :
    Permanent l s ↔ ∀ t ≥ s, s < target l t := by
  constructor
  · intro hp t hst
    rcases lt_or_ge (l t) (l (t+1)) with hr | hd
    · exact (target_rise hr).symm ▸ Nat.lt_succ_of_le hst
    · have hs := hp _ (Nat.lt_succ_of_le hst)
      obtain ⟨u, hu, hu', he⟩ := h.crosses hst hs.le hd
      exact (hu.lt_of_ne (fun e => hs.ne (e ▸ he))).trans_le (le_target hu' he)
  · intro hp
    have gt : l s < l (s+1) :=
      lt_of_not_ge fun hh => (hp s le_rfl).not_ge (target_drop hh)
    exact h.persist (u := s+1) le_rfl (fun _ ht ht' => ht.antisymm ht' ▸ gt)
      (fun _ ht => hp _ (Nat.le_of_lt ht))

end Stair

/-! ## Slowing down

The slot count from the scheduler serves as a clock. In stream and
withdrawal constructions, the current word is held until the clock
ticks again. -/

structure Clock (k : ℕ → ℕ) : Prop extends Stair k where
  mono : Monotone k

def held (a : ℝ) (k : ℕ → ℕ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  if k t = 0 then a else y (k t - 1)

variable {k : ℕ → ℕ} {a b : ℝ} {y : ℕ → ℝ}

private lemma held_mem (hy : ∀ t, y t ∈ Icc a b) (t : ℕ) :
    held a k y t ∈ Icc a b := by
  unfold held
  split
  · exact ⟨le_rfl, (hy 0).1.trans (hy 0).2⟩
  · exact hy _

namespace Clock

lemma pred (h : Clock k) : Clock (fun t => k t - 1) :=
  { start := by rw [h.start]
    step := fun t => by have := h.step t; omega
    tendsto := (tendsto_sub_atTop_nat 1).comp h.tendsto
    mono := fun _ _ ht => Nat.sub_le_sub_right (h.mono ht) 1 }

lemma stretch (h : Clock k) (hl : Stair l) : Stair (fun t => l (k t)) := by
  refine ⟨by rw [h.start, hl.start], fun t => ?_, hl.tendsto.comp h.tendsto⟩
  rcases (h.mono t.le_succ).eq_or_lt with e | lt
  · rw [← e]; exact Nat.le_succ _
  · rw [(h.step t).antisymm lt]
    exact hl.step _

private lemma of_stretch (h : Clock k) (ht : Permanent (fun u => l (k u)) t) :
    Permanent l (k t) := by
  intro i hi
  obtain ⟨u, -, rfl⟩ := h.permanent i
  exact ht u (lt_of_not_ge fun hu => hi.not_ge (h.mono hu))

private lemma eventual (h : Clock k) {p : ℕ → ℝ → Prop}
    (hp : ∀ᶠ i in atTop, p i (y i)) :
    ∀ᶠ t in atTop, p (k t - 1) (held a k y t) := by
  filter_upwards [h.pred.tendsto.eventually hp, h.tendsto.eventually (eventually_gt_atTop 0)]
    with t ht hpos
  rw [held, ite_eq_right hpos.ne']
  exact ht

private lemma often (h : Clock k) {p : ℕ → ℝ → Prop}
    (hp : ∃ᶠ i in atTop, p i (y i)) :
    ∃ᶠ t in atTop, Permanent (fun u => k u - 1) t ∧ p (k t - 1) (held a k y t) := by
  refine ((h.pred.frequently hp).and_eventually
    (h.tendsto.eventually (eventually_gt_atTop 0))).mono fun t ht => ?_
  rw [held, ite_eq_right ht.2.ne']
  exact ht.1

end Clock

lemma Span.held {u v : ℝ} (hy : Span a b u v y) (h : Clock k) : Span a b u v (held a k y) :=
  ⟨held_mem hy.mem,
    fun c hc => h.eventual (p := fun _ w => c ≤ w) (hy.lower c hc),
    fun c hc => h.eventual (p := fun _ w => w ≤ c) (hy.upper c hc),
    (h.often (p := fun _ w => w ≤ u) hy.low).mono fun _ h => h.2,
    (h.often (p := fun _ w => v ≤ w) hy.high).mono fun _ h => h.2⟩

lemma Revisions.held {r : ℝ} (hy : Revisions a b r l y) (h : Clock k) :
    Revisions a b r (fun t => l (k t - 1)) (held a k y) := by
  refine ⟨h.pred.stretch hy.toStair, held_mem hy.mem, fun c hc => ?_, ?_⟩
  · refine (h.eventual (a := a) (p := fun i w => Permanent l i → w ≤ c) (hy.upper c hc)).mono ?_
    exact fun _ h' ht => h' (h.pred.of_stretch ht)
  · refine (h.often (a := a) (p := fun i w => Permanent l i ∧ r ≤ w) hy.high).mono fun t ht => ?_
    exact ⟨fun u hu => ht.2.1 _ (ht.1 u hu), ht.2.2⟩

def weight : ℕ → ℝ
  | 0 => 0
  | n+1 => 2⁻¹ ^ n

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact pow_nonneg (by norm_num) _

def emit (k w : ℕ → ℕ) (t : ℕ) : ℕ :=
  if k t = k (t+1) then 0 else w (k t)

namespace Clock

open Finset
variable {w : ℕ → ℕ}

private lemma sum_emit (h : Clock k) (s : ℕ) :
    ∑ t ∈ range s, weight (emit k w t) = ∑ i ∈ range (k s), weight (w i) := by
  induction s with
  | zero => rw [h.start, sum_range_zero, sum_range_zero]
  | succ s ih =>
    rw [sum_range_succ, ih, emit]
    rcases (h.mono s.le_succ).eq_or_lt with he | lt
    · rw [ite_eq_left he, weight, add_zero, he]
    · rw [ite_eq_right lt.ne, (h.step s).antisymm lt, sum_range_succ]

lemma hasSum_emit (h : Clock k) (hw : Summable fun i => weight (w i)) :
    HasSum (fun t => weight (emit k w t)) (∑' i, weight (w i)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => weight_nonneg _)]
  simp_rw [h.sum_emit]
  exact hw.hasSum.tendsto_sum_nat.comp h.tendsto

lemma tail_emit (h : Clock k) (hw : Summable fun i => weight (w i)) (j : ℕ) :
    ∑' t, weight (emit k w (j+t)) = ∑' i, weight (w (k j + i)) := by
  have he := h.hasSum_emit hw
  simp_rw [Nat.add_comm j, Nat.add_comm (k j)]
  apply add_left_cancel (a := ∑ t ∈ range j, weight (emit k w t))
  rw [he.summable.sum_add_tsum_nat_add, he.tsum_eq, h.sum_emit, hw.sum_add_tsum_nat_add]

end Clock

lemma delay_weights [Sharp α] {A : α → ℕ → Prop} (h : Comp o A) :
    ∃ w : α → ℕ → ℕ, Comp o w ∧ ∀ x, (∃ e, ¬ A x e) →
      ∃ e, ¬ A x e ∧ HasSum (fun t => weight (w x t)) (e : ℝ) := by
  obtain ⟨p, cp, hp⟩ := h.uncurry.split
  let k (x : α) : ℕ → ℕ :=
    Nat.rec 0 fun t i => i + (p (x,i) t.unpair.2).toNat
  have ck : Comp o k := by unfold k; effective
  let w x t := (p (x,k x t) t.unpair.2).toNat
  have cw : Comp o w := by unfold w; effective
  refine ⟨w, cw, ?_⟩
  rintro x ⟨e, he⟩
  have step (t : ℕ) : k x (t+1) = k x t + (p (x,k x t) t.unpair.2).toNat := rfl
  have ub (t : ℕ) : k x t ≤ e := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [step]
      cases hpt : p (x,k x t) t.unpair.2 with
      | false => exact ih
      | true =>
        have : A x (k x t) := (hp (x,k x t)).mpr ⟨_, hpt⟩
        exact Nat.succ_le_of_lt (ih.lt_of_ne fun eq => he (eq ▸ this))
  let j := ⨆ t, k x t
  have tk : Tendsto (k x) atTop (𝓝 j) := by
    apply tendsto_atTop_ciSup
    · apply monotone_nat_of_le_succ
      intro t
      rw [step]
      exact Nat.le_add_right _ _
    · exact ⟨e, forall_mem_range.mpr ub⟩
  refine ⟨j, ?_, ?_⟩
  · intro hj
    obtain ⟨n, hn⟩ := (hp (x,j)).mp hj
    have ev : ∀ᶠ t in atTop, k x t = j := tk.eventually (show ∀ᶠ i in 𝓝 j, i = j by simp)
    obtain ⟨m, hm⟩ := eventually_atTop.mp ev
    have hle := Nat.left_le_pair m n
    have hs := step (m.pair n)
    rw [hm _ hle.step, hm _ hle, Nat.unpair_pair, hn] at hs
    exact Nat.succ_ne_self _ hs.symm
  · have sums (t : ℕ) : ∑ u ∈ Finset.range t, weight (w x u) = Nat.cast (k x t) := by
      induction t with
      | zero => rw [Finset.sum_range_zero]; exact (Nat.cast_zero).symm
      | succ t ih =>
        rw [Finset.sum_range_succ, ih, step, Nat.cast_add]
        dsimp only [w]
        cases p (x,k x t) t.unpair.2 <;> simp [weight]
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => weight_nonneg _)]
    simp_rw [sums]
    exact (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).continuousAt.tendsto.comp tk

end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Streams
