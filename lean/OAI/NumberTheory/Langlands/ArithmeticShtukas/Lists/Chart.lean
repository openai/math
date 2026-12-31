module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Charts for regular comparisons

For `cap:recut`. We only need to pass between a restricted set of charts (rational
lengths, bounded absolute clocks, nonnegative and monotone turns, no low turns). In
particular these include the short starting chart and its shifts to stations, by
whole periods or near-periods on high legs so that folding recovers a short color.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications

noncomputable section

variable {n : ℕ} {Emb : Type} (d : Lists n Emb)

/-- Absolute order position. -/
def absPos : d.Leg → ℕ
  | .inl i => i.val
  | .inr i => d.low.length + i.val

/-- Restricted class of folds. Equal-turn ties are broken in absolute order. -/
structure Alcove (f : Fold d.Leg) : Prop where
  low (i : d.Low) : f.turn (.inl i) = 0
  nonneg (i : d.Leg) : 0 ≤ f.turn i
  mono {i j} : d.absPos i < d.absPos j → f.turn i ≤ f.turn j
  tied : f.order.Pairwise fun i j ↦ f.turn i = f.turn j → d.absPos i < d.absPos j

/-- Chart for a regular trip. -/
structure Chart (c : ClockData d.Leg) (B : ℝ) (p : ℕ) where
  color : c.Color
  fold : Fold d.Leg
  range : d.Range c B color
  rat : c.RatLen color
  chamber : c.Chamber p fold color
  alcove : d.Alcove fold
  bound : ∀ i, fold.lag p i < B

lemma pairwise_absPos : d.order.Pairwise fun i j ↦ d.absPos i < d.absPos j := by
  rw [order_pairwise]
  exact ⟨fun _ _ lt ↦ lt, fun _ _ lt ↦ by simpa [absPos] using Fin.val_fin_lt.mpr lt,
    fun i j ↦ lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩

variable {d} {c : ClockData d.Leg} {B : ℝ} {p : ℕ}

lemma alcove_highFold {k : d.High → ℤ} (kn : ∀ i, 0 ≤ k i) (km : Monotone k) :
    d.Alcove (d.highFold k) where
  low _ := rfl
  nonneg := by
    rintro (i|i)
    · exact le_rfl
    · exact kn i
  mono := by
    rintro (i|i) (j|j) h
    · exact le_rfl
    · exact kn j
    · simp only [absPos] at h
      omega
    · exact km (by simpa [absPos] using h.le)
  tied := by
    apply d.pairwise_absPos.imp
    exact fun h _ ↦ h

namespace Chart

/-- Elementary step to be used in either direction. -/
def Edge (x y : d.Chart c B p) : Prop :=
  x.fold = y.fold ∨ x.fold.Wall y.fold ∨ (x.color = y.color ∧ x.fold.Rotate y.fold)

/-- Chart constructor when the folded clocks are short in original order. -/
def high (t : c.Color) (k : d.High → ℤ) (kn : ∀ i, 0 ≤ k i) (km : Monotone k)
    (range : d.Range c B t) (rat : c.RatLen t)
    (short : d.Short c (c.fold p (d.highFold k) t)) (hp : 1 < p) : d.Chart c B p where
  color := t
  fold := d.highFold k
  range := range
  rat := rat
  chamber := by
    exact ⟨short.range.regular.strict, short.range.spread.mono (half_le_log hp)⟩
  alcove := alcove_highFold kn km
  bound i := by
    have h := short.range.regular.pos (c.first (.inl i))
    rw [ClockData.fold_apply, ClockData.first, ClockData.extend_inl, sub_pos] at h
    exact h.trans (range.lt _)

end Chart

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
