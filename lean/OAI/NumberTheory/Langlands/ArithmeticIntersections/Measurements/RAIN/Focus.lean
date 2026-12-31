module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot

/-!
# Focusing on one term at the center
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open scoped NNRat
variable {c : LocalScene p N} {H T B : Type} [Finite L]

/-- A query for a full line in one term of a bill. -/
structure Query (sh : Show c L H T) where
  line : Line p L H T
  mem : line ∈ sh.lines
  q : ℚ≥0

variable {sh : Show c L H T}

namespace Query

variable (r : Query sh)

abbrev offer (u : H → QpBar p) (s : T → ℝ) : Offer c.s p N L :=
  Offer.step c.frame (0,r.line.time) (r.line.request u) (r.line.score s) r.q

/-- A leg from a query, with fixed entries and variable scoring. -/
abbrev leg (u : H → QpBar p) (s : B → T → ℝ) : Leg c B L :=
  ⟨Bool, fun b => (r.offer u (s b)).token.tag.score,
    (r.offer u 0).token.val⟩

def weight (k : Bool) : ℚ≥0 := if k then r.q else 0

lemma score (u : H → QpBar p) (s : B → T → ℝ) (b : B) (k : Bool) :
    (r.leg u s).score b k = r.weight k * r.line.score (s b) := by
  cases k
  · change (0:ℝ) = ↑(0 : ℚ≥0) * _
    simp
  · rfl

lemma val (u : H → QpBar p) (s : B → T → ℝ) (l : L) (k : Bool) (i : c.s.ι) :
    (r.leg u s).val l k i = (r.line.request u l) ^ c.frame.len (r.weight k) i := by
  cases k
  · change 1 = _ ^ c.frame.len 0 i
    simp
  · rfl

end Query

def Theme.Affine (Θ : Theme c (T → ℝ) L) : Prop :=
  ∀ t, Scoring (fun s => Θ.score s t)

abbrev Theme.atScores (Θ : Theme c (T → ℝ) L) (s : B → T → ℝ) : Theme c B L :=
  ⟨Θ.plate, Θ.score ∘ s, fun _ => Θ.format _⟩

/-- These data pick a term to test. -/
structure Focus (sh : Show c L H T) where
  J : Type
  [finite : Fintype J]
  query : J → Query sh
  theme : Theme c (T → ℝ) L
  bg : c.D.data.Fam L
  cap : Caps

attribute [instance] Focus.finite

namespace Focus

variable (f : Focus sh) (u : B → H → QpBar p) (s : B → T → ℝ) (a : B)

abbrev time (j : f.J) := (f.query j).line.time

/-- A snapshot with legs at center and price data varying over B. -/
abbrev snap : Snapshot c B f.time L :=
  ⟨sh.base.osc, fun b => (sh.kit (u b) (s b)).stock, .atom f.bg, f.cap, f.theme.atScores s,
    fun j => (f.query j).leg (u a) s⟩

structure Good : Prop where
  wf : (f.snap u s a).WF
  affine : f.theme.Affine
  budget (b : B) : ((f.snap u s a).fund b).price ≤ sh.pay (u b) (s b)

end Focus

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
