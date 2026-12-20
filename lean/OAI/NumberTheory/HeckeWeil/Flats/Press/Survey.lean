module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.File
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Design

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

/-- Claims for port totals and mixer scores. -/
@[oom_inline] abbrev Measure := Port f.D ⊕ t.Index

/-- Survey report. -/
@[oom_inline] abbrev Summary := Form c f.B t.Measure

/-- Contribution per new lane (use mixer index zero for totals). -/
def record (w : t.Index → Vec t.k → Port f.D → ℕ) : t.Measure → ℕ
  | .inl d => ∑ k, w 0 k d
  | .inr i => score (w i)

/-- Arbitrary fixed choice (tabulatable). -/
def choose (best : t.Index → Prop) : t.Index :=
  if h : ∃ i, best i then h.choose else 0

/-- Pick mixer minimizing aggregate score. -/
def vote (r : t.Summary) : t.Index :=
  t.choose fun i => ∀ j, roll r (.inr i) ≤ roll r (.inr j)

@[wire_rule] lemma vote_gates : Gates t.vote (toll c ⌜200000⌝) := by
  unfold vote roll
  have w : width (t.Index → Prop) ≤ c.h / 2 := by oom
  wire; oom [Bus.card (t.Index → Prop)]

lemma wins_vote (r : t.Summary) (j : t.Index) :
    roll r (.inr (t.vote r)) ≤ roll r (.inr j) := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => roll r (.inr i))
  have h : ∃ i, ∀ j, roll r (.inr i) ≤ roll r (.inr j) := ⟨i, hi⟩
  rw [vote, choose, dite_eq_left h]
  exact h.choose_spec j

/-- Extract reported totals. -/
def totals (r : t.Summary) : Totals f := fun b d => r b (.inl d)

/-- Then design pattern. -/
def pattern (a : Header f) (r : t.Summary) : t.Pat :=
  t.design (t.packGraph a.graph (t.vote r)) (t.totals r)

@[wire_rule] lemma pattern_gates :
    Gates (fun p : Header f × t.Summary => t.pattern p.1 p.2)
      (toll c ⌜230000⌝) := by
  unfold pattern totals
  wire; oom

/-- Validator for survey jobs. -/
abbrev Surveyor := Validator c Unit Unit t.Measure

variable (s : Stock f)

/-- Lap mark: one pack per mixer from a single chunk of the old file. -/
def census (_ : Unit) (y : t.Y) (z : Unit → Bits c.q) : Mark t.Measure :=
  (True, t.record fun i k =>
    (s.gate (s.o.see (z ()) ((t.mix i).get (y, k)))).w)

lemma surveyor (n) (hn : n < c.p) :
    ∃ v : t.Surveyor, Reserved n (n + 1) (v.Need (t.census s)) := by
  refine Validator.build _ (fun _ y label => ?_) (by oom) (by oom) (by oom) (by oom) hn
  exact ((Read.array fun i => Read.array fun k => s.o.read (label ()) ((t.mix i).get (y, k))).map
    (fun m => (True, t.record fun i k => (s.gate (m i k)).w))).le (by intro; oom)

/-- Issue survey jobs. -/
def survey (v : t.Surveyor) (r : t.Summary) :=
  v.jobs (fun _ => ()) r fun b _ => s.p.loc b

@[wire_rule] lemma survey_gates (v : t.Surveyor) :
    Gates (t.survey s v) (toll c ⌜210000⌝) := by
  unfold survey
  wire [v.jobs_gates (I := f.B) (by oom) (by oom)]; oom

lemma survey_uses (v : t.Surveyor) (r p) :
    (∑ b, (t.survey s v r b).uses p) ≤ rent c := by
  simp only [survey, Validator.jobs, v.uses, Fintype.sum_unique]
  exact (s.p.charge p).trans (by oom)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Turn
