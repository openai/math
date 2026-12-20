module
public import OAI.NumberTheory.BSD.C12.Change.Mono.Triple
public import OAI.NumberTheory.BSD.C12.BLex.Width

/-!
# Numerical input for strictness in the curve change
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.C12.Change.Triple

open RankCircuits.EC (Geo)

variable {E : Geo} {A : AC} (P : Triple)

/-- Diagonal/split data. -/
def Split (T : BLex (widthChart E P.scope) A) (σ : ℝ) : Prop :=
  ∀ (d a b : ℚ), 0 < a + b →
    T.Good (P.diag d a b) ∧
    (T.eval (P.diag d a b)).Semistable (d * σ)

/-- Split property and numbers on rays. The numbers will be supplied
by an Euler-polynomial computation, so only asked at good widths. -/
structure Live (T : BLex (widthChart E P.scope) A) (σ : ℝ) : Prop where
  diag : P.Split T σ
  rank (c u : ℚ) (hu : 0 < u) (h : T.Good (P.ray c u)) :
    (T.eval (P.ray c u)).rank = u
  mass (c u : ℚ) (hu : 0 < u) (h : T.Good (P.ray c u)) :
    (T.eval (P.ray c u)).mass = (5 * (c : ℝ) * σ) * u

variable {P} {T : BLex (widthChart E P.scope) A} {σ : ℝ}

theorem Split.hasGood (h : P.Split T σ) : T.HasGood :=
  ⟨_, (h 0 0 1 (by simp)).1⟩

theorem Live.hasGood (h : P.Live T σ) : T.HasGood :=
  h.diag.hasGood

end OAI.NumberTheory.BSD.C12.Change.Triple
