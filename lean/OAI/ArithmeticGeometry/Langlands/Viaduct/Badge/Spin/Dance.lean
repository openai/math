module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law

/-!
# A finite matching dance
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped symmDiff
open Mosaic NumberTheory.Langlands.Grid MeasureTheory Function

namespace Spin

variable {I : Type} [Fintype I]

omit [Fintype I] in
/-- Join of finitely many words. -/
theorem canGather (w : I → Word) (s : Finset I) :
    ∃ p : Word, ∀ {L : Type} [CompleteLattice L] (x : Edge → L),
      p.eval x = ⨆ i ∈ s, (w i).eval x := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨.bot, ?_⟩
    simp
  | insert i s _ ih =>
    obtain ⟨p, h⟩ := ih
    refine ⟨.sup (w i) p, ?_⟩
    intro L _ x
    simp [h, iSup_or, iSup_sup_eq]

def gather (w : I → Word) : Word :=
  (canGather w Finset.univ).choose

lemma eval_gather {L : Type} [CompleteLattice L] (w : I → Word) (x : Edge → L) :
    (gather w).eval x = ⨆ i, (w i).eval x := by
  simpa [gather] using (canGather w Finset.univ).choose_spec x

/-- Insert test column 0 at front. -/
def seed (p : Word) : Word :=
  p.paint (Prod.map id Nat.succ)

def aim : Word := .var (0, 0)

/-- Success word on the full array, from a mask on the tail array. -/
def hit (p : Word) (σ : ℕ → ℕ) : Word :=
  .inf (.inf (seed p) aim) (.var (σ 0, 0))

/--
Pieces are positive mask words on an array with test column omitted.
Each step changes the row colors and preserves its piece (universally).
-/
structure Dance (r : Word → ℝ) (a : ℝ) where
  I : Type
  [fin : Fintype I]
  left : ℕ → Bool
  right : ℕ → Bool
  red : left 0 = true
  blue : right 0 = false
  step : I → ℕ → ℕ
  square (i) : Involutive (step i)
  move (i n) : right (step i n) = left n
  piece : I → Word
  keep (i) {L : Type} [CompleteLattice L] (x : Edge → L) :
    (piece i).eval (x ∘ Prod.map (step i) id) = (piece i).eval x
  budget : ∑ i, r (piece i) ≤ 1 + a
  fill : 1 - 2*a < r (gather piece)
  win : r aim - 4*a < r (gather (fun i => hit (piece i) (step i)))

attribute [instance] Dance.fin

/-- There are matching dances with arbitrarily small errors. -/
def Rhythm (r : Word → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Nonempty (Dance r a)

end Spin

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
