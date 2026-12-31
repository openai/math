module

public import OAI.Geometry.PlaneColoring.PaletteCrossing.Schema
public import OAI.Geometry.PlaneColoring.Regal.Plan

/-! Two-, three-, five-phase mesh parameters. -/

open OAI.Tactic

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.PaletteCrossing
open Fan FiniteModel Regal

/-- Extend an ordered phase interval by inserting a new last phase. -/
def push (u : J → ℝ) (n : J) (x : ℝ) : J → ℝ :=
  fun i => if i < n then u i else x

def Through (n : J) (u : J → ℝ) (x : ℝ) : Prop :=
  (∀ i j, i < j → j < n → u i < u j) ∧
  ∀ j, j < n → u j ≤ x

lemma one (x : ℝ) : Through 1 (fun _ => x) x :=
  ⟨fun i j l m => ((by decide : ∀ i j : J, i < j → ¬ j < 1) i j l m).elim, fun _ _ => le_rfl⟩

lemma step {n u x y} (h : Through n u x) (l : x < y) :
    Through (n+1) (push u n y) y := by
  constructor
  · intro i j ij jn
    have hi := (by decide : ∀ n i j : J, i < j → j < n+1 → i < n) n i j ij jn
    unfold push
    rw [ite_eq_left hi]
    split
    · exact h.1 i j ij ‹_›
    · exact lt_of_le_of_lt (h.2 i hi) l
  · intro j _
    unfold push
    split
    · exact le_trans (h.2 j ‹_›) l.le
    · exact le_rfl

lemma ordered {l u x} (h : Through (h l) u x) (b : x < u 0 + 1) : Ordered l u :=
  ⟨h.1 _ _, fun hj => lt_of_le_of_lt (h.2 _ hj) b⟩

def twoPhase (t a : ℝ) := push (fun _ => t) 1 a
def threePhase (t a b : ℝ) := push (twoPhase t a) 2 b

def plan2 (x : ℂ) {t a : ℝ} (l : t < a) (u : a < t+1) : Plan where
  lot := lot2
  ix := 0
  base := x
  α := twoPhase t a
  valid := by constructor <;> decide
  ordered := ordered (step (one _) l) u

def sweep (x : ℂ) (t : ℝ) : Plan where
  lot := sweeping
  ix := 0
  base := x
  α := twoPhase t (t+1/2)
  valid := by constructor <;> decide
  ordered := ordered (step (one _) (show t < t+1/2 by linarith)) (show _ < t+1 by linarith)

def plan3 (x : ℂ) {t a b : ℝ} (l : t < a) (m : a < b) (u : b < t+1) : Plan where
  lot := lot3
  ix := 0
  base := x
  α := threePhase t a b
  valid := by constructor <;> decide
  ordered := ordered (step (step (one _) l) m) u

def plan5 (x : ℂ) {t a b c d : ℝ}
    (l : t < a) (m : a < b) (n : b < c) (p : c < d) (u : d < t+1) : Plan where
  lot := lot5
  ix := 0
  base := x
  α := push (push (threePhase t a b) 3 c) 4 d
  valid := by constructor <;> decide
  ordered := ordered (step (step (step (step (one _) l) m) n) p) u

end OAI.Geometry.PlaneColoring.PaletteCrossing
