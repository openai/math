module

public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Compare
public import OAI.Geometry.PlaneColoring.Cover.Ribbon.Stripe

/-!
# Marking and widening the ribbon: definitions

These definitions are global along a walk. `Window` will restrict to
two windows to derive each finite implication.
-/

@[expose] public section
noncomputable section

open OAI.Combinatorics.DegreeTwo
namespace OAI.Geometry.PlaneColoring.Cover.Ribbon

variable {H : Cover} (w : H.Chain)

def Bend (i : ℤ) : Prop := ¬(w.pos (i-1) ↔ w.pos i)

/-- Edge sign, flipped at the center of a constant triple. -/
def Gray (i : ℤ) : Prop :=
  w.pos i ↔ (Bend w i ∨ Bend w (i+1))

def Alternates : Prop :=
  ∀ i, ¬(Gray w i ↔ Gray w (i+1))

def GoodPair (i j : ℤ) : Prop :=
  Plus H (w i).x (w j).x ↔ ¬(Gray w i ∧ ¬Gray w j)

/-- Two prior good diagonals. -/
def Previous (d : ℤ) : Prop :=
  ∀ i j, j-i = d-1 ∨ j-i = d-2 → GoodPair w i j

variable [H.Knots]

theorem skipAt (i : ℤ) : Skip (w (i-1)) (w i) (w (i+1)) :=
  ⟨w.adj_prev i,w.adj i,w.nonbacktracking i⟩

theorem skipFrom (i : ℤ) : Skip (w i) (w (i+1)) (w (i+2)) := by
  simpa [add_assoc] using skipAt w (i+1)

theorem tripleAt (i : ℤ) :
    0 < dist (w i).x (w (i+3)).x ∧ dist (w i).x (w (i+3)).x < Real.sqrt 3 ∧
    (w.pos (i+1) → dist (w i).x (w (i+3)).x < 1) ∧
    (¬w.pos (i+1) → 1 < dist (w i).x (w (i+3)).x) := by
  have f := skipFrom w i
  have g := skipFrom w (i+1)
  rw [show i+1+1=i+2 by omega, show i+1+2=i+3 by omega] at g
  rw [Cover.Chain.pos,show i+1+1=i+2 by omega]
  exact ⟨dist_pos.mpr (f.triple_bounds g).1,(f.triple_bounds g).2,f.triple_comparison g⟩

theorem stripeAt (i : ℤ)
    (h : Bend w (i+2)) (ne : (w i).x ≠ (w (i+4)).x)
    (s : Stripe (w i) (w (i+1)) (w (i+3)) (w (i+4)))
    (s' : Stripe (w (i+4)) (w (i+3)) (w (i+1)) (w i)) : False := by
  have f := skipFrom w i
  have g := skipFrom w (i+1)
  have k := skipFrom w (i+2)
  rw [show i+1+1=i+2 by omega, show i+1+2=i+3 by omega] at g
  rw [show i+2+1=i+3 by omega, show i+2+2=i+4 by omega] at k
  apply s.incompatible f g k s' ne
  simpa only [Bend, Cover.Chain.pos, sub_add_cancel, show i+2-1=i+1 by omega,
    show i+1+1=i+2 by omega, show i+2+1=i+3 by omega] using h

private theorem six_dvd {n : ℕ} (h : n ∣ 6) (hne : n ≠ 6) : n ∣ 2 ∨ n ∣ 3 := by
  have := Nat.le_of_dvd (by decide) h
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

theorem six (hn : w.period ≠ 6) (i : ℤ) : w i ≠ w (i+6) := by
  have eq (n : ℕ) : w i = w (i+n) ↔ w.period ∣ n := by
    simp [w.eq_iff_dvd, Int.natCast_dvd_natCast]
  intro h
  rcases six_dvd ((eq 6).mp h) hn with h|h
  · exact (skipFrom w i).distinct (congrArg Knot.x ((eq 2).mpr h))
  · exact (dist_pos.mp (tripleAt w i).1) (congrArg Knot.x ((eq 3).mpr h))

end OAI.Geometry.PlaneColoring.Cover.Ribbon
