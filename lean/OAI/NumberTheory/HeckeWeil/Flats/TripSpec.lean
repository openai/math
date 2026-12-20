module
public import OAI.NumberTheory.HeckeWeil.Flats.SpeedSpec
public import OAI.NumberTheory.HeckeWeil.Flats.Paid

/-!
# Junction of Tag acceleration, diagonal system and closing barrier
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

def pole {k : ℕ} (t : Tip k) : Point k :=
  EuclideanSpace.single t.2 (if t.1 then (1 : ℝ) else -1)

/-- Each tip sees its rail assignment. -/
def railView (k : ℕ) (A : Type) : View (Point k) (Tip k → A) :=
  View.pi fun t => View.atom (pole t) A

def returnRail {k : ℕ} {A : Type} (x : Tip k → A) : ℚ :=
  if ∀ i, x (false, i) = x (true, i) then 1 else 0

namespace Scale

variable (c : Scale)

@[oom_hint] def fullPrice := 2 * c.k * c.E
@[oom_hint] def speedSave := c.E / c.r ^ ⌜100⌝
@[oom_hint] def tripSave := c.E / c.r ^ ⌜500⌝

def slotPole (π : c.Partition) (s : c.Slot) : Point c.k := pole (π s.1).1

def socketView (π : c.Partition) : View (Point c.k) (c.Tick → c.Socket) :=
  View.pi fun _ => View.pi fun s => View.atom (c.slotPole π s) (Bits c.q)

/-- Accelerator goal. Product of taggable workers ≈ fast + cheap,
where cheap means significant price saving compared to a return-rail price. -/
def Speed : Prop :=
  ∀ (π : c.Partition) (w : c.Worker), c.Taggable w →
    ∃ (f : c.Fast) (d : (c.Tick → c.Input) → ℚ),
      (∀ x, Near (c.r ^ 5 * c.E) (∏ t, w (x t)) (f.eval x + d x)) ∧
      (∀ x, |d x| ≤ 2 ^ (c.E * c.s ^ ⌜400⌝)) ∧
      ∀ s : c.Tick → c.Setting,
        Paid (c.socketView π) (fun x => d (fun t => (s t, x t)))
          ((c.fullPrice : ℝ) - c.speedSave)

/-- Cheap trip from pole to pole, up to small and divisible errors. -/
def Trip : Prop :=
  ∃ n ≤ c.E, c.E ≤ n + c.E / c.r ^ ⌜900⌝ ∧
  ∃ (A : Type) (_ : Finite A), Nat.card A = 2 ^ n ∧
  ∃ d : (Tip c.k → A) → ℚ,
    (∀ x, Near (c.r * c.E) (returnRail x) (d x)) ∧
    (∀ x, |d x| ≤ 2 ^ (c.E * c.s ^ ⌜500⌝)) ∧
    Paid (railView c.k A) d ((c.fullPrice : ℝ) - c.tripSave)

end Scale

end OAI.NumberTheory.HeckeWeil.Flats
