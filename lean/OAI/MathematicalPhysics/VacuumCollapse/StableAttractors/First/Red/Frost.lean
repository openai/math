module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Convergence on punctured spaces
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

open Function

/-- Jet convergence at all points away from zero. -/
def Frost {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ∞) (f : ℋ (X d → E)) (g : X d → E) : Prop :=
  ∀ x₀, x₀ ≠ 0 → ∀ x : ℋ (X d), Cv x x₀ → CvJet n f x g x₀

/-- Jet convergence on doubly punctured space. -/
def Thaws {d : ℕ} (n : ℕ∞) (b : ℋ (X d → X 3 → ℝ)) (b₀ : X d → X 3 → ℝ) : Prop :=
  ∀ x₀ p₀, x₀ ≠ 0 → p₀ ≠ 0 →
  ∀ (x : ℋ (X d)) (p : ℋ (X 3)), Cv x x₀ → Cv p p₀ →
    CvJet n (uncurry b) (x, p) (uncurry b₀) (x₀, p₀)

/-- Regularity on doubly punctured space. -/
def Glaze {d : ℕ} (n : ℕ∞) (b : X d → X 3 → ℝ) : Prop :=
  ∀ x p, x ≠ 0 → p ≠ 0 → CAt n (uncurry b) (x, p)

/-! Some local formulae, used also for freezing limits. -/

/-- Christoffels with the scale removed. -/
def Γ (g : Met) (x : X 4) : Arr3 4 :=
  len x • christ g x

def dΓ (g h : Met) (x : X 4) : Arr3 4 :=
  len x • pd () (fun s : ℝ => christ (g + s • h) x) 0

/-- Wind as a function of the metric 1-jet. -/
def gust (j : Mat 4 × Arr3 4) (p : X 3) : X 4 × X 3 :=
  (X.cons 1 (fun i => pd i (Ray.ham j.1 0) p),
   fun i => -fderiv ℝ (fun g => Ray.ham g 0 p) j.1 (j.2 i.succ))

def air (g : Met) (x : X 4) : Mat 4 × Arr3 4 :=
  (g x, fun i => pd i g x)

/-- A possibly non-periodic metric with bounds sufficient to complete rays. -/
structure Wild (g : Met) : Prop where
  good : ∀ x, x ≠ 0 → TemporalAt 2 g x
  bound : ∃ K : ℝ, ∀ x, x ≠ 0 →
    temporalSize (g x) ≤ K ∧ len x * ‖fderiv ℝ g x‖ ≤ K

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
