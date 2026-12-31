module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Cauchy data, marking convention

Throughout, `Data` means a pair (spatial metric, second fundamental form) in fixed
coordinates on (a subset of) ℝ³. It is *raw* data: no bundled validity, regularity,
constraints or decay. Algebraic validity (only) is defined here. See also Launch.Vac
for the constraints and Launch.Wide for the statements about open sets.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

/-- Cauchy data in coordinates. -/
abbrev Data := V 3 → Mat 3 3 × Mat 3 3

namespace Data

/-- Spatial metric. -/
abbrev h (d : Data) (x : V 3) : Mat 3 3 := (d x).1

/-- Second fundamental form (+ half Lie derivative along future unit normal). -/
abbrev k (d : Data) (x : V 3) : Mat 3 3 := (d x).2

structure ValidAt (d : Data) (x : V 3) : Prop where
  pos : (d.h x).PosDef
  symm : (d.k x).IsSymm

def euclidean : Data := fun _ => (1, 0)

@[simp] lemma h_euclidean (x : V 3) : euclidean.h x = 1 := rfl
@[simp] lemma k_euclidean (x : V 3) : euclidean.k x = 0 := rfl

lemma validAt_euclidean (x : V 3) : euclidean.ValidAt x :=
  ⟨Matrix.PosDef.one, Matrix.isSymm_zero⟩

lemma ValidAt.congr {d e : Data} {x : V 3} (hd : d.ValidAt x) (he : e x = d x) :
    e.ValidAt x := by
  cases hd
  constructor <;> unfold h k at * <;> rw [he] <;> assumption

end Data

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
