module
public import OAI.NumberTheory.HeckeWeil.EN.Geometry
public import OAI.NumberTheory.HeckeWeil.AR.Solar

/-!
# Grading and promotion

Operations with product labels (`A ×ₑ B`). We always grade with
the **first** label as quotient and the **second** as kernel.

We only need the product setting: a reading of a quotient label
once fibers have been identified with a fixed second label.

Geometry development: Reading (properties of the ray), Heat
(heat as ray flow), Split (properties of split projection),
GradeLimit (existence of the limit), GradeGeometry. See GradeAPI
and PromotionAPI for properties.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

/-- Reading ray (time parameter only relevant when nonnegative). -/
def reading (G : Geo s) (A B : Reg s) (t : ℝ) : G (A ×ₑ B) :=
  anchor t ⊗ₑ 0

def entropy (x : G (A ×ₑ B)) : ℝ :=
  -rayPair (reading G A B) x

def heat (x : G (A ×ₑ B)) (t : ℝ) : G (A ×ₑ B) :=
  letI : Nonempty (G (A ×ₑ B)) := ⟨0⟩
  limUnder atTop fun u : ℝ => chord x (reading G A B u)
    (Set.projIcc 0 1 zero_le_one (t / u))

def grade (x : G (A ×ₑ B)) : G A × G B :=
  letI : Nonempty (G A × G B) := ⟨(0, 0)⟩
  limUnder atTop fun t : ℝ =>
    let p := split (heat x t)
    (shift p.1 (-t), p.2)

/-- Label change `(a,b) ↦ (b - f(a), a)`. -/
def Gate.difference (f : Value A B) : Gate (A ×ₑ B) (B ×ₑ A) :=
  (Gate.shear f).symm.trans (Gate.swap _ _)

def defect (x : G A) (f : Value A B) (y : G B) : ℝ :=
  entropy ((Gate.difference f).act (x ⊗ₑ y)) + len y

def promote (x : G A) (f : Value A B) (y : G B) : G A :=
  (grade ((Gate.difference f).act (x ⊗ₑ y))).2

def witness (x : G A) (f : Value A B) (y : G (B ×ₑ C)) : G (A ×ₑ C) :=
  let g := (((Gate.assoc _ _ _).symm.trans
    ((Gate.difference f).prod (Gate.refl C))).trans (Gate.assoc _ _ _))
  (grade (g.act (x ⊗ₑ y))).2

/-- Change to difference coordinates for sorting: `(a,b) ↦ (b-a,a)`. -/
def ENProof.delta (A : Reg s) : RIso (A ×ₑ A) (A ×ₑ A) :=
  fun i => { Gate.difference (Value.id A) i with
    map_add' := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      change (b + d + -(a + c), a + c) = (b + -a + (d + -c), a + c)
      congr 1
      abel }

end OAI.NumberTheory.HeckeWeil.Ent
