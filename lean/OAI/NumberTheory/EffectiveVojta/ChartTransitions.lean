module

public import OAI.NumberTheory.EffectiveVojta.IntermediatePatches

/-!
# Transitions between coordinate patches

Graph equations give exact partial transitions on field points. Composing with these
transitions combines lifts on a cover into a single lift to a chosen patch. The proofs
use the methods of `HeightGraphEquations` and `ModelContactEncoding`.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta

open AlgebraicGeometry CategoryTheory

variable {K : Type} [Field K] {X Y : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}

/-- Transition recipe: given coordinates in the first patch, emits precisely
the coordinates in the second patch (if the point is there). -/
def Patch.Transition (a b : Patch π) (α : K) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ a.U →
    ∀ ys : List F, ys ∈ r.eval ((π.pt x).toRingHom α) (a.coord x) ↔
      x.support ∈ b.U ∧ ys = b.coord x

namespace Routes

/-- Exact lift recipe: emits precisely the target coordinates, where applicable. -/
def Exact (f : Y ⟶ X) (a : Patch π) (α : K) (b : Patch ρ) (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (y : Y.pt F), (f.pt y).support ∈ a.U →
    ∀ ys : List F, ys ∈ r.eval ((π.pt (f.pt y)).toRingHom α) (a.coord (f.pt y)) ↔
      y.support ∈ b.U ∧ ys = b.coord y

variable {a : Patch π} {b : Patch ρ} {f : Y ⟶ X} {α : K} {r : Recipe}

theorem Exact.lift (h : Exact f a α b r) : Lift f a α b r :=
  fun y hy ys => (h y hy ys).mp

theorem exact_id_iff {b : Patch π} :
    Exact (𝟙 X) a α b r ↔ a.Transition b α r := by
  simp only [Exact, Scheme.pt.pt_id, Patch.Transition]

/-- Compile a list of pairs of recipes:
* In each pair the first recipe lifts to some patch where it emits;
  the second recipe is the transition from that patch to b.
* Collectively the first recipes emit above all points of a which admit lifts.

Then the compiled recipe lifts exactly into b. -/
theorem Valid.exact (hf : f ≫ π = ρ) {R : Routes}
    (h : Valid f a α (fun c => c.Transition b α) R) :
    Exact f a α b (R.compile a.n) := by
  intro F _ y hy ys
  let Z := {ys | y.support ∈ b.U ∧ ys = b.coord y}
  rw [h.eval_exact y hy (Z := Z)]
  · rfl
  · intro _ _ hs hc
    rw [← Scheme.pt.pt_comp, hf]
    exact Set.ext (hs y hc)

theorem Valid.transition {b : Patch π} {R : Routes}
    (h : Valid (𝟙 X) a α (fun c => c.Transition b α) R) :
    a.Transition b α (R.compile a.n) :=
  exact_id_iff.mp (h.exact (Category.id_comp π))

end Routes

theorem GraphEqs.transition {a b : Patch π} {α : K} {E : List Poly}
    (h : GraphEqs a b (𝟙 X) α E) :
    a.Transition b α (Recipe.graph a.n b.n E) :=
  Routes.exact_id_iff.mp (fun y hy => h.eval (fun _ _ _ he => by simpa using he) y hy)

end OAI.NumberTheory.EffectiveVojta
