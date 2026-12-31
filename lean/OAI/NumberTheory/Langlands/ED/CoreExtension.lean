module

public import OAI.NumberTheory.Langlands.ED.PencilExtension

/-!
# A variant of the pencil theorem

Here the input diagram has domain all integer diagonal widths; it
extends to all widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac

variable {d : Type} [Fintype d] {C : Ac} [Division]

/-- Integer diagonal widths. -/
def integerDiag (d : Type) [Fintype d] : Set (Width d) :=
  {W | ∃ x : d → ℤ, W = Width.diag (fun i => x i)}

/-- A pencil module without the domain axiom. -/
structure IsCore (T : Target C) (D : Set (Width d)) (A : Diagram d C) : Prop where
  id : ∀ W ∈ D, A.map (Division.id W) = aid _
  comp : ∀ ⦃W V U⦄, W ∈ D → V ∈ D → U ∈ D →
    ∀ (f : Division.Arrow W V) (g : Division.Arrow V U),
    A.map (Division.comp f g) = A.map f ≫ₐ A.map g
  add : ∀ ⦃W V⦄, W ∈ D → V ∈ D → ∀ f g : Division.Arrow W V,
    A.map (f + g) = A.map f + A.map g
  scalar : ∀ W ∈ D, ∀ a : K0, A.map (a • Division.id W) = T.scalar a (A W)
  pencil : ∀ W ∈ D, ∀ i : d, T.short
    (bip.lift (A.map (Division.s W i)) (A.map (Division.t W i)))
    (bip.desc (-A.map (Division.t (W + axis i) i)) (A.map (Division.s (W + axis i) i)))

theorem isPencil_iff_isCore {T : Target C} {D : Set (Width d)} {A : Diagram d C} :
    IsPencil T D A ↔ IsDomain D ∧ IsCore T D A :=
  ⟨fun h => ⟨h.domain, { h with }⟩, fun ⟨hd, h⟩ => { h with domain := hd }⟩

/-- The extension theorem between given domains. -/
structure CoreExtension (T : Target C) (D D' : Set (Width d)) : Prop where
  lift {A : Diagram d C} :
    IsCore T D A →
    ∃ B, IsPencil T D' B ∧ A.IsoOn B D
  full {A B : Diagram d C} {f : ∀ W, Mor (A W) (B W)} :
    IsPencil T D' A →
    IsPencil T D' B → A.Natural B D f →
    ∃ g, A.Natural B D' g ∧ ∀ W ∈ D, g W = f W
  faithful {A B : Diagram d C} {f g : ∀ W, Mor (A W) (B W)} :
    IsPencil T D' A →
    IsPencil T D' B →
    A.Natural B D' f → A.Natural B D' g →
    (∀ W ∈ D, f W = g W) → ∀ W ∈ D', f W = g W
  short {A B G : Diagram d C}
      {f : ∀ W, Mor (A W) (B W)} {g : ∀ W, Mor (B W) (G W)} :
    IsPencil T D' A →
    IsPencil T D' B → IsPencil T D' G →
    A.Natural B D' f → B.Natural G D' g →
    (∀ W ∈ D, T.short (f W) (g W)) → ∀ W ∈ D', T.short (f W) (g W)
  arrow {A B : Diagram d C} {f : ∀ W, Mor (A W) (B W)} :
    IsPencil T D' A →
    IsPencil T D' B → A.Natural B D' f →
    ∀ P : ∀ {X Y : C}, Mor X Y → Prop, ClosedArrow T P →
    (∀ W ∈ D, P (f W)) → ∀ W ∈ D', P (f W)

universe u

/-- Extension from the integer diagonal domain. -/
class CoreAPI : Prop where
  extend {d : Type} [Fintype d] {C : Ac.{u}} {T : Target C} :
    T.Effective → CoreExtension T (integerDiag d) Set.univ

end OAI.NumberTheory.Langlands.ED
