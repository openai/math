module

public import OAI.NumberTheory.Langlands.ED.Pencil
public import OAI.NumberTheory.Langlands.ED.Row

/-!
# Interface to the pencil theorem

A pencil module on a domain extends over its positive definite completion,
fully faithfully. This interface to the result is light: it doesn't refer to
vector bundles. We will also prove a formulation that identifies these pencil
modules with exact linear functors on positive bundles on the division tower.
Cf. Paper 2, "Extending from pencils".
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

universe u

open scoped Ac

variable [Division] {d : Type} [Fintype d] {C : Ac.{u}}

/-- Shift the width origin. -/
@[instance_reducible] def Diagram.twist (A : Diagram d C) (V : Width d) : Diagram d C where
  obj W := A (W + V)
  map f := A.map (Division.tensor f (Division.id V))

/-- A sequence in the shape of a pencil, with given entries, after applying A. -/
def PencilShort (T : Target C) (A : Diagram d C) {W X Y : Width d}
    (f g : Division.Arrow W X) (h k : Division.Arrow X Y) : Prop :=
  T.short (bip.lift (A.map f) (A.map g)) (bip.desc (A.map h) (A.map k))

/-- An arrow property inherited by retracts and extensions of arrows. -/
structure ClosedArrow (T : Target C) (P : ∀ {X Y : C}, Mor X Y → Prop) : Prop where
  retract : ∀ ⦃X Y X' Y' : C⦄ ⦃u : Mor X Y⦄ ⦃v : Mor X' Y'⦄
    (i : Mor X X') (j : Mor Y Y') (p : Mor X' X) (q : Mor Y' Y),
    i ≫ₐ p = aid X → j ≫ₐ q = aid Y →
    i ≫ₐ v = u ≫ₐ j → p ≫ₐ u = v ≫ₐ q →
    P v → P u
  extension : ∀ ⦃X Y Z X' Y' Z' : C⦄ ⦃a : Mor X X'⦄ ⦃b : Mor Y Y'⦄ ⦃c : Mor Z Z'⦄
    ⦃i : Mor X Y⦄ ⦃j : Mor X' Y'⦄ ⦃p : Mor Y Z⦄ ⦃q : Mor Y' Z'⦄,
    T.short i p → T.short j q →
    i ≫ₐ b = a ≫ₐ j → p ≫ₐ c = b ≫ₐ q →
    P a → P c → P b

/-- Consequences of the pencil theorem for completion, square steps and substitutions. -/
class PencilExtension : Prop where
  lift {d : Type} [Fintype d] {C : Ac.{u}} {T : Target C}
      {D : Set (Width d)} {A : Diagram d C} :
    T.Effective → IsPencil T D A →
    ∃ B, IsPencil T (completed D) B ∧ A.IsoOn B D
  full {d : Type} [Fintype d] {C : Ac.{u}} {T : Target C}
      {D : Set (Width d)} {A B : Diagram d C} {f : ∀ W, Mor (A W) (B W)} :
    T.Effective → IsDomain D → IsPencil T (completed D) A →
    IsPencil T (completed D) B → A.Natural B D f →
    ∃ g, A.Natural B (completed D) g ∧ ∀ W ∈ D, g W = f W
  faithful {d : Type} [Fintype d] {C : Ac.{u}} {T : Target C}
      {D : Set (Width d)} {A B : Diagram d C} {f g : ∀ W, Mor (A W) (B W)} :
    T.Effective → IsDomain D → IsPencil T (completed D) A →
    IsPencil T (completed D) B →
    A.Natural B (completed D) f → A.Natural B (completed D) g →
    (∀ W ∈ D, f W = g W) → ∀ W ∈ completed D, f W = g W
  short {d : Type} [Fintype d] {C : Ac.{u}} {T : Target C}
      {D : Set (Width d)} {A B G : Diagram d C}
      {f : ∀ W, Mor (A W) (B W)} {g : ∀ W, Mor (B W) (G W)} :
    T.Effective → IsDomain D → IsPencil T (completed D) A →
    IsPencil T (completed D) B → IsPencil T (completed D) G →
    A.Natural B (completed D) f → B.Natural G (completed D) g →
    (∀ W ∈ D, T.short (f W) (g W)) → ∀ W ∈ completed D, T.short (f W) (g W)
  arrow {d : Type} [Fintype d] {C : Ac.{u}} {T : Target C}
      {D : Set (Width d)} {A B : Diagram d C} {f : ∀ W, Mor (A W) (B W)} :
    T.Effective → IsDomain D → IsPencil T (completed D) A →
    IsPencil T (completed D) B → A.Natural B (completed D) f →
    ∀ P : ∀ {X Y : C}, Mor X Y → Prop, ClosedArrow T P →
    (∀ W ∈ D, P (f W)) → ∀ W ∈ completed D, P (f W)
  square {d : Type} [Fintype d] (W : Width d) (x : d → GaussRat) (q : ℚ) (hq : 0 ≤ q) :
    let X := W + q • Width.sq x
    let Y := X + q • Width.sq x
    ∃ (f g : Division.Arrow W X) (h k : Division.Arrow X Y),
      ∀ {C : Ac.{u}} {T : Target C} {D : Set (Width d)} {A : Diagram d C},
        T.Effective → IsPencil T D A → W ∈ D → X ∈ D → Y ∈ D →
          PencilShort T A f g h k
  square_twice {d : Type} [Fintype d] {C : Ac.{u}} {T : Target C}
      {D : Set (Width d)} {A : Diagram d C} {W : Width d} {x : d → GaussRat} :
    T.Effective → IsPencil T D A → W ∈ D → W + twice x ∈ D →
    W + twice x + twice x ∈ D →
    T.short
      (bip.lift (A.map (Division.sqS W x)) (A.map (Division.sqT W x)))
      (bip.desc (-A.map (Division.sqT (W + twice x) x))
        (A.map (Division.sqS (W + twice x) x)))
  twist {d : Type} [Fintype d] {C : Ac.{u}} {T : Target C}
      {D D' : Set (Width d)} {A : Diagram d C} {V : Width d} :
    T.Effective → IsPencil T D A → IsDomain D' →
    (∀ W ∈ D', W + V ∈ D) →
    IsPencil T D' (A.twist V)
  subst {d d' : Type} [Fintype d] [Fintype d'] {C : Ac.{u}} {T : Target C}
      {D : Set (Width d)} {D' : Set (Width d')} {A : Diagram d C}
      {L : Matrix d' d GaussRat} :
    T.Effective → IsPencil T D A → IsDomain D' →
    (∀ W ∈ D', W.pull L ∈ D) →
    IsPencil T D' (A.subst L)

theorem IsPencil.pencil_sq [PencilExtension.{u}] {T : Target C}
    {D : Set (Width d)} {A : Diagram d C}
    (ha : IsPencil T D A) (ht : T.Effective) {W} (hw : W ∈ D)
    (x : d → GaussRat) (hv : W + twice x ∈ D) (hu : W + twice x + twice x ∈ D) :
    T.short
      (bip.lift (A.map (Division.sqS W x)) (A.map (Division.sqT W x)))
      (bip.desc (-A.map (Division.sqT (W + twice x) x))
        (A.map (Division.sqS (W + twice x) x))) :=
  PencilExtension.square_twice ht ha hw hv hu

end OAI.NumberTheory.Langlands.ED
