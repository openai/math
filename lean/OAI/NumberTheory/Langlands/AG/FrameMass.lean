module

public import OAI.NumberTheory.Langlands.AG.Op.Calibrated
public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-!
# Integrating through an open fibration

Suppose (A → C) has an orientation `φ`, and (C) is proper. Often (φ)
has the homotopy property (e.g., a frame torsor killing no Chern classes).
Then any operation `β` on (A → pt) has a unique down-shift to (C),
and we can push that to evaluate the mass.

`HasFiberMass` packages the assertion about the mass *over one base fiber*
(`C` might only be relatively proper). For compatibility with calibration
notation we allow a proper map (D → A) supporting the class; and an extra
point-factor in the base for `β`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {A C D L : Space k} {f : A ⟶ C}

/-- The image of `β` in `A` is `φ`-pullback of a class on `C` of mass `m`. -/
def HasFrameMass (φ : Op f) (g : D ⟶ A) (β : Op D.toPt) (m : ℚ) : Prop :=
  ∃ α : Op C.toPt,
    (α.thenAs φ rfl : Op A.toPt) = β.post g rfl ∧
    α.post C.toPt (Category.comp_id _) = m • Op.unit (pt k)

/-- Homotopy property in a fiber. -/
def FiberHomotopy (l : pt k ⟶ L) (c : C ⟶ L) (φ : Op f) : Prop :=
  ∀ ⦃X Y : Space k⦄ ⦃i : X ⟶ C⦄ ⦃j : Y ⟶ A⦄ ⦃e : Y ⟶ X⦄,
    IsPullback i X.toPt c l →
    ∀ s : IsPullback j e f i, (φ.base s).UniversalIso

def HasFiberMass (l : pt k ⟶ L) (c : C ⟶ L) (φ : Op f) (g : D ⟶ A)
    {b : D ⟶ pt k ×ₛ L} (β : Op b) (m : ℚ) : Prop :=
  ∀ ⦃X Y Z : Space k⦄ ⦃i : X ⟶ C⦄ ⦃j : Y ⟶ A⦄ ⦃e : Y ⟶ X⦄ ⦃r : Z ⟶ D⦄ ⦃p : Z ⟶ Y⦄,
    IsPullback i X.toPt c l →
    ∀ (s : IsPullback j e f i)
      (_ : IsPullback r p g j)
      (t : IsPullback r Z.toPt b (prod.lift (𝟙 _) l)),
      HasFrameMass (φ.base s) p (β.base t) m

end OAI.NumberTheory.Langlands.AG
