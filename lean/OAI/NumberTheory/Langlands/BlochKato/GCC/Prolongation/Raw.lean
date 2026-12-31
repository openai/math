module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.ProlongDefs
public import OAI.NumberTheory.Langlands.BlochKato.GCC.RawLaw

/-!
# Raw matrix calibration away from the coefficient prime
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation

open WeilDegree _root_.NumberField

open Function _root_.Subgroup
open scoped RoomTopology

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {W : Type} [Group W] [TopologicalSpace W] [GalCompact W]

variable (w : Window ι)

/-- Matrix tuple: angles of actual Galois matrices of arithmetic Frobenius. -/
def Tuple {v : FinPlace ℚ} (l : ClosureHom ℚ v.Comp) (g : LocalWeil v.Comp)
    (x : w.Room) : Prop :=
  ∀ i, Angular (w.orbit (projection l (g, 1)) i) (x i)

/-- More familiar normalization by weights, on simple constituents:
multiply by `q^(b/2)` on geometric weight b. -/
def Centered {v : FinPlace ℚ} (l : ClosureHom ℚ v.Comp) (g : LocalWeil v.Comp)
    (x : w.Room) : Prop :=
  ∀ i (X : FRep (QpBar p) (AbsGal ℚ)), X.Geometric → X.Simple →
    ∀ f : (X.map ι.toRingHom).Hom (w.x i).val, Injective f → ∀ u,
    (x i).val (f u) = ((v.q : ℂ) ^ ((geometricWeight X : ℂ) / 2)) •
      (w.orbit (projection l (g, 1)) i).val (f u)

/-- Ordinary on window, excluding here also by separate assumption
the coefficient prime. -/
def Ordinary (v : FinPlace ℚ) : Prop := ∀ i, (w.x i).val.UnramifiedAt v


variable (D : Wall ι W)

abbrev Image := (D.toDisplay.pack w).range

def levelMap : W →ₜ* Image w D :=
  ⟨(D.toDisplay.pack w).toMonoidHom.rangeRestrict,
   (D.toDisplay.pack w).continuous.subtype_mk _⟩

lemma levelMap_surjective : Surjective (levelMap w D) := by
  rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩

def cxZero (H : Subgroup w.Room) : Subgroup w.Room :=
  Window.cx ((connectedComponentOfOne H).map H.subtype)

/-- x becomes k by connected complex conjugation. -/
def Rotates (x : w.Room) (k : Image w D) : Prop :=
  ∃ z ∈ cxZero w (Image w D), z * x * z⁻¹ = k


variable [LocalWDData]

/-- Away assertions: explicit raw trace of each specified class.
For any window containing a Tate slot; factors given, cf. Display.factor. -/
structure Raw {v : FinPlace ℚ} (l : ClosureHom ℚ v.Comp) (g : LocalWeil v.Comp) : Prop where
  ordinary : Ordinary w v ↔ Good ι D.label (levelMap w D) v
  tuple : ∃! x, Tuple w l g x
  centered : Ordinary w v → ∀ x, Tuple w l g x ↔ Centered w l g x
  rotates : ∀ x, Tuple w l g x → ∃ k, Rotates w D x k
  specified {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    (r : W →ₜ* G) (f : Image w D →ₜ* G) :
    Surjective r → (∀ u, f (levelMap w D u) = r u) → Good ι D.label r v →
    ∀ x, Tuple w l g x → ∀ y,
    (Specified ι D.label r l y ↔ ∃ k, Rotates w D x k ∧ f k = y)

/-- The raw comparison. -/
def Calibrated : Prop :=
  ∀ (w : Window ι), (∃ i, Cyclo (w.x i)) →
  ∀ (v : FinPlace ℚ), v.p.val ≠ p →
  ∀ (l : ClosureHom ℚ v.Comp) (g : LocalWeil v.Comp), deg g = 1 →
    Raw w D l g

end OAI.NumberTheory.Langlands.BlochKato.GCC.Prolongation
