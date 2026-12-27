module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Draft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth

/-!
# The late transfer questions exposed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C] [Abelian C]
variable {A B : Sample p}

attribute [local instance] Abelian.hasFiniteBiproducts

variable [LinearOrder ι]

section Test

/-- Insertion test also at winds which are not over firm rectangles. -/
def DraftInsert (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop :=
  ∀ ⦃J⦄ (e : Insertion p J) ⦃u h l⦄, Draft ℓ bw u h l e → ∀ n : ℤ, n < J.card →
    ((cubeFr J).cochain (e.diagram X)).ExactAt n

structure Tested (X : Subtype p ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) : Prop
    extends Tests13 X ℓ bw where
  draft : DraftInsert X ℓ bw

end Test

open Filter

/-- Hypotheses to transfer through a depth slot. -/
structure Depth.Motion (T : Depth p C) (ℓ : ℝ) (bw : ι → ℝ) (fee : ℝ → ℝ → ℝ) : Prop where
  tested : Tested T.L ℓ bw
  epic (i t) : EpicShrink (T.rootMark i t).diagram
  draft (i t) : DraftInsert (T.rootMark i t).diagram ℓ bw
  roof {A B : Sample p} (j : Join A B) : T.Guarded ⊤ ⊤ j
  late (B : Sample p) (u h η : ℝ) (pos : 0 < η) (r : ℝ) :
    ∃ b : T.Level B, b.Real ∧ b.Deep r ∧
      ∀ᶠ l in atTop, ∀ ⦃A⦄ (j : Join A B), Drift ℓ bw u h η l j →
        ∀ a : T.Level A, a.Deep (fee u h) → T.Guarded a b j

/-- Cohomological range for projection off the relative rows. -/
def bnd (A B : Sample p) : ℤ := if Disjoint A.block B.block then A.block.card else (A.block.card : ℤ) - 1

open HomologicalComplex

structure Edges {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (b : ℤ) : Prop where
  mono (k : ℤ) : k < b → Mono (homologyMap f k)
  epi (k : ℤ) : k < b - 1 → Epi (homologyMap f k)

lemma Edges.iso {X Y : CochainComplex C ℤ} {f : X ⟶ Y} {b : ℤ} (h : Edges f b)
    (k : ℤ) (hk : k < b - 1) : IsIso (homologyMap f k) :=
  have := h.epi k hk
  have := h.mono k (by omega)
  isIso_of_mono_of_epi _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
