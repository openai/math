module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Theorem


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open CategoryTheory CategoryTheory.MonoidalCategory
open Ordinary

attribute [local instance 2000] Preorder.smallCategory

variable {w : Weights}

/-- Sharpness tests, pointwise form sufficient. -/
structure FourRules {C : Type 1} [SmallCategory C] [Abelian C]
    [MonoidalCategory C] [Length C] (w : Weights) (W : Pole ⥤ C) : Prop where
  null_length (s : Seam) (hs : 0 ≤ s) (h : w.energy s = 0) (A B : Pole) :
    size (jointKernel W s A B) =
      max (w.width A - w.μ s) 0 * max (w.width B - w.ν s) 0
  restriction (s : Seam) (hs : 0 ≤ s) {A B A' B'} (a : A ≤ A') (b : B ≤ B') :
    (Subobject.pullback (inc W a ⊗ₘ inc W b)).obj (jointKernel W s A' B') =
      jointKernel W s A B
  large (s : Seam) (hs : 0 ≤ s) (hc : s.Compact) :
    ∃ r, ∀ A B, r ≤ w.width A → r ≤ w.width B →
      size (jointKernel W s A B) =
        (w.width A - w.μ s) * (w.width B - w.ν s) - w.energy s
  guard (P Q) (h : Apart P Q) (V) (g : Local.Guard P Q V) :
    ∃ r, ∀ A B, r ≤ w.width A → r ≤ w.width B →
      lowered W A B noPin V ≤ imposed W A B P noPin ⊔ imposed W A B Q noPin

structure JointRules (A : Stock w) : Prop where
  energy (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    Spectral.Formula w K
  sharp : FourRules w A.W
  entropy : EntropyLaw A.jets
  jet {I : Type} [Finite I] (s : I → Slot)
      (distinct : Pairwise fun i j => ¬ (s i).Same (s j))
      (B : Pole) (e : Expr (Marker s)) (t : ℝ) :
    ∃ (u : Ultrafilter ℕ) (_ : u.toFilter ≤ Filter.atTop)
      (p : Profile) (_ : w.width p.val = w.width B)
      (F : FieldOfWork) (G : Bases s),
      Based s F ∧ Ready (s := s) F ⟨p,e,t⟩ ∧ (∀ i, (G i).Over F.K) ∧
      IsGreatest (rates u F G p.val (fun _ : Unit => ⟨p,e,t⟩))
        (ENNReal.ofReal (size (e.weak (marks A.jets B) t)))

def Clean (A : Stock w) : Prop :=
  ∀ s t : Slot, s.Same t → ∀ x : s.P.Point, ∃ y : t.P.Point,
    ∀ B, A.jets.level B s x = A.jets.level B t y

def JointTheorem : Prop :=
  (∀ (w : Weights) (A : Stock w),
    (JointRules A ↔ Solution A)) ∧
  ∃ (w : Weights) (A : Stock w), JointRules A ∧ Clean A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
