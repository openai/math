module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelLink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Ample

/-!
# Biproduct and dual

The dual of a product splits, with projections dual to the inclusions.
We give some wrappers (namespace `AV.Biprod`) for `GS.prod` operations
with `AV` source/target annotations to ease inference with `dualHom`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open CategoryTheory Preadditive

variable {K : Type} [Field K]
variable {A B C : AV K} {X : GS K}

namespace Biprod

def p₁ (A B : AV K) : (A.prod B).Hom A := GS.prodFst _ _
def p₂ (A B : AV K) : (A.prod B).Hom B := GS.prodSnd _ _
def i₁ (A B : AV K) : A.Hom (A.prod B) := GS.prodInl _ _
def i₂ (A B : AV K) : B.Hom (A.prod B) := GS.prodInr _ _

def pair (u : X ⟶ A.toGS) (v : X ⟶ B.toGS) : X ⟶ (A.prod B).toGS :=
  GS.prodLift u v

@[reassoc (attr := simp)] lemma pair_p₁ (u : X ⟶ A.toGS) (v : X ⟶ B.toGS) :
    pair u v ≫ p₁ A B = u := rfl

@[reassoc (attr := simp)] lemma pair_p₂ (u : X ⟶ A.toGS) (v : X ⟶ B.toGS) :
    pair u v ≫ p₂ A B = v := rfl

@[reassoc (attr := simp)] lemma i₁_p₁ (A B : AV K) : i₁ A B ≫ p₁ A B = 𝟙 _ := rfl

@[reassoc (attr := simp)] lemma i₁_p₂ (A B : AV K) : i₁ A B ≫ p₂ A B = 0 := rfl

@[reassoc (attr := simp)] lemma i₂_p₁ (A B : AV K) : i₂ A B ≫ p₁ A B = 0 := rfl

@[reassoc (attr := simp)] lemma i₂_p₂ (A B : AV K) : i₂ A B ≫ p₂ A B = 𝟙 _ := rfl

lemma pair_ext {f g : X ⟶ (A.prod B).toGS}
    (h₁ : f ≫ p₁ A B = g ≫ p₁ A B) (h₂ : f ≫ p₂ A B = g ≫ p₂ A B) : f = g :=
  GS.prod_ext h₁ h₂

lemma total (A B : AV K) : p₁ A B ≫ i₁ A B + p₂ A B ≫ i₂ A B = 𝟙 _ := GS.prod_total _ _

@[reassoc (attr := simp)] lemma dual_p₁_i₁ (A B : AV K) :
    dualHom (p₁ A B) ≫ dualHom (i₁ A B) = 𝟙 _ := by
  rw [← dualHom_comp, i₁_p₁, dualHom_id]

@[reassoc (attr := simp)] lemma dual_p₂_i₁ (A B : AV K) :
    dualHom (p₂ A B) ≫ dualHom (i₁ A B) = 0 := by
  rw [← dualHom_comp, i₁_p₂, dualHom_zero]

@[reassoc (attr := simp)] lemma dual_p₁_i₂ (A B : AV K) :
    dualHom (p₁ A B) ≫ dualHom (i₂ A B) = 0 := by
  rw [← dualHom_comp, i₂_p₁, dualHom_zero]

@[reassoc (attr := simp)] lemma dual_p₂_i₂ (A B : AV K) :
    dualHom (p₂ A B) ≫ dualHom (i₂ A B) = 𝟙 _ := by
  rw [← dualHom_comp, i₂_p₂, dualHom_id]


lemma dual_ext {f g : X ⟶ (A.prod B).dual.toGS}
    (h₁ : f ≫ dualHom (i₁ A B) = g ≫ dualHom (i₁ A B))
    (h₂ : f ≫ dualHom (i₂ A B) = g ≫ dualHom (i₂ A B)) : f = g := by
  have h := congrArg dualHom (total A B)
  rw [dualHom_add, dualHom_comp, dualHom_comp, dualHom_id] at h
  rw [← Category.comp_id f, ← Category.comp_id g, ← h, comp_add, comp_add]
  simp only [← Category.assoc, h₁, h₂]

def dualPair (u : X ⟶ A.dual.toGS) (v : X ⟶ B.dual.toGS) : X ⟶ (A.prod B).dual.toGS :=
  u ≫ dualHom (p₁ A B) + v ≫ dualHom (p₂ A B)

@[reassoc (attr := simp)] lemma dualPair_i₁ (u : X ⟶ A.dual.toGS) (v : X ⟶ B.dual.toGS) :
    dualPair u v ≫ dualHom (i₁ A B) = u := by simp [dualPair]

@[reassoc (attr := simp)] lemma dualPair_i₂ (u : X ⟶ A.dual.toGS) (v : X ⟶ B.dual.toGS) :
    dualPair u v ≫ dualHom (i₂ A B) = v := by simp [dualPair]

end Biprod

open Biprod

def dualProd (A B : AV K) : (A.prod B).dual.toGS ≅ (A.dual.prod B.dual).toGS where
  hom := pair (dualHom (i₁ A B)) (dualHom (i₂ A B))
  inv := dualPair (p₁ _ _) (p₂ _ _)
  hom_inv_id := dual_ext (by simp) (by simp)
  inv_hom_id := pair_ext (by simp) (by simp)

/-- Direct sum of forms. -/
def polProd (f : A.Hom A.dual) (g : B.Hom B.dual) :
    (A.prod B).Hom (A.prod B).dual :=
  dualPair (p₁ A B ≫ f) (p₂ A B ≫ g)

variable (f : A.Hom A.dual) (g : B.Hom B.dual)

lemma polProd_def : polProd f g =
    p₁ A B ≫ f ≫ dualHom (p₁ A B) + p₂ A B ≫ g ≫ dualHom (p₂ A B) := rfl

@[reassoc (attr := simp)] lemma polProd_i₁ :
    polProd f g ≫ dualHom (i₁ A B) = p₁ A B ≫ f :=
  dualPair_i₁ _ _

@[reassoc (attr := simp)] lemma i₁_polProd :
    i₁ A B ≫ polProd f g = f ≫ dualHom (p₁ A B) := by
  simp [polProd_def]

@[reassoc (attr := simp)] lemma polProd_i₂ :
    polProd f g ≫ dualHom (i₂ A B) = p₂ A B ≫ g :=
  dualPair_i₂ _ _

@[reassoc (attr := simp)] lemma i₂_polProd :
    i₂ A B ≫ polProd f g = g ≫ dualHom (p₂ A B) := by
  simp [polProd_def]

instance [IsIso f] [IsIso g] : IsIso (polProd f g) := by
  refine ⟨pair (dualHom (i₁ A B) ≫ inv f) (dualHom (i₂ A B) ≫ inv g), ?_, ?_⟩
  · exact pair_ext (by simp) (by simp)
  · exact dual_ext (by simp) (by simp)

lemma polProd_neg : polProd (-f) (-g) = -polProd f g :=
  dual_ext (by simp) (by simp)

open GS.Var

/-- Picard class of graph pullback, additive in the form. -/
def diagonalClass (A : AV K) : A.Hom A.dual →+ A.space.Pics :=
  AddMonoidHom.mk' (fun f => (A.poincare.diagonal f).cl) (fun f g => by
    exact A.poincare.biPrimitive.right_add (gen A.toGS)
      (push f (gen A.toGS)) (push g (gen A.toGS)))

-- Same application of pair_eq as in `AV.IsPolarization.pull`.
lemma diagonalClass_pull (i : B.Hom A) :
    B.diagonalClass (i ≫ f ≫ dualHom i) = ((A.poincare.diagonal f).pull i.space).cl :=
  (dualHom_isAdjoint i).pair_eq (gen B.toGS) (push (i ≫ f) (gen B.toGS))

lemma diagonalClass_polProd :
    (A.prod B).diagonalClass (polProd f g) =
      ((A.poincare.diagonal f).pull (p₁ A B).space * (B.poincare.diagonal g).pull (p₂ A B).space).cl := by
  rw [polProd_def, map_add, diagonalClass_pull, diagonalClass_pull]; rfl

lemma tHom_polProd :
    tHom (polProd f g) = polProd (tHom f) (tHom g) := by
  rw [polProd_def, polProd_def, tHom_add, tHom_comp, tHom_comp_dualHom,
    tHom_comp (p₂ _ _), tHom_comp_dualHom, Category.assoc, Category.assoc]

variable {f g}

lemma IsPolarization.tHom_eq (hf : IsPolarization f) : tHom f = f :=
  (tHom_eq_iff _ _).mpr hf.symmetric

lemma IsPolarization.prod (hf : IsPolarization f) (hg : IsPolarization g) :
    IsPolarization (polProd f g) := by
  constructor
  · rw [← tHom_eq_iff, tHom_polProd, hf.tHom_eq, hg.tHom_eq]
  · exact (hf.ample.prod hg.ample).of_cl_eq (diagonalClass_polProd f g).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
