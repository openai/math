module

public import OAI.NumberTheory.Langlands.AG.WP.Basic
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-! # Base change with strict coordinates/line -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP

open Langlands

variable {k : Type} [CommRing k] {X Y Z : Space k} {I : Type} [Finite I]
  {A : CommAlgCat.{0} k}

@[instance_reducible]
def pulled (f : Y ⟶ X) (E : I → QC X) : I → QC Y :=
  fun i => (QC.pull f).obj (E i)

variable (w : Weights I) (f : Y ⟶ X) (E : I → QC X)

lemma forms_pulled : forms w (pulled f E) = (QC.pull f).obj (forms w E) := rfl

def ambBase : Ambient w (pulled f E) ⟶ Ambient w E :=
  Grass.pullback f (forms w E) 1

def vecBase (y : Y A) : Vec (pulled f E) y ≃ Vec E (f.app y) where
  toFun z := ⟨z.u,z.v⟩
  invFun z := ⟨z.u,z.v⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma rep_base (p : Ambient w (pulled f E) A) (z) :
    Rep w ((ambBase w f E).app p) (vecBase f E p.base z) ↔ Rep w p z := Iff.rfl

lemma exists_rep_base (p : Ambient w (pulled f E) A) :
    (∃ z, Rep w ((ambBase w f E).app p) z) ↔ ∃ z, Rep w p z :=
  ⟨fun ⟨z,h⟩ => ⟨_,(rep_base w f E p ((vecBase f E p.base).symm z)).mp h⟩,
   fun ⟨z,h⟩ => ⟨_,(rep_base w f E p z).mpr h⟩⟩

lemma hasRep_base (p : Ambient w (pulled f E) A) :
    HasRep w ((ambBase w f E).app p) ↔ HasRep w p := by
  unfold HasRep
  exact exists_congr fun _ => exists_congr fun φ => and_congr_right fun _ =>
    (iff_of_eq (congrArg (fun p => ∃ z, Rep w p z)
      ((ambBase w f E).naturality φ p).symm)).trans (exists_rep_base w f E _)

lemma locus_base (p : Ambient w (pulled f E) A) :
    (locus w E).mem ((ambBase w f E).app p) ↔ (locus w (pulled f E)).mem p := by
  simp only [locus, ← Space.Hom.naturality, hasRep_base]

def pullback : space w (pulled f E) ⟶ space w E :=
  (locus w (pulled f E)).restrict _ (ambBase w f E) fun hp => (locus_base w f E _).mpr hp

@[reassoc (attr := simp)]
lemma pullback_π : pullback w f E ≫ π w E = π w (pulled f E) ≫ f := rfl

lemma pullback_comp (g : Z ⟶ Y) :
    pullback w (g ≫ f) E = pullback w g (pulled f E) ≫ pullback w f E := rfl

lemma pullback_id : pullback w (𝟙 X) E = 𝟙 _ := rfl

lemma pullback_line :
    (line w E).pull (pullback w f E) = line w (pulled f E) := rfl

-- q and boundary pull back on the nose too (rfl, can be slow;
-- use pullback_line to compare bundles).

lemma isPullback : IsPullback (pullback w f E) (π w (pulled f E)) (π w E) f := by
  have h : IsPullback (ambBase w f E) (Grass.π _ _) (Grass.π _ _) f :=
    Grass.isPullback f (forms w E) 1
  refine Space.isPullback_of_app rfl ?_ ?_
  · intro A x y h₁ h₂
    exact Subtype.ext (h.app_ext (congrArg Subtype.val h₁) h₂)
  · intro A x y e
    obtain ⟨a,h₁,h₂⟩ := h.exists_app x.val y e
    exact ⟨⟨a,(locus_base w f E a).mp (h₁.symm ▸ x.property)⟩,Subtype.ext h₁,h₂⟩

end OAI.NumberTheory.Langlands.AG.WP
