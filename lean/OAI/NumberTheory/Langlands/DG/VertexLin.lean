module

public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
public import OAI.NumberTheory.Langlands.DG.Lin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory Limits Module

universe u

/-!
Evaluation adjunction on finite-hom linear sources.
-/

variable (A : Type) [Category.{0} A] [Preadditive A] [Linear ℚ A]

namespace lin

def Proper : Prop := ∀ a b : A, Module.Finite ℚ (a ⟶ b)

structure Direct : Prop where
  proper : Proper A
  fin : _root_.Finite A
  endos (a : A) : Function.Bijective (fun r : ℚ => r • 𝟙 a)
  rank : ∃ r : A → ℕ, ∀ a b, a ≠ b → r b ≤ r a → Subsingleton (a ⟶ b)

variable {A} {D : DGCat}

/-- Pointwise free: the element η exhibits every vertex as a copower. -/
def Free (F : Enh (lin A) D) (i : A) (X : D.Obj) (η : X ⟶ F.ob i) : Prop :=
  ∀ (j : A) {α : Type} (b : Basis α ℚ (i ⟶ j)) (Z : D.Obj),
    Function.Bijective (fun f : F.ob j ⟶ Z => fun a => η ≫ F.h.map ((ι A).map (b a)) ≫ f)

/-- Pointwise cofree. -/
def Cofree (F : Enh (lin A) D) (i : A) (X : D.Obj) (ε : F.ob i ⟶ X) : Prop :=
  ∀ (j : A) {α : Type} (b : Basis α ℚ (j ⟶ i)) (Z : D.Obj),
    Function.Bijective (fun f : Z ⟶ F.ob j => fun a => f ≫ F.h.map ((ι A).map (b a)) ≫ ε)

end lin


/-- Vertex Kan extension principle (background, proof elsewhere). -/
class VertexLaw : Prop where
  exists_free {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
    (h : lin.Proper A) {D : DGCat.{u}} [Stable D] (i : A) (X : D.Obj) :
    ∃ F : Enh (lin A) D, ∃ η, lin.Free F i X η
  bijective {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
    (h : lin.Proper A) {D : DGCat.{u}} [Stable D]
    {F : Enh (lin A) D} {i X η} (free : lin.Free F i X η)
    (G : Enh (lin A) D) :
    Function.Bijective (fun α : F ⟶ G => η ≫ atV α i)
  exists_cofree {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
    (h : lin.Proper A) {D : DGCat.{u}} [Stable D] (i : A) (X : D.Obj) :
    ∃ F : Enh (lin A) D, ∃ ε, lin.Cofree F i X ε
  bijective_cofree {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
    (h : lin.Proper A) {D : DGCat.{u}} [Stable D]
    {F : Enh (lin A) D} {i X ε} (free : lin.Cofree F i X ε)
    (G : Enh (lin A) D) :
    Function.Bijective (fun α : G ⟶ F => atV α i ≫ ε)

namespace lin

variable {A} {D : DGCat} {F : Enh (lin A) D} {i : A} {X} {η : X ⟶ F.ob i}



theorem Free.zero (t : Free F i X η) {j : A} (h : Subsingleton (i ⟶ j)) : IsZero (F.ob j) :=
  (IsZero.iff_id_eq_zero _).mpr
    ((t j (α := Empty) (Basis.empty _) _).injective (funext fun a => a.elim))

theorem basis_i {i : A} (h : Function.Bijective (fun r : ℚ => r • 𝟙 i)) : ∃ b : Basis Unit ℚ (i ⟶ i), b () = 𝟙 i :=
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ _ (𝟙 i)) h
  ⟨(Basis.singleton Unit ℚ).map e, by
    rw [Basis.map_apply,Basis.singleton_apply]
    exact one_smul ℚ _⟩

theorem Free.isIso_of (t : Free F i X η) (h : Function.Bijective (fun r : ℚ => r • 𝟙 i)) : IsIso η := by
  obtain ⟨b,e⟩ := basis_i h
  obtain ⟨f,hf⟩ := (t i b X).surjective (fun _ => 𝟙 X)
  have k := congrFun hf ()
  dsimp only at k
  erw [e,(ι A).map_id,F.h.map_id,Category.id_comp] at k
  refine ⟨⟨f,k,(t i b _).injective (funext fun () => ?_)⟩⟩
  erw [e,(ι A).map_id,F.h.map_id,Category.id_comp,Category.id_comp,
    ← Category.assoc,k,Category.id_comp,Category.comp_id]



theorem Free.isIso (t : Free F i X η) (h : Direct A) : IsIso η :=
  t.isIso_of (h.endos i)

variable {ε : F.ob i ⟶ X}

theorem Cofree.zero (t : Cofree F i X ε) {j : A} (h : Subsingleton (j ⟶ i)) : IsZero (F.ob j) :=
  (IsZero.iff_id_eq_zero _).mpr
    ((t j (α := Empty) (Basis.empty _) _).injective (funext fun a => a.elim))

theorem Cofree.isIso_of (t : Cofree F i X ε) (h : Function.Bijective (fun r : ℚ => r • 𝟙 i)) : IsIso ε := by
  obtain ⟨b,e⟩ := basis_i h
  obtain ⟨f,hf⟩ := (t i b X).surjective (fun _ => 𝟙 X)
  have k := congrFun hf ()
  dsimp only at k
  erw [e,(ι A).map_id,F.h.map_id,Category.id_comp] at k
  refine ⟨⟨f,(t i b _).injective (funext fun () => ?_),k⟩⟩
  erw [e,(ι A).map_id,F.h.map_id,Category.id_comp,
    Category.assoc,k,Category.comp_id,Category.id_comp]

theorem Cofree.isIso (t : Cofree F i X ε) (h : Direct A) : IsIso ε :=
  t.isIso_of (h.endos i)

end lin
end OAI.NumberTheory.Langlands.DG
