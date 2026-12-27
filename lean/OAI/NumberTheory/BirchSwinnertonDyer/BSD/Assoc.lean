module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt

/-!
# Associativity at a triple of twists
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory Limits Filter SharedCat

namespace SharedCat.BiAdd.Assoc

variable {A B C D E H : Type*} [Category* A] [Preadditive A]
  [Category* B] [Preadditive B]
  [Category* C] [Preadditive C]
  [Category* D] [Preadditive D]
  [Category* E] [Preadditive E]
  [Category* H] [Preadditive H]
variable {μ : BiAdd A B D}
variable {ν : BiAdd B C E}
variable {ξ : BiAdd D C H}
variable {ζ : BiAdd A E H}
variable {σ : μ.Assoc ν ξ ζ}
variable [HasVectors A]
variable [HasVectors B]
variable [HasVectors C]
variable [HasVectors D]
variable [HasVectors E]
variable [HasVectors H]
variable [Vec.Prod μ]
variable [Vec.Prod ν]
variable [Vec.Prod ξ]
variable [Vec.Prod ζ]

/-- Associator preserves products of unit vectors. -/
def Pointed (σ : μ.Assoc ν ξ ζ) : Prop :=
  (Vec.prod ξ (Vec.prod μ Vec.one Vec.one) Vec.one).ap (σ.app _ _ _).hom =
    Vec.prod ζ Vec.one (Vec.prod ν Vec.one Vec.one)

lemma Pointed.prod (h : σ.Pointed) {a : A} {b : B} {c : C}
    (u : Vec a) (v : Vec b) (w : Vec c) :
    (Vec.prod ξ (Vec.prod μ u v) w).ap (σ.app _ _ _).hom =
      Vec.prod ζ u (Vec.prod ν v w) := by
  rw [show u = Vec.one.ap u.hom by simp [Vec.ap_one],
    show v = Vec.one.ap v.hom by simp [Vec.ap_one],
    show w = Vec.one.ap w.hom by simp [Vec.ap_one]]
  rw [← Vec.prod_ap, ← Vec.prod_ap, ← Vec.ap_comp, σ.naturality,
    Vec.ap_comp, h, Vec.prod_ap, Vec.prod_ap]

end SharedCat.BiAdd.Assoc

namespace P2.Stack

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {M : Type*} [Finite M] [LinearOrder M]
  {L : Type*} [AddCommGroup L] [Preorder L] [IsOrderedAddMonoid L]
variable {N : Type*} [Finite N] [LinearOrder N]
  {R : Type*} [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]
variable {O : Type*} [Finite O] [LinearOrder O]
  {Λ : Type*} [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]
variable {τ : TMap₂ T U L}
variable {υ : TMap₂ U V R}
variable {δ : TMap₂ L V Λ}
variable {ε : TMap₂ T R Λ}
variable {A B C D E H : Type*} [Category* A] [Abelian A]
  [Category* B] [Abelian B]
  [Category* C] [Abelian C]
  [Category* D] [Abelian D]
  [Category* E] [Abelian E]
  [Category* H] [Abelian H]
variable {μ : BiAdd A B D}
variable {ν : BiAdd B C E}
variable {ξ : BiAdd D C H}
variable {ζ : BiAdd A E H}
variable {σ : μ.Assoc ν ξ ζ}
variable {X : Sh I T A}
variable {Y : Sh J U B}
variable {Z : Sh K V C}
variable {P : Sh M L D}
variable {Q : Sh N R E}
variable {W : Sh O Λ H}
variable {SL : Stack μ τ X Y P}
variable {SR : Stack ν υ Y Z Q}
variable {DL : Stack ξ δ P Z W}
variable {DR : Stack ζ ε X Q W}

/-- Associativity at one triple of sections. -/
structure AssocAt
    (SL : Stack μ τ X Y P)
    (SR : Stack ν υ Y Z Q)
    (DL : Stack ξ δ P Z W)
    (DR : Stack ζ ε X Q W)
    (σ : μ.Assoc ν ξ ζ) (x : T) (y : U) (z : V) : Prop where
  twist : δ (τ x y) z = ε x (υ y z)
  comm :
    ξ.map (SL.app x y).hom (𝟙 _) ≫ (DL.app (τ x y) z).hom ≫
        (Γ W).map (homOfLE twist.le) =
      (σ.app _ _ _).hom ≫ ζ.map (𝟙 _) (SR.app y z).hom ≫ (DR.app x (υ y z)).hom

attribute [reassoc] AssocAt.comm

variable [HasVectors A]
variable [HasVectors B]
variable [HasVectors C]
variable [HasVectors D]
variable [HasVectors E]
variable [HasVectors H]
variable [Vec.Prod μ]
variable [Vec.Prod ν]
variable [Vec.Prod ξ]
variable [Vec.Prod ζ]
variable [VectorSpan A]
variable [VectorSpan B]
variable [VectorSpan C]
variable [VectorSpan D]
variable [VectorSpan E]
variable [VectorSpan H]
variable [Vec.SpanProd μ]
variable [Vec.SpanProd ν]
variable [Vec.SpanProd ξ]
variable [Vec.SpanProd ζ]

variable {x : T} {y : U} {z : V}

lemma assocAt_pt (hp : σ.Pointed)
    (hx : Vec.Spanned ((Γ X).obj x)) (hy : Vec.Spanned ((Γ Y).obj y))
    (hz : Vec.Spanned ((Γ Z).obj z))
    (h : ∀ u v w,
      DL.pt (SL.pt ⟨x,u⟩ ⟨y,v⟩) ⟨z,w⟩ =
        DR.pt ⟨x,u⟩ (SR.pt ⟨y,v⟩ ⟨z,w⟩)) :
    SL.AssocAt SR DL DR σ x y z := by
  have tw : δ (τ x y) z = ε x (υ y z) := congrArg Pt.deg (h 0 0 0)
  refine ⟨tw, ?_⟩
  let sp := (hx.prod ((hy.prod hz ν).iso (SR.app y z)) ζ).iso (DR.app x (υ y z))
  apply ((hx.prod hy μ).prod hz ξ).ext sp.spanned
  rintro _ ⟨_,⟨u,-,v,-,rfl⟩,w,-,rfl⟩
  simp only [Vec.ap_comp, hp.prod, Vec.prod_ap, Vec.ap_id]
  exact (h u v w).le.choose_spec

end P2.Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
