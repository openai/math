module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRebase

/-!
# The rebasing condition
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {J : Type*} [Finite J] [LinearOrder J]
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {K : Type*} [Finite K] [LinearOrder K]
  {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Abelian C]
  [Category* D] [Abelian D]
  [Category* E] [Abelian E]
variable {X X₁ X₂ : Sh I T C}
variable {Y Y₁ Y₂ : Sh J U D}
variable {Z Z₁ Z₂ : Sh K V E}
variable {C' D' E' : Type*} [Category* C'] [Abelian C']
  [Category* D'] [Abelian D']
  [Category* E'] [Abelian E']
variable {X' X₁' : Sh I T C'}
variable {Y' Y₁' : Sh J U D'}
variable {Z' Z₁' : Sh K V E'}

variable {i : C ⥤ C'} {j : D ⥤ D'} {ℓ : E ⥤ E'}
variable {p : Txn i (TMap.id T) X X'} {q : Txn j (TMap.id U) Y Y'}
variable {w : Txn ℓ (TMap.id V) Z Z'}
variable {p₁ : Txn i (TMap.id T) X₁ X₁'} {q₁ : Txn j (TMap.id U) Y₁ Y₁'}
variable {w₁ : Txn ℓ (TMap.id V) Z₁ Z₁'}
variable {d : T} {e : U} {c : V}
variable {f : Sat X X₁ d} {g : Sat Y Y₁ e} {k : Sat Z Z₁ c}
variable {f' : Sat X' X₁' d} {g' : Sat Y' Y₁' e} {k' : Sat Z' Z₁' c}


namespace Txn

variable {F : C ⥤ D} {G : C' ⥤ D'} {sq : i ⋙ G ≅ F ⋙ j} {τ σ : TMap T U}
variable {S : Txn F τ X Y} {S' : Txn G τ X' Y'}
variable {R : Txn F σ X₁ Y₁} {R' : Txn G σ X₁' Y₁'}


/-- Compatibility across vertical change of coefficients. -/
structure Square (S : Txn F τ X Y) (S' : Txn G τ X' Y')
    (p : Txn i (TMap.id T) X X') (q : Txn j (TMap.id U) Y Y')
    (sq : i ⋙ G ≅ F ⋙ j) : Prop where
  comm (x : T) : G.map (p.app x).hom ≫ (S'.app x).hom =
    sq.hom.app _ ≫ j.map (S.app x).hom ≫ (q.app (τ x)).hom

set_option backward.isDefEq.respectTransparency false in
attribute [reassoc] Square.comm

lemma square_rebase (S : Txn F τ X Y)
    (p : Txn i (TMap.id T) X X') (q : Txn j (TMap.id U) Y Y')
    (sq : i ⋙ G ≅ F ⋙ j) (h : Transfers τ X' Y') :
    S.Square (S.rebase p q sq h) p q sq := ⟨S.rebase_app p q sq h⟩

lemma can_transfer (S : Txn F τ X Y) : Transfers τ X Y :=
  fun _ => S.conc

set_option backward.isDefEq.respectTransparency false in
lemma Square.eq_rebase (a : S.Square S' p q sq) :
    S' = S.rebase p q sq S'.can_transfer := by
  apply ext
  intro x
  ext : 1
  erw [← cancel_epi (G.map (p.app x).hom), a.comm, rebase_app]

lemma Square.rel (a : S.Square S' p q sq) (b : R.Square R' p₁ q₁ sq)
    (h : S.Rel R f g) (hf : p.Rel p₁ f f') (hg : q.Rel q₁ g g') :
    S'.Rel R' f' g' := by
  rw [a.eq_rebase, b.eq_rebase]
  exact h.rebase hf hg

lemma Square.natRel {R : Txn F τ X₁ Y₁} {R' : Txn G τ X₁' Y₁'}
    {f : X ⟶ X₁} {f' : X' ⟶ X₁'} {g : Y ⟶ Y₁} {g' : Y' ⟶ Y₁'}
    (a : S.Square S' p q sq) (b : R.Square R' p₁ q₁ sq)
    (h : S.NatRel R f g) (hf : p.NatRel p₁ f f') (hg : q.NatRel q₁ g g') :
    S'.NatRel R' f' g' :=
  rel_ofNat.mp (a.rel b h.ofNat hf.ofNat hg.ofNat)

end Txn

namespace Stack

variable {μ : BiAdd C D E} {ν : BiAdd C' D' E'}
variable {sq : μ.Compare ν i j ℓ} {τ σ : TMap₂ T U V}
variable {S : Stack μ τ X Y Z} {S' : Stack ν τ X' Y' Z'}
variable {R : Stack μ σ X₁ Y₁ Z₁} {R' : Stack ν σ X₁' Y₁' Z₁'}


/-- Compatibility across vertical change of coefficients. -/
structure Square (S : Stack μ τ X Y Z) (S' : Stack ν τ X' Y' Z')
    (p : Txn i (TMap.id T) X X') (q : Txn j (TMap.id U) Y Y')
    (w : Txn ℓ (TMap.id V) Z Z') (sq : μ.Compare ν i j ℓ) : Prop where
  comm (x : T) (y : U) : ν.map (p.app x).hom (q.app y).hom ≫ (S'.app x y).hom =
    (sq.app _ _).hom ≫ ℓ.map (S.app x y).hom ≫ (w.app (τ x y)).hom

set_option backward.isDefEq.respectTransparency false in
attribute [reassoc] Square.comm

lemma square_rebase (S : Stack μ τ X Y Z)
    (p : Txn i (TMap.id T) X X') (q : Txn j (TMap.id U) Y Y')
    (w : Txn ℓ (TMap.id V) Z Z') (sq : μ.Compare ν i j ℓ)
    (h : Transfers τ X' Y' Z') :
    S.Square (S.rebase p q w sq h) p q w sq := ⟨S.rebase_app p q w sq h⟩

lemma can_transfer (S : Stack μ τ X Y Z) : Transfers τ X Y Z :=
  fun _ _ => S.conc

set_option backward.isDefEq.respectTransparency false in
lemma Square.eq_rebase (a : S.Square S' p q w sq) :
    S' = S.rebase p q w sq S'.can_transfer := by
  apply ext
  intro x y
  ext : 1
  erw [← cancel_epi (ν.iso (p.app x) (q.app y)).hom, BiAdd.iso_hom,
    a.comm, rebase_app]

set_option backward.isDefEq.respectTransparency false in
lemma Square.rel (a : S.Square S' p q w sq) (b : R.Square R' p₁ q₁ w₁ sq)
    (h : S.Rel R f g k) (hf : p.Rel p₁ f f') (hg : q.Rel q₁ g g') (hk : w.Rel w₁ k k') :
    S'.Rel R' f' g' k' := by
  refine ⟨h.fee, fun x x₁ y y₁ hx hy => ?_⟩
  erw [← cancel_epi (ν.iso (p.app x) (q.app y)).hom, BiAdd.iso_hom, a.comm_assoc,
    ν.comp_map_assoc, ← hf.comm x x₁ hx, ← hg.comm y y₁ hy, ← ν.comp_map_assoc,
    b.comm, sq.naturality_assoc, ← ℓ.map_comp_assoc, h.comm, ℓ.map_comp_assoc, hk.comm]
  rfl

lemma Square.natRel {R : Stack μ τ X₁ Y₁ Z₁} {R' : Stack ν τ X₁' Y₁' Z₁'}
    {f : X ⟶ X₁} {f' : X' ⟶ X₁'} {g : Y ⟶ Y₁} {g' : Y' ⟶ Y₁'}
    {k : Z ⟶ Z₁} {k' : Z' ⟶ Z₁'}
    (a : S.Square S' p q w sq) (b : R.Square R' p₁ q₁ w₁ sq)
    (h : S.NatRel R f g k) (hf : p.NatRel p₁ f f') (hg : q.NatRel q₁ g g')
    (hk : w.NatRel w₁ k k') :
    S'.NatRel R' f' g' k' :=
  rel_ofNat.mp (a.rel b h.ofNat hf.ofNat hg.ofNat hk.ofNat)

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
