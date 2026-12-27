module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High

/-!
# Rebasing criterion at high twists and after a quotient
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter BSD.SharedCat

namespace BSD.SharedCat.BiAdd

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]

lemma map_isSplitEpi (μ : BiAdd C D E) {x x' : C} {y y' : D}
    (f : x ⟶ x') (g : y ⟶ y') [IsSplitEpi f] [IsSplitEpi g] :
    IsSplitEpi (μ.map f g) :=
  ⟨⟨⟨μ.map (section_ f) (section_ g), by simp [μ.comp_map]⟩⟩⟩

end BSD.SharedCat.BiAdd

namespace BSD.P2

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
variable {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
  {r : RayData I A T}
variable {B : Type} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
  {s : RayData J B U}
variable {H : Type} [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H] [IsDirectedOrder H]
  {t : RayData K H V}


namespace Txn

variable {F : C ⥤ D} {G : C' ⥤ D'} {sq : i ⋙ G ≅ F ⋙ j} {τ σ : TMap T U}
variable {S : Txn F τ X Y} {S' : Txn G τ X' Y'}
variable {R : Txn F σ X₁ Y₁} {R' : Txn G σ X₁' Y₁'}


set_option backward.isDefEq.respectTransparency false in
lemma square_high (rays : τ.Rays r s) (hy : s.IsWeak Y')
    (h : ∀ᶠ x in r.high, G.map (p.app x).hom ≫ (S'.app x).hom =
      sq.hom.app _ ≫ j.map (S.app x).hom ≫ (q.app (τ x)).hom) :
    S.Square S' p q sq := by
  suffices S' = S.rebase p q sq S'.can_transfer by rw [this]; exact square_rebase ..
  apply ext_high hy rays
  filter_upwards [h] with x hx
  ext : 1
  erw [← cancel_epi (G.map (p.app x).hom), rebase_app]
  exact hx

set_option backward.isDefEq.respectTransparency false in
lemma Square.descend (rays : τ.Rays r s) (hy : s.IsWeak Y₁')
    {R : Txn F τ X₁ Y₁} {R' : Txn G τ X₁' Y₁'}
    {f : X ⟶ X₁} {f' : X' ⟶ X₁'} {g : Y ⟶ Y₁} {g' : Y' ⟶ Y₁'}
    (a : S.Square S' p q sq) (h : S.NatRel R f g) (h' : S'.NatRel R' f' g')
    (hf : p.NatRel p₁ f f') (hg : q.NatRel q₁ g g')
    (epi : ∀ᶠ x in r.high, IsSplitEpi ((Γmap f).app x)) :
    R.Square R' p₁ q₁ sq := by
  apply square_high rays hy
  filter_upwards [epi] with x hx
  erw [← cancel_epi (G.map (i.map ((Γmap f).app x))), ← G.map_comp_assoc, hf.comm,
    G.map_comp_assoc, h'.comm, a.comm_assoc, ← Functor.comp_map, sq.hom.naturality_assoc,
    Functor.comp_map, ← j.map_comp_assoc, h.comm, j.map_comp_assoc, hg.comm]
  rfl

end Txn

namespace Stack

variable {μ : BiAdd C D E} {ν : BiAdd C' D' E'}
variable {sq : μ.Compare ν i j ℓ} {τ σ : TMap₂ T U V}
variable {S : Stack μ τ X Y Z} {S' : Stack ν τ X' Y' Z'}
variable {R : Stack μ σ X₁ Y₁ Z₁} {R' : Stack ν σ X₁' Y₁' Z₁'}


set_option backward.isDefEq.respectTransparency false in
lemma square_high
    (rl : ∀ x, (τ.left x).Rays s t) (rr : ∀ y, (τ.right y).Rays r t)
    (hz : t.IsWeak Z')
    (h : ∀ᶠ x in r.high, ∀ᶠ y in s.high,
      ν.map (p.app x).hom (q.app y).hom ≫ (S'.app x y).hom =
      (sq.app _ _).hom ≫ ℓ.map (S.app x y).hom ≫ (w.app (τ x y)).hom) :
    S.Square S' p q w sq := by
  suffices S' = S.rebase p q w sq S'.can_transfer by rw [this]; exact square_rebase ..
  apply ext_high hz rl rr
  filter_upwards [h] with x hx
  filter_upwards [hx] with y hy
  ext : 1
  erw [← cancel_epi (ν.iso (p.app x) (q.app y)).hom, BiAdd.iso_hom, rebase_app]
  exact hy

set_option backward.isDefEq.respectTransparency false in
lemma Square.descend
    (rl : ∀ x, (τ.left x).Rays s t) (rr : ∀ y, (τ.right y).Rays r t)
    (hz : t.IsWeak Z₁')
    {R : Stack μ τ X₁ Y₁ Z₁} {R' : Stack ν τ X₁' Y₁' Z₁'}
    {f : X ⟶ X₁} {f' : X' ⟶ X₁'} {g : Y ⟶ Y₁} {g' : Y' ⟶ Y₁'}
    {k : Z ⟶ Z₁} {k' : Z' ⟶ Z₁'}
    (a : S.Square S' p q w sq) (h : S.NatRel R f g k) (h' : S'.NatRel R' f' g' k')
    (hf : p.NatRel p₁ f f') (hg : q.NatRel q₁ g g') (hk : w.NatRel w₁ k k')
    (epif : ∀ᶠ x in r.high, IsSplitEpi ((Γmap f).app x))
    (epig : ∀ᶠ y in s.high, IsSplitEpi ((Γmap g).app y)) :
    R.Square R' p₁ q₁ w₁ sq := by
  apply square_high rl rr hz
  filter_upwards [epif] with x hx
  filter_upwards [epig] with y hy
  have := ν.map_isSplitEpi (i.map ((Γmap f).app x)) (j.map ((Γmap g).app y))
  erw [← cancel_epi (ν.map (i.map ((Γmap f).app x)) (j.map ((Γmap g).app y))),
    ν.comp_map_assoc, hf.comm, hg.comm, ← ν.comp_map_assoc, h'.comm, a.comm_assoc,
    sq.naturality_assoc, ← ℓ.map_comp_assoc, h.comm, ℓ.map_comp_assoc, hk.comm]
  rfl

end Stack
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
