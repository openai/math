module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Same

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn

open CategoryTheory SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]


variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
variable {τ : TMap T U} {σ : TMap T U}
variable {X X' : Sh I T C} {Y Y' : Sh J T D} {Z Z' : Sh K U E}

variable {S : Txn F (.id _) X Y} {S' : Txn F (.id _) X' Y'}
variable {R : Txn G τ Y Z} {R' : Txn G τ Y' Z'}
variable {P : Txn H σ X Z} {P' : Txn H σ X' Z'}

variable {d : T} {e : U}
variable {f : Sat X X' d} {g : Sat Y Y' d} {k : Sat Z Z' e}

lemma Rel.through (hf : S.Rel S' f g)
    (h : (S.trans R).Same P) (h' : (S'.trans R').Same P')
    (t : P.Rel P' f k) :
    R.Rel R' g k := by
  cases h
  obtain rfl := h'.eq
  refine ⟨t.fee, fun x y u => ?_⟩
  apply (cancel_epi (G.map (S.app x).hom)).mp
  erw [← G.map_comp_assoc, ← hf.comm x y u, G.map_comp_assoc, ← Category.assoc (G.map (S.app x).hom)]
  exact t.comm x y u


variable {X₁ X₂ : Sh I T C} {Z₁ Z₂ : Sh K U E}
variable {P₁ : Txn H σ X₁ Z₁} {P₂ : Txn H σ X₂ Z₂}

lemma NatRel.pasteComp
    {a : X ⟶ X₁} {a' : Z ⟶ Z₁} {b : X₁ ⟶ X₂} {b' : Z₁ ⟶ Z₂}
    (ha : P.NatRel P₁ a a') (hb : P₁.NatRel P₂ b b') :
    P.NatRel P₂ (a ≫ b) (a' ≫ b') := by
  rw [← rel_ofNat, Sat.ofNat_comp, Sat.ofNat_comp]
  exact ((rel_ofNat.mpr ha).comp (rel_ofNat.mpr hb)).relax _ _ (.zero _)

lemma Rel.trimRight {r : Sat X X₁ d} {b : Sat Z Z₁ e} (h : P.Rel P₁ r b)
    {e' : U} (he : e ≤ e') (hk : e' ≤ σ.lin d) :
    P.Rel P₁ r (b.relax he) := by
  simpa only [Sat.relax_refl] using h.relax le_rfl he (fee_iff.mpr hk)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
