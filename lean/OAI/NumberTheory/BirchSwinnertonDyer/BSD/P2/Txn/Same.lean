module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn

/-!
# Strict transaction identities

A convenient heterogeneous equality predicate for transactions. Compared to
`Agrees` this is more restrictive: underlying functors must be strictly equal
(not necessarily definitionally).
-/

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

variable {F F' F'' : C ⥤ D} {G G' : D ⥤ E}
variable {τ τ' τ'' : TMap T U} {σ σ' : TMap U V}
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

/-- Strict identity. -/
inductive Same (S : Txn F τ X Y) :
    {F' : C ⥤ D} → {τ' : TMap T U} → Txn F' τ' X Y → Prop where
  | refl : Same S S

namespace Same
variable {S : Txn F τ X Y} {S' : Txn F' τ' X Y} {S'' : Txn F'' τ'' X Y}

lemma functor (h : S.Same S') : F = F' := by cases h; rfl

lemma tm (h : S.Same S') : τ = τ' := by cases h; rfl

lemma eq {R : Txn F τ X Y} (h : S.Same R) : S = R := by cases h; rfl

lemma of_eq {R : Txn F τ X Y} (h : S = R) : S.Same R := by cases h; constructor

lemma symm (h : S.Same S') : S'.Same S := by cases h; constructor

lemma trans (h : S.Same S') (k : S'.Same S'') : S.Same S'' := by cases h; exact k

lemma agrees (h : S.Same S') :
    S.Agrees S' (eqToHom h.functor) (fun x => (congrArg (fun t : TMap T U => t x) h.tm).le) := by
  cases h
  intro x
  simp

lemma of_agrees (e : F = F') (t : τ = τ')
    (h : S.Agrees S' (eqToHom e) (fun x => (congrArg (fun t : TMap T U => t x) t).le)) :
    S.Same S' := by
  subst F' τ'
  apply of_eq
  ext x
  simpa using (h x).symm

lemma change (S : Txn F τ X Y) (e : F = F') :
    S.Same (S.changeF (eqToIso e)) := by
  subst F'
  apply of_eq
  ext x
  exact (Category.id_comp _).symm

variable {R : Txn G σ Y Z} {R' : Txn G' σ' Y Z}

lemma seq (h : S.Same S') (k : R.Same R') :
    (S.trans R).Same (S'.trans R') := by cases h; cases k; constructor

lemma pre (h : R.Same R') (S : Txn F τ X Y) : (S.trans R).Same (S.trans R') :=
  Same.seq .refl h

lemma post (h : S.Same S') (R : Txn G σ Y Z) : (S.trans R).Same (S'.trans R) :=
  h.seq .refl

set_option backward.isDefEq.respectTransparency false in
lemma cancel (S : Txn F τ X Y) (hs : Function.Surjective τ)
    (g : G = G') (h : (S.trans R).Same (S.trans R')) :
    R.Same R' := by
  subst G'
  have t : σ = σ' := TMap.ext fun y => by
    obtain ⟨x,rfl⟩ := hs y
    exact congrArg (fun a : TMap T V => a x) h.tm
  subst σ'
  apply of_eq
  ext y
  obtain ⟨x,rfl⟩ := hs y
  apply (cancel_epi (G.map (S.app x).hom)).mp
  exact congrArg (fun s : Txn _ _ _ _ => (s.app x).hom) h.eq

variable {L : Type*} [Finite L] [LinearOrder L]
variable {W : Type*} [AddCommGroup W] [Preorder W] [IsOrderedAddMonoid W]
variable {B : Type*} [Category* B] [Abelian B] {H : E ⥤ B}
variable {ρ : TMap V W} {A : Sh L W B}

lemma id_seq (S : Txn F τ X Y) : ((Txn.id X).trans S).Same S := by
  apply of_eq
  ext x
  exact (congrArg (· ≫ (S.app x).hom) (F.map_id _)).trans (Category.id_comp _)

lemma seq_id (S : Txn F τ X Y) : (S.trans (Txn.id Y)).Same S := by
  apply of_eq
  ext x
  exact Category.comp_id _

lemma assoc (S : Txn F τ X Y) (R : Txn G σ Y Z) (P : Txn H ρ Z A) :
    ((S.trans R).trans P).Same (S.trans (R.trans P)) := by
  apply of_eq
  ext x
  exact H.map_comp_assoc (G.map (S.app x).hom) (R.app (τ x)).hom _

end Same
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
