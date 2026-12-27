module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.To
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SkipRep

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
open _root_.CategoryTheory CategoryTheory SharedCat Skip

universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
variable [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {x x' : P} {y y' : Q} {z : R}
variable {t t' : T} {u u' : U} {v : V}
variable {F : P ⥤ Q} [F.Additive] {τ : TMap T U}
variable {G : Q ⥤ R} [G.Additive] {σ : TMap U V} {ρ : TMap T V}
variable (S : Txn (Obj.change F) τ X Y) (D : Txn (Obj.change G) σ Y Z)
variable (E : Txn (Obj.change (F ⋙ G)) ρ X Z)

private lemma repIsoTo_skip (a : τ t = u) (p : RepAt X t x) (q : RepAt Y u y) :
    S.skip a ≫ₛ q.skip = p.skip ≫ₛ repSkip F (S.repIsoTo a p q).hom :=
  (p.skip_iff _ _).mp (S.rel_repIsoTo ..)

/-- Composition on representatives, given strict composition of base functors. -/
lemma repIsoTo_trans (e : E.Same (S.trans D))
    (a : τ t = u) (b : σ u = v) (c : ρ t = v)
    (p : RepAt X t x) (q : RepAt Y u y) (r : RepAt Z v z) :
    G.map (S.repIsoTo a p q).hom ≫ (D.repIsoTo b q r).hom =
      (E.repIsoTo c p r).hom := by
  apply (repSkip_inj (F ⋙ G)).mp
  refine p.tight.cancel rfl ?_
  have e₀ := S.skip_trans D a b
  have e₁ : E.skip c = S.skip a ≫ₛ D.skip b :=
    (e.skip c ((congrArg σ a).trans b)).trans e₀.symm
  refine (congrArg (p.skip ≫ₛ ·) (repSkip_seq F G (S.repIsoTo a p q).hom
    (D.repIsoTo b q r).hom).symm).trans ?_
  refine (Skip.reassoc (S.repIsoTo_skip a p q).symm _).trans ?_
  refine (congrArg (S.skip a ≫ₛ ·) (D.repIsoTo_skip b q r).symm).trans ?_
  exact (Skip.reassoc' e₁.symm _).trans (E.repIsoTo_skip c p r)

lemma repIsoTo_nat (a : τ t = u) (b : τ t' = u') (l : t ≤ t') (m : u ≤ u')
    (p : RepAt X t x) (q : RepAt Y u y)
    (p' : RepAt X t' x') (q' : RepAt Y u' y') :
    F.map (p.send p' ((Γ X).map (homOfLE l))) ≫ (S.repIsoTo b p' q').hom =
      (S.repIsoTo a p q).hom ≫ q.send q' ((Γ Y).map (homOfLE m)) := by
  have hp := ((p.rel_send p' ((Γ X).map (homOfLE l))).change F).comp
    (S.rel_repIsoTo b p' q')
  rw [S.naturalityTo a b l m] at hp
  exact hp.unique ((S.rel_repIsoTo a p q).comp (q.rel_send ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
