module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Skip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.FrameRepVec

/-!
# Appending the parabolic adjustment to a transaction or stack

`appTo` and `repIsoTo`: when we want the output twist to be written as
something else, though equal to the result of the TMap.
-/

set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {t t' : T} {u u' : U} {v v' : V}

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

namespace Txn
variable {F : C ⥤ D} {τ : TMap T U}
variable (S : Txn F τ X Y)

@[reassoc]
lemma naturalityTo (e : τ t = u) (e' : τ t' = u')
    (h : t ≤ t') (k : u ≤ u') :
    F.map ((Γ X).map (homOfLE h)) ≫ (S.appTo e').hom =
      (S.appTo e).hom ≫ (Γ Y).map (homOfLE k) := by
  cases e; cases e'; simpa using S.naturality h

end Txn

namespace Stack
variable {μ : BiAdd C D E} {τ : TMap₂ T U V}
variable (S : Stack μ τ X Y Z)

def appTo (e : τ t u = v) :
    μ.obj ((Γ X).obj t) ((Γ Y).obj u) ≅ (Γ Z).obj v :=
  S.app t u ≪≫ (Γ Z).mapIso (eqToIso e)

lemma appTo_hom (e : τ t u = v) :
    (S.appTo e).hom = (S.app t u).hom ≫ (Γ Z).map (eqToHom e) := rfl

@[simp] lemma appTo_rfl : S.appTo (t := t) (u := u) rfl = S.app t u := by
  ext; simp [appTo_hom]

@[reassoc]
lemma naturalityTo (e : τ t u = v) (e' : τ t' u' = v')
    (h : t ≤ t') (k : u ≤ u') (l : v ≤ v') :
    μ.map ((Γ X).map (homOfLE h)) ((Γ Y).map (homOfLE k)) ≫ (S.appTo e').hom =
      (S.appTo e).hom ≫ (Γ Z).map (homOfLE l) := by
  cases e; cases e'; simpa using S.naturality h k

end Stack
end

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
variable [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {x : P} {y : Q} {z : R}

namespace Txn
variable {F : P ⥤ Q} [F.Additive] {τ : TMap T U}
variable (S : Txn (Obj.change F) τ X Y)
variable (e : τ t = u)
variable (r : RepAt X t x) (s : RepAt Y u y)

def repIsoTo (e : τ t = u)
    (r : RepAt X t x) (s : RepAt Y u y) : F.obj x ≅ y :=
  (r.change F).sendIso s (S.appTo e)

lemma rel_repIsoTo : (r.change F).Rel s (S.appTo e).hom (S.repIsoTo e r s).hom :=
  RepBy.rel_send ..

@[simp] lemma repIsoTo_rfl (s : RepAt Y (τ t) y) :
    S.repIsoTo rfl r s = S.repIso r s := by simp [repIsoTo, repIso]

variable [HasVectors P] [HasVectors Q] [Vec.Push F]

lemma repIsoTo_vec {a b} {va : Vec x} {vb : Vec y}
    (ha : r.RelVec a va) (hb : s.RelVec b vb)
    (h : S.pt ⟨t,a⟩ = ⟨u,b⟩) :
    (Vec.push F va).ap (S.repIsoTo e r s).hom = vb := by
  apply ((ha.push F).ap (S.rel_repIsoTo e r s)).unique
  rw [appTo_hom, Vec.ap_comp]
  convert hb using 1
  exact Pt.val_ap_of_le h.le

lemma repIsoTo_unit {r : RepAt X t (vunit _)} {s : RepAt Y u (vunit _)} {a b}
    (ha : r.RelVec a Vec.one) (hb : s.RelVec b Vec.one)
    (h : S.pt ⟨t,a⟩ = ⟨u,b⟩) :
    S.repIsoTo e r s = (Vec.pushIso F).symm := by
  apply Iso.ext
  have d := S.repIsoTo_vec e r s ha hb h
  rw [Vec.push_one] at d
  rw [← cancel_epi (Vec.pushIso F).hom, Iso.symm_hom, Iso.hom_inv_id]
  exact congrArg Vec.hom d

end Txn

namespace Stack
variable {μ : BiAdd P Q R} {τ : TMap₂ T U V}
variable (S : Stack μ.day τ X Y Z)
variable (e : τ t u = v)
variable (r : RepAt X t x) (s : RepAt Y u y) (q : RepAt Z v z)

def repIsoTo (e : τ t u = v)
    (r : RepAt X t x) (s : RepAt Y u y) (q : RepAt Z v z) : μ.obj x y ≅ z :=
  (r.day s μ).sendIso q (S.appTo e)

lemma rel_repIsoTo : (r.day s μ).Rel q (S.appTo e).hom (S.repIsoTo e r s q).hom :=
  RepBy.rel_send ..

@[simp] lemma repIsoTo_rfl (q : RepAt Z (τ t u) z) :
    S.repIsoTo rfl r s q = S.repIso r s q := by simp [repIsoTo, repIso]

variable [HasVectors P] [HasVectors Q] [HasVectors R] [Vec.Prod μ]

lemma repIsoTo_vec {a b c} {va : Vec x} {vb : Vec y} {vc : Vec z}
    (ha : r.RelVec a va) (hb : s.RelVec b vb) (hc : q.RelVec c vc)
    (h : S.pt ⟨t,a⟩ ⟨u,b⟩ = ⟨v,c⟩) :
    (Vec.prod μ va vb).ap (S.repIsoTo e r s q).hom = vc := by
  apply ((ha.prod μ hb).ap (S.rel_repIsoTo e r s q)).unique
  rw [appTo_hom, Vec.ap_comp]
  convert hc using 1
  exact Pt.val_ap_of_le h.le

lemma repIsoTo_unit {r : RepAt X t (vunit _)} {s : RepAt Y u (vunit _)}
    {q : RepAt Z v (vunit _)} {a b c}
    (ha : r.RelVec a Vec.one) (hb : s.RelVec b Vec.one) (hc : q.RelVec c Vec.one)
    (h : S.pt ⟨t,a⟩ ⟨u,b⟩ = ⟨v,c⟩) :
    S.repIsoTo e r s q = (Vec.prodIso μ).symm := by
  apply Iso.ext
  have d := S.repIsoTo_vec e r s q ha hb hc h
  rw [Vec.prod_one_one] at d
  rw [← cancel_epi (Vec.prodIso μ).hom, Iso.symm_hom, Iso.hom_inv_id]
  exact congrArg Vec.hom d

end Stack

namespace RepBy
variable {F : P ⥤ Q} [F.Additive] {τ : TMap T U}
variable (S : Txn (Obj.change F) τ X Y)
variable [HasVectors P] [HasVectors Q] [Vec.Push F]

lemma unit_viaTxn (r : RepAt X t (vunit _)) {a} (ha : r.RelVec a Vec.one) :
    ((r.viaTxn S).post (Vec.pushIso F).symm).RelVec (S.pt ⟨t,a⟩).val Vec.one := by
  have d := ((ha.push F).ap (r.rel_viaTxn S)).ap ((r.viaTxn S).rel_post (Vec.pushIso F).symm)
  have e : (Vec.push F Vec.one).ap (Vec.pushIso F).symm.hom = Vec.one :=
    Vec.ext (by simp [Vec.push_one])
  rw [Vec.ap_id,Vec.ap_id,e] at d
  exact d

end RepBy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
