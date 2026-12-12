module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MatrixCost
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Infinitesimal

/-! Determinant cost estimates. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K] [Readout V K]
variable {p q : V → Prop} {i : Type} [Fintype i] [DecidableEq i]

variable (q K) in
def tunnel [Alcove q] : Subring K where
  carrier := {x | Holds q x}
  zero_mem' := Holds.zero
  one_mem' := Holds.one
  add_mem' := Holds.add
  neg_mem' := Holds.neg
  mul_mem' := Holds.mul

variable (q p K) in
def tunnelPair [Alcove q] [AddCut p] [MulTo p q p] : Subring (K × K) where
  carrier := {x | Holds q x.1 ∧ Holds q x.2 ∧ Holds p (x.1-x.2)}
  zero_mem' := ⟨.zero, .zero, by simp only [Prod.fst_zero,Prod.snd_zero,sub_self]; exact Holds.zero⟩
  one_mem' := ⟨.one, .one, by simp only [Prod.fst_one,Prod.snd_one,sub_self]; exact Holds.zero⟩
  add_mem' := fun a b => ⟨a.1.add b.1, a.2.1.add b.2.1, by
    rw [Prod.fst_add,Prod.snd_add,add_sub_add_comm]
    exact a.2.2.add b.2.2⟩
  neg_mem' := fun a => ⟨a.1.neg,a.2.1.neg,by
    rw [Prod.fst_neg,Prod.snd_neg, ← neg_sub']
    exact a.2.2.neg⟩

  mul_mem' := fun {x y} a b => ⟨a.1.mul b.1,a.2.1.mul b.2.1,by
    rw [Prod.fst_mul,Prod.snd_mul,show _-x.2*y.2 = (x.1-x.2)*y.1 + x.2*(y.1-y.2) by
      rw [sub_mul,mul_sub,sub_add_sub_cancel]]
    exact (a.2.2.mul b.1).add (a.2.1.mul' b.2.2)⟩

namespace MaxEntry

variable [Alcove q] {A B : Matrix i i K}

lemma det (a : MaxEntry q A) : Holds q A.det := by
  let X : Matrix i i (tunnel K q) := of fun r s => ⟨_,a r s⟩
  have e : (tunnel K q).subtype X.det = A.det := RingHom.map_det ..
  rw [← e]; exact X.det.2

lemma adjugate (a : MaxEntry q A) : MaxEntry q A.adjugate := by
  let X : Matrix i i (tunnel K q) := of fun r s => ⟨_,a r s⟩
  have e : X.adjugate.map (tunnel K q).subtype = A.adjugate := RingHom.map_adjugate ..
  rw [← e]; exact fun r s => (X.adjugate r s).2

lemma inv (a : MaxEntry q A) (h : Holds q A.det⁻¹) : MaxEntry q A⁻¹ := by
  rw [inv_def,Ring.inverse_eq_inv]
  exact a.adjugate.smul h

lemma det_near [AddCut p] [MulTo p q p]
    (a : MaxEntry q A) (b : MaxEntry q B) (d : MaxEntry p (A-B)) :
    Holds p (A.det - B.det) := by
  let R := tunnelPair K p q
  let X : Matrix i i R := of fun r s => ⟨(A r s, B r s), a r s, b r s, d r s⟩
  have e : ((RingHom.fst K K).comp R.subtype) X.det = A.det := RingHom.map_det ..
  have f : ((RingHom.snd K K).comp R.subtype) X.det = B.det := RingHom.map_det ..
  rw [←e,←f]
  exact X.det.2.2.2

lemma mist_one_det (d : MaxEntry (Mist q) (A-1)) : Holds (Mist q) (A.det-1) := by
  have a : MaxEntry q A := by
    simpa using (d.relax Mist.cheaper).add .one
  simpa using a.det_near .one d

lemma mist_unit (d : MaxEntry (Mist q) (A-1)) : IsUnit A :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr d.mist_one_det.near_ne)

lemma both {X : GL i K} (a : MaxEntry q X.val) (h : Holds q X.val.det⁻¹) :
    Both q X := ⟨a,by simpa using a.inv h⟩

lemma mist_both {X : GL i K} (d : MaxEntry (Mist q) (X.val - 1)) :
    Both q X := by
  have a : MaxEntry q X.val := by simpa using (d.relax Mist.cheaper).add .one
  exact a.both d.mist_one_det.near_inv

end MaxEntry
end OAI.AlgebraicGeometry.ZilberPink.Availability
