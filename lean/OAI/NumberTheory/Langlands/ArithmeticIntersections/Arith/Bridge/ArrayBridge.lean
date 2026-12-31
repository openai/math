module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.UnitPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail

/-! # The bridge on arrays -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Packet Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} [∀ i, Coherent (R i)] {S : Arith}
  {p : Passage U R S} {A : ∀ i, (R i).Bundle} {B : S.Bundle}

namespace Bridge

variable (b : Bridge p A B)

include b in
theorem array_ui (a : Mat) : UI U (fun i => (A i).array a) := by
  have h (n : ℕ) : ∃ c : Mat, Fintype.card (Idx c) = n ∧ UI U (fun i => (A i).array c) := by
    induction n with
    | zero =>
      refine ⟨0, ?_, p.closed.zero.of_iso (Eventually.of_forall fun i => ?_)⟩
      · exact Fintype.card_eq_zero
      exact ⟨(R i).obj.iso (A i).arrays.zeroIso.symm⟩
    | succ n ih =>
      obtain ⟨c, rfl, hw⟩ := ih
      refine ⟨Langlands.bip c Mat.one, ?_, (hw.bip b.ui).of_iso (Eventually.of_forall fun i => ?_)⟩
      · change Fintype.card (Idx c ⊕ Idx Mat.one) = _
        rw [Fintype.card_sum]
        exact congrArg (Fintype.card (Idx c) + ·) Fintype.card_unique
      exact ⟨(R i).obj.iso ((A i).arrays.bipIso c Mat.one).symm⟩
  obtain ⟨c, e, u⟩ := h (Fintype.card (Idx a))
  let f : IsoA c a := Mat.iso (Fintype.equivOfCardEq e)
  exact u.of_iso (Eventually.of_forall fun i => ⟨(R i).obj.iso ((A i).arrays.iso f)⟩)

def arrayFrame : AF Mat (UISeq p.closed) where
  obj a := UISeq.of _ (b.array_ui a)
  map f := UISeq.mor _ _ (fun i => (A i).arrays.map f)
  map_aid a := by
    refine congrArg (UISeq.mor _ _) (funext fun i => ?_)
    exact (A i).arrays.map_aid a
  map_seq f g := by
    refine congrArg (UISeq.mor _ _) (funext fun i => ?_)
    exact (A i).arrays.map_seq f g
  map_add f g := by
    refine congrArg (UISeq.mor _ _) (funext fun i => ?_)
    exact (A i).arrays.map_add f g

abbrev arraySource : AF Mat S.C :=
  (b.arrayFrame.seq p.bundleT.toAF).seq S.obj

def array (a : Mat) : Bridge p (fun i => (A i).array a) (B.array a) where
  ui := b.array_ui a
  iso := Mat.liftIso b.arraySource (B.arrays.seq S.obj) b.iso a

theorem array_one : b.array Mat.one = b := by
  exact ext (congrArg IsoA.hom (Mat.liftIso_one ..))

theorem array_map {a c : Mat} (f : Mor a c) :
    (b.array a).mor (b.array c) (fun i => (A i).arrays.map f) = B.arrays.map f := by
  let G := B.arrays.seq S.obj
  let e := Mat.liftAI b.arraySource G b.iso
  change (e.app a).inv ≫ₐ b.arraySource.map f ≫ₐ (e.app c).hom = G.map f
  rw [e.natural, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]

theorem array_pr {a : Mat} (j : Idx a) :
    (b.array a).mor b (fun i => (A i).arrays.map (Mat.pr j)) = B.arrays.map (Mat.pr j) := by
  have h := b.array_map (Mat.pr j)
  rw [b.array_one] at h
  exact h

theorem mor_array {a : Mat} {C : ∀ i, (R i).Bundle} {D : S.Bundle} (q : Bridge p C D)
    {f : ∀ i, Mor (C i).obj ((A i).array a).obj} {g : Mor D.obj (B.array a).obj}
    (h : ∀ j : Idx a,
      q.mor b (fun i => f i ≫ₐ (A i).arrays.map (Mat.pr j)) =
        g ≫ₐ B.arrays.map (Mat.pr j)) :
    q.mor (b.array a) f = g := by
  apply Mat.ext_pr (B.arrays.seq S.obj)
  intro j
  exact ((congrArg (_ ≫ₐ ·) (b.array_pr j).symm).trans
    (mor_seq q (b.array a) b ..).symm).trans (h j)

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
