module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Bundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtGate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works

/-!
# Returns without right context
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2

variable {I α : Type} [Finite I] [LinearOrder I]
  {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
  {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {D : Dial b I T} {S : Station R B D}
  {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}
  {ps : List (Cut T)} {q : Toll b}

section

variable [S.Standard]


theorem unpad (h : S.Works .glob 0 f)
    (k : S.Repays ps q (fun i => (f i).right 1)) : S.Repays ps q f := by
  let w i := (WW.Weave.rUnit (x i)).symm
  let v i := WW.Weave.rUnit (y i)
  have t := S.valid_one h.src
  have g := h.right t
  let l := S.weaveIso h.src g.src w
  let r := S.weaveIso g.tgt h.tgt v
  have e : S.evalX0 f = l.hom ≫ S.evalX0 (fun i => (f i).right 1) ≫ r.hom := by
    have m := S.weave h.src g.src w
    have n := S.weave g.tgt h.tgt v
    refine (h.eval0_eq (m.comp0 (g.comp0 n)) ?_).trans ?_
    · intro i p a _
      rw [WOp.mat_comp,WOp.mat_comp,WOp.mat_weave, WOp.mat_weave,
        WW.Weave.cast_mat_mul, WW.Weave.mul_cast_mat,WOp.mat_right]
      ext
      simp [Matrix.one_apply]
      rw [ite_eq_left (by rfl)]; rfl
    · rw [m.has.eval0_comp (g.comp0 n).has, g.has.eval0_comp n.has]
      rfl
  refine ⟨h.has, ?_⟩
  change q.sh.Invertible (QSlot.map ps (S.evalX0 f))
  rw [e,QSlot.map_comp,QSlot.map_comp]
  have : IsIso (QSlot.map ps l.hom) := ((QSlot.functor ps).mapIso l).isIso_hom
  have : IsIso (QSlot.map ps r.hom) := ((QSlot.functor ps).mapIso r).isIso_hom
  exact (k.inv.comp_iso _).iso_comp _


variable (S) [S.Ports] [S.Returns]

theorem repay_cutoff (P : PinPrime b.u) (a : Letter) (j : I) {c d s}
      (hs : Affordable b c d s)
      (hh : ∀ i, a.Before (c i) (d i))
      (hc : S.Valid (fun i => .ins a j (c i)))
      (hd : S.Valid (fun i => .ins a j (d i))) :
    S.Repays [D.cut (P.cut j s)] (hs.toll P ^ a.height)
      (fun i => WOp.cutoff a j (c i) (d i)) :=
  unpad (Station.Ports.cutoff _ _ _ _ hh hc hd)
    (Station.Returns.repays_right _ _ _ hs hh hc hd (S.valid_one hc))

end

theorem refund (h : S.Repays ps q f) (hx : S.Slot ps x) (hy : S.Slot ps y) (t : T) :
    ∃ g, (hy.rig t).Lift (hx.rig t) g ∧
      h.has.actSlot hx hy t ≫ g = q.seen.app _ ∧ g ≫ h.has.actSlot hx hy t = q.seen.app _ := by
  obtain ⟨u,v,w⟩ : q.center.onObj.Invertible _ :=
    (h.inv.map q.center.onObj.onSh_pairs).map (F := (evaluation T _).obj t) (fun _ => rfl)
  refine ⟨_,Rig.lift_ap _ _ u,?_⟩
  rw [← h.has.ap_actSlot, ← Rig.ap_comp, ← Rig.ap_comp]
  exact ⟨(congrArg ((hx.rig t).ap _) v).trans (Rig.ap_toll ..),
    (congrArg ((hy.rig t).ap _) w).trans (Rig.ap_toll ..)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
