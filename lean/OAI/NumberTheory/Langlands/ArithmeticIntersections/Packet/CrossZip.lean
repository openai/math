module

public import OAI.NumberTheory.Langlands.Port.PortObserve
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Cross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.CrossCalc
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ArrayRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.ExpandTensor

/-! # Array zip for cross pricing -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Ac

namespace Mat

theorem iota_packIso_aux {C : Ac} (F G H : AF Mat C) {a b : Mat}
    [Tensor C] (e : IsoA (F one ⊗ₒ G one) (H one)) (i : Idx a) (j : Idx b) :
    e.hom ≫ₐ H.map (iota (pair i j)) =
      F.map (iota i) ⊗ₐ G.map (iota j) ≫ₐ (packIso F G H e a b).hom := by
  refine ext_pr H (prodCases fun k l => ?_)
  rw [Mor.seq_assoc, Mor.seq_assoc, packIso_pr, ← H.map_seq,
    ← Mor.seq_assoc, tMap_seq_tMap, ← F.map_seq, ← G.map_seq]
  by_cases h : i = k <;> by_cases h' : j = l <;> simp [h, h']

end Mat

namespace Mega

open Mat Arith

variable {R : Arith} {W : Wires R} {M : Mega W} [M.Quality] {z : Set Wire}

theorem zip_exists (c : M.Split z) (a b : Mat) [Nonempty (Idx a)] [Nonempty (Idx b)]
    [Nonempty (Idx (Mat.prod a b))] : Nonempty (ArrayZip c a b) := by
  let C := (M.hub.row M.quality.pos).array (Mat.prod a b)
  let d : (c.tillL.array a * c.tillR.array b).Iso C :=
    ⟨packIso c.left.arrays c.right.arrays M.hub.arrays c.iso a b, rfl⟩
  refine ⟨Port.ofIso d.toIsoA, (M.S.rank_iso (M.S.gen.iso d.toIsoA)).symm, ?_, ?_⟩
  · intro x y p q h k
    have l : c.inl.arrayPP x = p := (c.inl.cut_arrayB (d := a) x).symm.trans h
    have r : c.inr.arrayPP y = q := (c.inr.cut_arrayB (d := b) y).symm.trans k
    rw [← l, ← r, Port.cut_ofIso]
    have t := M.S.genTensor.arrayPort_rect c.left.arrays c.right.arrays M.hub.arrays
      (a := a) (b := b) c.iso x y
    erw [M.S.genTensor_rect] at t
    exact t.symm
  · intro _ v p q
    rw [Port.sys_ofIso v d, Split.pointLR]
    refine congrFun (((v.denseRange_pt _).prodMap (v.denseRange_pt _)).equalizer
      (((v.continuous_expand _).comp (v.system.continuous_act c.passage)).comp
        (v.system.continuous_mul ..))
      (((v.system.continuous_act d).comp (v.system.continuous_mul ..)).comp
        ((v.continuous_expand a).prodMap (v.continuous_expand b))) ?_) (p,q)
    funext t
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Place.Lat.mul_pt,
      Place.Lat.act_pt, Place.expand_pt]
    exact congrArg (Place.Lat.pt (A := C)) (Place.Lat.expand_act_tensor (A := c.left)
      (B := c.right) (C := M.hub) t.1 t.2 c.iso _
      (packIso_pr _ _ _ _) (iota_packIso_aux c.left.arrays c.right.arrays M.hub.arrays c.iso))

public theorem haveCross_aux [LMS.JTheory.{0}] [Port.Observe] : HaveCross :=
  haveCross_of zip_exists

end Mega
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
