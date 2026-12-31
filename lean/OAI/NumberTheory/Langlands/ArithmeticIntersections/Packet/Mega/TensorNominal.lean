module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Split.Fusion

/-!
# Tensor: equivariance and associativity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

open scoped Pointwise

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)
variable {M s} {z w : Set Wire}

abbrev Cell.globalize (x : M.Cell s z) : M.Ref s :=
  x.widen (Set.subset_univ _)

variable [s.Good]

theorem exists_reach_apart {x : M.Ref s} {Y : Type*} [SMul Sym Y] {y : Y}
    (d : Apart x y) :
    ∃ a, Local a ∧ M.Reach s a x.pt ∧ Apart a y := by
  obtain ⟨a,b,la,lb,p,q,h⟩ := d
  obtain ⟨z,hz,hz',ha,hb⟩ := exists_zone la lb h
  obtain ⟨_,hw,lw,r⟩ := (reach_of_lives hz (x := x) ⟨_,ha,la,p⟩).exists_small
  exact ⟨_,lw,r,_,_,lw,lb,supports_self _,q,disjoint_compl_right.mono hw hb⟩

private theorem slides_tensor (lz : Local z) {y : M.Ref s} (d : Apart z y) :
    Slides (fun x : M.Cell s z => (x.globalize.tensor y).pt) := by
  obtain ⟨a,la,r,h⟩ := exists_reach_apart d.symm
  obtain ⟨w,lw,lw',hz,ha⟩ := exists_zone lz la ((lz.apart_iff la).mp h.symm)
  obtain ⟨j⟩ := M.quality.split lw lw'
  have e : (fun x : M.Cell s z => (x.globalize.tensor y).pt) =
      (fun x => j.fuse x.pt y.pt) :=
    funext fun x => j.tensor_reach (x.reached.mono hz) (r.mono ha)
  rw [e]
  exact j.slides_left hz _

omit [s.Good] in
private theorem Lifts.stamp_iff {g u} (h : M.Lifts g u)
    {a : Word} (e : a.Placement) (t : v.system (M.wordRow a))
    (x y : v.system M.hubRow) :
    Port.Stamp (M.land (g • e)) t (M.turn v u x) (M.turn v u y) ↔
      Port.Stamp (M.land e) t x y := by
  rw [← h.ports]
  exact Port.Stamp.port (C := M.hubRow) (M.land e) t x y (.ofIso u)

theorem turn_cancel (u : M.Auto) (x : v.system M.hubRow) :
    M.turn v u (M.turn v u.symm x) = x := by
  rw [← turn_trans]
  simp

theorem turn_cancel' (u : M.Auto) (x : v.system M.hubRow) :
    M.turn v u.symm (M.turn v u x) = x := by
  rw [← turn_trans]
  simp

private theorem Slides.conjugate {g u} (h : M.Lifts g u)
    {f : M.Cell s (g • z) → v.system M.hubRow} (hf : Slides f) :
    Slides (fun x => M.turn v u.symm (f ((h.carries s z).map x))) where
  similarity := (similarity_turn _).comp_one (hf.similarity.comp_one (h.carries s z).similarity)
  bounded := by
    obtain ⟨d,b⟩ := hf.bounded
    refine ⟨d,fun x => ?_⟩
    rw [← ((similarity_turn u).isometry rfl).dist_eq, turn_cancel]
    exact b _
  stamp e he t x y hxy := by
    rw [← h.stamp_iff, turn_cancel, turn_cancel]
    exact hf.stamp _ (by rw [Word.Placement.range_smul]; exact Set.smul_set_mono he) t _ _
      ((h.stamp_iff ..).mpr hxy)

theorem Ref.smul_tensor (g : Sym) (x y : M.Ref s) :
    g • (x.tensor y) = (g • x).tensor (g • y) := by
  by_cases d : Apart x y
  · obtain ⟨a,la,r,p⟩ := exists_reach_apart d
    obtain ⟨u,h⟩ := M.quality.lifts g
    have k := (slides_tensor (la.smul g) (p.smul g)).conjugate h
    have q : Slides (fun b : M.Cell s a =>
        M.turn v u.symm ((g • b.globalize).tensor (g • y)).pt) := by
      have e (b : M.Cell s a) :
          g • b.globalize = ((h.carries s a).map b).globalize :=
        Cell.ext (h.turn _).symm
      simp_rw [e]
      exact k
    have e : (x.tensor y).pt = M.turn v u.symm ((g • x).tensor (g • y)).pt := by
      refine (slides_tensor la p).unique q ?_ ⟨_,r⟩
      have e : (0 : M.Cell s a).globalize = 0 := rfl
      rw [e, smul_zero, zero_tensor, zero_tensor, ← h.turn, turn_cancel']
    exact Cell.ext (by rw [← h.turn, e, turn_cancel])
  · rw [tensor_eq_zero d, smul_zero, tensor_eq_zero (by simpa using d)]

theorem Ref.supports_tensor {x y : M.Ref s} (hx : Supports z x) (hy : Supports z y) :
    Supports z (x.tensor y) :=
  fun g hg => by rw [smul_tensor, hx g hg, hy g hg]

theorem Ref.apart_tensor {A : Type*} [MulAction Sym A] {a : A} {x y : M.Ref s}
    (hx : Apart a x) (hy : Apart a y) : Apart a (x.tensor y) :=
  (hx.prod hy).map (fun p => p.1.tensor p.2) (fun _ => (smul_tensor ..).symm)

theorem Ref.tensor_assoc {x y z : M.Ref s}
    (d : Apart x y) (e : Apart x z) (f : Apart y z) :
    (x.tensor y).tensor z = x.tensor (y.tensor z) := by
  obtain ⟨a,la,rx,h⟩ := exists_reach_apart (d.prod e)
  obtain ⟨b,lb,ry,k⟩ := exists_reach_apart (h.fst.symm.prod f)
  have hz := slides_tensor (la.union lb) (h.snd.symm.union k.snd.symm).symm
  let i (q : M.Cell s a) : M.Cell s (a ∪ b) :=
    ⟨_, reach_tensor (x := q.globalize) la lb
      ((la.apart_iff lb).mp k.fst.symm) q.reached ry⟩
  have l : Slides (fun q : M.Cell s a => ((q.globalize.tensor y).tensor z).pt) :=
    hz.comp (i := i) (slides_tensor la h.fst) Set.subset_union_left
  have r := slides_tensor la (apart_tensor h.fst h.snd)
  apply Cell.ext
  refine l.unique r ?_ ⟨_,rx⟩
  have h : (0 : M.Cell s a).globalize = 0 := rfl
  rw [h,zero_tensor,zero_tensor]

theorem similarity_tensor_left (lz : Local z) {y : M.Ref s} (d : Apart z y) :
    BT.Similarity (fun x : M.Cell s z => x.globalize.tensor y) 1 :=
  Cell.similarity_pt.cancel_one (slides_tensor lz d).similarity

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
