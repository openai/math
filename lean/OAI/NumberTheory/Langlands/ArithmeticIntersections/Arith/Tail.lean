module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Raw
import OAI.NumberTheory.Langlands.BipSeq

/-!
# Factorizations with tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L : Arith} {s : Map T L} {l : ALim U R s}
  {P Q : ∀ i, (R i).G} {X Y : L.G}

/-- A factorization of k on the bounded-rank sequence category through the
wide generic functor. -/
structure Tail (l : ALim U R s) {E : Ac.{0}} [Abel E] [Tensor E]
    (k : TFun (GSeq U R) E) where
  F : TFun L.G E
  exact : F.toAF.Exact
  iso : TI k (l.g.seq F)

namespace Tail

variable {E : Ac.{0}} [Abel E] [Tensor E]
  {k : TFun (GSeq U R) E} (h : Tail l k)
  {Z W : E} (x : Raw l P X) (y : Raw l Q Y)
  (i : IsoA (h.F X) Z) (j : IsoA (h.F Y) W)

def frame : IsoA (k x.src) Z :=
  (h.iso.app _).trans (l.g.seqFrame h.F.toAF x.iso i)

theorem frame_map (f : ∀ i, Mor (P i) (Q i)) :
    k.atMor (h.frame x i) (h.frame y j) (U.seqMor _ _ f) = h.F.atMor i j (x.map y f) :=
  ((l.g.seq h.F).atMor_ai _ _ h.iso.toAI _).trans (l.g.seq_atMor ..)

theorem frame_cut (p : ∀ i, Sb (P i)) :
    k.atSub (h.frame x i) (U.seqCut _ p) = h.F.atSub i (x.cut p) := by
  simp only [frame, AF.atSub, AF.seqFrame, IsoA.trans_hom,Mor.seq_push,h.iso.push_sub]
  change _ = i.hom.push (h.F.sub (x.iso.hom.push _))
  erw [l.exact.seq_sub,h.exact.sub_push]; rfl

theorem frame_tensor :
    h.frame (x.tensor y) (h.F.mulFrame i j) = k.mulFrame (h.frame x i) (h.frame y j) := by
  unfold frame
  refine (congrArg _ (l.g.seqFrame_mulFrame h.F.toSTFun x.iso y.iso i j)).trans ?_
  exact (l.g.seq h.F).mulFrame_sti
    (l.g.seqFrame h.F.toAF x.iso i) (l.g.seqFrame h.F.toAF y.iso j) h.iso.toSTI

theorem frame_bip :
    h.frame (x.bip y) (h.F.bipFrame i j) = k.bipFrame (h.frame x i) (h.frame y j) := by
  unfold frame
  refine (congrArg _ (l.g.seqFrame_bipFrame h.F.toAF x.iso y.iso i j)).trans ?_
  exact (l.g.seq h.F).bipFrame_ai
    (l.g.seqFrame h.F.toAF x.iso i) (l.g.seqFrame h.F.toAF y.iso j) h.iso.toAI

theorem frame_unit :
    h.frame (Raw.unit l) h.F.unit.symm = k.unit.symm :=
  (l.g.seq h.F).unit_ti h.iso

theorem frame_via (e : IsoA X Y) :
    h.frame (x.via e) j = h.frame x ((h.F.iso e).trans j) := by
  apply IsoA.ext
  change _ ≫ₐ h.F.map (_ ≫ₐ _) ≫ₐ _ = _
  rw [AF.map_seq,Mor.seq_assoc]; rfl

theorem frame_trans (a : IsoA Z W) :
    h.frame x (i.trans a) = (h.frame x i).trans a := by
  simp [frame,AF.seqFrame,IsoA.trans_assoc]

abbrev fn := s.gT.seq h.F

theorem exact_fn : h.fn.toAF.Exact := s.exactG.seq h.exact

variable {A C : ∀ i, (R i).Bundle} {B D : T.Bundle}
  (a : Bridge l.pass A B) (b : Bridge l.pass C D)

def edge : IsoA (k a.ui.gen) (h.fn B.gen) := h.frame a.raw (.refl _)

theorem edge_map (f : ∀ i, Mor (A i).obj (C i).obj) :
    k.atMor (h.edge a) (h.edge b) (U.seqMor _ _ (fun i => (A i).map (C i) (f i))) =
      h.fn.map (B.map D (a.mor b f)) := by
  erw [edge,edge,h.frame_map,a.raw_mor,h.F.atMor_refl]; rfl

theorem edge_cut {p q} (e : a.Cut p q) :
    k.atSub (h.edge a) (U.seqCut _ p) = h.fn.sub q := by
  rw [Bridge.cut_iff_raw] at e
  erw [edge,h.frame_cut,e,h.F.atSub_refl,s.exactG.seq_sub]

private theorem product (z : Raw l P X) (e : IsoA X Y) (t : IsoA Z (h.F X)) :
    h.frame (z.via e) (.refl _) =
      (h.frame z t.symm).trans (t.trans (h.F.iso e)) := by
  erw [frame_via,← h.frame_trans, ← IsoA.trans_assoc]
  simp

theorem edge_tensor :
    h.edge (a.tensor b) =
      (k.mulFrame (h.edge a) (h.edge b)).trans (h.fn.mul _ _) := by
  unfold edge
  erw [Bridge.tensor_raw,h.product _ _ (h.F.mul _ _),← STFun.mulFrame_refl,h.frame_tensor]
  rfl


theorem edge_bip :
    h.edge (a.bip b) =
      (k.bipFrame (h.edge a) (h.edge b)).trans (h.fn.bipIso _ _).symm := by
  unfold edge
  erw [Bridge.bip_raw,h.product _ _ (h.F.bipIso _ _).symm,
    ← h.frame_bip,h.F.bipFrame_refl,s.g.seq_bipIso]; rfl

theorem edge_unit :
    h.edge l.pass.unit = k.unit.symm.trans h.fn.unit := by
  unfold edge
  erw [Bridge.unit_raw,h.product _ _ h.F.unit,h.frame_unit]; rfl

end Tail
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
