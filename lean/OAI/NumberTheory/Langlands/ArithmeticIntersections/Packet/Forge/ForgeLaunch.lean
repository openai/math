module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeTube
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpRules
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutHom

/-!
# Launching synthesis along linked seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

namespace Forge

variable {S : Space} {k : ℕ} {E : Type} {T : Target S k E}

variable [Zoom]
variable (T)

abbrev Target.pan : Ivl (zoom S k) := T.I.map (zStd k)
abbrev Target.chip : Ivl (zoom S k) := zIvl k T.B

/-- Run the synthesized map `a` on one component after a launch `u` into a seam. -/
abbrev Target.shot (J : Ivl S) (a u : Cut (zoom S k)) : Cut (zoom S k) :=
  u ≫ₖ T.pan.wk T.chip a (J.map (zStd k))

structure Launch (L J : Ivl S) (r : Set Wire) (u : Cut (zoom S k)) : Prop where
  ready : Ready T
  linked : ∃ D, Link T J r D ∧ u.ran = zCut k D
  hom : u.Hom (L.amp T.chip) (J.amp T.pan)

variable {T}
variable {L J : Ivl S} {r : Set Wire} {u a : Cut (zoom S k)}

namespace Launch

lemma of_iso (ready : Ready T) {D} (d : Link T J r D)
    {v : Ivl (zoom S k)} (sub : v.IsSub (J.amp T.pan)) (hi : v.hi = zCut k D)
    (iso : u.Iso (L.amp T.chip) v) : Launch T L J r u :=
  let rel := iso.rel
  ⟨ready,⟨_,d,iso.ran.trans hi⟩,
   ⟨.mk rel.dom_le (rel.ran_le.trans sub.hi_le) rel.lo_le_ker
     (sub.lo_eq.ge.trans rel.lo_le_mulVal),
    iso.dom,iso.mulVal.trans sub.lo_eq⟩⟩

variable (b : Launch T L J r u) (s : Solution T a)
include b

lemma bare : (J.map (zStd k)).Bare := b.linked.choose_spec.1.bare.map _
lemma supp : Supports r (J.map (zStd k)) := b.linked.choose_spec.1.support.zStdI k

lemma apartPan {α : Type*} [SMul Sym α] {x : α} (h : Supports r x) :
    Apart x T.pan := separate b.ready b.linked.choose_spec.1 h (b.ready.supports.zStdI k)

lemma apartChip {α : Type*} [SMul Sym α] {x : α} (h : Supports r x) :
    Apart x T.chip := separate b.ready b.linked.choose_spec.1 h b.ready.foil.supports_z

include s

lemma apart {α : Type*} [SMul Sym α] {x : α} (h : Supports r x) :
    Apart x a := separate b.ready b.linked.choose_spec.1 h s.supports

lemma wk : (T.pan.wk T.chip a (J.map (zStd k))).Hom (J.amp T.pan) (J.amp T.chip) :=
  s.hom.wk' b.bare (b.apartPan b.supp) (b.apartChip b.supp) (b.apart s b.supp)

lemma epic : (T.shot J a u).Epic (L.amp T.chip) (J.amp T.chip) := by
  refine ⟨b.hom.seq (b.wk s),?_⟩
  obtain ⟨_,d,eq⟩ := b.linked
  rw [Target.shot,Cut.ran_seq,eq,Ivl.amp,Ivl.tensor_comm]
  exact s.ruling b.ready d

lemma kill {x y : Cut (zoom S k)} (hx : (L.amp T.chip).Has x)
    (hy : y ≤ a.ker) (incl : u.image x ≤ T.pan.cyl (J.map (zStd k)) y) :
    x ≤ (T.shot J a u).ker := by
  rw [Target.shot,Cut.ker_seq,← b.hom.image_le_iff hx (b.wk s).rel.has_ker]
  rw [s.hom.rel.ker_wk b.bare (b.apartPan b.supp) (b.apartChip b.supp) (b.apart s b.supp)]
  exact incl.trans (Ivl.cyl_mono _ _ hy)

lemma pass {x : Cut (zoom S k)} {y : Cut S} (hy : J.Has y) (sy : Supports r y)
    (incl : u.image x ≤ J.ampSub T.pan y) :
    (T.shot J a u).image x ≤ J.ampSub T.chip y := by
  have w := b.supp.prod (sy.zStd k)
  rw [Target.shot,Cut.image_seq]
  apply (Cut.image_mono le_rfl incl).trans
  rw [Ivl.ampSub,Ivl.ampSub, ← Ivl.rect_hi_left, ← Ivl.rect_hi_left,
    s.hom.image_rect T.pan.has_hi (hy.map _) b.bare (b.apartPan w)
      (b.apartChip w) (b.apart s w) (b.apartPan w).hiK]
  exact Ivl.rect_mono _ _ (s.hom.rel.has_image _).2 le_rfl

end Launch

end Forge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
