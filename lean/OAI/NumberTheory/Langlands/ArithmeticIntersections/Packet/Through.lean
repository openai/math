module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Variation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports

/-!
# Through a passive cylinder

A variation inequality for corner ranks, also in zoomed spaces.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Function

variable {Γ : Type} [CommRing Γ] [LinearOrder Γ] {S : RawSpace Γ}
  {I J K : Ivl S} {X Y Z a D E H : Cut S}

def Ivl.patchSize (I K : Ivl S) (D X H : Cut S) : Γ :=
  (I ⊗ᵥ K).size (D ⊓ I.rect K X H)

variable [IsOrderedAddMonoid Γ]

theorem Cut.Hom.through (ha : a.Hom I J)
    (hd : (I ⊗ᵥ K).Has D) (he : (J ⊗ᵥ K).Has E)
    (carry : (I.wk J a K).image D ≤ E)
    (hh : K.Has H) (b : K.Bare)
    (hx : I.Has X) (hz : J.Has Z)
    (hxy : a.image X ≤ Y) (hzy : Z ≤ Y)
    (di : Apart (K,H) I) (dj : Apart (K,H) J)
    (da : Apart (K,H) a) (dx : Apart (K,H) X) (dz : Apart K Z) :
    I.patchSize K D X H - I.patchSize K D (X ⊓ a.rev.image Z) H ≤
      J.patchSize K E Y H - J.patchSize K E Z H := by
  have i := di.symm.fst.symm
  have j := dj.symm.fst.symm
  have d := da.symm.fst.symm
  apply (ha.wk b i j d).variation (hd.inf (hx.rect hh)) (he.inf (hz.rect hh))
  · refine le_inf ((Cut.image_mono le_rfl inf_le_left).trans carry)
      ((Cut.image_mono le_rfl inf_le_right).trans ?_)
    rw [ha.image_rect hx hh b di dj da dx]
    exact J.rect_mono K hxy le_rfl
  · exact inf_le_inf_left _ (J.rect_mono K hzy le_rfl)
  refine le_inf (inf_le_left.trans inf_le_left) ?_
  have hx' := ha.rel.rev.has_image Z
  have l := Ivl.rect_inf hx hx' hh K.has_hi b i dx.symm.fst.symm
    (d.revK.imageK dz) di.symm.snd i.symm.hiK
  rw [inf_eq_left.mpr hh.2] at l
  rw [l]
  refine le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans ?_)
  have low {α : Type} [MulAction Sym α] {x : α} (h : Apart K x) :
      Apart (K,K.lo) x := (h.symm.prod h.symm.loK).symm
  rw [Ivl.rect_hi_right, ← Ivl.corect_lo_right hx',
    ← ha.rev_image_corect hz K.has_lo b (low i) (low j) (low d) (low dz),
    Ivl.corect_lo_right hz, ← Ivl.rect_hi_right]
  exact Cut.image_mono le_rfl (inf_le_right.trans (J.rect_mono K le_rfl hh.2))

namespace Ivl

theorem patch_lip (hx : I.Has X) (hy : I.Has Y) (hh : K.Has H) (b : K.Bare)
    (di : Apart (K,H) I) (dx : Apart (K,H) X) (dy : Apart (K,H) Y) (D : Cut S) :
    I.patchSize K D X H - I.patchSize K D Y H ≤ X.gap Y * K.size H := by
  unfold patchSize
  calc
    _ ≤ (D ⊓ I.rect K X H).gap (D ⊓ I.rect K Y H) := by
      rw [gap_eq_size_sub_size (I ⊗ᵥ K)]
      exact sub_le_sub_left (size_mono _ inf_le_right) _
    _ ≤ (I.rect K X H).gap (I.rect K Y H) := by simpa using Cut.gap_inf D D _ _
    _ = _ := by
      have l := rect_inf hx hy hh hh b di.symm.fst.symm
        dx.symm.fst.symm dy.symm.fst.symm di.symm.snd di.symm.snd
      rw [inf_idem] at l
      rw [gap_eq_size_sub_size (I ⊗ᵥ K), ← l, size_rect hx hh b (di.prod dx),
        size_rect (hx.inf hy) hh b (di.prod (dx.infK dy)), ← sub_mul,
        gap_eq_size_sub_size I]

end Ivl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
