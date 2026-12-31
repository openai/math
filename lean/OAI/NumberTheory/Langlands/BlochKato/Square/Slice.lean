module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FreeCover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-!
# Passive probes for binary arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open ArithmeticIntersections.Packet

open Finset
open scoped Pointwise

variable {S : Space} {I J : Ivl S}

def enter (I J : Ivl S) (a : Cut S) : Cut S := Ivl.unit.wk J a I
def leave (I J : Ivl S) (a : Cut S) : Cut S := J.wk Ivl.unit a I



/-- A passive port address local on wires `s`. -/
structure Port (I J : Ivl S) (s : Set Wire) : Prop where
  bare : I.Bare
  local_s : Local s
  supports : Supports s J
  cover : ∃ n, J.FreeCover n s
  apart : Apart I s

namespace Port

variable {s : Set Wire} (p : Port I J s)
include p

theorem sep : Apart I J := p.apart.of_support p.local_s p.supports

variable {a : Cut S}

theorem enter_hom (ha : a.Hom Ivl.unit J) (sa : Supports s a) :
    (enter I J a).Hom I (I ⊗ᵥ J) := by
  have h := ha.wk' p.bare (p.apart.of_support p.local_s Supports.unitK.ivlI)
    p.sep (p.apart.of_support p.local_s sa)
  rw [Ivl.unit,Ivl.tensor_unit] at h
  exact h

theorem leave_hom (ha : a.Hom J Ivl.unit) (sa : Supports s a) :
    (leave I J a).Hom (I ⊗ᵥ J) I := by
  have h := ha.wk' p.bare p.sep (p.apart.of_support p.local_s Supports.unitK.ivlI)
    (p.apart.of_support p.local_s sa)
  rw [Ivl.unit,Ivl.tensor_unit] at h
  exact h


variable {x z : Cut S} (hx : I.Has x) (dx : Apart x s)
include hx dx

omit hx in
private theorem da {α : Type} [MulAction Sym α] {a : α} (sa : Supports s a) :
    Apart (I,x) a :=
  (p.apart.symm.prod dx.symm).symm.of_support p.local_s sa

theorem enter_image (ha : a.Hom Ivl.unit J) (sa : Supports s a) :
    (enter I J a).image x = J.rect I a.ran x := by
  have u := p.da dx (show Supports s (Ivl.unit (S := S)) from Supports.unitK.ivlI)
  have t := ha.image_rect (Ivl.has_hi _) hx p.bare u (p.da dx p.supports) (p.da dx sa) u.hiK
  rw [Ivl.rect_hi_left,Ivl.unit,Ivl.cyl_unit hx, ha.rel.image_hi] at t
  exact t

theorem leave_preimage (ha : a.Hom J Ivl.unit) (sa : Supports s a) :
    (leave I J a).rev.image x = J.corect I a.ker x := by
  have u := p.da dx (show Supports s (Ivl.unit (S := S)) from Supports.unitK.ivlI)
  have t := ha.rev_image_corect (Ivl.has_lo _) hx p.bare (p.da dx p.supports) u
    (p.da dx sa) u.loK
  rw [Ivl.corect_lo_left _ hx,Ivl.unit,Ivl.cyl_unit hx, ha.rel.rev.image_lo,Cut.mulVal_rev] at t
  exact t

theorem cyl_le (hz : (I ⊗ᵥ J).Has z) :
    I.cyl J x ≤ z ↔ ∀ a, a.Hom Ivl.unit J → Supports s a → (enter I J a).image x ≤ z := by
  rw [← Ivl.rect_hi_left]
  constructor
  · intro h a ha sa
    rw [p.enter_image hx dx ha sa]
    exact (Ivl.rect_mono _ _ ha.rel.has_ran.2 le_rfl).trans h
  intro h
  obtain ⟨n,i,o,hi,_,full,_⟩ := p.cover
  have t : Apart x J.hi ∧ J.rect I J.hi x ≤ z := by
    rw [← full]
    apply Finset.sup_induction (p := fun y => Apart x y ∧ J.rect I y x ≤ z)
    · refine ⟨dx.supported_left.apart Supports.botK,?_⟩
      rw [Ivl.tensor_comm] at hz
      unfold Ivl.rect
      simpa using hz.1
    · rintro y ⟨d,l⟩ y' ⟨d',l'⟩
      refine ⟨d.supK d',?_⟩
      rw [Ivl.rect_sup_left _ _ (Cut.In.of_le p.bare hx.2) d d']
      exact sup_le l l'
    · intro k _
      refine ⟨dx.of_support p.local_s (hi k).2.ranK,?_⟩
      rw [← p.enter_image hx dx (hi k).1 (hi k).2]
      exact h _ (hi k).1 (hi k).2
  exact t.2

theorem le_cyl (hz : (I ⊗ᵥ J).Has z) :
    z ≤ I.cyl J x ↔ ∀ a, a.Hom J Ivl.unit → Supports s a → (leave I J a).image z ≤ x := by
  rw [← Ivl.corect_lo_left J hx]
  constructor
  · intro h a ha sa
    rw [(p.leave_hom ha sa).image_le_iff hz hx,p.leave_preimage hx dx ha sa]
    exact h.trans (Ivl.corect_mono _ _ ha.rel.has_ker.1 le_rfl)
  intro h
  obtain ⟨n,_,o,_,ho,_,full⟩ := p.cover
  have dj := p.da dx p.supports
  have t (u : Finset (Fin n)) : ∃ y, J.Has y ∧ Apart (I,x) y ∧ z ≤ J.corect I y x ∧
      ∀ k ∈ u, y ≤ (o k).ker := by
    induction u using Finset.induction with
    | empty =>
      refine ⟨_,J.has_hi,dj.hiK,?_,by simp⟩
      rw [Ivl.corect_hi_left J hx,Ivl.tensor_comm]; exact hz.2
    | @insert k u _ ih =>
      obtain ⟨y,hy,dy,hz',l⟩ := ih
      obtain ⟨hk,sk⟩ := ho k
      have d := (p.da dx sk).kerK
      refine ⟨_,hy.inf hk.rel.has_ker,dy.infK d,?_,by simpa using fun i hi => inf_le_left.trans (l i hi)⟩
      rw [Ivl.corect_inf_left hy hk.rel.has_ker hx p.bare (dj.prod (dy.prod d))]
      rw [← p.leave_preimage hx dx hk sk]
      exact le_inf hz' (((p.leave_hom hk sk).image_le_iff hz hx).mp (h _ hk sk))
  obtain ⟨y,_,_,k,l⟩ := t univ
  exact k.trans (Ivl.corect_mono _ _ (full y (fun i => l i (mem_univ i))) le_rfl)

/-- Slice both passive axes by arbitrary supported probes. -/
theorem slice_iff {I' J' : Ivl S} {t} (q : Port I' J' t)
    {y r : Cut S} (hy : I'.Has y) (dy : Apart y t)
    (hr : r.Hom (I ⊗ᵥ J) (I' ⊗ᵥ J')) :
    r.image (I.cyl J x) ≤ I'.cyl J' y ↔
      ∀ a, a.Hom Ivl.unit J → Supports s a →
      ∀ b, b.Hom J' Ivl.unit → Supports t b →
      (enter I J a ≫ₖ r ≫ₖ leave I' J' b).image x ≤ y := by
  rw [hr.image_le_iff (hx.cyl J) (hy.cyl J'),
    p.cyl_le hx dx (hr.rel.rev.has_image _)]
  refine forall_congr' (fun a => imp_congr_right fun ha => imp_congr_right fun sa => ?_)
  have h := (p.enter_hom ha sa).rel.has_image x
  rw [← hr.image_le_iff h (hy.cyl J'),q.le_cyl hy dy (hr.rel.has_image _)]
  simp only [Cut.image_seq]

end Port

end OAI.NumberTheory.Langlands.BlochKato.Square
