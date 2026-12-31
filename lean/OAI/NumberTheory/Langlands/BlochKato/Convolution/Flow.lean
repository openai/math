module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Grammar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open ArithmeticIntersections.Packet TimeGroup Set _root_.Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] {S : Space}

/-!
## Slot cylinders, cutting one or both packets
-/

section

namespace Spread

open Langlands

variable {A : Slots G ℝ S} {u : Set Wire} {P Q P' Q' : Chart G ℝ}
  {F x y : Cut S}

variable (s : Spread A u P Q)
include s

theorem lo_both (f g) : (A.box (P.cut f) (Q.cut g)).lo =
    cyl A P Q (A.slot P f) ⊔ cyl A Q P (A.slot Q g) :=
  (A.box_cut_lo f g).trans (Ivl.corect_eq (s.a.mds.has_slot P f) (s.a.mds.has_slot Q g))

theorem lo_left (f) : (A.box (P.cut f) Q).lo = cyl A P Q (A.slot P f) :=
  (s.a.mds.slotIn_eq P (A.obj Q) f).symm

theorem lo_right (f) : (A.box P (Q.cut f)).lo = cyl A Q P (A.slot Q f) := by
  rw [A.box_comm]
  exact s.symm.lo_left _

theorem has_left (f) : (A.box P Q).Has (cyl A P Q (A.slot P f)) :=
  ((Member.slot s.a f : Member A u P _).cyl _)

theorem has_right (f) : (A.box P Q).Has (cyl A Q P (A.slot Q f)) := by
  rw [A.box_comm]
  exact s.symm.has_left _

theorem cyl_right (x g) :
    cyl A P (Q.cut g) x = cyl A P Q x ⊔ cyl A Q P (A.slot Q g) := by
  change x ⊗ᵤ (A.obj Q).hi ⊔ (A.box P (Q.cut g)).lo =
    x ⊗ᵤ (A.obj Q).hi ⊔ (A.box P Q).lo ⊔ _
  rw [s.lo_right, sup_assoc, sup_eq_right.mpr (s.has_right _).1]

/-- Disjoint half-width slots remain disjoint modulo the denominator. -/
theorem halves {f g : MP G ℝ} (hp : (f ⊔ g).mass ≤ P.width)
    (he : (f ⊔ g).mass = f.mass + g.mass) :
    cyl A P Q (A.slot P f) ⊓ cyl A P Q (A.slot P g) = (A.box P Q).lo := by
  have z : (f ⊓ g).mass = 0 := by linarith [MP.mass_sup_add_mass_inf f g]
  have h : A.slot P (f ⊓ g) = (A.obj P).lo := by
    rw [← (s.a.mds.has_slot _ _).size_eq_zero, s.a.mds.size_slot, z, min_eq_right (le_max_right ..)]
  rw [← s.cyl_inf (.slot s.a _) (.slot s.a _), ← s.a.mds.slot_inf P hp, h]
  exact Ivl.cyl_lo ..

theorem tri_left (r f) :
    A.tri (P.cut f) Q r = A.tri P Q r ⊔ (A.box (P.cut f) Q).lo := by
  simpa only [Chart.cut_zero] using s.a.tri_cut s.ne r f 0

theorem tri_right (r g) :
    A.tri P (Q.cut g) r = A.tri P Q r ⊔ (A.box P (Q.cut g)).lo := by
  simpa only [Chart.cut_zero] using s.a.tri_cut s.ne r 0 g

theorem tri_away (r) : Apart u (A.tri P Q r) := s.away.tri s.a.mobile s.symm.away r

end Spread

end

/-!
## Action on prescription cylinders
-/

section

/-- Properties of a cutter needed to act on prescriptions (first side). -/
structure Flow (A : Slots G ℝ S) (u : Set Wire) (P Q P' Q' : Chart G ℝ) (F : Cut S) : Prop where
  src : Spread A u P Q
  dst : Spread A u P' Q'
  hom : F.Hom (A.box P Q) (A.box P' Q')
  apart : Apart u F
  slot (f) : F.image (cyl A P Q (A.slot P f)) = cyl A P' Q' (A.slot P' f)
  div (D : A.Divisor) : F.image (cyl A P Q (D P)) = cyl A P' Q' (D P')

variable {A : Slots G ℝ S} {u : Set Wire} {P Q P' Q' : Chart G ℝ}
  {F x y : Cut S}

/-- Cylinder preimage of an upper bound. -/
theorem Spread.lower (s : Spread A u P Q) {z : Cut S} (hz : (A.box P Q).lo ≤ z) :
    Lower A u P (fun x => cyl A P Q x ≤ z) := by
  refine ⟨(Ivl.cyl_lo ..).le.trans hz,
    fun hx hy h k => (s.cyl_sup hx hy).le.trans (sup_le h k), ?_⟩
  intro x hx h
  rw [← Cut.gap_eq_zero]
  apply le_antisymm _ (Cut.gap_nonneg ..)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hr : 0 < 1 + (A.obj Q).rk := by linarith [(A.obj Q).rk_nonneg]
  obtain ⟨y, hy, le, g⟩ := h _ (div_pos hε hr)
  refine (Cut.gap_mono le_rfl le).trans ?_
  rw [s.cyl_gap hx hy]
  linarith [(le_div_iff₀ hr).mp g, Cut.gap_nonneg x y]

namespace Flow

variable (f : Flow A u P Q P' Q' F)
include f

private theorem mark {E : Cut S} (he : E ≤ Cut.unit) (heu : Supports u E)
    (hx : Member A u P x) (hy : Member A u P' y) (dx : Apart u x) (dy : Apart u y)
    (h : F.image (cyl A P Q x) ≤ cyl A P' Q' y) :
    cyl A P Q (x ⊗ᵤ E ⊔ (A.obj P).lo) ≤ F.rev.image (cyl A P' Q' (y ⊗ᵤ E ⊔ (A.obj P').lo)) := by
  have m : Marker u E := ⟨f.src.loc, he, heu⟩
  rw [m.cyl_mark f.src hx dx, m.cyl_mark f.dst hy dy,
    ← f.hom.image_le_iff (m.has (hx.cyl _)) (m.has (hy.cyl _))]
  exact m.maps f.hom f.apart (hx.cyl _) (hy.cyl _) (f.dst.cyl_apart dy) h

theorem maps (g : Generated A u P P' x y) :
    F.image (cyl A P Q x) ≤ cyl A P' Q' y := by
  let a := f.src.a
  rw [f.hom.image_le_iff ((g.fst a).cyl _) ((g.snd a).cyl _)]
  apply g.lift a (fun x y => cyl A P Q x ≤ F.rev.image (cyl A P' Q' y))
  · intro y _
    exact f.src.lower (f.hom.rel.rev.has_image _).1
  · exact fun _ _ _ _ _ _ h k => k.trans (Cut.image_mono_right (cyl_mono _ _ _ h))
  · intro x y z _ hy hz h k
    rw [f.dst.cyl_inf hy hz, f.hom.rev_image_inf (hy.cyl _)]
    exact le_inf h k
  · exact fun D _ h k => f.mark h k (.div D) (.div D) (f.src.div _) (f.dst.div _) (f.div _).le
  · exact fun g _ h k => f.mark h k (.slot a g) (.slot a g) (f.src.slot _) (f.dst.slot _) (f.slot _).le

end Flow

theorem Spread.rect (s : Spread A u P Q) (f g) :
    A.rect P Q f g = cyl A P Q (A.slot P f) ⊓ cyl A Q P (A.slot Q g) :=
  Ivl.rect_eq (s.a.mds.has_slot _ _) (s.a.mds.has_slot _ _) (A.bare_obj _) s.separate.symm

/-- Preserving slot cylinders suffices to map triangles forward. -/
theorem image_tri (s : Spread A u P Q) (t : Spread A u P' Q')
    (hom : F.Hom (A.box P Q) (A.box P' Q'))
    (l : ∀ g, F.image (cyl A P Q (A.slot P g)) ≤ cyl A P' Q' (A.slot P' g))
    (r : ∀ g, F.image (cyl A Q P (A.slot Q g)) ≤ cyl A Q' P' (A.slot Q' g))
    (f) :
    F.image (A.tri P Q f) ≤ A.tri P' Q' f := by
  rw [hom.image_le_iff (A.has_tri ..) (A.has_tri ..), A.tri_le]
  refine ⟨(hom.rel.rev.has_image _).1, ?_⟩
  intro i a b h
  rw [← hom.image_le_iff (A.has_tile ..) (A.has_tri ..)]
  refine le_trans ?_ (A.tile_le_tri P' Q' i h)
  rw [Slots.tile, Slots.tile, s.rect, t.rect]
  exact le_inf ((Cut.image_mono_right inf_le_left).trans (l _))
    ((Cut.image_mono_right inf_le_right).trans (r _))

structure Canal (A : Slots G ℝ S) (u : Set Wire) (P Q P' Q' : Chart G ℝ) (F : Cut S) : Prop where
  l : Flow A u P Q P' Q' F
  r : Flow A u Q P Q' P' F

theorem Canal.swap (c : Canal A u P Q P' Q' F) : Canal A u Q P Q' P' F := ⟨c.r, c.l⟩

/-- Horizontal pair isomorphism. -/
structure Ferry (A : Slots G ℝ S) (u : Set Wire) (P Q P' Q' : Chart G ℝ) (F : Cut S) : Prop
    extends Canal A u P Q P' Q' F where
  iso : F.Iso (A.box P Q) (A.box P' Q')
  widthL : P'.width = P.width
  widthR : Q'.width = Q.width

namespace Ferry

variable (f : Ferry A u P Q P' Q' F)
include f

theorem swap : Ferry A u Q P Q' P' F where
  toCanal := f.toCanal.swap
  iso := by rw [A.box_comm Q, A.box_comm Q']; exact f.iso
  widthL := f.widthR
  widthR := f.widthL

theorem tri (g) : F.image (A.tri P Q g) = A.tri P' Q' g := by
  apply (A.box P' Q').eq_of_le_of_size_eq (image_tri f.l.src f.l.dst f.l.hom
    (fun g => (f.l.slot g).le) (fun g => (f.r.slot g).le) _)
  rw [f.iso.size_image (A.has_tri ..), f.l.src.a.size f.l.src.ne, f.l.dst.a.size f.l.dst.ne,
    f.widthL, f.widthR]

theorem image_cyl (gen : Generated A u P P' x y)
    (size : (A.obj P).size x = (A.obj P').size y) :
    F.image (cyl A P Q x) = cyl A P' Q' y := by
  let a := f.l.src.a
  apply (A.box P' Q').eq_of_le_of_size_eq (f.l.maps gen)
  rw [f.iso.size_image ((gen.fst a).cyl _), f.l.src.cyl_size (gen.fst a),
    f.l.dst.cyl_size (gen.snd a), a.mds.rk_obj, a.mds.rk_obj, size, f.widthR]

end Ferry

end

end OAI.NumberTheory.Langlands.BlochKato.Convolution
