module

public import OAI.NumberTheory.Langlands.BlochKato.Square.SeamTiles
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutRectMix

/-!
# Raw gap in a binary seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

theorem gap_rect_left {S : Space} {I J : Ivl S} {x x' y : Cut S}
    (hx : I.Has x) (hx' : I.Has x') (hy : J.Has y)
    (b : J.Bare) (d : Apart (J,y) (I,x,x')) :
    (I.rect J x y).gap (I.rect J x' y) = x.gap x' * J.size y := by
  have dj := d.symm.fst.symm
  have di := d.fst.symm.snd
  rw [Ivl.gap_eq_size_sub_size (I ⊗ᵥ J),
    ← Ivl.rect_inf hx hx' hy hy b dj.fst dj.snd.fst dj.snd.snd di di, inf_idem,
    Ivl.size_rect hx hy b (d.fst.prod d.snd.fst),
    Ivl.size_rect (hx.inf hx') hy b (d.fst.prod (d.snd.fst.infK d.snd.snd)),
    ← sub_mul, ← Ivl.gap_eq_size_sub_size]

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable (A : Slots G ι S) (P Q : Post G ι)

/-- A ratio kernel w.r.t. p,q on cuts. -/
def chief [T2Space G] [SecondCountableTopology G] [ZoomGeometry]
    (j : ZIdx) (X Y : Packets G ι) : Cut S :=
  band A P Q j ⊓ ((P.cut X).box A ⊗ᵥ (Q.cut Y).box A).lo

variable {A} (h : A.Seams)
include h

section
variable {α : Type*} [MulAction Sym α] {x : α} {p q : Chart G ι}
variable (d : Apart x (p,q))
include d


private theorem apart_fixed (f X Y) :
    Apart x (A.box p q,A.tri p q f,(A.box (p.cut X) (q.cut Y)).lo) :=
  have dt := apart_box_tri h d f
  have dx : Apart x (p.cut X) := ((Chart.cut_apart _).mpr d.fst.symm).symm
  have dy : Apart x (q.cut Y) := ((Chart.cut_apart _).mpr d.snd.symm).symm
  dt.fst.prod (dt.snd.prod (dx.box h.mobile dy).loK)

private theorem apart_kernels (f X Y X' Y') :
    Apart x (A.box p q,A.kernel p q f X Y,A.kernel p q f X' Y') :=
  (apart_box_tri h d f).fst.prod ((d.fst.kernel h.mobile d.snd ..).prod
    (d.fst.kernel h.mobile d.snd ..))

omit d in
private theorem has_den (X Y) : (A.box p q).Has (A.box (p.cut X) (q.cut Y)).lo :=
  ⟨(h.mds.box_cut ..).lo_le, (A.box (p.cut X) (q.cut Y)).le⟩

omit d in
private theorem has_kernel (f X Y) : (A.box p q).Has (A.kernel p q f X Y) :=
  (A.has_tri ..).inf (has_den h ..)

end

variable {P Q} (d : Apart P Q)
include d

variable [T2Space G] [SecondCountableTopology G]
variable [ZoomGeometry]
variable (j : ZIdx)

local notation "bx" i:arg => A.box (P.get i) (Q.get i)
local notation "tri" i:arg => A.tri (P.get i) (Q.get i) (Lens.f (lens G) j)
local notation "ker" i:arg X:arg Y:arg => A.kernel (P.get i) (Q.get i) (Lens.f (lens G) j) (X i) (Y i)

theorem gap_to_chief (X Y : Packets G ι) :
    (band A P Q j).gap (chief A P Q j X Y) =
      (tri false).gap (ker false X Y) * (tri true).gap (ker true X Y) := by
  rw [chief,box_exchange h ((d.cutP Y).symm.cutP X).symm]
  have t {x y : Cut S} : x.gap (x ⊓ y) = x.gap y := by simp [Cut.gap]
  rw [t, Slots.kernel,Slots.kernel,t,t]
  exact Ivl.gap_rect_corect (A.has_tri ..) (A.has_tri ..) (has_den h ..) (has_den h ..)
    ((A.bare_obj _).tensor (A.bare_obj _))
    (apart_fixed h ((apart_fixed h (apart_axes d) ..).symm) ..)

private theorem chief_eq (X Y : Packets G ι) :
    chief A P Q j X Y =
      (bx false).rect (bx true) (ker false X Y) (tri true) ⊔
      (bx true).rect (bx false) (ker true X Y) (tri false) := by
  rw [chief,box_exchange h ((d.cutP Y).symm.cutP X).symm,Ivl.rect_comm (bx true)]
  exact Ivl.rect_inf_corect (A.has_tri ..) (A.has_tri ..) (has_den h ..) (has_den h ..)
    ((A.bare_obj _).tensor (A.bare_obj _))
    (apart_fixed h ((apart_fixed h (apart_axes d) ..).symm) ..)

theorem gap_chief (X Y X' Y' : Packets G ι) :
    (chief A P Q j X Y).gap (chief A P Q j X' Y') ≤
      (ker false X Y).gap (ker false X' Y') * (bx true).size (tri true) +
      (ker true X Y).gap (ker true X' Y') * (bx false).size (tri false) := by
  rw [chief_eq h d,chief_eq h d]
  refine (Cut.gap_sup ..).trans (add_le_add ?_ ?_) <;>
    refine (gap_rect_left (has_kernel h ..) (has_kernel h ..) (A.has_tri ..)
      ((A.bare_obj _).tensor (A.bare_obj _)) ?_).le
  · exact apart_kernels h (apart_box_tri h (apart_axes d) _).symm ..
  · exact apart_kernels h (apart_box_tri h (apart_axes d).symm _).symm ..

omit h [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G] [ZoomGeometry] in
theorem axes_wire_ne (i) : (P.get i).wire ≠ (Q.get i).wire :=
  Chart.apart_iff.mp ((d.getP i).symm.getP i).symm

variable [Infinite ι]

theorem band_le_cut (X Y : Packets G ι) :
    band A P Q j ≤ band A (P.cut X) (Q.cut Y) j := by
  have t (i) : (tri i) ≤ A.tri ((P.get i).cut (X i)) ((Q.get i).cut (Y i)) ((lens G).f j) := by
    rw [h.toGenerated.tri_cut (axes_wire_ne d i)]
    exact le_sup_left
  exact sup_le_sup (Cut.tensor_mono (t false) (t true))
    (((h.mds.box_cut ..).tensor (h.mds.box_cut ..)).lo_le)

variable [Zoom]

theorem delta_le_cut (X Y : Packets G ι) :
    (delta A P Q).hi ≤ (delta A (P.cut X) (Q.cut Y)).hi :=
  (zRep_hi_delta h d).le (zRep_hi_delta h ((d.cutP Y).symm.cutP X).symm)
    (.of_forall fun _ => band_le_cut h d ..)

end OAI.NumberTheory.Langlands.BlochKato.Square
