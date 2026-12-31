module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Split
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Collapse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replicate

/-!
# Row-counting for microscopic bands
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

open Langlands

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

/-- P: source chart. Q: fixed opposite chart. R: passive chart of reduced width.
F: fixed multi-profile of mass R.width, for stitching. -/
structure Fan (A : Slots G ι S) (P Q R : Chart G ι) (F : MP G ι) : Prop extends A.Scene where
  pq : Apart P Q
  pr : Apart P R
  qr : Apart Q R
  rp : 0 < R.width
  cut : F.mass = R.width
  room : R.width < P.width
  small : P.width - R.width ≤ 1

/-- The triple-space intersection. -/
def knot (A : Slots G ι S) (f v : Profile G) (P Q R : Chart G ι) : Cut S :=
  (A.box P Q).cyl (A.obj R) (A.tri P Q f) ⊓
    (A.box P R).cyl (A.obj Q) (A.tri P R v)

/-- Row over X, modulo D on Q,R. -/
def row (A : Slots G ι S) (f : Profile G)
    (P Q R : Chart G ι) (X : MP G ι) : Cut S :=
  (A.obj P).corect (A.box Q R) (A.slot P X) (A.tri Q R f.dual)

namespace Fan

variable (h : A.Fan P Q R F) (f v : Profile G)

/-- Count error in row X. -/
def meter (_h : A.Fan P Q R F) (f v : Profile G) (X : MP G ι) : ℝ :=
  ((A.knot f v P Q R) ⊓ A.row f P Q R (F ⊔ X)).gap (A.row f P Q R F)

theorem meter_nonneg (X) : 0 ≤ h.meter f v X :=
  Cut.gap_nonneg ..

theorem meter_le (X) :
    h.meter f v X ≤ (A.knot f v P Q R).gap (A.row f P Q R F) :=
  Cut.gap_mono_left inf_le_left _

include h

theorem row_mono : Monotone (A.row f P Q R) :=
  fun _ _ e => Ivl.corect_mono _ _ (h.mds.slot_mono _ e) le_rfl

theorem target_sep : Apart (A.box Q R, A.tri Q R f.dual) P :=
  ((Apart.box h.mobile h.pq h.pr).prod (Apart.tri h.mobile h.pq h.pr _)).symm

theorem row_inf (X Y : MP G ι) (hd : (X ⊔ Y).mass ≤ P.width) :
    A.row f P Q R X ⊓ A.row f P Q R Y = A.row f P Q R (X ⊓ Y) := by
  have d := h.target_sep f
  unfold row
  rw [h.mds.slot_inf P hd, Ivl.corect_inf_left (h.mds.has_slot ..) (h.mds.has_slot ..)
    (A.has_tri ..) ((A.bare_obj _).tensor (A.bare_obj _))
      ((h.mobile.apart_obj d).prod
      ((h.mobile.apart_slot d _).prod (h.mobile.apart_slot d _)))]

theorem meter_eq (X) :
    h.meter f v X = (A.knot f v P Q R ⊓ A.row f P Q R (F ⊔ X)).rk -
      (A.knot f v P Q R ⊓ A.row f P Q R F).rk := by
  rw [meter, Cut.gap, inf_assoc, inf_eq_right.mpr (h.row_mono f le_sup_left)]

theorem meter_pair {X Y : MP G ι} (d : Disjoint X Y)
    (hd : X.mass + Y.mass ≤ P.width - R.width) :
    h.meter f v X + h.meter f v Y ≤ h.meter f v (X ⊔ Y) := by
  have hd' : ((F ⊔ X) ⊔ (F ⊔ Y)).mass ≤ P.width := by
    rw [sup_sup_sup_comm, sup_idem]
    linarith [MP.mass_sup_le_add X Y, MP.mass_sup_le_add F (X ⊔ Y), h.cut]
  have l : (F ⊔ X) ⊓ (F ⊔ Y) = F := by
    trans F ⊔ (X ⊓ Y)
    · ext i x
      exact (sup_inf_left (F i x) (X i x) (Y i x)).symm
    rw [d.eq_bot, sup_bot_eq]
  rw [h.meter_eq, h.meter_eq, h.meter_eq, sub_add_sub_comm,
    ← Cut.rk_sup_add_rk_inf, inf_inf_inf_comm, inf_idem, h.row_inf _ _ _ hd', l]
  rw [← sub_sub, add_sub_cancel_right]
  exact sub_le_sub (Cut.rk_mono (sup_le
    (inf_le_inf le_rfl (h.row_mono f (sup_le_sup le_rfl le_sup_left)))
    (inf_le_inf le_rfl (h.row_mono f (sup_le_sup le_rfl le_sup_right))))) le_rfl

end Fan
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
