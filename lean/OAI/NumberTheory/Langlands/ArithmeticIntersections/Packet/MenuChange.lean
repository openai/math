module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.CutLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Changing a side
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι κ : Type} [Fintype κ] {S : Space}

theorem Ivl.stencil_bound {T : Cut S} {I I' J : Ivl S} {x x' y : κ → Cut S}
    (ht : T ≤ I.hi) (ht' : T ≤ I'.hi)
    (hx : ∀ i, I.Has (x i)) (hx' : ∀ i, I'.Has (x' i)) (hy : ∀ i, J.Has (y i))
    (b : J.Bare) (d : Apart (J, y) (I, x)) (d' : Apart (J, y) (I', x')) (dt : Apart (J, y) T) :
    |I.stencilSize J x y - I'.stencilSize J x' y| ≤
     (dist (T ⊓ I.lo) (T ⊓ I'.lo) +
        ∑ i, (I.hi.gap (T ⊔ I.lo) + I'.hi.gap (T ⊔ I'.lo) +
          dist (T ⊓ x i) (T ⊓ x' i))) * J.hi.rk := by
  apply abs_sub_le_iff.mpr
  constructor
  · refine (stencil_compare ht ht' hx hy b d d' dt).trans
      (mul_le_mul_of_nonneg_right (add_le_add ?_ (Finset.sum_le_sum fun i _ =>
        add_le_add (le_add_of_nonneg_right (Cut.gap_nonneg ..)) (Cut.gap_le_dist ..)))
        J.hi.rk_nonneg)
    rw [dist_comm]; exact Cut.gap_le_dist ..
  · refine (stencil_compare ht' ht hx' hy b d' d dt).trans
      (mul_le_mul_of_nonneg_right (add_le_add (Cut.gap_le_dist ..) (Finset.sum_le_sum ?_))
        J.hi.rk_nonneg)
    intro i _
    rw [dist_comm]
    exact add_le_add (le_add_of_nonneg_left (Cut.gap_nonneg ..)) (Cut.gap_le_dist ..)

theorem Ivl.stencil_dist {I I' J : Ivl S} {x x' y : κ → Cut S}
    (hx : ∀ i, I.Has (x i)) (hx' : ∀ i, I'.Has (x' i)) (hy : ∀ i, J.Has (y i))
    (b : J.Bare) (d : Apart (J, y) (I, x)) (d' : Apart (J, y) (I', x')) (hh : I.hi = I'.hi) :
    dist (I.stencilSize J x y) (I'.stencilSize J x' y) ≤
      (dist I.lo I'.lo + ∑ i, dist (x i) (x' i)) * J.hi.rk := by
  apply le_trans (stencil_bound le_rfl hh.le hx hx' hy b d d' d.fst.hiK)
  rw [inf_eq_right.mpr I.le, hh, inf_eq_right.mpr I'.le]
  apply mul_le_mul_of_nonneg_right _ J.hi.rk_nonneg
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [Cut.gap_of_le le_sup_left, Cut.gap_of_le le_sup_left, zero_add, zero_add,
    inf_eq_right.mpr (hx' i).2, ← hh, inf_eq_right.mpr (hx i).2]

namespace Slots

variable (A : Slots G ι S)

/-- Menu size (in box). -/
def serving (P Q : Chart G ι) (X Y : κ → MP G ι) : ℝ :=
  (A.box P Q).size (A.menu P Q X Y)

/-- Array of slots. -/
def items (P : Chart G ι) (X : κ → MP G ι) (i : κ) : Cut S := A.slot P (X i)

def roundItems (P K : Chart G ι) (X : κ → MP G ι) (i : κ) : Cut S :=
  (A.obj P).cyl (A.obj K) (A.items P X i)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem serving_eq (P Q : Chart G ι) (X Y : κ → MP G ι) :
    A.serving P Q X Y = (A.obj P).stencilSize (A.obj Q) (A.items P X) (A.items Q Y) := rfl

variable {A} {P Q K : Chart G ι}

section
omit [Fintype κ]

theorem MDS.has_items (h : A.MDS) (P : Chart G ι) (X : κ → MP G ι) (i) :
    (A.obj P).Has (A.items P X i) := h.has_slot ..

theorem MDS.has_round (h : A.MDS) (P K : Chart G ι) (X : κ → MP G ι) (i) :
    (A.box P K).Has (A.roundItems P K X i) :=
  (h.has_items P X i).cyl _

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

theorem Mobile.supports_items (h : A.Mobile) (P : Chart G ι) (X : κ → MP G ι) :
    Supports {P.wire} (A.obj P, A.items P X) :=
  (h.supports_obj P).prod (supports_pi.mpr fun i => h.supports_slot P (X i))

theorem Mobile.apart_items (h : A.Mobile) (e : P.wire ≠ Q.wire) (X Y : κ → MP G ι) :
    Apart (A.obj P, A.items P X) (A.obj Q, A.items Q Y) :=
  ⟨_, _, .singleton _, .singleton _, h.supports_items P X, h.supports_items Q Y, by simpa⟩

theorem Mobile.apart_round (h : A.Mobile) (e : P.wire ≠ Q.wire) (f : K.wire ≠ Q.wire)
    (X Y : κ → MP G ι) :
    Apart (A.obj Q, A.items Q Y) (A.box P K, A.roundItems P K X) := by
  let t := ({P.wire} : Set Wire) ∪ {K.wire}
  have a : Supports t (A.obj P) := (h.supports_obj P).mono subset_union_left
  have b : Supports t (A.obj K) := (h.supports_obj K).mono subset_union_right
  have r : Supports t (A.roundItems P K X) :=
    supports_pi.mpr fun i =>
      a.rectK b ((h.supports_slot P (X i)).mono subset_union_left) b.hiK
  exact ⟨_, t, .singleton _, (Local.singleton _).union (.singleton _), h.supports_items Q Y,
    (a.tensorI b).prod r, by simp [t, e.symm, f.symm]⟩

end

theorem serving_borrow (h : A.MDS) (g : A.Mobile)
    (d : P.wire ≠ Q.wire) (e : K.wire ≠ P.wire) (f : K.wire ≠ Q.wire)
    (X Y : κ → MP G ι) :
    (A.box P K).stencilSize (A.obj Q) (A.roundItems P K X) (A.items Q Y) =
      A.serving P Q X Y * max K.width 0 := by
  rw [← h.rk_obj, serving_eq]
  exact Ivl.stencil_borrow (h.has_items _ _) (h.has_items _ _) (A.bare_obj _) (A.bare_obj _)
    (g.apart_items d X Y) (g.apart_items e X X).symm.fst.symm (g.apart_items f Y Y).symm.fst.symm

theorem serving_change (h : A.MDS) (g : A.Mobile)
    {p : Pack} (d : p.wire ≠ Q.wire) (u v : MP G ι) (X X' Y : κ → MP G ι) :
    dist (A.serving ⟨p, u⟩ Q X Y) (A.serving ⟨p, v⟩ Q X' Y) ≤
      (dist u v + ∑ i, dist (u + X i) (v + X' i)) * (A.obj Q).hi.rk := by
  let P : Chart G ι := ⟨p, u⟩
  let P' : Chart G ι := ⟨p, v⟩
  have a := g.apart_items (P := P) d X Y
  have a' := g.apart_items (P := P') d X' Y
  rw [serving_eq, serving_eq]
  apply le_trans (Ivl.stencil_dist (h.has_items P X) (h.has_items P' X')
    (h.has_items Q Y) (A.bare_obj Q) a.symm a'.symm rfl)
  have lip (u v) : dist (A.atPack p u) (A.atPack p v) ≤ dist u v := by
    simpa using (h.atPack_interp p).dist_le u v
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ (Finset.sum_le_sum ?_))
    (A.obj Q).hi.rk_nonneg
  · exact lip u v
  · exact fun i _ => lip (u + X i) (v + X' i)

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
