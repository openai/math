module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotDivisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory

/-!
# Divisor evaluation corollaries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {D E : A.Divisor}

namespace Represents

variable [A.DivisorAlgebra]

lemma seq (ha : D.Rep P Q a) (hb : E.Rep Q R b) :
    (D + E).Rep P R (a ≫ₖ b) :=
  (DivisorAlgebra.isSum D E).seq ha hb

lemma add_apply (ha : D.Rep P Q a) (E : A.Divisor) :
    (D + E : A.Divisor) P = a.rev.image (E Q) :=
  (DivisorAlgebra.isSum D E).apply ha

lemma image_add (ha : D.Rep P Q a) (h : A.MDS) (E : A.Divisor) :
    a.image ((D + E : A.Divisor) P) = E Q := by
  rw [ha.add_apply E,(ha.good.epic h).image_rev_image (E.has Q)]

/-- P1 stabilization:residuation. -/
lemma image_residual (hle : D ≤ E) (ha : (E - D).Rep P Q a) (h : A.MDS) :
    a.image (E P) = D Q := by
  rw [← ha.image_add h D,tsub_add_cancel_of_le hle]

end Represents

namespace Divisor

variable [A.DivisorLaws] (h : A.Scene)
include h

lemma size_inf (hd : D.deg ≤ P.width) (he : E.deg ≤ P.width) :
    (A.obj P).size (D P ⊓ E P) =
      max (D ⊓ E : A.Divisor).deg (D.deg + E.deg - P.width) := by
  let := h.divisorAlgebra
  have g := (A.obj P).size_sup_add_size_inf (D P) (E P)
  have e : (D ⊔ E : A.Divisor).deg + (D ⊓ E : A.Divisor).deg = D.deg + E.deg := by
    rw [← deg_add, sup_add_inf, deg_add]
  rw [D.size_eq_deg h.mds hd,E.size_eq_deg h.mds he,← D.sup_apply E h,
    size _ h.mds,max_eq_left (D.nonneg.trans hd)] at g
  rcases le_total (D ⊔ E : A.Divisor).deg P.width with w|w
  · rw [min_eq_left w] at g
    rw [max_eq_left (by linarith)]
    linarith
  · rw [min_eq_right w] at g
    rw [max_eq_right (by linarith)]
    linarith

lemma inf_apply_iff (hd : D.deg ≤ P.width) (he : E.deg ≤ P.width) :
    (D ⊓ E : A.Divisor) P = D P ⊓ E P ↔ (D ⊔ E : A.Divisor).deg ≤ P.width := by
  let := h.divisorAlgebra
  have hlo : (D ⊓ E : A.Divisor).deg ≤ P.width := (deg_mono inf_le_left).trans hd
  have e : (D ⊔ E : A.Divisor).deg + (D ⊓ E : A.Divisor).deg = D.deg + E.deg := by
    rw [← deg_add,sup_add_inf,deg_add]
  constructor
  · intro heq
    have g := size_inf h hd he
    rw [← heq,size_eq_deg _ h.mds hlo,eq_comm,max_eq_left_iff] at g
    linarith
  · intro w
    refine Ivl.eq_of_le_of_size_ge (I := A.obj P)
      (le_inf (monotone P inf_le_left) (monotone P inf_le_right)) ?_
    rw [size_inf h hd he,size_eq_deg _ h.mds hlo,max_le_iff]
    exact ⟨le_rfl,by linarith⟩

lemma inf_apply (hp : (D ⊔ E : A.Divisor).deg ≤ P.width) :
    (D ⊓ E : A.Divisor) P = D P ⊓ E P := by
  let := h.divisorAlgebra
  exact (inf_apply_iff h ((deg_mono le_sup_left).trans hp)
    ((deg_mono le_sup_right).trans hp)).mpr hp

variable [A.DivisorAlgebra] {α : Type*}

lemma sup'_apply (s : Finset α) (hs : s.Nonempty) (f : α → A.Divisor) (P) :
    (s.sup' hs f) P = s.sup' hs (fun i => f i P) := by
  let m : SupHom A.Divisor (Cut S) := ⟨fun D => D P,fun D E => D.sup_apply E h P⟩
  exact map_finset_sup' m hs f

/-- P1 stabilization:eq-span (including the small-width convention). -/
lemma size_sup' (s : Finset α) (hs : s.Nonempty) (f : α → A.Divisor) (P) :
    (A.obj P).size (s.sup' hs (fun i => f i P)) =
      min (s.sup' hs f).deg (max P.width 0) := by
  rw [← sup'_apply h,size _ h.mds]

end Divisor
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
