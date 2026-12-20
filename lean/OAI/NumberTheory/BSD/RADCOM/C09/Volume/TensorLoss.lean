module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic

/-!
# Lattice estimates for grids
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open OAI.NumberTheory.HeckeWeil.AR Sheet

variable {C : Sheet} [C.Length]

section
variable [C.Tensor] [C.Rectangle] [C.ProductLength] [C.PureRects]
variable {X Y : C.Ob} {U V U' V' : C.Cut}

lemma gap_mul_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    gap (U*V) (X.cross Y U' V') = gap U U' * gap V V' := by
  rw [gap_eq, gap_eq, gap_eq, Cut.len_mul hu hv, Cut.mul_inf_cross hu hu' hv hv']
  have hu₂ : U ⊓ U' ≤ X.full := inf_le_left.trans hu
  have hv₂ : V ⊓ V' ≤ Y.full := inf_le_left.trans hv
  have z := len_val ((U ⊓ U')*V) (U*(V ⊓ V'))
  rw [Cut.len_mul hu₂ hv, Cut.len_mul hu hv₂, Cut.mul_inf_mul_cut hu₂ hu hv hv₂,
      inf_eq_left.mpr inf_le_left, inf_eq_right.mpr inf_le_left, Cut.len_mul hu₂ hv₂] at z
  linarith only [z]

end

variable [C.Complete] {ι : Type*}

lemma gap_meets_le [Fintype ι] {U X : C.Cut} (h : U ≤ X) (V : ι → C.Cut) :
    gap U (meets X V) ≤ ∑ i, gap U (V i) := by
  classical
  rw [← meetsFin_univ]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => rw [meetsFin_empty, Finset.sum_empty, gap_of_le h]
  | @insert i s hi ih =>
    rw [meetsFin_insert, Finset.sum_insert hi, add_comm]
    have z := gap_inf_le U U (meetsFin X V s) (V i)
    rw [inf_idem] at z
    exact z.trans (add_le_add ih le_rfl)

variable [C.Tensor] [C.Rectangle] [C.ProductLength] [C.PureRects]
variable {X Y : C.Ob}

lemma gap_grid [Fintype ι] {U V : ι → C.Cut}
    (hu : ∀ i, U i ≤ X.full) (hv : ∀ i, V i ≤ Y.full)
    {S : C.Cut} (hs : ∀ i, S ≤ X.cross Y (U i) (V i))
    {L N : C.Cut} (hl : L ≤ Y.full) (hn : N ≤ Y.full) :
    gap (S ⊓ X.cross Y (meets X.full U) N) (X.cross Y (meets X.full U) L)
      ≤ ∑ i, gap X.full (U i) * gap (V i ⊓ N) L := by
  rw [map_meets_finite (fun Z => X.cross Y Z L)
        (fun i _ hz => Ob.cross_inf_left hz (hu i) hl),
      Ob.cross_full_left _ hl]
  refine (gap_meets_le
      (inf_le_right.trans (Ob.cross_le_full (meets_le_self ..) hn)) _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← gap_mul_cross le_rfl (hu i) (inf_le_right.trans hn) hl]
  have bound : S ⊓ X.cross Y (meets X.full U) N ≤ X.cross Y (U i) (V i ⊓ N) := by
    rw [Ob.cross_inf_right (hu i) (hv i) hn]
    exact inf_le_inf (hs i) (Ob.cross_mono _ _ (meets_le _ _ i) le_rfl)
  rw [← gap_sup' (X.full * _) _]
  exact gap_mono_left (bound.trans (sup_le_sup le_sup_left le_rfl)) _

end OAI.NumberTheory.BSD.RADCOM.C09
