module

public import OAI.NumberTheory.Langlands.ED.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Vertical-horizontal calculation: stable class

`Dry` is like `Vertical` without the affine hypothesis (we also
track positive rank at zero). This class is stable under products.
For neutrality at joint widths, bound negative slopes from below
from smaller split widths, and positive slopes from above from larger.
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable [Division]
variable {R : Arith}
variable {d e : Type} [Fintype d] [Fintype e]

structure Dry (s : Scalar R) (D : Set (Width d)) (A : Diagram d R.B) : Prop
    extends s.Family D A where
  zero : 0 ∈ D
  neutral : ∀ W ∈ D, Bundle.Neutral (A W)
  pos : 0 < brank (A 0)

variable {D : Set (Width d)}
variable {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}

theorem Vertical.dry (ha : s.Vertical D A) (hs : s.Valid) (pos : 0 < brank (A 0)) :
    s.Dry D A :=
  ⟨ha.family hs,ha.zero,ha.neutral,pos⟩

theorem Dry.degree_zero (ha : s.Dry D A) : bdeg (A 0) = 0 :=
  (ha.neutral 0 ha.zero).deg

variable [PencilExtension.{0}]

namespace Family

variable [Coherent R] {W V : Width d} (ha : s.Family D A)
include ha

theorem no_negative (t) (hw : W ∈ D) (p : Width.Nonneg (V-W)) :
    Bundle.dNeg (A W) t ≤ 0 → Bundle.dNeg (A V) t ≤ 0 := by
  have hf : SendsShort s.target R.obj := fun _ _ _ _ _ h => h
  apply ha.upper.path_induction hw p (fun U => Bundle.dNeg (A U) t ≤ 0)
  intro U _ x lower _ ih
  refine (Bundle.dNeg_epic (Bundle.bip (A U) (A U)) _
    (ha.pencil.sq_epic ha.effective ha.upper hf lower) t).trans ?_
  erw [Bundle.dNeg_bip]
  exact add_nonpos ih ih

theorem no_positive (t) (hw : W ∈ D) (p : Width.Nonneg (V-W)) :
    Bundle.dPlus (A V) t ≤ 0 → Bundle.dPlus (A W) t ≤ 0 := by
  have hf : SendsShort s.target R.obj := fun _ _ _ _ _ h => h
  apply ha.upper.path_down hw p (fun U => Bundle.dPlus (A U) t ≤ 0)
  intro U u x _ _ ih
  refine (Bundle.dPlus_monic _ (Bundle.bip (A (U + twice x)) (A (U + twice x)))
    (ha.pencil.sq_short ha.effective ha.upper hf u x).monic t).trans ?_
  erw [Bundle.dPlus_bip]
  exact add_nonpos ih ih

theorem neutral_between (hw : W ∈ D) (nw : Bundle.Neutral (A W))
    (nv : Bundle.Neutral (A V)) {U}
    (p : Width.Nonneg (U-W)) (q : Width.Nonneg (V-U)) :
    Bundle.Neutral (A U) := by
  erw [Bundle.neutral_iff_dAbs] at *
  refine le_antisymm (add_nonpos ?_ ?_) (Bundle.dAbs_nonneg ..)
  · exact ha.no_positive 0 (ha.upper.up hw p) q ((Bundle.dPlus_le_dAbs ..).trans nv.le)
  · exact ha.no_negative 0 hw p ((Bundle.dNeg_le_dAbs ..).trans nw.le)

end Family

variable [Compatible R] {E : Set (Width e)}

theorem Dry.box (ha : s.Dry D A) (hb : s.Dry E B)
    {X} (hx : IsBox s.target (tensorBi _) D E A B X) :
    s.Dry (joint D E) X := by
  have hf := ha.toFamily.box hb.toFamily hx
  refine ⟨hf, zero_mem_joint ha.zero hb.zero, ?_, ?_⟩
  · have split {W V} (w : W ∈ D) (v : V ∈ E) : Bundle.Neutral (X (W.sum V)) :=
      ((ha.neutral _ w).tensor (hb.neutral _ v)).of_iso
        (R.obj.iso (hx.splitting.iso w v))
    intro U u
    obtain ⟨_,w,_,v,p⟩ := (ha.upper.mem_joint hb.upper _).mp u
    obtain ⟨_,w',_,v',q⟩ := ha.upper.exists_split_larger hb.upper U
    exact hf.neutral_between (sum_mem_joint w v) (split w v) (split w' v') p q
  · have eq := brank_iso (hx.splitting.isoAt ha.zero hb.zero Width.sum_zero_zero.symm)
    change _ = brank (_ ⊗ₒ _) at eq
    rw [eq, brank_tensor]
    exact mul_pos ha.pos hb.pos

theorem Dry.prod [Division.Laws] (ha : s.Dry D A) (hb : s.Dry E B) :
    s.Dry (joint D E) (s.prod D E A B) :=
  ha.box hb (ha.isBox hb.toFamily)

end OAI.NumberTheory.Langlands.ED.Scalar
