module

public import OAI.NumberTheory.BSD.C11.C.GrLim.Tensor
public import OAI.NumberTheory.BSD.C11.Mural.Pi
public import OAI.NumberTheory.BSD.C11.Mural.Tensor
import OAI.NumberTheory.BSD.C11.C.GrLim.TensorAPI

/-!
# Pointwise column product and tensor-product mural

One-sided compatibility. Linearizing individual inputs (total order), then taking the
pointwise tensor cell by cell, lands inside the linearization of the pointwise tensor
(choosing any linear extension on joint cells). No compatibility constraint on this
linear extension is needed.
-/

public section
namespace OAI.NumberTheory.BSD.Mural

open ShaFiniteness Stage Obj
open C11

variable {C : Stage}

theorem exists_marks_range {X Y : C.Obj} {ι : Type} [PartialOrder ι] [Finite ι]
    (m : Mural ι X Y) (i : ι) (U : X.Cut) :
    ∃ S : C.Obj, ∃ a : S ⟶ₒ X, ∃ b : S ⟶ₒ Y, m.Marks i a b ∧
      a.range ≤ U ∧ b.range = m.apply i U := by
  let V := (m.net.hi i).incl.comap U
  refine ⟨_, _, _, (m.presents i).marks.comp V.incl, ?_, ?_⟩
  · rw [Hom.range_comp, Cut.range_incl, Hom.gc]
  · rw [Hom.range_comp, Cut.range_incl, (m.presents i).apply_eq]

variable [C.Tensor] [C.TensorFlat] {I J : Type} [Finite I] [Finite J]
variable {ι : I → Type} [∀ i, PartialOrder (ι i)] [∀ i, Finite (ι i)]
variable {X Y : I → C.Obj} (m : ∀ i, Mural (ι i) (X i) (Y i))

theorem pointCut_apply_le (r : ∀ i, ι i) (U : ∀ i, (C.copies J (X i)).Cut) :
    pointCut (fun i => ((m i).cp J).apply (r i) (U i)) ≤
      ((Mural.tensor m).cp J).apply r (pointCut U) := by
  choose S a b hm ha hb using fun i => ((m i).cp J).exists_marks_range (r i) (U i)
  have H : ((Mural.tensor m).cp J).Marks r (pointTensor a) (pointTensor b) := by
    intro x
    apply (ink_cp ..).mpr
    intro j
    have Hj : ∀ i, (m i).Marks (r i) (eval _ j ∘ₒ a i) (eval _ j ∘ₒ b i) :=
      fun i s => (ink_cp ..).mp (hm i s) j
    exact Marks.tensor Hj x
  simp_rw [← hb, ← range_pointTensor]
  have he := H.apply_map ⊤
  rw [Hom.map_top, Hom.map_top] at he
  rw [← he]
  exact apply_mono _ _ (range_pointTensor_le ha)

theorem pointCut_linear_le [C.Full] [∀ i, Std.Total (α := ι i) (· ≤ ·)]
    (U : ∀ i, (C.copies J (X i)).Cut) :
    pointCut (fun i => ((m i).cp J).linear (U i)) ≤
      ((Mural.tensor m).cp J).linear (pointCut U) := by
  let M := (Mural.tensor m).cp J
  cases nonempty_fintype (∀ i, ι i)
  refine Ortho.le_of_map_le M.sum_pin (fun r => ?_)
  have hpin : M.pin r = Hom.piMap fun _ => Hom.tensor (fun i => (m i).pin (r i)) := by
    rw [show M = (Mural.tensor m).cp J from rfl, pin_cp, pin_tensor]
  rw [hpin, map_pointCut]
  simp_rw [← pin_cp, map_pin_linear_eq]
  refine (pointCut_apply_le m r U).trans (?_ : M.apply _ _ ≤ M.linear _)
  refine le_trans ?_ (M.split_linear _ r)
  rw [M.map_pin_linear]
  exact M.apply_mono r le_sup_right

end OAI.NumberTheory.BSD.Mural
