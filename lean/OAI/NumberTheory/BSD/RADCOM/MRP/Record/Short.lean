module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Ride
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Motion
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackFlag
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackSign
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ArrFlag
import OAI.NumberTheory.BSD.RADCOM.MRP.LowRank
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Short motion for low-rank riders

Suppose the sector stack carries a label, and an external automorphism
is used conditionally on this label. It shifts the extended flag if label
projectors shift the original flag. If the external automorphisms differ
from identity by low relative rank, we get a displacement bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet
open Arr Ob

theorem Arr.motion_sq_le [C.Length] [C.Complete] {A : C.Ob} {x y : C.Arr}
    (hx : x :ₒ A ⟶ A) (ix : x.Iso) (he : x ⊚ y = A.id)
    {F : A.Flag} {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ t, x.map (F.atCut t) ≤ F.atCut (t - L))
    (hs' : ∀ t, y.map (F.atCut t) ≤ F.atCut (t - L)) :
    x.motion F ^ 2 ≤ 2 * L^2 * len (x - A.id) := by
  let S : Set.Iic A.full := ⟨(x - A.id).im, by rw [Set.mem_Iic]; wt⟩
  refine MRP.low_rank_displacement (x := F) (y := x.pushFlag A F) S hL
    (((ix.via hx).len_map F).trans (one_mul _)) (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · change (x.pushFlag A F).atCut t ≤ F.atCut _
    rw [(ix.via hx).cut]
    apply hs
  · change F.atCut t ≤ (x.pushFlag A F).atCut _
    rw [(ix.via hx).cut]
    refine le_trans ?_ (map_mono x (hs' t))
    rw [← map_comp, he, map_id]
    exact le_inf le_rfl (F.atCut_le _)
  · change (x.pushFlag A F).atCut t ≤ F.atCut t ⊔ (x - A.id).im
    rw [(ix.via hx).cut]
    apply map_le_iff.mpr
    intro a ha
    have h : A.id a + (x - A.id) a = x a := by
      rwₒ [sub_apply, add_sub_cancel]
    rw [← h]
    exact Cut.add_mem_sup (A.id_mem_of_mem ha) ((x - A.id).apply_mem_im a)

namespace Stack
variable [C.Tensor] {Λ : Type} [Fintype Λ] (X : C.Stack Λ) {A : C.Ob}
variable {f : J → C.Arr} (hf : ∀ j, f j :ₒ A ⟶ A)
include hf

theorem ride_sum [Finite J] (l : Λ → J) :
    X.ride A A (fun s => f (l s)) =
      (A * X.total).sumAll (A * X.total) (fun j => f j * X.diagInd {s | l s = j}) := by
  apply (X.tensorLeft A).inc_ext (X.ride_on ..) (by wt)
  intro s
  rw [ride, diag_inc _ _ (by intro; wt), tensorLeft_inc]
  have hi : A.id * X.inc s :ₒ A * X.part s ⟶ A * X.total := by wt
  rw [sumAll_comp _ hi, sumAll_eq_single (l s) (by wt)]
  · rwₒ [← comp_mul_comp, ← comp_mul_comp, diagInd_inc, ite_eq_left (by rfl),
      id_comp, comp_id, comp_id]
  · intro j hj
    rwₒ [← comp_mul_comp, diagInd_inc, ite_eq_right (show s ∉ {s | l s = j} from Ne.symm hj), mul_zero_arr]
    congr 1; wt

variable [C.Rectangle] [C.Length] [C.ProductLength] {l : Λ → J}

theorem ride_rank {δ : ℝ} (h : ∀ j, len (f j - A.id) ≤ δ * A.rk) (l : Λ → J) :
    len (X.ride A A (fun s => f (l s)) - (A * X.total).id) ≤
      δ * (A.rk * X.total.rk) := by
  rw [← X.ride_id, ride, ride, ← diag_sub _ _ (by intro; wt), len_diag _ _ (by intro; wt),
    X.rk_total, ← mul_assoc, mul_sum]
  apply sum_le_sum
  intro s _
  rw [← sub_mul_arr (by wt), len_mul, len_id]
  exact mul_le_mul_of_nonneg_right (h _) (rk_nonneg _)

variable [Finite J] [C.Complete] {L : ℝ} {F : X.total.Flag}

theorem ride_shift
    (hs : ∀ j t, (X.diagInd {s | l s = j}).map (F.atCut t) ≤ F.atCut (t - L)) (t) :
    (X.ride A A (fun s => f (l s))).map ((A.rFlag X.total F).atCut t) ≤
      (A.rFlag X.total F).atCut (t - L) := by
  have := F.atCut_le t
  rw [atCut_rFlag, atCut_rFlag, X.ride_sum hf l]
  apply sumAll_map_le
  intro j
  rwₒ [map_mul_cut]
  exact mul_le_mul' (by wt) (hs j t)

theorem ride_short (hL : 0 ≤ L)
    (hs : ∀ j t, (X.diagInd {s | l s = j}).map (F.atCut t) ≤ F.atCut (t - L))
    (hi : ∀ j, (f j).Iso)
    {δ : ℝ} (h : ∀ j, len (f j - A.id) ≤ δ * A.rk) :
    (X.ride A A (fun s => f (l s))).motion (A.rFlag X.total F) ^ 2 ≤
      2 * L^2 * (δ * (A.rk * X.total.rk)) := by
  have hg : ∀ j, (f j).inv :ₒ A ⟶ A := by intro; wt
  have he : X.ride A A (fun s => f (l s)) ⊚ X.ride A A (fun s => (f (l s)).inv) =
      (A * X.total).id := by
    simp_rw [← X.ride_comp (fun s => hg (l s)) (fun s => hf (l s)), (hi _).comp_inv, (hf _).tgt,
      X.ride_id]
  exact (motion_sq_le (X.ride_on ..) (X.ride_iso (fun _ => hf _) (fun _ => hi _)) he hL
    (X.ride_shift hf hs) (X.ride_shift hg hs)).trans
      (mul_le_mul_of_nonneg_left (X.ride_rank hf h l) (by positivity))

end Stack
end Sheet
end OAI.NumberTheory.BSD.RADCOM
