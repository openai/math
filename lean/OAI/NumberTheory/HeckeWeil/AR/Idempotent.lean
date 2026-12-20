module

public import OAI.NumberTheory.HeckeWeil.AR.Present
public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Intrinsic indicators in a BT cone

Indicator points (equality in `InCap.size_sq_le_len`) form a rank lattice;
the equality condition is preserved on sorting, since squared norm is a valuation.
Their squared distances are `d1`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [BTCone X] {x y : X}

lemma isInd_zero : IsInd (0 : X) := ⟨le_rfl, anchor_nonneg zero_le_one, by simp⟩

lemma isInd_one : IsInd (anchor 1 : X) :=
  ⟨anchor_nonneg zero_le_one, le_rfl, by rw [size_sq_anchor, len_anchor]; simp⟩

lemma closed_isInd : IsClosed {x : X | IsInd x} :=
  isClosed_Ici.inter (isClosed_Iic.inter (isClosed_eq (by fun_prop) continuous_len))

lemma InCap.size_sq_le_len (hx : InCap 0 1 x) : size x ^ 2 ≤ len x := by
  rw [← pair_self]
  have hx' : 0 ≤ x := (anchor_zero (X := X)).symm.trans_le hx.1
  simpa using pair_mono_right hx' hx.2

namespace IsInd

lemma cap (hx : IsInd x) : InCap 0 1 x := ⟨by rw [anchor_zero]; exact hx.1, hx.2.1⟩

lemma sort (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊓ y) ∧ IsInd (x ⊔ y) := by
  have i := hx.cap.inf hy.cap
  have s := hx.cap.sup hy.cap
  refine ⟨⟨le_inf hx.1 hy.1, i.2, ?_⟩, ⟨hx.1.trans le_sup_left, s.2, ?_⟩⟩ <;>
    linarith [hx.2.2, hy.2.2, size_sq_sort x y, len_val x y, i.size_sq_le_len, s.size_sq_le_len]

lemma inf (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊓ y) := (hx.sort hy).1
lemma sup (hx : IsInd x) (hy : IsInd y) : IsInd (x ⊔ y) := (hx.sort hy).2

lemma pair_of_le (hx : IsInd x) (h : x ≤ y) (hy : y ≤ anchor 1) :
    pair x y = len x :=
  le_antisymm (by simpa using pair_mono_right hx.1 hy)
    (by rw [← hx.2.2, ← pair_self]; exact pair_mono_right hx.1 h)

lemma dist_of_le (hx : IsInd x) (hy : IsInd y) (h : x ≤ y) :
    dist x y ^ 2 = len y - len x := by
  have e := hx.pair_of_le h hy.2.1
  unfold pair at e
  linarith [hx.2.2, hy.2.2]

lemma dist_sq (hx : IsInd x) (hy : IsInd y) : dist x y ^ 2 = d1 x y := by
  rw [← dist_inf_sup, (hx.inf hy).dist_of_le (hx.sup hy) inf_le_sup, d1_eq_sub]

lemma pair_len (hx : IsInd x) (hy : IsInd y) : pair x y = len (x ⊓ y) := by
  rw [pair, hx.dist_sq hy, d1_eq_sub]
  linarith [len_val x y, hx.2.2, hy.2.2]

end IsInd

namespace IndicatorObj

/- We expose the intrinsic structure the proof will use;
not a global instance (RecognitionAPI supplies abstract instances). -/

lemma val_injective : Function.Injective (val : IndicatorObj X → X) :=
  fun _ _ h => IndicatorObj.ext h

local instance : LE (IndicatorObj X) := ⟨fun x y => x.val ≤ y.val⟩
local instance : LT (IndicatorObj X) := ⟨fun x y => x.val < y.val⟩
local instance : Min (IndicatorObj X) := ⟨fun x y => ⟨_, x.good.inf y.good⟩⟩
local instance : Max (IndicatorObj X) := ⟨fun x y => ⟨_, x.good.sup y.good⟩⟩

local instance : Lattice (IndicatorObj X) :=
  Function.Injective.lattice val val_injective Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

local instance : ValLat (IndicatorObj X) where
  len x := len x.val
  len_mono _ _ h := len_mono h
  len_val x y := ValLat.len_val x.val y.val

local instance : Strict (IndicatorObj X) := ⟨fun {_ _} h => strictMono_len (L := X) h⟩

local instance : BoundedOrder (IndicatorObj X) where
  top := ⟨_, isInd_one⟩
  bot := ⟨_, isInd_zero⟩
  le_top x := x.good.2.1
  bot_le x := x.good.1

local instance : MetricSpace (IndicatorObj X) := rankMetric _

lemma metric (p q : IndicatorObj X) : dist p q = dist p.val q.val ^ 2 :=
  (p.good.dist_sq q.good).symm

local instance : CompleteSpace (IndicatorObj X) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  have hc : CauchySeq (fun n => (f n).val) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0] at hf ⊢
    simpa only [metric, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hf.sqrt
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  have hi := closed_isInd.mem_of_tendsto hz (.of_forall fun n => (f n).good)
  refine ⟨⟨z, hi⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hz ⊢
  simp only [metric]
  simpa using hz.pow 2

/-- Indicator rank lattice with induced operations and metric `d1`. -/
abbrev intrinsic : RankLat (IndicatorObj X) := RankLat.of _ len_zero (fun _ _ => rfl)

attribute [local instance] intrinsic

lemma total_intrinsic : total (IndicatorObj X) = rate X :=
  (len_anchor 1).trans (mul_one _)

end OAI.NumberTheory.HeckeWeil.AR.IndicatorObj
