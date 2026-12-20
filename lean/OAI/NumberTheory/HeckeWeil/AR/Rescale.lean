module

public import Mathlib.Topology.UniformSpace.Equiv
public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Rescaling

Distances and lengths both rescale by c. Rates stay invariant. For
nonpositive c we use rescale factor 1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

@[ext] structure Rescale (c : ℝ) (X : Type*) where
  val : X

def rescale (c : ℝ) {X : Type*} (x : X) : Rescale c X := ⟨x⟩

namespace Rescale

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

def factor (c : ℝ) : ℝ := if 0 < c then c else 1

lemma factor_pos (c : ℝ) : 0 < factor c := by unfold factor; split <;> positivity

variable {c : ℝ} {X : Type*}

lemma factor_eq (hc : 0 < c) : factor c = c := ite_eq_left hc

@[simp] lemma val_rescale (c : ℝ) (x : X) : (rescale c x).val = x := rfl
@[simp] lemma rescale_val (x : Rescale c X) : rescale c x.val = x := rfl

lemma val_injective : Function.Injective (val : Rescale c X → X) := fun _ _ => Rescale.ext
lemma rescale_injective (c : ℝ) : Function.Injective (rescale c : X → Rescale c X) :=
  fun _ _ => congrArg val

instance [Zero X] : Zero (Rescale c X) := ⟨⟨0⟩⟩
@[simp] lemma val_zero [Zero X] : (0 : Rescale c X).val = 0 := rfl
@[simp] lemma rescale_zero [Zero X] (c : ℝ) : rescale c (0 : X) = 0 := rfl

section
variable [MetricSpace X]

instance : MetricSpace (Rescale c X) where
  dist x y := factor c * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle ..) (factor_pos _).le
  eq_of_dist_eq_zero h := Rescale.ext <| dist_eq_zero.mp <|
    (mul_eq_zero.mp h).resolve_left (factor_pos _).ne'

lemma dist_eq (x y : Rescale c X) : dist x y = factor c * dist x.val y.val := rfl
lemma dist_rescale (c : ℝ) (x y : X) :
    dist (rescale c x) (rescale c y) = factor c * dist x y := rfl

lemma size_eq [Zero X] (x : Rescale c X) : size x = factor c * size x.val := rfl
lemma size_rescale [Zero X] (c : ℝ) (x : X) : size (rescale c x) = factor c * size x := rfl

lemma pair_val [Zero X] (x y : Rescale c X) :
    pair x y = factor c ^ 2 * pair x.val y.val := by
  rw [pair, pair, size_eq, size_eq, dist_eq]
  ring

lemma pair_rescale [Zero X] (c : ℝ) (x y : X) :
    pair (rescale c x) (rescale c y) = factor c ^ 2 * pair x y :=
  pair_val ..

lemma uniformContinuous_rescale (c : ℝ) : UniformContinuous (rescale c (X := X)) :=
  LipschitzWith.uniformContinuous (K := ⟨factor c, (factor_pos _).le⟩)
    (.of_dist_le_mul fun _ _ => le_rfl)

lemma uniformContinuous_val : UniformContinuous (val : Rescale c X → X) :=
  LipschitzWith.uniformContinuous (K := ⟨(factor c)⁻¹, inv_nonneg.mpr (factor_pos _).le⟩)
    (.of_dist_le_mul fun _ _ => (inv_mul_cancel_left₀ (factor_pos _).ne' _).ge)

@[fun_prop] lemma continuous_rescale (c : ℝ) : Continuous (rescale c (X := X)) :=
  (uniformContinuous_rescale c).continuous

@[fun_prop] lemma continuous_val : Continuous (val : Rescale c X → X) :=
  uniformContinuous_val.continuous

def equivalence (c : ℝ) (X : Type*) [MetricSpace X] : UniformEquiv X (Rescale c X) where
  toFun := rescale c
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := uniformContinuous_rescale c
  uniformContinuous_invFun := uniformContinuous_val

instance [CompleteSpace X] : CompleteSpace (Rescale c X) :=
  (equivalence _ _).completeSpace_iff.mp inferInstance

variable [Space X]

instance : Space (Rescale c X) where
  segment a b t := by
    refine ⟨rescale c (chord a.val b.val t), fun z => ?_⟩
    simp only [dist_eq, val_rescale]
    convert! mul_le_mul_of_nonneg_left (cn a.val b.val t z.val) (sq_nonneg (factor c)) using 1 <;>
      ring

lemma rescale_chord (c : ℝ) (x y : X) (t : I) :
    rescale c (chord x y t) = chord (rescale c x) (rescale c y) t := by
  apply eq_chord
  · rw [dist_rescale, dist_rescale, dist_chord_left, mul_left_comm]
  · rw [dist_rescale, dist_rescale, dist_chord_right, mul_left_comm]

@[simp] lemma val_chord (x y : Rescale c X) (t : I) :
    (chord x y t).val = chord x.val y.val t :=
  congrArg val (rescale_chord c x.val y.val t).symm

end

instance [Cat X] : Cat (Rescale c X) where
  comparison := inferInstance
  complete := inferInstance

section
variable [Cone X]

instance : Cone (Rescale c X) where
  dil t x := rescale c (dil t x.val)
  dil_nonpos ht x := Rescale.ext (dil_nonpos ht x.val)
  dil_one x := Rescale.ext (dil_one x.val)
  dil_mul ht hs x := Rescale.ext (dil_mul ht hs x.val)
  dist_dil ht x y := by rw [dist_rescale, dist_eq x, dist_dil ht, mul_left_comm]
  dist_dil_self ht hs x := by rw [dist_rescale, size_eq x, dist_dil_self ht hs, mul_left_comm]

lemma rescale_dil (c : ℝ) (t : ℝ) (x : X) :
    rescale c (dil t x) = dil t (rescale c x) := rfl
@[simp] lemma val_dil (t : ℝ) (x : Rescale c X) :
    (dil t x).val = dil t x.val := rfl

lemma rescale_cadd (c : ℝ) (x y : X) :
    rescale c (cadd x y) = cadd (rescale c x) (rescale c y) := by
  rw [cadd_eq, cadd_eq, rescale_dil, rescale_chord]

@[simp] lemma val_cadd (x y : Rescale c X) :
    (cadd x y).val = cadd x.val y.val :=
  congrArg val (rescale_cadd c x.val y.val).symm

end

instance [Len X] : Len (Rescale c X) := ⟨fun x => factor c * len x.val⟩
lemma len_eq [Len X] (x : Rescale c X) : len x = factor c * len x.val := rfl
lemma len_rescale [Len X] (c : ℝ) (x : X) : len (rescale c x) = factor c * len x := rfl

section
variable [Axis X]

instance : Axis (Rescale c X) where
  shift x t := rescale c (shift x.val (t / factor c))
  rate := rate X
  rate_nonneg := rate_nonneg
  shift_zero x := Rescale.ext (by simp)
  shift_shift x s t := Rescale.ext (by simp [shift_shift, add_div])
  len_zero := by rw [len_eq, val_zero, len_zero, mul_zero]
  len_shift x s := by
    rw [len_rescale, len_eq x, len_shift]
    field_simp [(factor_pos c).ne']

@[simp] lemma rate_rescale (c : ℝ) : rate (Rescale c X) = rate X := rfl

@[simp] lemma val_shift (x : Rescale c X) (t : ℝ) :
    (shift x t).val = shift x.val (t / factor c) := rfl

lemma rescale_shift (c : ℝ) (x : X) (t : ℝ) :
    rescale c (shift x t) = shift (rescale c x) (factor c * t) :=
  Rescale.ext (by rw [val_shift, mul_div_cancel_left₀ _ (factor_pos c).ne']; rfl)

@[simp] lemma val_anchor (t : ℝ) :
    (anchor t : Rescale c X).val = anchor (t / factor c) := rfl

lemma rescale_anchor (c : ℝ) (t : ℝ) :
    rescale c (anchor t : X) = anchor (factor c * t) := rescale_shift c 0 t

end

instance [Axial X] : Axial (Rescale c X) where
  dist_sq_shift x y s := by
    rw [dist_eq, val_shift, dist_eq x, len_eq x, len_eq y, rate_rescale, mul_pow, dist_sq_shift]
    field_simp [(factor_pos c).ne']

instance [AxialCone X] : AxialCone (Rescale c X) where

section
variable [Lattice X]

instance : LE (Rescale c X) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (Rescale c X) := ⟨fun x y => x.val < y.val⟩
instance : Min (Rescale c X) := ⟨fun x y => rescale c (x.val ⊓ y.val)⟩
instance : Max (Rescale c X) := ⟨fun x y => rescale c (x.val ⊔ y.val)⟩
instance : Lattice (Rescale c X) :=
  Function.Injective.lattice val val_injective Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

lemma le_iff_val {x y : Rescale c X} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp] lemma rescale_le_rescale {x y : X} : rescale c x ≤ rescale c y ↔ x ≤ y := Iff.rfl

@[simp] lemma val_inf (x y : Rescale c X) : (x ⊓ y).val = x.val ⊓ y.val := rfl
lemma rescale_inf (c : ℝ) (x y : X) : rescale c (x ⊓ y) = rescale c x ⊓ rescale c y := rfl

@[simp] lemma val_sup (x y : Rescale c X) : (x ⊔ y).val = x.val ⊔ y.val := rfl
lemma rescale_sup (c : ℝ) (x y : X) : rescale c (x ⊔ y) = rescale c x ⊔ rescale c y := rfl

end

instance [ValLat X] : ValLat (Rescale c X) where
  len_mono _ _ h := mul_le_mul_of_nonneg_left (len_mono (le_iff_val.mp h)) (factor_pos _).le
  len_val x y := by simp only [len_eq, val_inf, val_sup, ← mul_add, len_val]

lemma gap_eq [ValLat X] (x y : Rescale c X) : gap x y = factor c * gap x.val y.val := by
  simp only [gap, len_eq, val_inf, mul_sub]

section
variable [ShiftLat X]

instance : ShiftLat (Rescale c X) where
  shift_mono _ _ _ h := le_iff_val.mpr (shift_mono _ (le_iff_val.mp h))
  monotone_shift x _ _ h := monotone_shift x.val (div_le_div_of_nonneg_right h (factor_pos _).le)

lemma call_eq (x y : Rescale c X) (t : ℝ) :
    call x y t = factor c * call x.val y.val (t / factor c) := gap_eq ..

lemma call_rescale (c : ℝ) (x y : X) (t : ℝ) :
    call (rescale c x) (rescale c y) (factor c * t) = factor c * call x y t := by
  rw [call_eq, mul_div_cancel_left₀ _ (factor_pos _).ne']; rfl

lemma capped_iff {x : Rescale c X} : Capped x ↔ Capped x.val := by
  constructor
  · rintro ⟨_, _, ha, hb⟩
    exact ⟨_, _, le_iff_val.mp ha, le_iff_val.mp hb⟩
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨factor c * a, factor c * b, ?_, ?_⟩ <;> rw [← rescale_anchor]
    · exact rescale_le_rescale.mpr ha
    · exact rescale_le_rescale.mpr hb

end

instance [WBT X] : WBT (Rescale c X) where
  dist_sq_sort x y z w := by
    simp only [dist_eq, val_inf, val_sup, mul_pow, ← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_sq_sort ..) (sq_nonneg _)

lemma tight_iff [WBT X] {x : Rescale c X} : Tight x ↔ Tight x.val :=
  ⟨fun h => map_mem_closure continuous_val h fun _ => capped_iff.mp,
    fun h => map_mem_closure (continuous_rescale c) h fun _ => capped_iff.mpr⟩

instance [BT X] : BT (Rescale c X) where
  tight x := tight_iff.mpr (bt_tight x.val)

instance [WBTCone X] : WBTCone (Rescale c X) where
  dil_mono t _ _ h := dil_mono t (le_iff_val.mp h)

instance [BTCone X] : BTCone (Rescale c X) where

end Rescale

end OAI.NumberTheory.HeckeWeil.AR
