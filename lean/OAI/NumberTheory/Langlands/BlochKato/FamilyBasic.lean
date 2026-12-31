module

public import OAI.NumberTheory.Langlands.BlochKato.Family
public import OAI.NumberTheory.Langlands.EN.GeoBasic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Elementary API on degree families and references
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab

variable {K : LabelKit} {G H : Geo K} {A B : Lab K}

namespace Interaction.Law

variable {J : Interaction G H} (h : J.Law)

include h

theorem lip_left (x y : State G A) (z) :
    |J x z - J y z| ≤ dist z 0 * dist x y := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · simpa only [h.zero_right, sub_zero] using h.lip x y z 0
  · simpa only [h.zero_right, sub_zero, dist_comm y x] using h.lip y x z 0

theorem lip_right (x : State G A) (z w) :
    |J x z - J x w| ≤ dist z w * dist x 0 := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · simpa only [h.zero_left, sub_zero] using h.lip x 0 z w
  · simpa only [h.zero_left, sub_zero, dist_comm w z] using h.lip x 0 w z

theorem bound (x : State G A) (z) :
    |J x z| ≤ dist z 0 * dist x 0 := by
  simpa only [h.zero_left, sub_zero] using h.lip_left x 0 z

end Interaction.Law

namespace Test

variable {T : Test G}

namespace Law

variable (h : T.Law)
include h

theorem error_nonneg (z w : T.Refs A) : 0 ≤ T.error z w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) dist_nonneg

theorem value_zero (z : T.Refs A) : T.value z 0 = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [(h.law i).zero_left, mul_zero]

theorem value_nil (x : State G A) : T.value 0 x = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Pi.zero_apply, (h.law i).zero_right, mul_zero]

theorem lip (z w : T.Refs A) (x y : State G A) :
    (T.value z x - T.value w x) - (T.value z y - T.value w y) ≤ T.error z w * dist x y := by
  simp only [value, error, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, ← mul_sub, ← mul_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.law i).lip ..) (h.nonneg i)

theorem abs_lip (z w : T.Refs A) (x y : State G A) :
    |(T.value z x - T.value w x) - (T.value z y - T.value w y)| ≤ T.error z w * dist x y :=
  abs_sub_le_iff.mpr ⟨h.lip .., by rw [dist_comm]; apply h.lip⟩

theorem lip_value (z : T.Refs A) (x y : State G A) :
    |T.value z x - T.value z y| ≤ T.error z 0 * dist x y := by
  simpa only [h.value_nil, sub_zero] using h.abs_lip z 0 x y

theorem lip_refs (z w : T.Refs A) (x : State G A) :
    |T.value z x - T.value w x| ≤ T.error z w * dist x 0 := by
  simpa only [h.value_zero, sub_zero] using h.abs_lip z w x 0

theorem bound (z : T.Refs A) (x : State G A) :
    |T.value z x| ≤ T.error z 0 * dist x 0 := by
  simpa only [h.value_nil, sub_zero] using h.lip_refs z 0 x

theorem continuous (z : T.Refs A) : Continuous (T.value z) :=
  LipschitzWith.continuous (K := ⟨_, h.error_nonneg z 0⟩)
    (LipschitzWith.of_dist_le_mul fun x y => h.lip_value z x y)

theorem value_push (e : Gate A B) (z : T.Refs A) (x : State G A) :
    T.value (T.push e z) (EN.push e x) = T.value z x :=
  Finset.sum_congr rfl fun i _ => congrArg _ ((h.law i).push_both ..)

theorem value_dilate (z : T.Refs A) (x : State G A) {r : ℝ} (hr : 0 ≤ r) :
    T.value z (dilate r x) = r * T.value z x := by
  unfold value
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [(h.law i).dilate_left _ _ hr, mul_left_comm]

end Law

theorem Adds.value_tens (h : T.Adds) (z : T.Refs A) (w : T.Refs B)
    (x : State G A) (y : State G B) :
    T.value (T.tens z w) (x ⊗ₑ y) = T.value z x + T.value w y := by
  unfold value tens
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h i x y, mul_add]

end Test

namespace Family
variable {f : Family G} {T : Test G}

theorem Law.zero_mem (h : f.Law) (A) : 0 ∈ (f A).dom := by
  simpa only [anchor_zero] using (h.anchor A 0).1

theorem Law.zero (h : f.Law) (A) : f A 0 = 0 := by
  simpa only [anchor_zero] using (h.anchor A 0).2

theorem Law.push_mem (h : f.Law) (e : Gate A B) (x : State G A) :
    push e x ∈ (f B).dom ↔ x ∈ (f A).dom := by
  refine ⟨fun hx => ?_, fun hx => (h.map_push _ hx).1⟩
  simpa only [push_symm_push] using (h.map_push e.symm hx).1

namespace Admits
variable (h : f.Admits T) (ht : T.Law)
include h ht

theorem aug_apply (z : T.Refs A) (x : State G A) :
    f.aug T z x = f A x + T.value z x :=
  (f A).perturb_apply (ht.continuous z) (h z) x

theorem aug_nil (A) : f.aug T (0 : T.Refs A) = f A := by
  have ext {a b : Concave (State G A)} : a.dom = b.dom → a.val = b.val → a = b := by
    cases a; cases b; congr!
  refine ext rfl ?_; funext x; rw [h.aug_apply ht, ht.value_nil, add_zero]

theorem aug_lip (z w : T.Refs A) (x y : State G A) :
    |(f.aug T z x - f.aug T w x) - (f.aug T z y - f.aug T w y)| ≤ T.error z w * dist x y := by
  simp only [h.aug_apply ht, add_sub_add_left_eq_sub]
  exact ht.abs_lip ..

variable (hf : f.Law)
include hf

theorem aug_zero (z : T.Refs A) : f.aug T z 0 = 0 := by
  rw [h.aug_apply ht, ht.value_zero, hf.zero, add_zero]

theorem aug_push (e : Gate A B) (z : T.Refs A) {x} (hx : x ∈ (f A).dom) :
    f.aug T (T.push e z) (push e x) = f.aug T z x := by
  rw [h.aug_apply ht, h.aug_apply ht, ht.value_push, (hf.map_push _ hx).2]

theorem aug_dilate (z : T.Refs A) {x r} (hx : x ∈ (f A).dom) (hr : 0 ≤ r) :
    f.aug T z (dilate r x) = r * f.aug T z x := by
  rw [h.aug_apply ht, h.aug_apply ht, ht.value_dilate _ _ hr,
    (hf.map_dilate hx hr).2, mul_add]

theorem aug_le (z : T.Refs A) {x} (hx : x ∈ (f A).dom) :
    f.aug T z x ≤ T.error z 0 * dist x 0 := by
  rw [h.aug_apply ht]
  exact (add_le_of_nonpos_left (hf.nonpos hx)).trans (le_of_abs_le (ht.bound ..))

end Admits
end Family
end OAI.NumberTheory.Langlands.BlochKato
