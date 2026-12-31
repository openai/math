module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import Mathlib.Topology.Algebra.Group.Matrix
import OAI.NumberTheory.Langlands.Adele.StrongApprox

/-!
# Strong approximation for SL

Supplement for P5 permitted subtotals, MS pulse:level (auxiliary
place usable for strong approximation). Argument from proof of
pulse:transfer: concatenate words and use additive strong
approximation (here via monoid closure).
-/

open Matrix Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

section
open Matrix.SpecialLinearGroup
variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n] [Nontrivial n]

local notation "t" => Matrix.SpecialLinearGroup.transvection

/-- Transvections generate over a field, by four-transvection formula for paired diagonals. -/
lemma word (P : SpecialLinearGroup n F → Prop)
    (tr : ∀ (i j) (h : i ≠ j) (a), P (t h a))
    (mu : ∀ A B, P A → P B → P (A * B)) (x) : P x := by
  refine diagonal_transvection_induction' P x ?_ tr mu
  intro i j h c hc
  have e : t h (c - 1) * t h.symm 1 =
      diag2n h c hc * (t h.symm c * t h (1 - c⁻¹)) := by
    ext k l
    simp [transvection_coe, add_mul, mul_add, diag2n_coe]
    rcases eq_or_ne i k with rfl | hik
    · simp [single_apply, one_apply, h.symm, mul_sub, hc]
      grind
    rcases eq_or_ne j k with rfl | hjk
    · simp [single_apply, one_apply, h, h.symm, mul_sub, hc]
      grind
    simp [hik, hjk, hik.symm, hjk.symm]
  rw [← mul_inv_eq_iff_eq_mul] at e
  rw [← e, _root_.mul_inv_rev, transvection_inv, transvection_inv]
  exact mu _ _ (mu _ _ (tr ..) (tr ..)) (mu _ _ (tr ..) (tr ..))

end

lemma all_parts {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type} [∀ i, Monoid (M i)]
    (N : Submonoid ((i : ι) → M i)) (a : ∀ i (x : M i), Pi.mulSingle i x ∈ N) (x) : x ∈ N := by
  have mem (s : Finset ι) : (fun i => if i ∈ s then x i else 1) ∈ N := by
    induction s using Finset.induction with
    | empty => simp; exact N.one_mem
    | @insert i s hi ih =>
      convert N.mul_mem (a i (x i)) ih using 1
      funext j
      by_cases e : j = i
      · subst j; simp [hi]
      · simp [e]
  simpa using mem Finset.univ

variable {K : Type} [Field K] [NumberField K]
    {n : Type} [Fintype n] [DecidableEq n] [Nontrivial n]

/-- Strong approximation for the determinant-one group of size ≥ 2.

With any omitted place, can approximate over any finite set of other
places by global elements, integral at all places besides these and
the omitted place (at infinite places no integrality condition).
-/
public theorem approxSL (om : Place K) (s : Finset (Place K)) (omitHere : om ∉ s) :
    Dense {x : ∀ v : s, SpecialLinearGroup n v.val.Comp |
      ∃ g : SpecialLinearGroup n K,
        (∀ v : s, SpecialLinearGroup.map (algebraMap K _) g = x v) ∧
        ∀ w : Place K, w ≠ om → w ∉ s → ∀ i j, algebraMap K _ (g i j) ∈ w.ring} := by
  classical
  intro x
  let S := {x : ∀ v : s, SpecialLinearGroup n v.val.Comp |
    ∃ g : SpecialLinearGroup n K,
      (∀ v : s, SpecialLinearGroup.map (algebraMap K _) g = x v) ∧
      ∀ w : Place K, w ≠ om → w ∉ s → ∀ i j, algebraMap K _ (g i j) ∈ w.ring}
  -- The desired closure is a monoid; thus need a transvection at a single place.
  let N := Submonoid.topologicalClosure {
    carrier := S
    one_mem' := ⟨1, by simp, fun w _ _ i j => by
      by_cases e : i = j <;> simp [e]⟩
    mul_mem' := by
      rintro _ _ ⟨g, f, G⟩ ⟨h, e, H⟩
      refine ⟨g * h, fun v => by rw [map_mul, f, e]; rfl, fun w a b i j => ?_⟩
      simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, map_sum, map_mul]
      exact sum_mem fun k _ => mul_mem (G w a b i k) (H w a b k j)
  }
  refine all_parts N ?_ x
  intro v z
  refine word (fun z => Pi.mulSingle v z ∈ N) ?_
    (fun _ _ a b => by rw [Pi.mulSingle_mul]; exact N.mul_mem a b) z
  intro i j h c
  -- Transvection map from additive adèles; approximate the single entry.
  let f (a : Adele K) (w : s) := SpecialLinearGroup.transvection h (a w.val)
  have cf : Continuous f := by
    refine continuous_pi fun w => Continuous.subtype_mk ?_ _
    refine continuous_const.add ?_
    refine continuous_matrix fun k l => ?_
    simp only [single_apply]
    split
    · exact Adele.continuous_eval _
    · exact continuous_const
  let z := Adele.single v.val c
  have e : f z = Pi.mulSingle v (SpecialLinearGroup.transvection h c) := by
    funext w
    by_cases hw : w = v
    · subst w; simp [z, f]
    · have ne : w.val ≠ v.val := fun e => hw (Subtype.ext e)
      simp [f, z, ne, hw]
  rw [← e]
  change f z ∈ closure S
  rw [mem_closure_iff_nhds]
  intro t ht
  let V (w : Place K) : Set w.Comp := if w = v.val then Set.univ else w.ring
  have nh : {a : Adele K | ∀ w, a w ∈ V w} ∈ 𝓝 z := by
    refine (RestrictedProduct.isOpen_box Place.isOpen_ring (V := V) ?_ ?_).mem_nhds ?_
    · intro w; unfold V; split; exact isOpen_univ; exact w.isOpen_ring
    · filter_upwards [eventually_cofinite_ne v.val] with w hw using ite_eq_right hw
    · intro w
      by_cases hw : w = v.val <;> simp [V, z, hw]
  obtain ⟨_, ⟨hV, ht'⟩, a, b, rfl⟩ := mem_closure_iff_nhds.mp (Adele.dense_diagonal_single om z) _
    (inter_mem nh (cf.continuousAt.preimage_mem_nhds ht))
  refine ⟨_, ht', SpecialLinearGroup.transvection h a, ?_, ?_⟩
  · intro w
    have hw : w.val ≠ om := ne_of_mem_of_not_mem w.prop omitHere
    ext k l
    change algebraMap K _ (SpecialLinearGroup.transvection h a |>.val k l) = _
    simp [f, hw, SpecialLinearGroup.transvection_coe, single_apply, one_apply,
      apply_ite (algebraMap _ _)]
  · intro w hw hw' k l
    have ha : algebraMap K w.Comp a ∈ w.ring := by
      have ne : w ≠ v.val := (ne_of_mem_of_not_mem v.prop hw').symm
      simpa [V, hw, ne] using hV w
    simp only [SpecialLinearGroup.transvection_coe, Matrix.add_apply, map_add]
    refine add_mem ?_ ?_
    · by_cases e : k = l <;> simp [one_apply, e]
    · rw [single_apply]; split; exact ha; simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas
