module
public import OAI.NumberTheory.HeckeWeil.G.Beam
public import OAI.NumberTheory.HeckeWeil.G.Reset
public import OAI.NumberTheory.HeckeWeil.AR.Charge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Charge and fee calculus -/

open OAI.NumberTheory.HeckeWeil.AR Filter Finset
open scoped BigOperators Topology

variable {P : Type} {ν : P → ℝ}

namespace Bare

variable (S : Bare ν) {A B : S.F}

section
variable (v : P)

lemma charge_act (g : A ⟶ᵍ B) (x : S.X A) (z : S.Y v A) :
    charge (S.R v) (g ▷ᵍ x) (g ▷ᵍ z) = charge (S.R v) x z :=
  tendsto_nhds_unique_of_eventuallyEq ((S.solar v).tendsto_pair ..)
    ((S.solar v).tendsto_pair ..)
    (.of_forall fun _ => by simp only [← act_dil, S.R_act, Web.pair_act])

lemma charge_mix (I : Slots) (g : I.GLQ)
    (x : S.X (S.F.copy I ▣ A)) (z : S.Y v (S.F.copy I ▣ A)) :
    charge (S.R v) (mix I g x) (mix I g z) = charge (S.R v) x z :=
  tendsto_nhds_unique_of_eventuallyEq ((S.solar v).tendsto_pair ..)
    ((S.solar v).tendsto_pair ..)
    (.of_forall fun _ => by simp only [← mix_dil, S.R_mix, pair_mix])

lemma charge_stack (I : Slots) (x : I → S.X A) (z : I → S.Y v A) :
    charge (S.R v) (stack I x) (stack I z) = 𝔼 i, charge (S.R v) (x i) (z i) :=
  tendsto_nhds_unique_of_eventuallyEq ((S.solar v).tendsto_pair ..)
    (tendsto_avg fun _ => (S.solar v).tendsto_pair ..)
    (.of_forall fun _ => by simp only [← stack_dil, S.R_stack, pair_stack, expect_div])

lemma charge_ten (x : S.X A) (y : S.X B) (z : S.Y v A) (w : S.Y v B) :
    charge (S.R v) (x ⊗ᵍ y) (z ⊗ᵍ w) =
      charge (S.R v) x z + charge (S.R v) y w + len x * len w + len y * len z := by
  apply tendsto_nhds_unique_of_eventuallyEq ((S.solar v).tendsto_pair ..)
    (((((S.solar v).tendsto_pair ..).add ((S.solar v).tendsto_pair ..)).add_const _).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← ten_dil, S.R_ten, pair_ten_left_dev (S.center_dev_R ..) (S.center_dev_R ..),
    S.len_R, S.len_R, len_dil ht.le, len_dil ht.le]
  field_simp

end

variable (s : Finset P)

lemma fee_act (g : A ⟶ᵍ B) (x m : S.X A) (z : ∀ v, S.Y v A) :
    S.fee s (g ▷ᵍ x) (g ▷ᵍ m) (fun v => g ▷ᵍ z v) = S.fee s x m z := by
  simp [fee, charge_act]

lemma fee_mix (I : Slots) (g : I.GLQ) (x m : S.X (S.F.copy I ▣ A))
    (z : ∀ v, S.Y v (S.F.copy I ▣ A)) :
    S.fee s (mix I g x) (mix I g m) (fun v => mix I g (z v)) = S.fee s x m z := by
  simp [fee, charge_mix]

lemma fee_stack (I : Slots) (x m : I → S.X A) (z : I → ∀ v, S.Y v A) :
    S.fee s (stack I x) (stack I m) (fun v => stack I (fun i => z i v)) =
      𝔼 i, S.fee s (x i) (m i) (z i) := by
  simp [fee, charge_stack, pair_stack, expect_sum_comm, ← mul_expect, expect_sub_distrib]

lemma fee_ten (x : S.X A) (y : S.X B)
    {m : S.X A} {n : S.X B} {z : ∀ v, S.Y v A} {w : ∀ v, S.Y v B}
    (hm : ∀ v, len (z v) = len m) (hn : ∀ v, len (w v) = len n) :
    S.fee s (x ⊗ᵍ y) (m ⊗ᵍ n) (fun v => z v ⊗ᵍ w v) = S.fee s x m z + S.fee s y n w := by
  rw [fee, fee, fee, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [charge_ten, pair_ten_left_dev (center_dev ..) (center_dev ..), hm, hn]
  ring

lemma fee_shift (x : S.X A) (t : ℝ)
    {m : S.X A} {z : ∀ v, S.Y v A} (hm : ∀ v, len (z v) = len m) :
    S.fee s (shift x t) m z = S.fee s x m z := by
  simp [fee, pair_shift_left, fun v => (S.solar (A := A) v).charge_shift_left, hm]

lemma fee_zero (m : S.X A) (z : ∀ v, S.Y v A) : S.fee s 0 m z = 0 := by
  simp [fee, fun v => (S.solar (A := A) v).charge_zero_left]

lemma fee_ref_zero (x : S.X A) : S.fee s x 0 0 = 0 := by
  simp [fee, fun v => (S.solar (A := A) v).charge_zero_right]

lemma fee_ref_shift (x m : S.X A) (z : ∀ v, S.Y v A) (t : ℝ) :
    S.fee s x (shift m t) (fun v => shift (z v) t) = S.fee s x m z := by
  simp [fee, pair_shift_right, fun v => (S.solar (A := A) v).charge_shift_right]

lemma fee_dil {t : ℝ} (ht : 0 ≤ t) (x m : S.X A) (z : ∀ v, S.Y v A) :
    S.fee s (dil t x) m z = t * S.fee s x m z := by
  rw [fee, fee, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [pair_dil_left ht, (S.solar v).charge_dil ht]
  ring

lemma fee_nonneg (x m : S.X A) : 0 ≤ S.fee s x m (fun v => S.R v m) :=
  sum_nonneg fun v _ => mul_nonneg (S.pos v).le (sub_nonneg.mpr ((S.solar v).pair_le_charge ..))

lemma tendsto_fee {ι : Type*} {l : Filter ι} {x m : ι → S.X A}
    {z : ι → ∀ v, S.Y v A} {x' m' z'}
    (hx : Tendsto x l (𝓝 x')) (hm : Tendsto m l (𝓝 m'))
    (hz : ∀ v, Tendsto (fun i => z i v) l (𝓝 (z' v))) :
    Tendsto (fun i => S.fee s (x i) (m i) (z i)) l (𝓝 (S.fee s x' m' z')) :=
  tendsto_finsetSum s fun v _ =>
    (((S.solar v).tendsto_charge hx (hz v)).sub (hx.pair hm)).const_mul _

lemma fee_sub_le (x y m : S.X A) (z : ∀ v, S.Y v A) :
    S.fee s x m z - S.fee s y m z ≤
      (∑ v ∈ s, ν v * (size (z v) + size m)) * dist x y := by
  rw [fee, fee, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_sub, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (S.pos v).le
  linarith [(abs_le.mp ((S.solar v).abs_charge_sub_left x y (z v))).2,
    (abs_le.mp (abs_pair_sub_left x y m)).1]

end Bare

variable {S : Bare ν}

namespace Tests

variable (T : Tests S) {A : S.F}

lemma zero (A : S.F) : T.test (S.X.o A) 0 := by
  simpa using! T.anchor A 0

variable {m : S.X A} {z : ∀ v, S.Y v A}

lemma length (hm : T.test m z) (v : P) : len (z v) = len m := by
  simpa [len_shift, Lat.rate_one, ← sub_eq_add_neg, sub_eq_zero]
    using (T.centered hm v).len_zero

lemma shift (hm : T.test m z) (t : ℝ) :
    T.test (shift m t) (fun v => shift (z v) t) := by
  simpa [AR.anchor, ten_shift, Lat.act_shift] using
    T.act (S.F.unitor A) (T.ten hm (T.anchor _ t))

lemma fee_mono (hm : T.test m z) (x : S.X A)
    {s t} (hs : T.must ⊆ s) (hst : s ⊆ t) :
    S.fee s x m z ≤ S.fee t x m z := by
  refine sum_le_sum_of_subset_of_nonneg hst fun v _ hv => ?_
  rw [T.aligned hm v (fun h => hv (hs h))]
  exact mul_nonneg (S.pos v).le (sub_nonneg.mpr ((S.solar v).pair_le_charge ..))

end OAI.NumberTheory.HeckeWeil.G.Tests
