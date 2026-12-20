module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sound
public import OAI.NumberTheory.HeckeWeil.G.WebConvolution

/-!
# Ray families with common displacement law

`Tone` packages a family of rays based at zero having common displacement law to zero
at time 1. In full webs, this implies `Sound`. We give this simple useful extra ingredient
and the displacement block APIs needed when working with `Tone`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G


open MeasureTheory Filter
open scoped Topology ENNReal

variable {σ : Type*}

section Common

variable {X : σ → Type*} [∀ i, WBT (X i)]

structure Tone (x : ∀ i : σ, ℝ → X i) : Prop where
  zero (i) : x i 0 = 0
  ray (i) : IsRay (x i)
  common (i j) : displ (x i 1) 0 = displ (x j 1) 0

lemma rev_common {A B : Type*} [WBT A] [WBT B] [LawTheory A] [LawTheory B]
    {x y : A} {x' y' : B} (h : displ x y = displ x' y') : displ y x = displ y' x' := by
  rw [← displ_rev x y, h, displ_rev]

end Common

section Tails
variable {X : σ → Type*} [∀ i, WBT (X i)] [∀ i, LawTheory (X i)]

-- Need not assume all points tight if inputs are.


lemma size_common (z : ∀ i : σ, X i) (common : ∀ i j, displ 0 (z i) = displ 0 (z j))
    (tight : ∀ i, Tight (z i)) (i j) : size (z i) = size (z j) := by
  rw [← sq_eq_sq₀ (size_nonneg _) (size_nonneg _),
    ← tight_iff_second.mp (tight i), ← tight_iff_second.mp (tight j), common i j]

lemma sz_bound_common (z : ∀ i : σ, X i) (common : ∀ i j, displ 0 (z i) = displ 0 (z j))
    (tight : ∀ i, Tight (z i)) : ∃ C, ∀ i, size (z i) ≤ C := by
  rcases isEmpty_or_nonempty σ with h | ⟨⟨i⟩⟩
  · exact ⟨0, isEmptyElim⟩
  · exact ⟨_, fun j => (size_common z common tight j i).le⟩

lemma tails_common (z : ∀ i : σ, X i) (common : ∀ i j, displ 0 (z i) = displ 0 (z j))
    (tight : ∀ i, Tight (z i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ i, dist (clip (z i) (-C) C) (z i) ≤ ε := by
  rcases isEmpty_or_nonempty σ with h | ⟨⟨i⟩⟩
  · exact ⟨0, le_rfl, isEmptyElim⟩
  obtain ⟨C, hC, ep⟩ := ((eventually_ge_atTop 0).and
    (((tight i).tendsto_clip.size.pow 2).eventually
      (lt_mem_nhds (sub_lt_self _ (sq_pos_of_pos hε))))).exists
  refine ⟨C, hC, fun j => ?_⟩
  have p := (projects_clip (z j) (neg_le_self hC)).sq_le
    (show InCap (-C) C (0 : X j) from
      ⟨anchor_nonpos (neg_nonpos.mpr hC), anchor_nonneg hC⟩)
  rw [dist_origin, dist_origin, size_common z common tight j i] at p
  have hc : ∀ k l, displ 0 (clip (z k) (-C) C) = displ 0 (clip (z l) (-C) C) := by
    intro k l
    simp only [clip, anchor, displ_inf, displ_sup]
    rw [common k l]
  rw [size_common _ hc (fun _ => (capped_clip ..).tight) j i] at p
  rw [dist_comm]
  exact le_of_sq_le_sq (by linarith) hε.le

end Tails

lemma ray_displ_left {Z : Type*} [WBT Z] [LawTheory Z]
    {z : ℝ → Z} (hr : IsRay z) (h0 : z 0 = 0) {t} (ht : 0 ≤ t) :
    displ 0 (z t) = (displ 0 (z 1)).map (t * ·) := by
  rcases le_total t 1 with h | h
  · rw [← hr.chord_fraction ht h, h0, displ_chord, fraction_eq ht h, div_one]
  · rw [← hr.chord_fraction zero_le_one h, h0, displ_chord,
        Measure.map_map (by fun_prop) (by fun_prop)]
    nth_rw 1 [← Measure.map_id (μ := displ 0 (z t))]
    congr 1
    funext s
    rw [Function.comp_apply, ← mul_assoc, mul_comm t, fraction_mul zero_le_one h, one_mul]
    rfl

lemma ray_displ_right {Z : Type*} [WBT Z] [LawTheory Z]
    {z : ℝ → Z} (hr : IsRay z) (h0 : z 0 = 0) {t} (ht : 0 ≤ t) :
    displ (z t) 0 = (displ (z 1) 0).map (t * ·) := by
  rw [← displ_rev 0, ray_displ_left hr h0 ht, ← displ_rev 0 (z 1),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext s
  simp

namespace Tone
section
variable {X : σ → Type*} [∀ i, WBT (X i)] [∀ i, LawTheory (X i)] {x : ∀ i, ℝ → X i}


lemma common_all (hx : Tone x) (i j) {t} (ht : 0 ≤ t) :
    displ (x i t) 0 = displ (x j t) 0 := by
  rw [ray_displ_right (hx.ray i) (hx.zero i) ht,
    ray_displ_right (hx.ray j) (hx.zero j) ht, hx.common i j]

lemma accel (hx : Tone x) {c : ℝ} (hc : 0 ≤ c) : Tone (fun i t => x i (t*c)) where
  zero i := by rw [zero_mul, hx.zero]
  ray i := by
    refine isRay_of_dist (v := c * dist (x i 0) (x i 1)) (fun s t hs ht => ?_)
    rw [hx.ray i (mul_nonneg hs hc) (mul_nonneg ht hc),
      ← sub_mul, abs_mul, abs_of_nonneg hc, mul_assoc]
  common i j := hx.common_all i j (mul_nonneg zero_le_one hc)

lemma sound_of_tight (hx : Tone x) (tight : ∀ i, Tight (x i 1)) : Sound x where
  zero := hx.zero
  ray := hx.ray
  speed := sz_bound_common _ (fun i j => rev_common (hx.common i j)) tight
  len_eq i j := by
    simpa only [displ_mean, len_zero, sub_zero] using
      congrArg (fun μ => ∫ t : ℝ, t ∂μ) (rev_common (hx.common i j))
  tails := tails_common _ (fun i j => rev_common (hx.common i j)) tight

end

lemma sound {X : σ → Type*} [∀ i, BT (X i)] [∀ i, LawTheory (X i)]
    {x : ∀ i, ℝ → X i} (hx : Tone x) : Sound x :=
  hx.sound_of_tight (fun _ => bt_tight _)

end Tone

variable {F : Frame} {A B : F}
open scoped BigOperators

section Stack

variable [Copies F] {W : Web F} [Lat W] [Blocks W]

lemma _root_.OAI.NumberTheory.HeckeWeil.G.call_stack (I : Slots) (x y : I → W A) (s : ℝ) :
    call (stack I x) (stack I y) s = 𝔼 i, call (x i) (y i) s := by
  rw [call, gap, ← Blocks.stack_shift, ← Blocks.stack_inf, len_stack, len_stack, ← Finset.expect_sub_distrib]
  rfl

lemma _root_.OAI.NumberTheory.HeckeWeil.G.call_mix (I : Slots) (g : I.GLQ) (x y : W (F.copy I ▣ A)) (s : ℝ) :
    call (mix I g x) (mix I g y) s = call x y s := by
  rw [call, gap, ← Blocks.mix_shift, ← Blocks.mix_inf, len_mix, len_mix]
  rfl

variable [DisplAPI.{1}] [StrikeAPI]

lemma _root_.OAI.NumberTheory.HeckeWeil.G.displ_mix (I : Slots) (g : I.GLQ) (x y : W (F.copy I ▣ A)) :
    displ (mix I g x) (mix I g y) = displ x y :=
  displ_unique (displ_int ..) (fun _ => by rw [displ_call, call_mix])


lemma _root_.OAI.NumberTheory.HeckeWeil.G.displ_stack (I : Slots) (x y : I → W A) :
    displ (stack I x) (stack I y) = (Fintype.card I : NNReal)⁻¹ • (∑ i, displ (x i) (y i)) := by
  refine displ_unique (integrable_finsetSum_measure.mpr (fun i _ =>
    displ_int ..)).smul_measure_nnreal (fun s => ?_)
  rw [call_stack, Finset.expect_eq_sum_div_card, Finset.card_univ]
  simp_rw [← displ_call]
  unfold strike
  rw [integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_natCast,
    smul_eq_mul, div_eq_inv_mul, integral_finsetSum_measure]
  intro i _
  exact ((displ_int ..).sub (integrable_const _)).sup (integrable_const _)

lemma _root_.OAI.NumberTheory.HeckeWeil.G.integral_displ_stack (I : Slots) (x y : I → W A)
    (f : ℝ → ℝ) (hf : ∀ i, Integrable f (displ (x i) (y i))) :
    (∫ t, f t ∂displ (stack I x) (stack I y)) = 𝔼 i, ∫ t, f t ∂displ (x i) (y i) := by
  rw [displ_stack, Finset.expect_eq_sum_div_card, Finset.card_univ,
      integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_natCast,
      smul_eq_mul, div_eq_inv_mul, integral_finsetSum_measure]
  exact fun i _ => hf i

end Stack


namespace Tone

variable {W : σ → Web F} [∀ i, Lat (W i)]

lemma ten [ProductDisplAPI.{1}] [∀ i, AllTight (W i)] [∀ i, TrivialCenter (W i)]
    {x : ∀ i, ℝ → W i A} {y : ∀ i, ℝ → W i B}
    (hx : Tone x) (hy : Tone y) : Tone (fun i t => x i t ⊗ᵍ y i t) where
  zero i := by rw [hx.zero, hy.zero, Web.ten_zero]
  ray i := ray_ten (hx.ray i) (hy.ray i)
  common i j := by
    rw [← Web.ten_zero, ← Web.ten_zero (W j), displ_ten_pair, displ_ten_pair,
      hx.common i j, hy.common i j]

lemma scalar [DisplAPI.{1}] (W : σ → Web F) [∀ i, Lat (W i)] (A : F) (s : ℝ) :
    Tone (fun i t => (anchor (t*s) : W i A)) where
  zero _ := by simp
  ray i := (Sound.scalar W A s).ray i
  common i j := rev_common (by simp [anchor, displ_shift_right, displ_self, Lat.rate_one])

variable [DisplAPI.{1}] [StrikeAPI]

lemma act (g : A ⟶ᵍ B) {x : ∀ i, ℝ → W i A} (hx : Tone x) :
    Tone (fun i t => g ▷ᵍ x i t) where
  zero i := by rw [hx.zero, Web.act_zero]
  ray i := ray_act g (hx.ray i)
  common i j := by rw [← Web.act_zero (W i) g, ← Web.act_zero (W j) g,
    act_displ, act_displ, hx.common i j]

variable [Copies F] [∀ i, Blocks (W i)]


lemma stack (I : Slots) (x : I → ∀ i, ℝ → W i A) (hx : ∀ k, Tone (x k)) :
    Tone (fun i t => G.stack I (fun k => x k i t)) where
  zero _ := by simp only [(hx _).zero, stack_zero]
  ray i := ray_stack _ _ (fun k => (hx k).ray i)
  common i j := by
    rw [← stack_zero (W := W i) (A := A) I, ← stack_zero (W := W j) (A := A) I,
      displ_stack, displ_stack]
    simp only [(hx _).common i j]

lemma mix (I : Slots) (g : I.GLQ) {x : ∀ i, ℝ → W i (F.copy I ▣ A)} (hx : Tone x) :
    Tone (fun i t => G.mix I g (x i t)) where
  zero _ := by rw [hx.zero, mix_zero]
  ray i := ray_mix _ g (hx.ray i)
  common i j := by
    rw [← mix_zero (W := W i) (A := A) I g, ← mix_zero (W := W j) (A := A) I g,
      displ_mix, displ_mix, hx.common i j]

end Tone

lemma Cue.tone [Copies F] (W : σ → Web F) [∀ i, Lat (W i)] [∀ i, AllTight (W i)]
    [∀ i, TrivialCenter (W i)] [∀ i, Blocks (W i)]
    [StrikeAPI] [DisplAPI.{1}] [ProductDisplAPI.{1}] (m : Cue A) :
    Tone (fun i => m.run (W i)) := by
  induction m with
  | anchor => exact Tone.scalar ..
  | act g _ h => exact h.act g
  | ten _ _ h k => exact h.ten k
  | stack I _ h => exact Tone.stack I _ h
  | mix I g _ h => exact h.mix I g

end OAI.NumberTheory.BSD.RADCOM.C02
