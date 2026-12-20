module

public import OAI.NumberTheory.BSD.C09.Width.Bellman
public import OAI.NumberTheory.BSD.Prob.Law.Defs
import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Slope estimates used in the width comparisons

Including a uniform mesh of the strict slope flags, feeding into
the discrete Bellman lemma.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Width

open MeasureTheory Set Filter Topology

/-! ## Simple convolution call estimates -/

variable {A B : Law} {b : ℝ}

/-- Jensen with mean lower bound. -/
public theorem mul_lower (A B : Law) {t : ℝ} (ht : B.mass * t ≤ B.mean) (s : ℝ) :
    B.mass * A.call (s - t) ≤ (A * B).call s := by
  rw [Law.call_mul, Law.call, ← integral_const_mul]
  apply integral_mono ((A.call_int _).const_mul _) (A.call_mul_int ..)
  intro x
  change B.mass * max (x - (s - t)) 0 ≤ B.call (s - x)
  cash [B.call_sub_put (s-x), B.call_nonneg (s-x), B.put_nonneg (s-x)]

/-- Bound contribution from high slopes in B by a call. -/
public theorem mul_upper (A B : Law) (s t : ℝ) :
    (A * B).call s ≤ B.mass * A.call (s - t) + B.call t * A.mass := by
  rw [mul_comm A, Law.call_mul, Law.mass, ← smul_eq_mul, ← integral_const,
    show B.call t = ∫ x, max (x-t) 0 ∂B.μ from rfl,
    ← integral_mul_const, ← integral_add (integrable_const _) ((B.call_int t).mul_const _)]
  apply integral_mono (B.call_mul_int ..)
    ((integrable_const _).add ((B.call_int _).mul_const _))
  intro x
  change A.call (s - x) ≤ A.call (s - t) + max (x - t) 0 * A.mass
  rcases le_total x t with h | h
  · simpa [h] using A.call_anti (sub_le_sub_left h s)
  · cash [A.call_lip (s-x) (s-t)]

/-- For two nonpositive laws at width b, convolution call ≤
product of calls divided by b (for b positive). -/
public theorem mul_upper_product (hA : A.Upper 0) (hB : B.Upper 0) (b : ℝ) :
    b * (A * B).call (-b) ≤ A.call (-b) * B.call (-b) := by
  rw [Law.call_mul, ← integral_const_mul, show A.call (-b) = ∫ x, max (x - -b) 0 ∂A.μ from rfl, ← integral_mul_const]
  apply integral_mono_ae ((A.call_mul_int ..).const_mul _) ((A.call_int _).mul_const _)
  filter_upwards [hA] with x hx
  change b * B.call (-b - x) ≤ max (x - -b) 0 * B.call (-b)
  rw [Law.call, Law.call, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((B.call_int _).const_mul _) ((B.call_int _).const_mul _)
  filter_upwards [hB] with y hy
  change b * max (y - (-b - x)) 0 ≤ max (x - -b) 0 * max (y - -b) 0
  cash

/-! ## Strict prefix mesh -/

namespace Mesh

def t (h : ℝ) (i : ℕ) : ℝ := -(i*h)

@[simp] lemma t_zero (h : ℝ) : t h 0 = 0 := by simp [t]

lemma t_succ (h : ℝ) (i : ℕ) : t h (i+1) = t h i - h := by
  simp only [t, Nat.cast_add, Nat.cast_one]
  ring

variable {h : ℝ}

/-- Bound one mesh-step contribution to the call at strike s. -/
lemma step_upper (A : Law) (s : ℝ) (hh : 0 ≤ h) (i : ℕ) :
    A.call (max s (t h (i+1))) - A.call (max s (t h i)) ≤
      h * A.tail (t h (i+1)) := by
  have ts := t_succ h i
  rcases le_total s (t h i) with hs | hs
  · rw [max_eq_right hs]
    have hs' : t h (i+1) ≤ t h i := by cash
    cash [A.call_anti (le_max_right s (t h (i+1))), (A.call_sub_mem hs').2]
  · rw [max_eq_left hs, max_eq_left (by cash), sub_self]
    exact mul_nonneg hh (A.tail_nonneg _)

open Finset (range)

lemma upper (hA : A.Upper 0) (hB : B.Upper 0) (hh : 0 ≤ h) (n : ℕ) :
    (A * B).call (t h n) ≤
      h * conv n (fun i => A.tail (t h (i+1))) (fun j => B.tail (t h (j+1))) := by
  rw [mul_comm A, Law.call_mul]
  let f (i : ℕ) :=
    (Ioi (t h (n - 1 - i + 1))).indicator (fun _ => h * A.tail (t h (i+1)))
  have hf (i) : Integrable (f i) B.μ := (integrable_const _).indicator measurableSet_Ioi
  calc
    _ ≤ ∫ x, ∑ i ∈ range n, f i x ∂B.μ := by
      apply integral_mono_ae (B.call_mul_int ..) (integrable_finsetSum _ fun i _ => hf i)
      filter_upwards [hB] with x hx
      let s := t h n - x
      let g i := A.call (max s (t h i))
      have hs : A.call s = g n - g 0 := by
        unfold g
        rw [t_zero, hA.call (le_max_right s 0), sub_zero,
          max_eq_left (show t h n ≤ s by unfold s; cash)]
      change A.call s ≤ _
      rw [hs, ← Finset.sum_range_sub]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases hxt : x ∈ Ioi (t h (n - 1 - i + 1))
      · simpa [f, hxt] using step_upper A s hh i
      · have xt : x ≤ t h (n - 1 - i + 1) := not_lt.mp hxt
        rw [show n - 1 - i + 1 = n - i by omega, t, Nat.cast_sub hi'.le] at xt
        have hle : t h i ≤ s := by
          unfold s t
          linarith only [xt]
        have hle' : t h (i+1) ≤ s := by rw [t_succ]; cash only [hle, hh]
        unfold g f
        rw [max_eq_left hle, max_eq_left hle', sub_self, indicator_of_notMem hxt]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hf i), conv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold f
      rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul]
      unfold Law.tail
      ring

/-- Mesh lower bound for a call difference. -/
lemma lower (C : Law) {D : Law} (hD : D.Upper 0) (hh : 0 ≤ h) (n : ℕ) :
    h * ∑ i ∈ range n, (C.tail (t h (i+2)) - D.tail (t h (i+2))) ≤
      C.call (t h (n+2)) - D.call (t h n) := by
  let f i := C.call (t h (i+2)) - D.call (t h i)
  have h0 : 0 ≤ f 0 := by
    unfold f
    rw [t_zero, hD.call le_rfl, sub_zero]
    exact C.call_nonneg _
  apply le_trans _ (sub_le_self (f n) h0)
  rw [← Finset.sum_range_sub, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have tmono (j) : t h (j+1) ≤ t h j := by rw [t_succ]; exact sub_le_self _ hh
  have Cstep := (C.call_sub_mem (tmono (i+2))).1
  have Dstep := (D.call_sub_mem (tmono i)).2
  unfold f
  cash only [Cstep, Dstep, C.tail_le_tail' (t h (i+2)), D.tail_anti (tmono (i+1)),
    t_succ h i, t_succ h (i+2), hh]

end Mesh

/-! ## Mesh applied to Bellman -/

open Mesh HeckeWeil.AR

variable {L R W : Type*} [RankLat L] [RankLat R] [RankLat W]

/--
`A` and `B` are left/right slope laws, with strict prefix cuts `X` and
`Y`. Thus the product has slope law `A * B`, prefix `Z`.
`D` is the slope law after meeting `d`.
-/
public theorem mesh
    {r : Rect L R W} {d : W} {D : Law}
    {S : Slots L} {T : Slots R}
    (hA : A.Upper 0) (hB : B.Upper 0) (hD : D.Upper 0)
    (X : ℝ → L) (Y : ℝ → R) (Z : ℝ → W)
    (lenX : ∀ s, len (X s) = A.tail s)
    (lenY : ∀ s, len (Y s) = B.tail s)
    (lenZ : ∀ s, len (Z s) = (A * B).tail s)
    (new : ∀ s, D.tail s ≤ len (Z s ⊓ d))
    (box : ∀ s t, r.box (X s) (Y t) ≤ Z (s + t))
    (goodX : ∀ s, S.Good (X s))
    (goodY : ∀ s, T.Good (Y s))
    (left : Matches r d S.f T.f) (right : Matches r.swap d T.f S.f)
    {k l : ℕ} (hk : 1 ≤ (k : ℝ)) (hl : 1 ≤ (l : ℝ))
    (killX : ∀ s, Kills S.f k (X s))
    (killY : ∀ s, Kills T.f l (Y s))
    (s : ℝ) :
    (k + l - 1 : ℝ) * (A * B).call s ≤
      (k : ℝ) * l * ((A * B).call s - D.call s) := by
  rcases le_total 0 s with hs | hs
  · rw [hD.call hs, sub_zero]
    apply mul_le_mul_of_nonneg_right _ ((A * B).call_nonneg _)
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)]
  have ht : Tendsto (fun n : ℕ => s - 2 * (-s / n)) atTop (𝓝 s) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (-s)).const_mul 2).const_sub s
  have tc := ((A * B).continuous_call.tendsto s).comp ht
  apply ge_of_tendsto ((tc.sub_const _).const_mul _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  let h := -s / n
  have hh : 0 ≤ h := div_nonneg (by simpa) (by positivity)
  have ts : t h n = s := by
    rw [t, show h = -s / n from rfl, mul_div_cancel₀ _ (by positivity), neg_neg]
  have ts' : t h (n+2) = s - 2 * h := by
    rw [t_succ, t_succ, ts]
    ring
  dsimp only [Function.comp_apply]
  rw [← ts', ← ts]

  have flags (i j : ℕ) :
      r.box (X (t h (i+1))) (Y (t h (j+1))) ≤ Z (t h (i+j+2)) := by
    rw [show t h (i+j+2) = t h (i+1) + t h (j+1) by unfold t; push_cast; ring]
    exact box ..
  have bound := bellman (x := fun i => X (t h (i+1))) (y := fun j => Y (t h (j+1)))
    (z := fun i => Z (t h (i+2))) left right flags
    (fun _ => goodX _) (fun _ => goodY _) (fun _ => killX _) (fun _ => killY _) n
  simp only [Function.comp_def, lenX, lenY] at bound
  have hk' : 0 ≤ (k : ℝ) + l - 1 := by linarith only [hk, hl]
  apply (mul_le_mul_of_nonneg_left (upper hA hB hh n) hk').trans
  rw [mul_left_comm _ h]
  apply (mul_le_mul_of_nonneg_left bound hh).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (lower _ hD hh n)
  apply mul_le_mul_of_nonneg_left _ hh
  apply Finset.sum_le_sum
  intro i _
  rw [gap_eq, lenZ]
  exact sub_le_sub le_rfl (new _)

end OAI.NumberTheory.BSD.C09.Width
