module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Couple
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Coupling estimate for capacities by finite grids
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


namespace Coupling

open MeasureTheory Filter OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Topology

/-- Secant slopes sandwich. We parameterize capacity by width, i.e.
negative of strike (`H t` below would be `Deg.H (-t)`). -/
structure Tangents (H p : ℝ → ℝ) : Prop where
  continuous : Continuous H
  lower {s t : ℝ} : s ≤ t → (t-s) * p s ≤ H t - H s
  upper {s t : ℝ} : s ≤ t → H t - H s ≤ (t-s) * p t

def grid (a b : ℝ) (d : ℕ) (p : ℝ → ℝ) : ℝ :=
  (b/d) * ∑ j ∈ range d, p (a + j * (b/d))

lemma Tangents.tendsto {H p : ℝ → ℝ} (hp : Tangents H p)
    {a : ℕ → ℝ} {s b : ℝ} (ha : Tendsto a atTop (𝓝 s)) (hb : 0 ≤ b) :
    Tendsto (fun d => grid (a d) b d p) atTop (𝓝 (H (s+b) - H s)) := by
  let h (d : ℕ) := b/d
  have left : ∀ᶠ d in atTop,
      H (a d + b - h d) - H (a d - h d) ≤ grid (a d) b d p := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hh : 0 ≤ h d := div_nonneg hb (Nat.cast_nonneg d)
    let f (j : ℕ) := a d + j * h d - h d
    have f₀ : f 0 = a d - h d := by simp [f]
    have fd : f d = a d + b - h d := by
      have : (d:ℝ) * h d = b := mul_div_cancel₀ _ (by positivity)
      unfold f; rw [this]
    rw [← fd, ← f₀]
    calc
      _ = ∑ j ∈ range d, (H (f (j+1)) - H (f j)) := (sum_range_sub (H ∘ f) d).symm
      _ ≤ _ := by
        rw [grid, mul_sum]
        refine sum_le_sum fun j _ => ?_
        have step : f (j+1) - f j = h d := by unfold f; push_cast; ring
        have h' := hp.upper (sub_nonneg.mp (step.symm ▸ hh) : f j ≤ f (j+1))
        rw [step] at h'
        refine h'.trans (le_of_eq ?_)
        rw [show f (j+1) = a d + j * h d by unfold f; push_cast; ring]
  have right : ∀ᶠ d in atTop, grid (a d) b d p ≤ H (a d + b) - H (a d) := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hh : 0 ≤ h d := div_nonneg hb (Nat.cast_nonneg d)
    let f (j : ℕ) := a d + j * h d
    have f₀ : f 0 = a d := by simp [f]
    have fd : f d = a d + b := by
      have : (d:ℝ) * h d = b := mul_div_cancel₀ _ (by positivity)
      unfold f; rw [this]
    calc
      _ ≤ ∑ j ∈ range d, (H (f (j+1)) - H (f j)) := by
        rw [grid, mul_sum]
        refine sum_le_sum fun j _ => ?_
        have step : f (j+1) - f j = h d := by unfold f; push_cast; ring
        have h' := hp.lower (sub_nonneg.mp (step.symm ▸ hh) : f j ≤ f (j+1))
        rw [step] at h'
        exact h'
      _ = H (f d) - H (f 0) := sum_range_sub (H ∘ f) d
      _ = _ := by rw [fd, f₀]
  have th : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ left right
  · simpa only [sub_zero, Function.comp_def] using
      (hp.continuous.continuousAt.tendsto.comp ((ha.add_const b).sub th)).sub
        (hp.continuous.continuousAt.tendsto.comp (ha.sub th))
  · exact (hp.continuous.continuousAt.tendsto.comp (ha.add_const b)).sub
      (hp.continuous.continuousAt.tendsto.comp ha)

private lemma grid_upper {H p : ℝ → ℝ} (hm : Monotone H) (hz : H 0 = 0)
    (hp : Tangents H p)
    {h : ℝ} (hh : 0 ≤ h) {x : ℝ} (hx : x ≤ 0) (d : ℕ) :
    H (d*h+x) ≤ ∑ j ∈ range d,
      (Set.Ici (-(((↑(d-1-j):ℝ) + 1) * h))).indicator
        (fun _ => h * p ((j+1)*h)) x := by
  let f (j : ℕ) := min (j*h) (d*h+x)
  have fd : f d = d*h+x := min_eq_right (by linarith)
  have f0 : H (f 0) ≤ 0 := by
    rw [← hz]
    exact hm (le_trans (min_le_left _ _) (by simp))
  rw [← fd]
  calc
    _ ≤ H (f d) - H (f 0) := by linarith only [f0]
    _ = ∑ j ∈ range d, (H (f (j+1)) - H (f j)) := (sum_range_sub (H ∘ f) d).symm
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      rw [mem_range] at hj
      rw [show -(((↑(d-1-j):ℝ) + 1) * h) = j*h - d*h by
        rw [Nat.cast_sub (by omega : j ≤ d-1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        ring]
      have step : (j:ℝ)*h ≤ (j+1)*h := by linarith
      unfold f
      rw [Nat.cast_add, Nat.cast_one]
      by_cases ha : x ∈ Set.Ici (j*h - d*h)
      · rw [Set.indicator_of_mem ha, min_eq_left (by
          rw [Set.mem_Ici] at ha; linarith : (j:ℝ)*h ≤ d*h+x)]
        have u := hp.upper step
        rw [show ((j:ℝ)+1)*h-j*h = h by ring] at u
        exact (sub_le_sub_right (hm (min_le_left _ _)) _).trans u
      · rw [Set.indicator_of_notMem ha]
        have low : d*h+x ≤ (j:ℝ)*h := by rw [Set.mem_Ici] at ha; linarith
        rw [min_eq_right (low.trans step), min_eq_right low, sub_self]

lemma integral_le_pair
    {H p : ℝ → ℝ} (hm : Monotone H) (hz : H 0 = 0) (hn : ∀ s, 0 ≤ H s) (hp : Tangents H p)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ≤ 0)
    (q : ℝ → ℝ) (hq : ∀ s, q s = μ.real (Set.Ici (-s)))
    {h : ℝ} (hh : 0 ≤ h) (d : ℕ) :
    (∫ x, H (d*h+x) ∂μ) ≤
      h * pair d (fun j => q ((j+1)*h)) (fun j => p ((j+1)*h)) := by
  let f (j : ℕ) : ℝ → ℝ :=
    (Set.Ici (-(((↑(d-1-j):ℝ) + 1) * h))).indicator (fun _ => h * p ((j+1)*h))
  have hf : ∀ j ∈ range d, Integrable (f j) μ :=
    fun _ _ => (integrable_const _).indicator measurableSet_Ici
  calc
    _ ≤ ∫ x, ∑ j ∈ range d, f j x ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => hn _))
        (integrable_finsetSum _ hf) (hμ.mono (fun _ hx => grid_upper hm hz hp hh hx d))
    _ = _ := by
      rw [integral_finsetSum _ hf, pair_comm, pair, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [integral_indicator measurableSet_Ici, setIntegral_const, hq, smul_eq_mul]
      ring

variable {L : Type*} [ValLat L]
variable {A B : Flank L} {D : L}

/-- Integrated coupling loss. A and B carry the left and right cuts.
`X,Y` are slope prefixes (parameterized by minus slope), `μ` the
left slope measure. `H,U,V` are capacities: respectively on the
right, on the product, on the product intersected with D. `W,W'`
are prefixes for the last two. -/
lemma Coupled.capacity (hc : Coupled A B D)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (X Y W W' : ℝ → L) (H U V : ℝ → ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ≤ 0)
    (hx : ∀ t, A.good (X t)) (hy : ∀ t, B.good (Y t))
    (ba : ∀ f : ℕ → ℝ, A.Budget n (X ∘ f))
    (bb : ∀ f : ℕ → ℝ, B.Budget m (Y ∘ f))
    (hw : ∀ s t, A.cyl (X s) ⊓ B.cyl (Y t) ≤ W (s+t))
    (hw' : ∀ t, W' t ≤ W t ⊓ D)
    (tail : ∀ s, len (X s) = μ.real (Set.Ici (-s)))
    (conv : ∀ s, U s = ∫ x, H (s+x) ∂μ)
    (mon : Monotone H) (nonneg : ∀ s, 0 ≤ H s)
    (zh : H 0 = 0) (zu : U 0 = 0) (zv : V 0 = 0)
    (th : Tangents H (len ∘ Y))
    (tu : Tangents U (len ∘ W))
    (tv : Tangents V (len ∘ W'))
    {t : ℝ} (ht : 0 ≤ t) :
    (((n:ℝ)+m-1)/(n*m)) * U t ≤ U t - V t := by
  have hstart : Tendsto (fun d : ℕ => 2*(t/d)) atTop (𝓝 0) := by
    have h : Tendsto (fun d : ℕ => t/d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h.const_mul 2
  have lim := (tu.tendsto hstart ht).sub (tv.tendsto hstart ht)
  rw [zero_add, zu, zv, sub_zero, sub_zero] at lim
  have den : 0 < (n:ℝ)*m := by positivity
  have num : 0 ≤ (n:ℝ)+m-1 := by
    rw [sub_nonneg]
    exact_mod_cast show 1 ≤ n+m by omega
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  let h : ℝ := t/d
  have hh : 0 ≤ h := by dsimp [h]; positivity
  let f (j : ℕ) := ((j:ℝ)+1)*h
  let g (j : ℕ) := 2*h + j*h
  let z := pair d (len ∘ X ∘ f) (len ∘ Y ∘ f)
  have low : U t ≤ h * z := by
    have eqn : (d:ℝ)*h = t := mul_div_cancel₀ _ (by positivity)
    rw [← eqn, conv]
    exact integral_le_pair mon zh nonneg th μ hμ (len ∘ X) tail hh d
  have loss : (((n:ℝ)+m-1)/(n*m)) * z ≤ Coupled.phi d D (W ∘ g) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ den, mul_comm _ ((n:ℝ)*m)]
    refine hc.loss_bound d n m (X ∘ f) (Y ∘ f) (W ∘ g)
      (fun _ => hx _) (fun _ => hy _) (fun i j => ?_) (ba _) (bb _)
    simp only [Function.comp_apply]
    rw [show g (i+j) = f i + f j by unfold g f; push_cast; ring]
    exact hw _ _
  refine (mul_le_mul_of_nonneg_left low (div_nonneg num den.le)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left loss hh).trans ?_
  rw [grid, grid, ← mul_sub, ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) hh
  intro j _
  rw [gap_eq]
  exact sub_le_sub le_rfl (len_mono (hw' _))

end Coupling
end OAI.NumberTheory.BSD.RADCOM.C09
