module
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip
public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic

/-! # Lipschitz segment operations -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open CAT
open scoped NNReal

variable {M : Type*} [MetricSpace M] [Busemann M]

lemma lipschitz_clip : LipschitzWith 1 clip := by
  unfold clip
  simpa using ((LipschitzWith.const 0).max ((LipschitzWith.const 1).min LipschitzWith.id)
    : LipschitzWith _ clip)

lemma dist_mix_fixed_le (t : ℝ) (x y x' y' : M) :
    dist (mix t x y) (mix t x' y') ≤ max (dist x x') (dist y y') := by
  rw [← mix_clip t x y, ← mix_clip t x' y']
  refine (dist_mix_mix_le (clip_mem t) ..).trans ?_
  rcases le_total (dist x x') (dist y y') with h | h
  · rw [max_eq_right h]
    nlinarith [(clip_mem t).2]
  · rw [max_eq_left h]
    nlinarith [(clip_mem t).1]

lemma dist_mix_le' (t t' : ℝ) (x y x' y' : M) :
    dist (mix t x y) (mix t' x' y') ≤
      max (dist x x') (dist y y') + |t - t'| * dist x' y' := by
  refine (dist_triangle _ (mix t x' y') _).trans (add_le_add (dist_mix_fixed_le ..) ?_)
  rw [← mix_clip t,← mix_clip t',dist_mix_mix (clip_mem _) (clip_mem _)]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  simpa [Real.dist_eq] using lipschitz_clip.dist_le_mul t t'


lemma dist_mix_travel_le (t t' : ℝ) (x y x' y' : M) :
    dist (mix t x y) (mix t' x' y') ≤
      3 * max (dist x x') (dist y y') +
        |clip t * dist x y - clip t' * dist x' y'| := by
  let D := max (dist x x') (dist y y')
  rw [← mix_clip t,← mix_clip t']
  refine (dist_mix_le' ..).trans ?_
  have hd : |dist x' y' - dist x y| ≤ 2 * D := by
    have hx : dist x x' ≤ D := le_max_left ..
    have hy : dist y y' ≤ D := le_max_right ..
    rw [abs_le]
    exact ⟨by linarith [dist_triangle x x' y,dist_triangle x' y' y,dist_comm y y'],
      by linarith [dist_triangle x' x y',dist_triangle x y y',dist_comm x x']⟩
  have hd' : |clip t * dist x' y' - clip t * dist x y| ≤ 2 * D := by
    rw [← mul_sub, abs_mul,abs_of_nonneg (clip_mem t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (clip_mem t).2).trans hd
  rw [show |clip t - clip t'| * dist x' y' = |(clip t - clip t') * dist x' y'| by rw [abs_mul,abs_of_nonneg dist_nonneg], sub_mul]
  have h := abs_sub_le (clip t * dist x' y') (clip t * dist x y) (clip t' * dist x' y')
  change D + _ ≤ 3 * D + _
  linarith


section
variable {N : Type*} [PseudoMetricSpace N]
  {f g : N → M} {t : N → ℝ} {K L D : ℝ≥0} {s : Set N} {x : N}

lemma lipschitzOn_mix (ht : LipschitzOnWith L t s)
    (hf : LipschitzOnWith K f s) (hg : LipschitzOnWith K g s)
    (hd : ∀ z ∈ s, dist (f z) (g z) ≤ D) :
    LipschitzOnWith (K + L * D) (fun z ↦ mix (t z) (f z) (g z)) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ (dist_mix_le' ..).trans ?_
  rw [NNReal.coe_add,NNReal.coe_mul,add_mul,mul_right_comm (L:ℝ)]
  exact add_le_add (max_le (hf.dist_le_mul x hx y hy) (hg.dist_le_mul x hx y hy))
    (mul_le_mul (ht.dist_le_mul x hx y hy) (hd y hy) dist_nonneg (by positivity))

lemma LipAt.mix_travel (hf : LipAt f x) (hg : LipAt g x)
    (ht : LipAt (fun z ↦ clip (t z) * dist (f z) (g z)) x) :
    LipAt (fun z ↦ mix (t z) (f z) (g z)) x := by
  refine ((hf.prodMk hg).prodMk ht).of_dist_le (C:=4) ?_

  refine Eventually.of_forall fun z ↦ (dist_mix_travel_le ..).trans ?_
  rw [show (4:ℝ) = 3+1 by norm_num,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
    (by rw [Prod.dist_eq]; exact le_max_right ..)

protected lemma LipAt.mix (ht : LipAt t x) (hf : LipAt f x) (hg : LipAt g x) :
    LipAt (fun z ↦ mix (t z) (f z) (g z)) x :=
  hf.mix_travel hg (((LipschitzWith.lipAt lipschitz_clip).comp ht).mul (hf.dist hg))

end

variable {X : Type} [TopologicalSpace X] [Surface X]
  {f g : X → M} {t : X → ℝ} {x : X}

protected lemma NiceAt.mix (ht : NiceAt t x) (hf : NiceAt f x) (hg : NiceAt g x) :
    NiceAt (fun z ↦ mix (t z) (f z) (g z)) x :=
  fun c hx ↦ (ht c hx).mix (hf c hx) (hg c hx)

lemma NiceAt.mix_travel (hf : NiceAt f x) (hg : NiceAt g x)
    (ht : NiceAt (fun z ↦ clip (t z) * dist (f z) (g z)) x) :
    NiceAt (fun z ↦ mix (t z) (f z) (g z)) x :=
  fun c hx ↦ (hf c hx).mix_travel (t:=t ∘ c) (hg c hx) (ht c hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
