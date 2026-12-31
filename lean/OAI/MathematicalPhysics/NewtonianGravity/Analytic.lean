module

public import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
public import OAI.MathematicalPhysics.NewtonianGravity.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Asymptotic analytic estimates

Analytic counterpart to `CEst`. `AEst l x r f w` bounds functions along a filter `l` of
indices: eventually, `f i` has holomorphic extension bounded by `C * |w i|` on a
(complexified) ball centered at `x i` of radius `d * r i`, for fixed positive constants
`C` and `d`. Positivity of the length unit `r i` is included (eventually); no positivity
or nonvanishing is required of `w i`. Use `.bound` (or `.uniform`) to unpack and
`AEst.of_bound` to build with a general big-O bound.

`AMov` estimates just the motion from the value at the center. By Schwarz, one can use
any positive constant in the bound by shrinking `d` (`AMov.small_bound`). Hence these
estimates compose freely (`AEst.comp_mov`, `AMov.comp`).

By Cauchy, differentiating divides the weight by the length unit, and `AEst` implies
`CEst` to any order, without additional completeness hypotheses.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

open Asymptotics

variable {E F G H ι ι' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter ι} {l' : Filter ι'} {x y : ι → E}
  {r s w v : ι → ℝ} {f f' : ι → E → F}

section Hol
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {x : ι → X} {f : ι → X → Y}

theorem aHol_iff :
    AHol l x r f w ↔
    (∀ᶠ i in l, 0 < r i) ∧
    (∀ᶠ z in near l x r, AnalyticAt ℂ (f z.1) z.2) ∧
    (fun z => f z.1 z.2) =O[near l x r] (fun z => w z.1) := by
  constructor
  · rintro ⟨hr, d, hd, C, _, h⟩
    exact ⟨hr, eventually_near.mpr ⟨d, hd, h.mono fun _ hi => hi.analytic⟩,
      IsBigO.of_bound C (eventually_near.mpr ⟨d, hd, h.mono fun _ hi => hi.bound⟩)⟩
  · rintro ⟨hr, ha, hb⟩
    obtain ⟨C, hC, h⟩ := isBigO_iff'.mp hb
    obtain ⟨d, hd, he⟩ := eventually_near.mp (ha.and h)
    exact ⟨hr, d, hd, C, hC, he.mono fun _ hi =>
      ⟨fun y hy => (hi y hy).1, fun y hy => (hi y hy).2⟩⟩

theorem AHol.cEst [NormedSpace ℝ X] [NormedSpace ℝ Y]
    (h : AHol l x r f w) (k : ℕ) : CEst k l x r f w := by
  obtain ⟨hr, d, hd, C, _, h⟩ := h
  -- Work in the tube filter and use the smaller unit (d/2)*r.
  have hp := half_pos hd
  refine CEst.of_jet hr (CJet.shrink ?_ near_pos ((isBigO_refl ..).const_mul_right hp.ne'))
  refine CJet.of_bound (near_pos.mono fun _ => mul_pos hp)
    (((isBigO_refl ..).abs_left.const_mul_left C).const_mul_left ((k : ℝ) ^ k)) ?_
  filter_upwards [tendsto_fst_near.eventually h, near_ball hp, near_pos] with z hz hy hr
  exact (hz.move (by est [mem_ball.mp hy])).cScaled (mul_pos hp hr) k

private theorem AHol.uniform (h : AHol l x r f w) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, HolBound (d * r i) (f i) (x i) (d⁻¹ * |w i|) := by
  obtain ⟨hr, d, hd, C, hC, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hd, Ioc_mem_nhdsGT (inv_pos.mpr hC)] with e he he'
  have hle : C ≤ e⁻¹ := (inv_inv C) ▸ inv_anti₀ he.1 he'.2
  filter_upwards [h, hr] with i hi hp
  exact (hi.shrink (mul_le_mul_of_nonneg_right he.2 hp.le)).mono
    (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

end Hol

/-! ### Basic API -/

namespace AEst

theorem pos (h : AEst l x r f w) : ∀ᶠ i in l, 0 < r i :=
  AHol.pos h

theorem bound (h : AEst l x r f w) :
    ∃ d > 0, ∃ C > 0, ∀ᶠ i in l, ABound (d * r i) (f i) (x i) (C * |w i|) :=
  AHol.bound h

theorem of_bound {d : ℝ} {m : ι → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i) (hd : 0 < d) (hm : m =O[l] w)
    (h : ∀ᶠ i in l, ABound (d * r i) (f i) (x i) (m i)) :
    AEst l x r f w := by
  obtain ⟨C, hC, hm⟩ := isBigO_iff'.mp hm
  refine ⟨hr, d, hd, C, hC, (h.and hm).mono fun _ hi => ?_⟩
  exact hi.1.mono ((le_abs_self _).trans hi.2)

theorem extend (h : AEst l x r f w) :
    AHol l (fun i => Cplx.ofReal (x i)) r (fun i => Cplx.extend (f i)) w := h

/-- For synchronizing finitely many bounds: a radius factor `d` and constant `d⁻¹`
work for all sufficiently small positive `d`. -/
theorem uniform (h : AEst l x r f w) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, ABound (d * r i) (f i) (x i) (d⁻¹ * |w i|) :=
  h.extend.uniform

private theorem small_pos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin

theorem of_hol {g : ι → Cplx E → Cplx F}
    (h : AHol l (fun i => Cplx.ofReal (x i)) r g w)
    (he : ∀ᶠ z in near l x r, g z.1 (Cplx.ofReal z.2) = Cplx.ofReal (f z.1 z.2)) :
    AEst l x r f w := by
  obtain ⟨d, hd, hb, hg⟩ := (small_pos.and (h.uniform.and (eventually_near_small he))).exists
  refine ⟨h.pos, d, hd, d⁻¹, inv_pos.mpr hd, (hb.and hg).mono fun _ hi => ?_⟩
  exact ABound.of_hol hi.1 hi.2

theorem cEst (h : AEst l x r f w) (k : ℕ) : CEst k l x r f w := by
  have h' := CEst.comp_clm (A := fun _ => Cplx.ofRealL) (z := x)
    (h.extend.cEst k) h.pos ((isBigO_refl ..).const_mul_left _)
  simpa only [Cplx.ofRealL_apply, Cplx.extend_ofReal, Cplx.reL_apply, Cplx.re_ofReal]
    using h'.clm Cplx.reL

theorem analyticAt (h : AEst l x r f w) :
    ∀ᶠ z in near l x r, AnalyticAt ℝ (f z.1) z.2 := by
  obtain ⟨d, hd, _, _, h⟩ := h.bound
  exact eventually_near.mpr ⟨d, hd, h.mono fun _ hi => hi.analytic⟩

theorem isBigO (h : AEst l x r f w) : (fun i => f i (x i)) =O[l] w :=
  (h.cEst 0).isBigO

theorem tendsto (h : AEst l x r f w) (hw : ∀ᶠ i in l, 0 < w i) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (near l x r) (near l (fun i => f i (x i)) w) :=
  (h.cEst 1).tendsto le_rfl hw

theorem littleO (h : AEst l x r f w) :
    (fun z => f z.1 z.2 - f z.1 (x z.1)) =o[near l x r] (fun z => w z.1) :=
  (h.cEst 1).littleO le_rfl

theorem mono (h : AEst l x r f w) (hw : w =O[l] v) : AEst l x r f v := by
  obtain ⟨d, hd, _, _, hb⟩ := h.bound
  exact of_bound h.pos hd (hw.abs_left.const_mul_left _) hb

theorem shrink (h : AEst l x r f w) (hs : ∀ᶠ i in l, 0 < s i) (hsr : s =O[l] r) :
    AEst l x s f w := by
  rw [AEst, aHol_iff] at h ⊢
  exact ⟨hs, h.2.1.filter_mono (near_shrink h.1 hsr), h.2.2.mono (near_shrink h.1 hsr)⟩

theorem reindex {a : ι' → ι} (h : AEst l x r f w) (ha : Tendsto a l' l) :
    AEst l' (fun i => x (a i)) (fun i => r (a i)) (fun i => f (a i)) (fun i => w (a i)) := by
  obtain ⟨hr, d, hd, C, hC, h⟩ := h
  exact ⟨ha.eventually hr, d, hd, C, hC, ha.eventually h⟩

theorem filter_mono {l₁ : Filter ι} (h : AEst l x r f w) (hl : l₁ ≤ l) :
    AEst l₁ x r f w :=
  h.reindex (tendsto_id'.mpr hl)

theorem move (h : AEst l x r f w) (hy : (fun i => y i - x i) =o[l] r) :
    AEst l y r f w := by
  have hy' : (fun i => Cplx.ofReal (y i) - Cplx.ofReal (x i)) =o[l] r := by
    rw [← isLittleO_norm_left]
    simpa only [← Cplx.ofReal_sub, Cplx.norm_ofReal] using hy.norm_left
  rw [AEst, aHol_iff] at h ⊢
  rwa [near_move hy']

theorem congr (h : AEst l x r f w) (he : ∀ᶠ z in near l x r, f' z.1 z.2 = f z.1 z.2) :
    AEst l x r f' w :=
  of_hol h.extend (he.mono fun _ hz => by rw [Cplx.extend_ofReal, hz])

protected theorem near (h : AEst l x r f w) :
    AEst (near l x r) Prod.snd (fun z => r z.1) (fun z => f z.1) (fun z => w z.1) :=
  (h.reindex tendsto_fst_near).move littleO_near

theorem ultra (h : ∀ u : Ultrafilter ι, ↑u ≤ l → AEst ↑u x r f w) :
    AEst l x r f w := by
  have hr := ultra_bounds (l := l) (P := fun i => 0 < r i)
    (Q := fun C d i => ABound (d * r i) (f i) (x i) (C * |w i|))
    (fun _ hp _ _ _ _ hC hd hi =>
      (hi.shrink (mul_le_mul_of_nonneg_right hd hp.le)).mono
        (mul_le_mul_of_nonneg_right hC (abs_nonneg _)))
    (fun u hu => by
      obtain ⟨hp, d, hd, C, hC, hb⟩ := h u hu
      exact ⟨hp, C, hC, d, hd, hb⟩)
  obtain ⟨hp, C, hC, d, hd, hb⟩ := hr
  exact ⟨hp, d, hd, C, hC, hb⟩

theorem compact {T : Type*} [TopologicalSpace T] {K : Set T} {σ : ι → T}
    (hK : IsCompact K) (hσ : Tendsto σ l (𝓝ˢ K))
    (h : ∀ t ∈ K, AEst (l ⊓ comap σ (𝓝 t)) x r f w) :
    AEst l x r f w := by
  refine ultra fun u hu => ?_
  obtain ⟨t, ht, hu'⟩ := ultra_compact hK hσ hu
  exact (h t ht).filter_mono hu'

theorem fixed [CompleteSpace F] {f : E → F} {a : E} (hf : AnalyticAt ℝ f a) (hx : Tendsto x l (𝓝 a)) :
    AEst l x (fun _ => 1) (fun _ => f) (fun _ => 1) := by
  obtain ⟨d, hd, C, hC, ha⟩ := exists_aBound hf
  have ht := (isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hx)
  refine move (x := fun _ => a)
    ⟨Eventually.of_forall (fun _ => one_pos), d, hd, C, hC, Eventually.of_forall fun _ => ?_⟩ ht
  simpa only [abs_one, mul_one] using ha.extend

theorem fixed_compact [CompleteSpace F] {f : E → F} {K : Set E} (hK : IsCompact K)
    (hf : ∀ a ∈ K, AnalyticAt ℝ f a) (hx : Tendsto x l (𝓝ˢ K)) :
    AEst l x (fun _ => 1) (fun _ => f) (fun _ => 1) :=
  compact hK hx fun a ha => fixed (hf a ha) (map_le_iff_le_comap.mpr inf_le_right)

/-! ### Algebra -/

theorem const {c : ι → F} (hr : ∀ᶠ i in l, 0 < r i) (hc : c =O[l] w) :
    AEst l x r (fun i _ => c i) w :=
  of_bound hr one_pos hc.norm_left (Eventually.of_forall fun _ => ABound.const _)

theorem zero (hr : ∀ᶠ i in l, 0 < r i) :
    AEst l x r (fun _ _ => (0 : F)) w :=
  const hr (isBigO_zero ..)

theorem prodMk {g : ι → E → G} (h : AEst l x r f w) (h' : AEst l x r g w) :
    AEst l x r (fun i y => (f i y, g i y)) w := by
  obtain ⟨d, hd, hb, hb'⟩ := (small_pos.and (h.uniform.and h'.uniform)).exists
  refine ⟨h.pos, d, hd, _, inv_pos.mpr hd, (hb.and hb').mono fun _ hi => ?_⟩
  exact (hi.1.prodMk hi.2).mono (max_le le_rfl le_rfl)

theorem clm (A : F →L[ℝ] G) (h : AEst l x r f w) :
    AEst l x r (fun i y => A (f i y)) w := by
  obtain ⟨d, hd, C, _, hb⟩ := h.bound
  exact of_bound h.pos hd (((isBigO_refl ..).abs_left.const_mul_left C).const_mul_left _)
    (hb.mono fun _ hi => hi.clm A)

theorem add (h : AEst l x r f w) (h' : AEst l x r f' w) :
    AEst l x r (fun i y => f i y + f' i y) w :=
  (h.prodMk h').clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem neg (h : AEst l x r f w) : AEst l x r (fun i y => -f i y) w :=
  h.clm (-ContinuousLinearMap.id ℝ F)

theorem sub (h : AEst l x r f w) (h' : AEst l x r f' w) :
    AEst l x r (fun i y => f i y - f' i y) w := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem fst {f : ι → E → F × G} (h : AEst l x r f w) :
    AEst l x r (fun i y => (f i y).1) w :=
  h.clm (.fst ..)

theorem snd {f : ι → E → F × G} (h : AEst l x r f w) :
    AEst l x r (fun i y => (f i y).2) w :=
  h.clm (.snd ..)

theorem translate {a : ι → E} (h : AEst l (fun i => a i + x i) r f w) :
    AEst l x r (fun i y => f i (a i + y)) w := by
  obtain ⟨d, hd, C, hC, hb⟩ := h.bound
  exact ⟨h.pos, d, hd, C, hC, hb.mono fun _ hi => hi.translate⟩

theorem sub_center (hr : ∀ᶠ i in l, 0 < r i) :
    AEst l x r (fun i y => y - x i) r := by
  refine of_bound hr one_pos (isBigO_refl ..) (Eventually.of_forall fun _ => ?_)
  rw [one_mul]
  exact ABound.sub_center

protected theorem id (hr : ∀ᶠ i in l, 0 < r i) (hx : x =O[l] r) :
    AEst l x r (fun _ y => y) r := by
  simpa only [sub_add_cancel] using (sub_center (x := x) hr).add (const hr hx)

section
variable {J : Type*} [Fintype J] {V : J → Type*}
  [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {f : ι → E → (j : J) → V j}

theorem pi (hr : ∀ᶠ i in l, 0 < r i)
    (h : ∀ j, AEst l x r (fun i y => f i y j) w) :
    AEst l x r f w := by
  obtain ⟨d, hd, hb⟩ := (small_pos.and (eventually_all.mpr fun j => (h j).uniform)).exists
  refine ⟨hr, d, hd, d⁻¹, inv_pos.mpr hd, (eventually_all.mpr hb).mono fun _ hi => ?_⟩
  exact ABound.pi (by positivity) hi

theorem apply (h : AEst l x r f w) (j : J) :
    AEst l x r (fun i y => f i y j) w :=
  h.clm (.proj j)

end

theorem bilin {g : ι → E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (h : AEst l x r f w) (h' : AEst l x r g v) :
    AEst l x r (fun i y => B (f i y) (g i y)) (fun i => w i * v i) := by
  obtain ⟨d, hd, hb, hb'⟩ := (small_pos.and (h.uniform.and h'.uniform)).exists
  have hm := (isBigO_refl w l).abs_left.const_mul_left d⁻¹
  have hn := (isBigO_refl v l).abs_left.const_mul_left d⁻¹
  exact of_bound h.pos hd ((hm.const_mul_left _).mul hn)
    ((hb.and hb').mono fun _ hi => hi.1.bilin B hi.2)

theorem clm_apply {A : ι → E → F →L[ℝ] G}
    (h : AEst l x r A w) (h' : AEst l x r f v) :
    AEst l x r (fun i y => A i y (f i y)) (fun i => w i * v i) :=
  h.bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) h'

theorem smul {g : ι → E → ℝ} (h : AEst l x r g w) (h' : AEst l x r f v) :
    AEst l x r (fun i y => g i y • f i y) (fun i => w i * v i) :=
  h.bilin (ContinuousLinearMap.lsmul ℝ ℝ) h'

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : ι → E → R}

theorem mul (h : AEst l x r f w) (h' : AEst l x r g v) :
    AEst l x r (fun i y => f i y * g i y) (fun i => w i * v i) :=
  h.bilin (ContinuousLinearMap.mul ℝ R) h'

theorem pow (h : AEst l x r f w) (n : ℕ) :
    AEst l x r (fun i y => f i y ^ n) (fun i => w i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact const h.pos (isBigO_const_one ..)
  | succ n ih => simpa only [pow_succ] using ih.mul h

end

theorem sum {J : Type*} {S : Finset J} {f : J → ι → E → F}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : ∀ j ∈ S, AEst l x r (f j) w) :
    AEst l x r (fun i y => ∑ j ∈ S, f j i y) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hr
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sum_sigma {J : ι → Type*} [∀ i, Fintype (J i)]
    {f : (i : ι) → J i → E → F} {w : (i : ι) → J i → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : AEst (comap (Sigma.fst (β := J)) l)
      (fun z => x z.1) (fun z => r z.1)
      (fun z => f z.1 z.2) (fun z => w z.1 z.2)) :
    AEst l x r (fun i y => ∑ j, f i j y) (fun i => ∑ j, |w i j|) := by
  obtain ⟨d, hd, C, hC, hb⟩ := h.bound
  refine ⟨hr, d, hd, C, hC, (eventually_comap.mp hb).mono fun i hi => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), Finset.mul_sum]
  exact ABound.sum fun j _ => hi ⟨i, j⟩ rfl

theorem sum_wide {J : Type*} {S : ι → Finset J} {f : ι → J → E → F} {w : ι → J → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (h : AEst (wide l (fun i => (S i : Set J)))
      (fun z => x z.1) (fun z => r z.1)
      (fun z => f z.1 z.2) (fun z => w z.1 z.2)) :
    AEst l x r (fun i y => ∑ j ∈ S i, f i j y) (fun i => ∑ j ∈ S i, |w i j|) := by
  obtain ⟨d, hd, C, hC, hb⟩ := h.bound
  refine ⟨hr, d, hd, C, hC, (eventually_wide.mp hb).mono fun i hi => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), Finset.mul_sum]
  exact ABound.sum hi

theorem mov (h : AEst l x r f w) : AMov l x r f w :=
  h.sub (const h.pos h.isBigO)

/-! ### Derivatives -/

protected theorem fderiv (h : AEst l x r f w) :
    AEst l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i) := by
  obtain ⟨d, hd, C, hC, hb⟩ := h.bound
  refine ⟨h.pos, d/2, half_pos hd, C / (d/2), by positivity, ?_⟩
  filter_upwards [hb, h.pos] with i hi hr
  rw [abs_div, abs_of_pos hr, div_mul_div_comm]
  have h' := hi.fderiv (mul_lt_mul_of_pos_right (half_lt_self hd) hr)
  rwa [← sub_mul, sub_half] at h'

protected theorem iteratedFDeriv (h : AEst l x r f w) (n : ℕ) :
    AEst l x r (fun i => iteratedFDeriv ℝ n (f i)) (fun i => w i / r i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, div_one, iteratedFDeriv_zero_eq_comp]
    exact h.clm (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap
  | succ n ih =>
    simp only [pow_succ, div_mul_eq_div_div, iteratedFDeriv_succ_eq_comp_left]
    exact ih.fderiv.clm
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ => E) F).symm.toLinearIsometry.toContinuousLinearMap

end AEst

/-! ### Variation estimates -/

namespace AMov

theorem est (h : AMov l x r f w) :
    AEst l x r (fun i y => f i y - f i (x i)) w := h

theorem pos (h : AMov l x r f w) : ∀ᶠ i in l, 0 < r i :=
  h.est.pos

theorem toEst (h : AMov l x r f w) (h0 : (fun i => f i (x i)) =O[l] w) :
    AEst l x r f w := by
  simpa only [sub_add_cancel] using h.est.add (AEst.const h.pos h0)

theorem cMov (h : AMov l x r f w) (k : ℕ) : CMov k l x r f w :=
  h.est.cEst k

theorem mono (h : AMov l x r f w) (hw : w =O[l] v) : AMov l x r f v :=
  h.est.mono hw

theorem shrink (h : AMov l x r f w) (hs : ∀ᶠ i in l, 0 < s i) (hsr : s =O[l] r) :
    AMov l x s f w :=
  h.est.shrink hs hsr

theorem reindex {a : ι' → ι} (h : AMov l x r f w) (ha : Tendsto a l' l) :
    AMov l' (fun i => x (a i)) (fun i => r (a i)) (fun i => f (a i)) (fun i => w (a i)) :=
  h.est.reindex ha

theorem filter_mono {l₁ : Filter ι} (h : AMov l x r f w) (hl : l₁ ≤ l) :
    AMov l₁ x r f w :=
  h.est.filter_mono hl

theorem ultra (h : ∀ u : Ultrafilter ι, ↑u ≤ l → AMov ↑u x r f w) :
    AMov l x r f w :=
  AEst.ultra h

theorem compact {T : Type*} [TopologicalSpace T] {K : Set T} {σ : ι → T}
    (hK : IsCompact K) (hσ : Tendsto σ l (𝓝ˢ K))
    (h : ∀ t ∈ K, AMov (l ⊓ comap σ (𝓝 t)) x r f w) :
    AMov l x r f w :=
  AEst.compact hK hσ h

theorem move (h : AMov l x r f w) (hy : (fun i => y i - x i) =o[l] r) :
    AMov l y r f w := by
  simpa only [AMov, sub_sub_sub_cancel_right] using (h.est.move hy).mov.est

theorem congr (h : AMov l x r f w) (he : ∀ᶠ z in near l x r, f' z.1 z.2 = f z.1 z.2) :
    AMov l x r f' w := by
  have hx := (tendsto_center_near h.pos).eventually he
  exact h.est.congr ((he.and (tendsto_fst_near.eventually hx)).mono fun _ hi =>
    congrArg₂ (· - ·) hi.1 hi.2)

protected theorem near (h : AMov l x r f w) :
    AMov (near l x r) Prod.snd (fun z => r z.1) (fun z => f z.1) (fun z => w z.1) := by
  simpa only [AMov, sub_sub_sub_cancel_right] using h.est.near.mov.est

protected theorem id (hr : ∀ᶠ i in l, 0 < r i) :
    AMov l x r (fun _ y => y) r :=
  AEst.sub_center hr

theorem const (hr : ∀ᶠ i in l, 0 < r i) (c : ι → F) :
    AMov l x r (fun i _ => c i) w := by
  simp only [AMov, sub_self]
  exact AEst.zero hr

theorem zero (hr : ∀ᶠ i in l, 0 < r i) :
    AMov l x r (fun _ _ => (0 : F)) w :=
  const hr _

theorem add (h : AMov l x r f w) (h' : AMov l x r f' w) :
    AMov l x r (fun i y => f i y + f' i y) w := by
  simp only [AMov, add_sub_add_comm]
  exact h.est.add h'.est

theorem neg (h : AMov l x r f w) : AMov l x r (fun i y => -f i y) w := by
  simpa only [AMov, neg_sub_neg, neg_sub] using h.est.neg

theorem sub (h : AMov l x r f w) (h' : AMov l x r f' w) :
    AMov l x r (fun i y => f i y - f' i y) w := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem prodMk {g : ι → E → G} (h : AMov l x r f w) (h' : AMov l x r g w) :
    AMov l x r (fun i y => (f i y, g i y)) w :=
  h.est.prodMk h'.est

theorem fst {f : ι → E → F × G} (h : AMov l x r f w) :
    AMov l x r (fun i y => (f i y).1) w :=
  h.est.fst

theorem snd {f : ι → E → F × G} (h : AMov l x r f w) :
    AMov l x r (fun i y => (f i y).2) w :=
  h.est.snd

theorem clm (A : F →L[ℝ] G) (h : AMov l x r f w) :
    AMov l x r (fun i y => A (f i y)) w := by
  simpa only [AMov, map_sub] using h.est.clm A

theorem translate {a : ι → E} (h : AMov l (fun i => a i + x i) r f w) :
    AMov l x r (fun i y => f i (a i + y)) w :=
  h.est.translate

theorem tendsto (h : AMov l x r f w) (hw : ∀ᶠ i in l, 0 < w i) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (near l x r) (near l (fun i => f i (x i)) w) :=
  (h.cMov 1).tendsto le_rfl hw

theorem littleO (h : AMov l x r f w) :
    (fun z => f z.1 z.2 - f z.1 (x z.1)) =o[near l x r] (fun z => w z.1) :=
  (h.cMov 1).littleO le_rfl

theorem lip (h : AMov l x r f w) :
    ∃ d > 0, ∃ C > 0, ∀ᶠ i in l,
      ∀ y ∈ ball (x i) (d * r i), ∀ z ∈ ball (x i) (d * r i),
        dist (f i y) (f i z) ≤ C * |w i| / r i * dist y z :=
  (h.cMov 1).lip le_rfl

protected theorem fderiv (h : AMov l x r f w) :
    AEst l x r (fun i => fderiv ℝ (f i)) (fun i => w i / r i) :=
  h.est.fderiv.congr (Eventually.of_forall fun _ => (fderiv_sub_const _).symm)

/-- By shrinking the domain suitably, one can bound the analytic
variation by an arbitrarily small fraction of the scale. -/
theorem small_bound (h : AMov l x r f w) {c : ℝ} (hc : 0 < c) :
    ∃ d > 0, ∀ᶠ i in l,
      ABound (d * r i) (fun y => f i y - f i (x i)) (x i) (c * |w i|) := by
  obtain ⟨e, he, C, hC, hb⟩ := h.est.bound
  let d := min e (e * c / C)
  have hd : 0 < d := lt_min he (by positivity)
  have hde : d ≤ e := min_le_left ..
  have hdc : C * d / e ≤ c := by est [he, hC, show d ≤ e * c / C from min_le_right ..]
  refine ⟨d, hd, (hb.and h.pos).mono ?_⟩
  rintro i ⟨hi, hr⟩
  refine (hi.schwarz_bound (sub_self _) (mul_le_mul_of_nonneg_right hde hr.le)).mono ?_
  rw [← mul_assoc, mul_div_mul_right _ _ hr.ne']
  est [hdc]

theorem variation (h : AMov l x r f w)
    (hs : ∀ᶠ i in l, 0 < s i) (hsr : s =O[l] r) :
    AMov l x s f (fun i => w i * s i / r i) := by
  obtain ⟨e, he, C, hC, hb⟩ := h.est.bound
  obtain ⟨B, hB, hsB⟩ := isBigO_iff'.mp hsr
  refine ⟨hs, e/B, by positivity, C/B, by positivity, ?_⟩
  filter_upwards [hb, h.pos, hs, hsB] with i hi hr hs hsB
  rw [Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hr.le] at hsB
  have hd : e/B * s i ≤ e * r i := by est [hsB, he, hB]
  rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hs]
  exact (hi.schwarz_bound (sub_self _) hd).mono (by est [he, hB, hr])

end AMov

/-! ### Composition -/

namespace AEst

theorem comp_mov {g : ι → F → G}
    (hg : AEst l (fun i => f i (x i)) w g v) (hf : AMov l x r f w) :
    AEst l x r (fun i y => g i (f i y)) v := by
  obtain ⟨e, he, C, hC, hg'⟩ := hg.bound
  obtain ⟨d, hd, hf'⟩ := hf.small_bound he
  refine ⟨hf.pos, d, hd, C, hC, ?_⟩
  filter_upwards [hg', hf', hg.pos] with i hg hf hw
  rw [abs_of_pos hw] at hf
  exact hg.comp hf (mul_pos he hw)

theorem comp {g : ι → F → G}
    (hg : AEst l (fun i => f i (x i)) w g v) (hf : AEst l x r f w) :
    AEst l x r (fun i y => g i (f i y)) v :=
  hg.comp_mov hf.mov

theorem post {g : ι → F → G}
    (hf : AEst l x r f w) (hg : AEst l (fun i => f i (x i)) w g v) :
    AEst l x r (fun i y => g i (f i y)) v :=
  hg.comp hf

theorem comp_clm {A : ι → G →L[ℝ] E} {z : ι → G}
    (h : AEst l (fun i => A i (z i)) r f w)
    (hs : ∀ᶠ i in l, 0 < s i) (hA : (fun i => ‖A i‖ * s i) =O[l] r) :
    AEst l z s (fun i y => f i (A i y)) w := by
  refine h.comp_mov (f := fun i y => A i y) ?_
  have ha := const (x := z) hs (isBigO_refl A l).norm_right
  exact ((ha.clm_apply (sub_center hs)).mono hA).congr
    (Eventually.of_forall fun _ => (map_sub _ _ _).symm)

theorem rescale (h : AEst l x r f w) :
    AEst l (fun _ => 0) (fun _ => 1) (fun i y => f i (x i + r i • y)) w := by
  have hp : ∀ᶠ _ in l, (0 : ℝ) < 1 := Eventually.of_forall fun _ => one_pos
  have hx := AEst.id (x := fun _ => (0 : E)) hp (isBigO_zero ..)
  have hy := (const hp (isBigO_refl r l)).smul hx
  simp only [mul_one] at hy
  exact comp_mov (by simpa only [smul_zero, add_zero] using h)
    ((AMov.const hp x).add hy.mov)

theorem of_rescale (hr : ∀ᶠ i in l, 0 < r i)
    (h : AEst l (fun _ => 0) (fun _ => 1) (fun i y => f i (x i + r i • y)) w) :
    AEst l x r f w := by
  have hx := sub_center (x := x) hr
  have hw : (fun i => (r i)⁻¹ * r i) =O[l] (fun _ => (1 : ℝ)) :=
    (isBigO_refl ..).trans_eventuallyEq (hr.mono fun _ hi => inv_mul_cancel₀ hi.ne')
  have hy := ((const hr (isBigO_refl (fun i => (r i)⁻¹) l)).smul hx).mono hw
  let g i y := f i (x i + r i • y)
  refine (comp (g := g) (by simpa only [sub_self, smul_zero] using h) hy).congr ?_
  filter_upwards [near_pos] with z hz
  dsimp only [g]
  rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul, add_sub_cancel]

theorem inv {g : ι → E → ℝ} (hg : AEst l x r g v)
    (h : v =O[l] (fun i => g i (x i)))
    (hne : ∀ᶠ i in l, g i (x i) ≠ 0) :
    AEst l x r (fun i y => (g i y)⁻¹) (fun i => (v i)⁻¹) := by
  refine mono ?_ (h.inv_rev hg.isBigO.eq_zero_imp)
  obtain ⟨d, hd, hb⟩ := (hg.mono h).mov.small_bound (half_pos one_pos)
  refine ⟨hg.pos, d, hd, 2, zero_lt_two, ?_⟩
  filter_upwards [hb, hne] with i hi hn
  have hp := norm_pos_iff.mpr hn
  rw [abs_inv, ← Real.norm_eq_abs]
  rw [← Real.norm_eq_abs] at hi
  have hh := hi.inv (by est [hp])
  rwa [one_div_mul_eq_div, sub_half, inv_div, div_eq_mul_inv] at hh

theorem div {f g : ι → E → ℝ} (hf : AEst l x r f w) (hg : AEst l x r g v)
    (h : v =O[l] (fun i => g i (x i)))
    (hne : ∀ᶠ i in l, g i (x i) ≠ 0) :
    AEst l x r (fun i y => f i y / g i y) (fun i => w i / v i) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h hne)

end AEst

namespace AMov

theorem comp {g : ι → F → G}
    (hg : AMov l (fun i => f i (x i)) w g v) (hf : AMov l x r f w) :
    AMov l x r (fun i y => g i (f i y)) v :=
  hg.est.comp_mov hf

end AMov

end OAI.MathematicalPhysics.NewtonianGravity
