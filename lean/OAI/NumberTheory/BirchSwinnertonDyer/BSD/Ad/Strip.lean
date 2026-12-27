module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.SM
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.EnergyCore
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Scalar line estimates. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

public section
noncomputable section

namespace BSD.Ad.ACL
open Set _root_.Filter Filter MeasureTheory

open intervalIntegral in
theorem ac_bound {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : IntervalIntegrable g volume a b)
    (hd : ∀ x ∈ Ioo a b, deriv f x ^ 2 ≤ g x) :
    (f b - f a)^2 ≤ (b-a) * ∫ x in a..b, g x := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  let D := f b - f a
  have le : ∫ x in a..b, (2*(b-a)*D)*deriv f x ≤
      ∫ x in a..b, (b-a)^2*g x + D^2 := by
    refine integral_mono_on_of_le_Ioo hab (hf.intervalIntegrable_deriv.const_mul _)
      ((hg.const_mul _).add intervalIntegrable_const) (fun x hx => ?_)
    linear_combination sq_nonneg ((b-a) * deriv f x - D) + (b-a)^2 * hd x hx
  rw [integral_add (hg.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hf.integral_deriv_eq_sub] at le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  dsimp [D] at le
  linear_combination le

@[expose] def Cheap (f : ℝ → ℝ) (a b K : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (f x - f y)^2 ≤ |x-y| * K

theorem cheap_of_ac {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : IntegrableOn g (Ioc a b)) (hd : ∀ x ∈ Icc a b, deriv f x ^ 2 ≤ g x)
    {K : ℝ} (hK : ∫ x in Ioc a b, g x ≤ K) :
    Cheap f a b K := by
  intro y hy x hx
  wlog h : x ≤ y generalizing x y
  · rw [sub_sq_comm, abs_sub_comm]
    exact this x hx y hy (not_le.mp h).le
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hg
  have hs : uIcc x y ⊆ uIcc a b := by
    rw [uIcc_of_le h, uIcc_of_le hab]
    exact Icc_subset_Icc hx.1 hy.2
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  apply (ac_bound h (hf.mono hs) (hi.mono_set hs)
    (fun x' hx' => hd x' ⟨hx.1.trans hx'.1.le, hx'.2.le.trans hy.2⟩)).trans
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  rw [← intervalIntegral.integral_of_le hab] at hK
  refine (intervalIntegral.integral_mono_interval hx.1 h hy.2 ?_ hi).trans hK
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x' hx'
  exact (sq_nonneg _).trans (hd x' (Ioc_subset_Icc_self hx'))

@[expose] def rect (a b c d : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioc a b ∧ z.im ∈ Ioc c d}

theorem measurable_rect {a b c d} : MeasurableSet (rect a b c d) :=
  (Complex.continuous_re.measurable measurableSet_Ioc).inter
    (Complex.continuous_im.measurable measurableSet_Ioc)

theorem preserving_rect {a b c d} :
    MeasurePreserving Complex.measurableEquivRealProd.symm
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
      (volume.restrict (rect a b c d)) := by
  rw [Measure.prod_restrict]
  exact (Complex.volume_preserving_equiv_real_prod.symm _).restrict_preimage measurable_rect

private theorem cheap_aux {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    {e : (ℝ × ℝ) ≃ᵐ ℂ} {μ : Measure ℂ}
    (he : MeasurePreserving e ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) μ)
    {f g : ℂ → ℝ} (hg : Integrable g μ)
    (hf : ∀ x ∈ Icc a b,
      AbsolutelyContinuousOnInterval (fun y => f (e (x,y))) c d ∧
      ∀ y ∈ Icc c d, deriv (fun y => f (e (x,y))) y ^ 2 ≤ g (e (x,y)))
    {E : ℝ} (hE : ∫ z, g z ∂μ ≤ E) :
    ∃ x ∈ Icc a b, Cheap (fun y => f (e (x,y))) c d (E/(b-a)) := by
  let h := he.integrable_comp_of_integrable hg
  have hn : volume.restrict (Ioc a b) ≠ 0 := by simp [Measure.restrict_eq_zero, hab]
  obtain ⟨x,hx,hmem,hi⟩ :=
    ((frequently_ae_iff.mpr (measure_le_average_pos hn h.integral_prod_left).ne').and_eventually
      ((ae_restrict_mem measurableSet_Ioc).and h.prod_right_ae)).exists
  replace hmem := Ioc_subset_Icc_self hmem
  refine ⟨x,hmem,cheap_of_ac hcd (hf x hmem).1 hi (hf x hmem).2 (hx.trans ?_)⟩
  rw [setAverage_eq, ← integral_prod _ h, Real.volume_real_Ioc_of_le hab.le,
    smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((he.integral_comp' g).le.trans hE)
    (sub_nonneg.mpr hab.le)

theorem vertical {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d)
    {f g : ℂ → ℝ} (hg : IntegrableOn g (rect a b c d))
    (hf : ∀ x ∈ Icc a b,
      AbsolutelyContinuousOnInterval (fun y => f ⟨x,y⟩) c d ∧
      ∀ y ∈ Icc c d, deriv (fun y => f ⟨x,y⟩) y ^ 2 ≤ g ⟨x,y⟩)
    {E : ℝ} (hE : ∫ z in rect a b c d, g z ≤ E) :
    ∃ x ∈ Icc a b, Cheap (fun y => f ⟨x,y⟩) c d (E/(b-a)) :=
  cheap_aux hab hcd preserving_rect hg hf hE

theorem horizontal {a b c d : ℝ} (hab : a ≤ b) (hcd : c < d)
    {f g : ℂ → ℝ} (hg : IntegrableOn g (rect a b c d))
    (hf : ∀ y ∈ Icc c d,
      AbsolutelyContinuousOnInterval (fun x => f ⟨x,y⟩) a b ∧
      ∀ x ∈ Icc a b, deriv (fun x => f ⟨x,y⟩) x ^ 2 ≤ g ⟨x,y⟩)
    {E : ℝ} (hE : ∫ z in rect a b c d, g z ≤ E) :
    ∃ y ∈ Icc c d, Cheap (fun x => f ⟨x,y⟩) a b (E/(d-c)) :=
  cheap_aux (e := MeasurableEquiv.prodComm.trans Complex.measurableEquivRealProd.symm)
    hcd hab (preserving_rect.comp Measure.measurePreserving_swap) hg hf hE

open Topology

@[expose] def sp (f : ℂ → ℝ) (z v : ℂ) : ℝ :=
  limUnder (𝓝[>] (0:ℝ)) (fun t => dist (f (z+t • v)) (f z)/t)

theorem deriv_le_sp (f : ℂ → ℝ) {p : ℝ → ℂ} {x : ℝ} {v : ℂ}
    (hp : ∀ t : ℝ, p x+t • v = p (x+t)) :
    deriv (fun t => f (p t)) x ^ 2 ≤ sp f (p x) v ^ 2 := by
  by_cases h : DifferentiableAt ℝ (fun t => f (p t)) x
  · have he : sp f (p x) v = |deriv (fun t => f (p t)) x| := by
      refine Tendsto.limUnder_eq ?_
      refine ((h.hasDerivAt.tendsto_slope_zero.mono_left
        (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))).abs).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      rw [smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht, hp, Real.dist_eq,
        div_eq_inv_mul]
    rw [he,sq_abs]
  · rw [deriv_zero_of_not_differentiableAt h]
    simpa using sq_nonneg (sp f (p x) v)

theorem deriv_le_vertical (f : ℂ → ℝ) (x y : ℝ) :
    deriv (fun t => f ⟨x,t⟩) y ^ 2 ≤ sp f ⟨x,y⟩ Complex.I ^ 2 :=
  deriv_le_sp f (p := fun t => ⟨x,t⟩) (by intro; apply Complex.ext <;> simp)

theorem deriv_le_horizontal (f : ℂ → ℝ) (x y : ℝ) :
    deriv (fun t => f ⟨t,y⟩) x ^ 2 ≤ sp f ⟨x,y⟩ 1 ^ 2 :=
  deriv_le_sp f (p := fun t => ⟨t,y⟩) (by intro; apply Complex.ext <;> simp)

theorem isometry_vertical (x : ℝ) : Isometry (fun t => (⟨x,t⟩ : ℂ)) := by
  refine isometry_iff_dist_eq.mpr fun a b => ?_
  have : (⟨x,a⟩ : ℂ)-⟨x,b⟩ = ((a-b:ℝ):ℂ)*Complex.I := by apply Complex.ext <;> simp
  rw [dist_eq_norm,this,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,dist_eq_norm]

theorem isometry_horizontal (y : ℝ) : Isometry (fun t => (⟨t,y⟩ : ℂ)) := by
  refine isometry_iff_dist_eq.mpr fun a b => ?_
  have : (⟨a,y⟩ : ℂ)-⟨b,y⟩ = ((a-b:ℝ):ℂ) := by apply Complex.ext <;> simp
  rw [dist_eq_norm,this,Complex.norm_real,dist_eq_norm]

end BSD.Ad.ACL
end
end

/-! # From small scalar energy to a transverse line at dyadic height

An ingredient of resolved transversality in Ad G.7.
-/

namespace BSD.Ad.Strip
noncomputable section
open ACL Set MeasureTheory
open scoped NNReal

public structure Control (f g : ℂ → ℝ) (L : ℝ≥0) : Prop where
  lip : LipschitzWith L f
  speed : ∀ z v, (v=1 ∨ v=Complex.I) → sp f z v ^ 2 ≤ g z

namespace Control

variable {f g : ℂ → ℝ} {L : ℝ≥0} (h : Control f g L)

include h in
lemma nonneg (z) : 0 ≤ g z :=
  (sq_nonneg _).trans (h.speed z 1 (.inl rfl))

def Nice (f : ℂ → ℝ) (b M s y : ℝ) : Prop :=
  y ∈ Icc b (b+s) ∧ Cheap (fun x => f ⟨x,y⟩) 0 1 (M/s)

variable {b c M : ℝ} (hi : IntegrableOn g (rect 0 1 b c))
  (hM : ∫ z in rect 0 1 b c, g z ≤ M)

include h hM in
lemma nn : 0 ≤ M := (integral_nonneg h.nonneg).trans hM

include h hi hM

lemma bound {S} (hs : S ⊆ rect 0 1 b c) :
    ∫ z in S, g z ≤ M :=
  (setIntegral_mono_set hi (Filter.Eventually.of_forall h.nonneg)
    (Filter.Eventually.of_forall hs)).trans hM

lemma nice {s : ℝ} (hs : 0 < s) (hc : b+s ≤ c) :
    ∃ y, Nice f b M s y := by
  have sub : rect 0 1 b (b+s) ⊆ rect 0 1 b c :=
    fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans hc⟩
  obtain ⟨y,hy,e⟩ := horizontal (f := f) zero_le_one (lt_add_of_pos_right _ hs)
    (hi.mono_set sub) (fun y _ => ⟨
      ((h.lip.comp (isometry_horizontal y).lipschitzWith).lipschitzOnWith).absolutelyContinuousOnInterval,
      fun x _ => (deriv_le_horizontal ..).trans (h.speed _ _ (.inl rfl))⟩)
    (h.bound hi hM sub)
  rw [add_sub_cancel_left] at e
  exact ⟨y,hy,e⟩

lemma vert {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hx' : x+s ≤ 1) (hbc : b ≤ c) :
    ∃ x' ∈ Icc x (x+s), Cheap (fun y => f ⟨x',y⟩) b c (M/s) := by
  have sub : rect x (x+s) b c ⊆ rect 0 1 b c :=
    fun z hz => ⟨⟨hx.trans_lt hz.1.1, hz.1.2.trans hx'⟩, hz.2⟩
  obtain ⟨x',hz,e⟩ := vertical (f := f) (lt_add_of_pos_right _ hs) hbc
    (hi.mono_set sub) (fun x _ => ⟨
      ((h.lip.comp (isometry_vertical x).lipschitzWith).lipschitzOnWith).absolutelyContinuousOnInterval,
      fun y _ => (deriv_le_vertical ..).trans (h.speed _ _ (.inr rfl))⟩)
    (h.bound hi hM sub)
  rw [add_sub_cancel_left] at e
  exact ⟨x',hz,e⟩

omit h hi hM in
lemma hop {a t s d : ℝ} (hs : 0 < s) (hn : 0 ≤ M)
    (h : (a-t)^2 ≤ d*(M/s)) (hd : d ≤ 2*s) :
    dist a t ≤ √(2*M) := by
  rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply h.trans
  rw [← mul_div_assoc, div_le_iff₀ hs]
  linear_combination M * hd

lemma descend {s x y y' : ℝ} (hs : 0 < s) (hc : b+s ≤ c)
    (hx : 0 ≤ x) (hx' : x+s ≤ 1)
    (hy : Nice f b M s y) (hy' : Nice f b M (s/2) y') :
    dist (f ⟨x,y⟩) (f ⟨x,y'⟩) ≤ 3*√(2*M) := by
  obtain ⟨x',⟨hx₁,hx₂⟩,v⟩ := h.vert hi hM hs hx hx' (by linarith)
  obtain ⟨⟨hy₁,hy₂⟩,q⟩ := hy
  obtain ⟨⟨hy₃,hy₄⟩,q'⟩ := hy'
  have xm : x ∈ Icc (0:ℝ) 1 := ⟨hx,hx₁.trans (hx₂.trans hx')⟩
  have xm' : x' ∈ Icc (0:ℝ) 1 := ⟨hx.trans hx₁,hx₂.trans hx'⟩
  have hn := h.nn hM
  have h₁ := hop hs hn (q x xm x' xm') (by rw [abs_le]; constructor <;> linarith)
  have h₂ := hop hs hn (v y ⟨hy₁,hy₂.trans hc⟩ y' ⟨hy₃, by linarith⟩)
    (by rw [abs_le]; constructor <;> linarith)
  have h₃ := hop (half_pos hs) hn (q' x' xm' x xm) (by rw [abs_le]; constructor <;> linarith)
  apply (dist_triangle4 _ (f ⟨x',y⟩) (f ⟨x',y'⟩) _).trans
  linear_combination h₁+h₂+h₃

lemma bridge (n : ℕ) {s x y : ℝ} (hs : 0 < s) (hc : b+s ≤ c)
    (hx : 0 ≤ x) (hx' : x+s ≤ 1)
    (hy : Nice f b M s y) :
    dist (f ⟨x,y⟩) (f ⟨x,b⟩) ≤ 3*n*√(2*M) + L*s/2^n := by
  induction n generalizing s y with
  | zero =>
    apply (h.lip.dist_le_mul ..).trans
    rw [(isometry_vertical x).dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hy.1.1)]
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hy.1.2]) L.2
  | succ n ih =>
    have hc' : b+s/2 ≤ c := by linarith
    obtain ⟨y',hy'⟩ := h.nice hi hM (half_pos hs) hc'
    apply (dist_triangle _ (f ⟨x,y'⟩) _).trans
    rw [Nat.cast_succ,pow_succ]
    linear_combination h.descend hi hM hs hc hx hx' hy hy' +
      ih (half_pos hs) hc' (by linarith) hy'

omit hi hM in
lemma strip (n : ℕ) {s E : ℝ} (hs : 0 < s) (hc : b+s ≤ c)
    (hs' : s ≤ 1/2) (hn : (n:ℝ)^2*s ≤ 1)
    (hi : IntegrableOn g (rect 0 1 b c)) (hE : 0 ≤ E)
    (hM : ∫ z in rect 0 1 b c, g z ≤ s*E) :
    dist (f ⟨0,b⟩) (f ⟨1/2,b⟩) ≤ 7*√(2*E) + L/2^n := by
  obtain ⟨y,hy⟩ := h.nice hi hM hs hc
  have h₁ := h.bridge hi hM n hs hc (le_refl 0) (by linarith) hy
  have h₂ := h.bridge hi hM n hs hc (x := 1/2) (by norm_num) (by linarith) hy
  rw [dist_comm] at h₁
  have h₃ : dist (f ⟨0,y⟩) (f ⟨1/2,y⟩) ≤ √(2*E) := by
    rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    apply (hy.2 0 ⟨le_rfl,zero_le_one⟩ (1/2) ⟨by norm_num,by norm_num⟩).trans
    rw [mul_div_cancel_left₀ _ hs.ne']
    exact mul_le_mul_of_nonneg_right (by norm_num) hE
  have h₄ : n*√(2*(s*E)) ≤ √(2*E) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linear_combination 2*E*hn
  apply (dist_triangle4 _ (f ⟨0,y⟩) (f ⟨1/2,y⟩) _).trans
  linear_combination h₁+h₂+h₃+6*h₄+2*L/2^n*hs'

omit hi hM in
public theorem exists_line (N n : ℕ) (hN : 2 ≤ N) (hn : n^2 ≤ N)
    {m : ℕ} (hm : 0 < m)
    (hi : IntegrableOn g (rect 0 1 0 m)) {E : ℝ}
    (hE : ∫ z in rect 0 1 0 m, g z ≤ m*E) :
    ∃ j : ℕ, j < m * N ∧ dist (f ⟨0,j/N⟩) (f ⟨1/2,j/N⟩) ≤ 7*√(2*E) + L/2^n := by
  let y (i : ℕ) := (i:ℝ)/N
  let F (i : ℕ) := ∫ z in rect 0 1 0 (y i), g z
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hsum : ∑ i ∈ Finset.range (m*N), (F (i+1) - F i) ≤
      ∑ _i ∈ Finset.range (m*N), (N:ℝ)⁻¹ * E := by
    rw [Finset.sum_range_sub F, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_mul,mul_assoc,mul_inv_cancel_left₀ hp.ne']
    refine (sub_le_self _ (show 0 ≤ F 0 from integral_nonneg h.nonneg)).trans ?_
    simpa only [F,y,Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne'] using hE
  obtain ⟨j,hj,hgap⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.mpr (Nat.mul_pos hm (by omega))⟩ hsum
  rw [Finset.mem_range] at hj
  have ys : y (j+1)=y j+(N:ℝ)⁻¹ := by simp [y,add_div]
  have y0 : 0 ≤ y j := by unfold y; positivity
  have yy : y j ≤ y (j+1) := by rw [ys]; exact le_add_of_nonneg_right (by positivity)
  have y1 : y (j+1) ≤ m := (div_le_iff₀ hp).mpr (by exact_mod_cast Nat.succ_le_of_lt hj)
  have hv : IntegrableOn g (rect 0 1 0 (y (j+1))) :=
    hi.mono_set (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans y1⟩)
  refine ⟨j,hj,h.strip n (by positivity) ys.ge ?_ ?_
    (hv.mono_set fun _ hz => ⟨hz.1,y0.trans_lt hz.2.1,hz.2.2⟩) (nonneg_of_mul_nonneg_right (h.nn hE) (by positivity)) ?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN'
  · rw [← div_eq_mul_inv]
    exact (div_le_one hp).mpr (by exact_mod_cast hn)
  · have : rect 0 1 (y j) (y (j+1)) =
        rect 0 1 0 (y (j+1)) \ rect 0 1 0 (y j) := by
      ext
      simp only [rect, _root_.Set.mem_ofPred_eq, mem_sdiff, mem_Ioc]
      grind
    rw [this, setIntegral_sdiff measurable_rect hv (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans yy⟩)]
    exact hgap

end Control

@[expose] public def digits (k : ℕ) := 8 * Nat.log 2 k

public theorem Control.dyadic {f g : ℂ → ℝ} {L : ℝ≥0} (h : Control f g L)
    {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : C ≤ k*Real.log 2)
    (hL : (L:ℝ) ≤ Real.exp (C*k))
    {m : ℕ} (hm : 0 < m)
    (hi : IntegrableOn g (rect 0 1 0 m)) {E : ℝ}
    (hE : ∫ z in rect 0 1 0 m, g z ≤ m*E) :
    ∃ j : ℕ, j < m * 2^digits k ∧
      dist (f ⟨0,j/2^digits k⟩) (f ⟨1/2,j/2^digits k⟩) ≤ 7*√(2*E) + 1 := by
  have hl : 1 ≤ Nat.log 2 k :=
    (show 1 ≤ Nat.log 2 2 by decide).trans (Nat.log_mono_right hk)
  have hN : 2 ≤ 2^digits k := by
    simpa using (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (show 1 ≤ digits k by
      unfold digits; omega))
  have hn : (k^2)^2 ≤ 2^digits k := by
    rw [← pow_mul]
    apply (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide) (by unfold digits; omega)
  obtain ⟨j,hj,hj'⟩ := h.exists_line _ _ hN hn hm hi hE
  rw [Nat.cast_pow,Nat.cast_ofNat] at hj'
  refine ⟨j,hj,hj'.trans (add_le_add le_rfl ?_)⟩
  rw [div_le_one (by positivity)]
  apply hL.trans
  conv_rhs => rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul, Nat.cast_pow]
  rw [Real.exp_le_exp]
  linear_combination (k:ℝ)*hC

open _root_.Filter Filter Topology

variable {ι : Type*} {l : Filter ι}

@[expose] public def height (k j : ℕ) : ℝ := j / 2^digits k

public theorem transverse {k : ι → ℕ} {r : ι → ℝ} (hk : Tendsto k l atTop)
    (hr : Tendsto r l atTop) (f : ι → ℂ → ℝ) (A : ℝ) {B : ℝ} (hB : 0 < B)
    (hb : ∀ m : ℕ, 0 < m → ∀ᶠ i in l,
      ∃ g : ℂ → ℝ, ∃ L : ℝ≥0, Control (f i) g L ∧
        (L:ℝ) ≤ Real.exp (A*k i) ∧
        IntegrableOn g (rect 0 1 0 m) ∧ ∫ z in rect 0 1 0 m, g z ≤ B * r i) :
    ∃ j : ι → ℕ, Tendsto (fun i =>
      dist (f i ⟨0,height (k i) (j i)⟩) (f i ⟨1/2,height (k i) (j i)⟩)^2 / r i)
      l (𝓝 0) := by
  let d i j := dist (f i ⟨0,height (k i) j⟩) (f i ⟨1/2,height (k i) j⟩)
  choose j hj using fun i => exists_lt_of_ciInf_lt (lt_add_one (⨅ n, d i n))
  refine ⟨j, tendsto_order.2 ⟨fun a ha => ?_, fun ε he => ?_⟩⟩
  · filter_upwards [hr.eventually (eventually_ge_atTop 0)] with i hi
    exact ha.trans_le (div_nonneg (sq_nonneg _) hi)
  obtain ⟨m,hm⟩ := exists_nat_gt (400*B/ε)
  have hm0 : 0 < m := by exact_mod_cast (lt_of_le_of_lt (show 0 ≤ 400*B/ε by positivity) hm)
  have hck : Tendsto (fun i => k i * Real.log 2) l atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_mul_const (Real.log_pos (by norm_num))
  filter_upwards [hk.eventually (eventually_ge_atTop 2), hck.eventually (eventually_ge_atTop A),
    hr.eventually (eventually_ge_atTop (20/ε)), hb m hm0] with i ki hi ri hi'
  have rp : 0 < r i := lt_of_lt_of_le (by positivity) ri
  obtain ⟨g,L,hc,hl,ig,hg⟩ := hi'
  let E := ε*r i/400
  have e : 0 < E := by unfold E; positivity
  have er : B*r i ≤ m*E := by
    unfold E
    rw [div_lt_iff₀ he] at hm
    linear_combination r i/400 * hm
  obtain ⟨n,-,hd⟩ := hc.dyadic ki hi hl hm0 ig (hg.trans er)
  have bd : BddBelow (range (d i)) := ⟨0,by rintro _ ⟨x,rfl⟩; exact dist_nonneg⟩
  have z := (ciInf_le bd n).trans hd
  rw [div_lt_iff₀ rp]
  calc
    _ ≤ (7*√(2*E)+1+1)^2 := by
      apply pow_le_pow_left₀ dist_nonneg
      exact (hj i).le.trans (by gcongr)
    _ ≤ 196*E + 8 := by
      linear_combination 98 * Real.sq_sqrt (show 0 ≤ 2*E by positivity) +
        sq_nonneg (7*√(2*E)-2)
    _ < _ := by unfold E; rw [div_le_iff₀ he] at ri; linarith

end
end BSD.Ad.Strip

/-! Strip comparison from primitive energies. -/

namespace BSD.Ad.Strip

open CAT RS _root_.Filter Filter Topology Metric MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section

universe u

def cut (r : ℝ) (z : ℂ) := min 1 (max 0 (4 - r⁻¹ * ‖z‖))

lemma cut_lip {r : ℝ} (hr : 0 < r) :
    LipschitzWith (r⁻¹).toNNReal (cut r) := by
  have h : LipschitzWith (r⁻¹).toNNReal (fun z : ℂ => 4-r⁻¹*‖z‖) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z w
    rw [Real.dist_eq, sub_sub_sub_cancel_left, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hr), Real.coe_toNNReal _ (by positivity), dist_comm, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (by positivity)
  simpa using! (LipschitzWith.const 1).min ((LipschitzWith.const 0).max h)

lemma cut_on {r : ℝ} (hr : 0 < r) :
    ∀ z ∈ closedBall 0 (2*r), ∀ᶠ w in 𝓝 z, cut r w = 1 := by
  intro z hz
  have hz' : ‖z‖ < 3*r := by
    rw [mem_closedBall_zero_iff] at hz; linarith
  filter_upwards [(continuous_norm.tendsto z).eventually_lt_const hz'] with w hw
  apply min_eq_left
  apply le_max_of_le_right
  rw [le_sub_comm, ← div_eq_inv_mul, div_le_iff₀ hr]
  linarith

lemma cut_off {r : ℝ} (hr : 0 < r) :
    ∀ z ∉ closedBall 0 (4*r), cut r z = 0 := by
  intro z hz
  rw [mem_closedBall_zero_iff,not_le] at hz
  rw [cut,max_eq_left,min_eq_right]
  · norm_num
  · rw [sub_nonpos, ← div_eq_inv_mul, le_div_iff₀ hr]
    exact hz.le

def cost : ℝ := 16 * volume.real (ball (0:ℂ) 1)

lemma cost_nonneg : 0 ≤ cost := by unfold cost; positivity

lemma cut_cost {r : ℝ} (hr : 0 < r) :
    ((dir ℝ).mass (cut r)).real (closedBall 0 (4*r)) ≤ cost := by
  rw [measureReal_def]
  apply (ENNReal.toReal_mono (by exact ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne) (dir_mass_bound_lip measurableSet_closedBall
    (fun _ _ => univ_mem) (cut_lip hr).lipschitzOnWith)).trans_eq
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, Real.coe_toNNReal _ (by positivity)]
  rw [Measure.addHaar_closedBall _ _ (by positivity)]
  rw [Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    cost,measureReal_def]
  field_simp; ring

lemma bubble
    {X : Type u} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
    (c : Primitive X) {F G : ℂ → X} {L : ℝ≥0}
    (hf : LipschitzWith L F) (hg : LipschitzWith L G) {r B D : ℝ}
    (hr : 1 ≤ r)
    (hb : (c.mass F).real (closedBall 0 (4*r)) + (c.mass G).real (closedBall 0 (4*r)) ≤ B)
    (hd : ∀ z ∈ closedBall 0 (4*r), dist (F z) (G z) ≤ D) :
    ∃ g : ℂ → ℝ, Control (fun z => dist (F z) (G z)) g (L+L) ∧
      IntegrableOn g (ACL.rect 0 1 0 r) ∧
      ∫ z in ACL.rect 0 1 0 r, g z ≤ 4 * B + 6 * D^2 * cost := by
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr' : ACL.rect 0 1 0 r ⊆ closedBall 0 (2*r) := by
    rintro z ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    rw [mem_closedBall_zero_iff]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_pos h₁,abs_of_pos h₃]
    linarith
  let f z := dist (F z) (G z)
  have hl : LipschitzWith (L+L) f := lipschitzWith_iff_dist_le_mul.mpr fun z w => by
    rw [NNReal.coe_add, add_mul]
    exact (dist_dist_dist_le ..).trans (add_le_add (hf.dist_le_mul z w) (hg.dist_le_mul z w))
  have hn (z) (_ : z ∈ closedBall (0:ℂ) (2*r)) : LipAt f z := hl.lipAt
  have hk := isCompact_closedBall (0:ℂ) (2*r)
  have hi := integrable_dirDensity measurableSet_closedBall hn
    (dir_mass_lt_top hk (fun _ _ => hl.lipAt.niceAt))
  refine ⟨fun z => 2 * dirDensity f z, ⟨hl, ?_⟩, (hi.mono_set hr').const_mul _, ?_⟩
  · rintro z v (rfl | rfl) <;> exact hl.lipAt.speed_sq_le (by simp)
  rw [integral_const_mul]
  have hsub := setIntegral_mono_set (s := ACL.rect 0 1 0 r) hi (.of_forall (dirDensity_nonneg f))
    (.of_forall hr')
  rw [← dir_mass_real measurableSet_closedBall hn] at hsub
  have hc := c.cutoff hk (isCompact_closedBall 0 (4*r))
    (closedBall_subset_closedBall (by linarith))
    (fun _ _ => hf.lipAt.niceAt) (fun _ _ => hg.lipAt.niceAt)
    hd (fun _ => (cut_lip rp).lipAt.niceAt) (cut_off rp) (cut_on rp)
  unfold f at hsub ⊢
  linear_combination 2*hsub + 2*hc + 4*hb + 6*D^2*cut_cost rp

variable {I : Type} (e : Macro I)
    {X : I → Type u} [∀ i, MetricSpace (X i)] [∀ i, CAT0 (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, WSpace (X i)]

/-- Fields with tiny charge and moderate Lipschitz growth. -/
public structure Wispy (c : ∀ i, Primitive (X i)) (F : ∀ i, ℂ → X i) : Prop where
  mild : ∃ A : ℝ, ∀ᶠ i in e.filter, LipschitzWith (Real.exp (A*(e.s i).k)).toNNReal (F i)
  tiny : ∀ r : ℝ, e.dense (fun i => ((c i).mass (F i)).real (closedBall 0 r)) = 0

/-- Evaluate a scalar field at dyadic heights. -/
@[expose] public def spike (k j : ℕ) (x : ℝ) : ℂ := ⟨x,height k j⟩

variable {e} {c : ∀ i, Primitive (X i)} {F G : ∀ i, ℂ → X i}

public theorem Wispy.stripe (hf : Wispy e c F) (hg : Wispy e c G) (B : ℝ)
    (hd : ∀ R : ℝ, ∀ᶠ i in e.filter, ∀ z ∈ closedBall 0 R,
      dist (F i z) (G i z) ≤ B * √(e.s i).r) :
    ∃ j : I → ℕ, e.dense (fun i =>
      (dist (F i (spike (e.s i).k (j i) 0)) (G i (spike (e.s i).k (j i) 0)) -
        dist (F i (spike (e.s i).k (j i) (1/2))) (G i (spike (e.s i).k (j i) (1/2))))^2) = 0 := by
  obtain ⟨a,ha⟩ := hf.mild
  obtain ⟨b,hb⟩ := hg.mild
  let A := max a b
  have hC : 0 < 4 + 6 * B^2 * cost := by have := cost_nonneg; positivity
  have he (x y : ℝ) : (x-y)^2 = dist x y ^ 2 := by rw [Real.dist_eq,sq_abs]
  simp only [spike,e.dense_eq_zero,he]
  apply transverse e.large e.tendsto_r (fun i z => dist (F i z) (G i z)) (A+1) hC
  intro m hm
  let K : Set ℂ := closedBall 0 (4*(m:ℝ))
  have he' : e.dense (fun i => ((c i).mass (F i)).real K + ((c i).mass (G i)).real K) = 0 := by
    unfold K; rw [e.dense_add,hf.tiny,hg.tiny,add_zero]
  filter_upwards [ha,hb,hd (4*m),e.boost_rate 2 (lt_add_one A),
    (e.dense_eq_zero.mp he').eventually_le_const zero_lt_one] with i hl hl' hi hboost he'
  rw [div_le_one (e.s i).r_pos] at he'
  have mono (c : ℝ) (h : c ≤ A) :
      (Real.exp (c*(e.s i).k)).toNNReal ≤ (Real.exp (A*(e.s i).k)).toNNReal := by gcongr
  obtain ⟨g,hg,hg₁,hg₂⟩ := bubble (c i) (hl.weaken (mono _ (le_max_left ..)))
    (hl'.weaken (mono _ (le_max_right ..))) (by exact_mod_cast hm) he' hi
  refine ⟨g,_,hg,?_,hg₁,hg₂.trans_eq ?_⟩
  · rw [NNReal.coe_add,Real.coe_toNNReal _ (by positivity), ← two_mul]
    exact hboost
  · rw [mul_pow, Real.sq_sqrt (e.s i).r_pos.le]
    ring

end
end BSD.Ad.Strip

end OAI.NumberTheory.BirchSwinnertonDyer
