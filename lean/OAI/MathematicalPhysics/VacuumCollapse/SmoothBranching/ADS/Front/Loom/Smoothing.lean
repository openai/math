module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Observables
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar

/-!
# Group mollification for the model evolution

We will mollify the model generator at scale μ by averaging
conjugations with right shifts. In step coordinates this reduces
to scalar convolution, the subject of this file.

The averaging kernel is central, so we can apply derivatives
to either factor in the convolution.

`Slick` functions are bounded also after any number of
μ-scale derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Ultra.Auction

open RM Micro MeasureTheory
open scoped ComplexConjugate

open _root_.Filter
open scoped Topology _root_.ContDiff

/-! ## Differentiation along right shifts -/

/-- Directional derivative. -/
def ink (i : Fin 3) (f : S3 → ℂ) (x : S3) : ℂ :=
  deriv (fun t => f (turn x i t)) 0

/-- Directional derivative at scale μ. -/
def dab (μ : ℝ) (i : Fin 3) (f : S3 → ℂ) (x : S3) : ℂ :=
  μ * ink i f x

def Dry (f : S3 → ℂ) : Prop :=
  ∀ x i, HasDerivAt (fun t => f (turn x i t)) (ink i f x) 0

theorem dry_of {f} (h : ∀ x i, DifferentiableAt ℝ (fun t => f (turn x i t)) 0) :
    Dry f :=
  fun x i => (h x i).hasDerivAt

theorem dab_eq (μ i f x) : dab μ i f x = μ * ink i f x := rfl

attribute [irreducible] ink dab

namespace Dry
variable {f g : S3 → ℂ}

theorem const (z : ℂ) : Dry (fun _ => z) :=
  dry_of (fun _ _ => differentiableAt_const _)

theorem add (hf : Dry f) (hg : Dry g) : Dry (f + g) :=
  dry_of fun x i => ((hf x i).add (hg x i)).differentiableAt

theorem mul (hf : Dry f) (hg : Dry g) : Dry (f * g) :=
  dry_of fun x i => ((hf x i).mul (hg x i)).differentiableAt

theorem dab_add (hf : Dry f) (hg : Dry g) (μ i) :
    dab μ i (f + g) = dab μ i f + dab μ i g := by
  funext x
  rw [Pi.add_apply, dab_eq, dab_eq, dab_eq,
    (hf.add hg x i).unique ((hf x i).add (hg x i)), mul_add]

theorem dab_mul (hf : Dry f) (hg : Dry g) (μ i) :
    dab μ i (f * g) = dab μ i f * g + f * dab μ i g := by
  funext x
  rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, dab_eq, dab_eq, dab_eq,
    (hf.mul hg x i).unique ((hf x i).mul (hg x i)), turn_zero]
  ring

end Dry

theorem dab_const (μ i z) : dab μ i (fun _ => z) = 0 := by
  funext x
  rw [dab_eq, ink, deriv_const, mul_zero, Pi.zero_apply]

theorem dab_smul (μ i) (c : ℂ) (f) : dab μ i (c • f) = c • dab μ i f := by
  funext x
  rw [Pi.smul_apply, dab_eq, dab_eq, ink, ink, smul_eq_mul]
  simp_rw [Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field, mul_left_comm]

/-! ## Slick estimates -/

open Ultra

abbrev Tissue := S3 → ℂ

section
variable (μ : Hy ℝ) (x : Hy S3) (A : Hy ℝ)

/-- Finite-depth bound at one point. -/
def Sleek : ℕ → Hy Tissue → Prop
  | 0, f => Ev (Dry f) ∧ ‖f x‖ ≲[.base] A
  | n + 1, f => Sleek n f ∧ ∀ i, Sleek n (dab μ i f)

/-- All scaled derivatives bounded. -/
def Slick (f : Hy Tissue) : Prop :=
  ∀ x n, Sleek μ x A n f

end

section
variable {μ A B : Hy ℝ} {x : Hy S3} {n : ℕ} {f g : Hy Tissue}

theorem sleek_zero :
    Sleek μ x A 0 f ↔ Ev (Dry f) ∧ ‖f x‖ ≲[.base] A := by rw [Sleek]

theorem sleek_succ :
    Sleek μ x A (n + 1) f ↔ Sleek μ x A n f ∧ ∀ i, Sleek μ x A n (dab μ i f) := by rw [Sleek]

attribute [irreducible] Sleek

namespace Sleek

theorem base (h : Sleek μ x A n f) : Ev (Dry f) ∧ ‖f x‖ ≲[.base] A := by
  induction n with
  | zero => exact sleek_zero.mp h
  | succ n ih => exact ih (sleek_succ.mp h).1

theorem mono (h : Sleek μ x A n f) (hab : A ≲[.base] B) : Sleek μ x B n f := by
  induction n generalizing f with
  | zero => exact sleek_zero.mpr ⟨h.base.1, h.base.2.trans hab⟩
  | succ n ih =>
    rw [sleek_succ] at h ⊢
    exact ⟨ih h.1, fun i => ih (h.2 i)⟩

theorem congr (h : Sleek μ x A n f) (e : Ev (f = g)) : Sleek μ x A n g := by
  induction n generalizing f g with
  | zero =>
    rw [sleek_zero] at h ⊢
    refine ⟨?_, .trans (.of_le (.of_forall (norm_nonneg _)) ?_) h.2⟩
    · filter_upwards [h.1, e] with _ hf e using e ▸ hf
    · filter_upwards [e] with _ e
      rw [e]
  | succ n ih =>
    rw [sleek_succ] at h ⊢
    refine ⟨ih h.1 e, fun i => ih (h.2 i) (e.mono (fun e => ?_))⟩
    rw [e]

theorem add (h : Sleek μ x A n f) (k : Sleek μ x A n g) :
    Sleek μ x A n (f + g) := by
  induction n generalizing f g with
  | zero =>
    rw [sleek_zero] at *
    refine ⟨?_, .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      (h.2.add k.2)⟩
    filter_upwards [h.1, k.1] with _ h k using h.add k
  | succ n ih =>
    rw [sleek_succ] at h k ⊢
    refine ⟨ih h.1 k.1, fun i => (ih (h.2 i) (k.2 i)).congr ?_⟩
    filter_upwards [h.1.base.1, k.1.base.1] with _ h k using (h.dab_add k ..).symm

theorem mul (h : Sleek μ x A n f) (k : Sleek μ x B n g) :
    Sleek μ x (A * B) n (f * g) := by
  induction n generalizing f g with
  | zero =>
    rw [sleek_zero] at h k ⊢
    simp only [Pi.mul_apply, norm_mul]
    refine ⟨?_, h.2.mul k.2⟩
    filter_upwards [h.1, k.1] with _ h k using h.mul k
  | succ n ih =>
    rw [sleek_succ] at h k ⊢
    refine ⟨ih h.1 k.1, fun i => ((ih (h.2 i) k.1).add (ih h.1 (k.2 i))).congr ?_⟩
    filter_upwards [h.1.base.1, k.1.base.1] with _ h k using (h.dab_mul k ..).symm

theorem const {c : Hy ℂ} (h : ‖c‖ ≲[.base] A) : Sleek μ x A n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact sleek_zero.mpr ⟨.of_forall (Dry.const _), h⟩
  | succ n ih =>
    rw [sleek_succ]
    simp_rw [dab_const]
    exact ⟨ih h, fun _ => ih (c := 0) (by simp only [norm_zero]; exact .zero)⟩

end Sleek

namespace Slick

theorem bound (h : Slick μ A f) (x : Hy S3) : ‖f x‖ ≲[.base] A :=
  (h x 0).base.2

theorem dry (h : Slick μ A f) : Ev (Dry f) := (h 1 0).base.1

theorem dabbed (h : Slick μ A f) (i) : Slick μ A (dab μ i f) :=
  fun x n => (sleek_succ.mp (h x (n + 1))).2 i

theorem of_dabbed (hd : Ev (Dry f)) (hb : ∀ x : Hy S3, ‖f x‖ ≲[.base] A)
    (hs : ∀ i, Slick μ A (dab μ i f)) : Slick μ A f := by
  intro x n
  induction n with
  | zero => exact sleek_zero.mpr ⟨hd, hb x⟩
  | succ n ih => exact sleek_succ.mpr ⟨ih, fun i => hs i x n⟩

theorem congr (h : Slick μ A f) (e : Ev (f = g)) : Slick μ A g :=
  fun x n => (h x n).congr e

theorem mono (h : Slick μ A f) (hab : A ≲[.base] B) : Slick μ B f :=
  fun x n => (h x n).mono hab

theorem const {c : Hy ℂ} (h : ‖c‖ ≲[.base] A) : Slick μ A (fun _ => c) :=
  fun _ _ => .const h

theorem add (h : Slick μ A f) (k : Slick μ A g) : Slick μ A (f + g) :=
  fun x n => (h x n).add (k x n)

theorem mul (h : Slick μ A f) (k : Slick μ B g) : Slick μ (A * B) (f * g) :=
  fun x n => (h x n).mul (k x n)

theorem smul (h : Slick μ A f) {c : Hy ℂ} (hc : ‖c‖ ≲[.base] B) :
    Slick μ (B * A) (c • f) :=
  (const hc).mul h

end Slick

end

/-! ## Differentiation under the integral sign -/

theorem area_int {E : Type} [NormedAddCommGroup E] {f : S3 → E} (hc : Continuous f) :
    Integrable f area3 :=
  hc.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem area_deriv (f g : ℝ → S3 → ℂ) (hf : ∀ t, Continuous (f t))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ t x, HasDerivAt (fun z => f z x) (g t x) t) (t) :
    HasDerivAt (fun z => ∫ x, f z x ∂area3) (∫ x, g t x ∂area3) t := by
  obtain ⟨s, hts, hs⟩ := exists_compact_mem_nhds t
  obtain ⟨C, hC⟩ := (hts.prod isCompact_univ).exists_bound_of_continuousOn hg.continuousOn
  have hc : Continuous (g t) := hg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (.of_forall fun z => (area_int (hf z)).aestronglyMeasurable) (area_int (hf t))
    (area_int hc).aestronglyMeasurable
    (.of_forall fun x z hz => hC (z, x) ⟨hz, trivial⟩)
    (integrable_const C) (.of_forall fun x z _ => hd z x)).2

theorem unit_top : IsTopologicalGroup S3 where
  continuous_mul := (S3.cd_mul (k := 1)).continuous
  continuous_inv := (S3.cd_inv (k := 1)).continuous

attribute [local instance] unit_top

theorem area_left (y : S3) (f : Tissue) :
    (∫ z, f (y * z) ∂area3) = ∫ z, f z ∂area3 :=
  (S3.area_mp_mul_left y).integral_comp
    ((continuous_const.mul continuous_id).measurableEmbedding (mul_right_injective y)) f

theorem cont_exp : Continuous S3.exp :=
  (S3.cd_exp (k := 1)).continuous

theorem area_right (y : S3) (f : Tissue) :
    (∫ z, f (z * y) ∂area3) = ∫ z, f z ∂area3 :=
  (S3.area_mp_mul_right y).integral_comp
    ((continuous_id.mul continuous_const).measurableEmbedding (mul_left_injective y)) f

theorem area_inv (f : Tissue) :
    (∫ z, f z⁻¹ ∂area3) = ∫ z, f z ∂area3 :=
  S3.area_mp_inv.integral_comp (continuous_inv.measurableEmbedding inv_injective) f

theorem Dry.path {f : Tissue} (hf : Dry f) (x i t) :
    HasDerivAt (fun s => f (turn x i s)) (ink i f (turn x i t)) t := by
  have h := hf (turn x i t) i
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h ⊢
  simpa only [turn, zero_add, zero_smul, S3.exp_zero, mul_one, S3.exp_add_smul,
    mul_assoc] using h

/-- Scalar convolution. -/
def dabble (d : S3 → ℝ) (f : Tissue) (x : S3) : ℂ :=
  ∫ z, (d z : ℂ) * f (x * z) ∂area3

theorem dabble_def (d f x) :
    dabble d f x = ∫ z, (d z : ℂ) * f (x * z) ∂area3 := rfl

attribute [irreducible] dabble

theorem dabble_shift (d f x) :
    dabble d f x = ∫ z, (d (x⁻¹ * z) : ℂ) * f z ∂area3 := by
  rw [← area_left x, dabble_def]
  simp_rw [inv_mul_cancel_left]

section
variable {d : S3 → ℝ}

theorem dabble_central (hk : ∀ x y, d (x * y) = d (y * x)) (f x) :
    dabble d f x = ∫ z, (d z : ℂ) * f (z * x) ∂area3 := by
  rw [dabble_shift]
  simp_rw [hk x⁻¹]
  rw [← area_right x]
  simp_rw [mul_inv_cancel_right]

theorem dab_dabble (hk : ∀ x y, d (x * y) = d (y * x)) (hc : Continuous d)
    {f} (hd : Dry f) (hf : Continuous f) (μ i) (hi : Continuous (ink i f)) :
    dab μ i (dabble d f) = dabble d (dab μ i f) := by
  funext x
  have he (t : ℝ) (z : S3) : z * turn x i t = turn (z * x) i t := (mul_assoc ..).symm
  have he' : Continuous (fun w : ℝ × S3 => turn (w.2 * x) i w.1) :=
    (continuous_snd.mul continuous_const).mul
      (cont_exp.comp (continuous_fst.smul continuous_const))
  have hc' : Continuous (fun z => (d z : ℂ)) := Complex.continuous_ofReal.comp hc
  rw [dab_eq, ink]
  simp_rw [dabble_central hk, he]
  rw [(area_deriv _ (fun t z => (d z : ℂ) * ink i f (turn (z * x) i t)) ?_ ?_ ?_ 0).deriv]
  · simp_rw [turn_zero, dab_eq, mul_left_comm _ (μ : ℂ)]
    rw [integral_const_mul]
  · intro t
    exact hc'.mul (hf.comp ((continuous_id.mul continuous_const).mul continuous_const))
  · exact (hc'.comp continuous_snd).mul (hi.comp he')
  · exact fun t z => (hd.path (z * x) i t).const_mul _

theorem dabble_add (hc : Continuous d) {f g : Tissue}
    (hf : Continuous f) (hg : Continuous g) :
    dabble d (f + g) = dabble d f + dabble d g := by
  funext x
  rw [Pi.add_apply, dabble_shift, dabble_shift, dabble_shift]
  have h : Continuous (fun z => (d (x⁻¹ * z) : ℂ)) :=
    Complex.continuous_ofReal.comp (hc.comp (continuous_const.mul continuous_id))
  simp_rw [Pi.add_apply, mul_add]
  exact integral_add (area_int (h.mul hf)) (area_int (h.mul hg))

end

theorem cont_val : Continuous (fun x : S3 => x.1) := continuous_subtype_val

/-! ## Bumps -/

/-- Standard smooth bump. We permit dependence on the width parameter so
that after differentiating we get a bump of exactly the same type. -/
structure Dye where
  fn : ℝ × V 4 → ℝ
  cd : ContDiff ℝ ∞ fn
  zero : ∀ w, 1 < ‖w.2‖ → fn w = 0

namespace Dye

def drop (a : Dye) (i : Fin 3) : Dye where
  fn w := fderiv ℝ a.fn w
    (0, mulQL (pureQL (-axis i)) (oneQ + w.1 • w.2))
  cd := (a.cd.fderiv_right (by simp)).clm_apply
    (contDiff_const.prodMk ((mulQL _).contDiff.comp
      (contDiff_const.add (contDiff_fst.smul contDiff_snd))))
  zero := by
    intro w hw
    have he : a.fn =ᶠ[𝓝 w] 0 := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually (lt_mem_nhds hw)]
        with z hz using a.zero z hz
    rw [he.fderiv_eq, fderiv_zero]
    rfl

/-- Rescaled bump with normalization B. -/
def shade (a : Dye) (μ B : ℝ) (x : S3) : ℝ :=
  B * a.fn (μ, μ⁻¹ • (x.1 - oneQ))

variable (a : Dye)

theorem continuous (μ B) : Continuous (a.shade μ B) :=
  continuous_const.mul (a.cd.continuous.comp (continuous_const.prodMk
    ((continuous_const (y := μ⁻¹)).smul (cont_val.sub (continuous_const (y := oneQ))))))

theorem shade_deriv {μ : ℝ} (hμ : 0 < μ) (B : ℝ) (x z : S3) (i) (t) :
    HasDerivAt (fun s => a.shade μ B ((turn x i s)⁻¹ * z))
      (μ⁻¹ * (a.drop i).shade μ B ((turn x i t)⁻¹ * z)) t := by
  let y (s) := (turn x i s)⁻¹ * z
  have ey (s) : y s = S3.exp (s • (-axis i)) * (x⁻¹ * z) := by
    unfold y turn
    rw [mul_inv_rev, smul_neg, S3.exp_neg, mul_assoc]
  let u := mulQL (pureQL (-axis i)) (y t).1
  have hy : HasDerivAt (fun s => (y s).1) u t := by
    simp only [u, ey, mulQL_apply, pureQL_apply]
    exact S3.hasDerivAt_exp_mul ..
  let w (s) := (μ, μ⁻¹ • ((y s).1 - oneQ))
  have hw : HasDerivAt w (μ⁻¹ • (0, u)) t := by
    rw [Prod.smul_mk, smul_zero]
    exact (hasDerivAt_const t μ).prodMk ((hy.sub_const oneQ).const_smul μ⁻¹)
  have hh := ((a.cd.differentiable (by simp) (w t)).hasFDerivAt.comp_hasDerivAt t hw).const_mul B
  rw [map_smul, smul_eq_mul, mul_left_comm B] at hh
  have e : (a.drop i).shade μ B (y t) = B * fderiv ℝ a.fn (w t) (0, u) := by
    rw [shade, drop]
    simp only [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul, add_sub_cancel]
    rfl
  change HasDerivAt _ (μ⁻¹ * (a.drop i).shade μ B (y t)) _
  rw [e]
  exact hh

theorem deriv {μ : ℝ} (hμ : 0 < μ) (B : ℝ) {f : Tissue} (hf : Continuous f) (x i) :
    HasDerivAt (fun t => dabble (a.shade μ B) f (turn x i t))
      ((μ : ℂ)⁻¹ * dabble ((a.drop i).shade μ B) f x) 0 := by
  let g (t) (z) := (μ : ℂ)⁻¹ * (↑((a.drop i).shade μ B ((turn x i t)⁻¹ * z)) * f z)
  have e : (μ : ℂ)⁻¹ * dabble ((a.drop i).shade μ B) f x = ∫ z, g 0 z ∂area3 := by
    simp only [dabble_shift, g, turn_zero, integral_const_mul]
  rw [e]
  simp_rw [dabble_shift]
  apply area_deriv _ g
  · intro t
    exact (Complex.continuous_ofReal.comp
      ((a.continuous μ B).comp (continuous_const.mul continuous_id))).mul hf
  · have hc : Continuous (fun w : ℝ × S3 => (turn x i w.1)⁻¹ * w.2) :=
      (continuous_const.mul (cont_exp.comp
        (continuous_fst.smul continuous_const))).inv.mul continuous_snd
    exact continuous_const.mul ((Complex.continuous_ofReal.comp
      (((a.drop i).continuous μ B).comp hc)).mul (hf.comp continuous_snd))
  · intro t z
    have h := (a.shade_deriv hμ B x z i t).ofReal_comp.mul_const (f z)
    rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc] at h
    exact h

theorem dab_drop {μ : ℝ} (hμ : 0 < μ) (B : ℝ) {f : Tissue} (hf : Continuous f) (i) :
    dab μ i (dabble (a.shade μ B) f) = dabble ((a.drop i).shade μ B) f := by
  funext x
  rw [dab_eq, ink, (a.deriv hμ B hf x i).deriv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hμ.ne')]

theorem shade_zero {μ : ℝ} (hμ : 0 < μ) (B : ℝ) {z : S3} (hz : μ < dist z 1) :
    a.shade μ B z = 0 := by
  rw [shade, a.zero _ ?_, mul_zero]
  change 1 < ‖μ⁻¹ • _‖
  rw [norm_smul, Real.norm_of_nonneg (by positivity), lt_inv_mul_iff₀ hμ, mul_one]
  exact hz

theorem bounded : ∃ C, ∀ w, w.1 ∈ Set.Icc (0 : ℝ) 1 → ‖a.fn w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall 0 1) |>.exists_bound_of_continuousOn a.cd.continuous.continuousOn
  refine ⟨max C 0, fun w hw => ?_⟩
  by_cases h : 1 < ‖w.2‖
  · rw [a.zero _ h, norm_zero]
    exact le_max_right ..
  exact le_trans (hC w ⟨hw, by simpa using h⟩) (le_max_left ..)

end Dye

theorem rad_four (v : V 4) : rad v ≤ 2 * ‖v‖ := by
  convert rad_le v using 2
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

def woad : Dye where
  fn w := Real.smoothTransition (2 - 2 * rad w.2 ^ 2)
  cd := by
    simp_rw [rad_sq]
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_snd.dotProduct contDiff_snd)))
  zero := by
    intro w h
    exact Real.smoothTransition.zero_of_nonpos
      (by nlinarith [norm_le_rad w.2])

def volumeWoad (μ : ℝ) : ℝ := ∫ z, woad.shade μ 1 z ∂area3

/-- Central mollifier of mass one at width μ. -/
def dye (μ : ℝ) : S3 → ℝ :=
  woad.shade μ (volumeWoad μ)⁻¹

theorem continuous_dye (μ) : Continuous (dye μ) :=
  woad.continuous ..

theorem dye_eq (μ) {x y : S3}
    (h : rad (x.1 - (1 : S3).1) = rad (y.1 - (1 : S3).1)) :
    dye μ x = dye μ y := by
  change rad (x.1 - oneQ) = rad (y.1 - oneQ) at h
  simp only [dye, woad, Dye.shade, rad_smul, h]

theorem dye_inv (μ z) : dye μ z⁻¹ = dye μ z := by
  apply dye_eq
  rw [← S3.chord_left z⁻¹ 1 z, mul_inv_cancel, mul_one, rad_sub_comm]

theorem dye_central (μ x y) : dye μ (x * y) = dye μ (y * x) := by
  apply dye_eq
  rw [← S3.chord_left (x * y) 1 x⁻¹, ← S3.chord_right (y * x) 1 x⁻¹,
    inv_mul_cancel_left, mul_inv_cancel_right, one_mul, mul_one]

section
variable {μ : ℝ}

theorem volumeWoad_ge (hμ : μ ∈ Set.Ioc 0 1) :
    (μ / 4) ^ 3 / 4 ≤ volumeWoad μ := by
  obtain ⟨hp, h1⟩ := hμ
  have he (z : S3) (hz : z ∈ Metric.closedBall 1 (μ / 4)) : woad.shade μ 1 z = 1 := by
    have hz' : ‖z.1 - oneQ‖ ≤ μ / 4 := hz
    have hr : rad (μ⁻¹ • (z.1 - oneQ)) ≤ 1 / 2 := by
      rw [rad_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ hp]
      linarith [rad_four (z.1 - oneQ)]
    simp only [Dye.shade, one_mul, woad]
    exact Real.smoothTransition.one_of_one_le (by
      nlinarith [rad_nonneg (μ⁻¹ • (z.1 - oneQ))])
  apply le_trans (S3.area_closedBall 1 (by positivity) (by linarith)).1
  rw [← mul_one (area3.real _), ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator measurableSet_closedBall]
  refine integral_mono ((integrable_const 1).indicator measurableSet_closedBall)
    (area_int (woad.continuous μ 1)) ?_
  intro z
  by_cases hz : z ∈ Metric.closedBall 1 (μ / 4)
  · rw [Set.indicator_of_mem hz, he z hz]
  · rw [Set.indicator_of_notMem hz, Dye.shade, one_mul]
    exact Real.smoothTransition.nonneg _

theorem volumeWoad_pos (hμ : μ ∈ Set.Ioc 0 1) : 0 < volumeWoad μ :=
  lt_of_lt_of_le (by have := hμ.1; positivity) (volumeWoad_ge hμ)

theorem dye_mass (hμ : μ ∈ Set.Ioc 0 1) : (∫ z, dye μ z ∂area3) = 1 := by
  have e (z) : dye μ z = (volumeWoad μ)⁻¹ * woad.shade μ 1 z := by
    rw [dye, Dye.shade, Dye.shade, one_mul]
  simp_rw [e]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (volumeWoad_pos hμ).ne'

end

attribute [irreducible] dye

/-- Scalar mollification. -/
def moll (μ : ℝ) : Tissue → Tissue :=
  dabble (dye μ)

theorem moll_add (μ) {f g} (hf : Continuous f) (hg : Continuous g) :
    moll μ (f + g) = moll μ f + moll μ g :=
  dabble_add (continuous_dye _) hf hg

theorem dry_moll {μ} (hp : 0 < μ) {f} (hf : Continuous f) :
    Dry (moll μ f) := by
  rw [moll, dye]
  exact dry_of fun x i => (woad.deriv hp _ hf x i).differentiableAt

theorem dab_moll {f} (hd : Dry f) (hf : Continuous f) (μ i) (hi : Continuous (ink i f)) :
    dab μ i (moll μ f) = moll μ (dab μ i f) :=
  dab_dabble (dye_central μ) (continuous_dye _) hd hf μ i hi

theorem moll_const {μ} (hμ : μ ∈ Set.Ioc 0 1) (c) :
    moll μ (fun _ => c) = fun _ => c := by
  funext x
  rw [moll, dabble_def, integral_mul_const, integral_complex_ofReal, dye_mass hμ,
    Complex.ofReal_one, one_mul]

theorem moll_def (μ f x) : moll μ f x = ∫ z, (dye μ z : ℂ) * f (x * z) ∂area3 :=
  dabble_def ..

attribute [irreducible] moll

/-- Local integral bound for bumped estimates. -/
private theorem area_cap_max {c : S3} {r : ℝ} (hr : r ∈ Set.Ioc 0 1) {f : Tissue}
    (hf : Continuous f) (hs : ∀ x, r < dist x c → f x = 0) :
    ∃ x, dist x c ≤ r ∧ ‖∫ z, f z ∂area3‖ ≤ ‖f x‖ * (512 * r ^ 3) := by
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall c r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr.1.le) hf.norm.continuousOn
  refine ⟨x, hx, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall c r)]
  · exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top ..)
      (fun _ h => hm h)).trans
      (mul_le_mul_of_nonneg_left (S3.area_closedBall _ hr.1.le hr.2).2 (norm_nonneg _))
  · exact fun _ h => hs _ (not_le.mp h)

/-! ## Slick smoothing -/

section
variable {μ A : Hy ℝ} {x : Hy S3} {f : Hy Tissue}

private theorem dabble_bound (a : Dye) (hμ : Ev (μ ∈ Set.Ioc 0 1))
    (hf : Ev (Continuous f))
    (h : ∀ z : Hy S3, Ev (dist z 1 ≤ μ) → ‖f (x * z)‖ ≲[.base] A) :
    ‖dabble (a.shade μ (volumeWoad μ)⁻¹) f x‖ ≲[.base] A := by
  let d : Hy (S3 → ℝ) := a.shade μ (volumeWoad μ)⁻¹
  let g : Hy Tissue := fun z => (d z : ℂ) * f (x * z)
  have he : Ev (∃ z, dist z 1 ≤ μ ∧ ‖dabble d f x‖ ≤ ‖g z‖ * (512 * μ ^ 3)) := by
    filter_upwards [hμ, hf] with _ hm hf
    rw [dabble_def]
    apply area_cap_max hm
    · exact (Complex.continuous_ofReal.comp (a.continuous ..)).mul
        (hf.comp (continuous_const.mul continuous_id))
    · intro z hz
      unfold d
      rw [a.shade_zero hm.1 _ hz, Complex.ofReal_zero, zero_mul]
  obtain ⟨z, hz⟩ := ev_exists.mp he
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (hz.mono And.right)) ?_
  simp only [g, d, Dye.shade, norm_mul, Complex.norm_real]
  obtain ⟨C, hC⟩ := a.bounded
  have hc : Ev (0 ≤ ‖a.fn (μ, μ⁻¹ • (z.1 - oneQ))‖ ∧
      ‖a.fn (μ, μ⁻¹ • (z.1 - oneQ))‖ ≤ C) :=
    hμ.mono fun hm => ⟨norm_nonneg _, hC _ ⟨hm.1.le, hm.2⟩⟩

  aprice [h z (hz.mono And.left), hc, hμ.mono volumeWoad_ge, hμ.mono And.left]

private theorem sleek_dabble (a : Dye) (hμ : Ev (μ ∈ Set.Ioc 0 1))
    (hf : Ev (Continuous f))
    (h : ∀ z : Hy S3, Ev (dist z 1 ≤ μ) → ‖f (x * z)‖ ≲[.base] A) (n) :
    Sleek μ x A n (dabble (a.shade μ (volumeWoad μ)⁻¹) f) := by
  induction n generalizing a with
  | zero =>
    refine sleek_zero.mpr ⟨?_, dabble_bound a hμ hf h⟩
    filter_upwards [hμ, hf] with _ hm hf
    exact dry_of fun y i => (a.deriv hm.1 _ hf y i).differentiableAt
  | succ n ih =>
    refine sleek_succ.mpr ⟨ih a, fun i => (ih (a.drop i)).congr ?_⟩
    filter_upwards [hμ, hf] with _ hm hf using (a.dab_drop hm.1 _ hf i).symm

theorem sleek_moll (hμ : Ev (μ ∈ Set.Ioc 0 1))
    (hf : Ev (Continuous f))
    (h : ∀ z : Hy S3, Ev (dist z 1 ≤ μ) → ‖f (x * z)‖ ≲[.base] A) (n) :
    Sleek μ x A n (moll μ f) := by
  simp_rw [moll, dye]
  exact sleek_dabble woad hμ hf h n

theorem slick_moll (hμ : Ev (μ ∈ Set.Ioc 0 1)) (hf : Ev (Continuous f))
    (h : ∀ x : Hy S3, ‖f x‖ ≲[.base] A) :
    Slick μ A (moll μ f) :=
  fun _ => sleek_moll hμ hf (fun _ _ => h _)

/-- No global bound needed to control derivatives and smoothing error:
small oscillation on the cap suffices. -/
theorem moll_osc (hμ : Ev (μ ∈ Set.Ioc 0 1)) (hf : Ev (Continuous f))
    (h : ∀ x z : Hy S3, Ev (dist z 1 ≤ μ) → ‖f (x * z) - f x‖ ≲[.base] A) :
    (∀ x : Hy S3, ‖moll μ f x - f x‖ ≲[.base] A) ∧
    ∀ i, Slick μ A (dab μ i (moll μ f)) := by
  have hs (x : Hy S3) (n) : Sleek μ x A n (moll μ f + (fun _ => -f x)) := by
    apply Sleek.congr (f := moll μ (f + (fun _ => -f x)))
    · refine sleek_moll hμ (hf.mono fun hh => hh.add continuous_const) ?_ n
      intro z hz
      simpa only [Pi.add_apply, ← sub_eq_add_neg] using h x z hz
    · filter_upwards [hμ, hf] with _ hm hf
      rw [moll_add μ hf continuous_const, moll_const hm]
  constructor
  · intro x
    simpa only [Pi.add_apply, ← sub_eq_add_neg] using (hs x 0).base.2
  · intro i x n
    refine ((sleek_succ.mp (hs x (n + 1))).2 i).congr ?_
    filter_upwards [hμ, hf] with _ hm hf
    rw [(dry_moll hm.1 hf).dab_add (Dry.const _), dab_const, add_zero]

end

private theorem moll_at_one (μ) (f : Tissue) (x) :
    moll μ (fun z => f (x * z)) 1 = moll μ f x ∧
    moll μ (fun z => f (x * z⁻¹)) 1 = moll μ f x := by
  simp only [moll_def, one_mul, true_and]
  rw [← area_inv]
  apply integral_congr_ae
  filter_upwards with z
  rw [dye_inv, inv_inv]

/-- High accuracy from centered second differences. -/
theorem moll_second {μ A : Hy ℝ} {f : Hy Tissue} {x : Hy S3}
    (hμ : Ev (μ ∈ Set.Ioc 0 1)) (hf : Ev (Continuous f))
    (h : ∀ z : Hy S3, Ev (dist z 1 ≤ μ) →
      ‖f (x * z) + f (x * z⁻¹) - 2 * f x‖ ≲[.base] A) :
    ‖moll μ f x - f x‖ ≲[.base] A := by
  let a : Hy Tissue := fun z => f (x * z)
  let b : Hy Tissue := fun z => f (x * z⁻¹)
  have ha : Ev (Continuous a) :=
    hf.mono fun hc => hc.comp (continuous_const.mul continuous_id)
  have hb : Ev (Continuous b) :=
    hf.mono fun hc => hc.comp (continuous_const.mul continuous_inv)
  let g : Hy Tissue := a + b + fun _ => -(2 * f x)
  have hg : Ev (Continuous g) := by
    filter_upwards [ha, hb] with _ ha hb using (ha.add hb).add continuous_const
  have hu : ‖moll μ g 1‖ ≲[.base] A :=
    (sleek_moll (x := 1) hμ hg (fun z hz => by
      simpa only [one_mul, g, a, b, Pi.add_apply, ← sub_eq_add_neg] using h z hz) 0).base.2

  have he : Ev (‖moll μ g 1‖ = 2 * ‖moll μ f x - f x‖) := by
    filter_upwards [hμ, ha, hb] with _ hm ha hb
    have hh : moll μ g 1 = 2 * (moll μ f x - f x) := by
      unfold g
      rw [moll_add μ (ha.add hb) continuous_const, moll_const hm,
        moll_add μ ha hb, Pi.add_apply, Pi.add_apply]
      unfold a b
      rw [(moll_at_one μ f x).1, (moll_at_one μ f x).2]
      ring
    rw [hh, norm_mul]
    norm_num
  aprice [he, hu]

/-! ## Elementary geometry and estimates -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sph_lip {f : S3 → E} (hf : Cm S3 1 f) : ∃ K, LipschitzWith K f := by
  suffices h : LocallyLipschitzOn Set.univ f by
    simpa using h.exists_lipschitzOnWith_of_compact isCompact_univ
  intro x _
  obtain ⟨K, t, ht, h⟩ :=
    (cmAt_flat_iff.mp (hf.cmAt.comp _ (sph.cdAt_toSph (sph.incl_ne_zero x)))).exists_lipschitzOnWith
  refine ⟨K, sph.incl ⁻¹' t, ?_, ?_⟩
  · rw [nhdsWithin_univ]
    exact cont_val.continuousAt.preimage_mem_nhds ht
  · intro y hy z hz
    simpa only [Function.comp_apply, sph.toSph_incl] using!
      (h (show sph.incl y ∈ t from hy) (show sph.incl z ∈ t from hz))

theorem cm_base_lip {f : S3 → E} (hf : Cm S3 1 f) (x y : Hy S3) :
    ‖f x - f y‖ ≲[.base] dist x y := by
  obtain ⟨K, h⟩ := sph_lip hf
  have he : Ev (0 ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ K * dist x y) :=
    .of_forall ⟨norm_nonneg _, dist_eq_norm (f x) (f y) ▸ h.dist_le_mul _ _⟩
  aprice [he]

private theorem mvt_some (f g : ℝ → E) (hd : ∀ t, HasDerivAt f (g t) t) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖f 1 - f 0‖ ≤ 2 * ‖g t‖ := by
  by_contra! hn
  have h : ‖f 1 - f 0‖ ≤ (‖f 1 - f 0‖ / 2) * ‖(1 : ℝ) - 0‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hd t).hasDerivWithinAt)
      _ (convex_Icc (0 : ℝ) 1) (by simp) (by simp)
    intro t ht
    linarith [hn t ht]
  rw [sub_zero, norm_one, mul_one] at h
  linarith [hn 0 (by simp), norm_nonneg (g 0)]

theorem mvt_rate {b : Budget} {A : Hy ℝ} (f g : Hy (ℝ → E))
    (hd : Ev (∀ t, HasDerivAt f (g t) t))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) → ‖g t‖ ≲[b] A) :
    ‖f 1 - f 0‖ ≲[b] A := by
  obtain ⟨t, ht⟩ := ev_exists.mp (hd.mono (mvt_some f g))
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (ht.mono And.right)) ?_
  aprice [h t (ht.mono And.left)]

end

section
variable {E : Type} [NormedAddCommGroup E]
  {b : Budget} {A : Hy ℝ} {x y : Hy E}

theorem cost_congr (h : ‖x‖ ≲[b] A) (e : Ev (x = y)) : ‖y‖ ≲[b] A := by
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) h
  filter_upwards [e] with _ e
  rw [e]

theorem cost_add (h : ‖x‖ ≲[b] A) (g : ‖y‖ ≲[b] A) : ‖x + y‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (h.add g)

theorem cost_sub (h : ‖x‖ ≲[b] A) (g : ‖y‖ ≲[b] A) : ‖x - y‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))) (h.add g)

theorem cost_sum {ι : Type} (s : Finset ι) {f : Hy (ι → E)}
    (h : ∀ i ∈ s, ‖f i‖ ≲[b] A) :
    ‖∑ i ∈ s, f i‖ ≲[b] A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; exact .zero
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp_rw [Finset.sum_insert hi]
    exact cost_add h.1 (ih h.2)

end

theorem dist_right (x z : S3) : dist (x * z) x ≤ 2 * dist z 1 := by
  calc
    _ ≤ rad ((x * z).1 - x.1) := norm_le_rad _
    _ = rad (z.1 - (1 : S3).1) := by simpa only [mul_one] using S3.chord_left z 1 x
    _ ≤ _ := rad_four _

theorem log_ok {z : S3} (h : dist z 1 ≤ 1) :
    S3.exp (S3.log z) = z ∧ rad (S3.log z) ≤ 4 * dist z 1 := by
  have hχ : S3.chi z < Real.pi := by
    have hz : ‖S3.z z - S3.z 1‖ ≤ 1 := le_trans (norm_le_pi_norm (z.1 - (1 : S3).1) 3) h
    apply lt_of_le_of_ne (S3.chi_le_pi _)
    intro he
    rw [S3.z_one, ← S3.cos_chi z, he, Real.cos_pi] at hz
    norm_num at hz
  refine ⟨S3.exp_log hχ, ?_⟩
  have hc := S3.chord_exp_ge (S3.log z) (by rw [S3.rad_log hχ]; exact hχ.le)
  rw [S3.exp_log hχ] at hc
  have he : rad (z.1 - oneQ) ≤ 2 * dist z 1 := rad_four _
  linarith

open scoped Matrix

theorem cm_exp_path {f : Tissue} (hf : Cm S3 1 f) (x) (v : V 3) (t : ℝ) :
    HasDerivAt (fun s => f (S3.exp (s • v) * x))
      (∑ j, v j • Qderiv j f (S3.exp (t • v) * x)) t :=
  S3.hasDerivAt_basis hf.cmAt (S3.hasDerivAt_exp_mul ..)

theorem right_exp (x) (v : V 3) (s : ℝ) :
    x * S3.exp (s • v) = S3.exp (s • (S3.rotate x *ᵥ v)) * x := by
  rw [← Matrix.mulVec_smul, S3.exp_rotate, inv_mul_cancel_right]

theorem dry_cm {f : Tissue} (hf : Cm S3 1 f) : Dry f := by
  apply dry_of
  intro x i
  simp_rw [turn, right_exp x]
  exact (cm_exp_path hf x _ 0).differentiableAt

theorem ink_eq {f : Tissue} (hf : Cm S3 1 f) (i x) :
    ink i f x = ∑ j, S3.rotate x j i • Qderiv j f x := by
  simp_rw [ink, turn, right_exp x]
  rw [(cm_exp_path hf ..).deriv, zero_smul, S3.exp_zero, one_mul,
    axis, Matrix.mulVec_single_one]
  rfl

theorem cont_ink {f : Tissue} (hf : Cm S3 1 f) (hq : ∀ i, Continuous (Qderiv i f)) (i) :
    Continuous (ink i f) := by
  rw [funext (ink_eq hf i)]
  exact continuous_finsetSum _ fun j _ =>
    ((S3.cm_rotate (k := 1)).matrix_elem j i).continuous.smul (hq j)

/-! ## C¹ with Lipschitz derivatives -/

/-- First derivatives, and their Lipschitz constants, bounded by order A. -/
structure Honed (A : Hy ℝ) (f : Hy Tissue) : Prop where
  cm : Ev (Cm S3 1 f)
  q_cont : Ev (∀ i, Continuous (Qderiv i f))
  first (i) (x : Hy S3) : ‖Qderiv i f x‖ ≲[.base] A
  lip (i) (x y : Hy S3) : ‖Qderiv i f x - Qderiv i f y‖ ≲[.base] A * dist x y

theorem compact_base {E : Type} [NormedAddCommGroup E] {f : S3 → E} (hf : Continuous f)
    (x : Hy S3) : ‖f x‖ ≲[.base] 1 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have he : Ev (0 ≤ ‖f x‖ ∧ ‖f x‖ ≤ C) := .of_forall ⟨norm_nonneg _, hC _ trivial⟩
  aprice [he]

theorem rot_base (i j : Fin 3) (x : Hy S3) : ‖S3.rotate x i j‖ ≲[.base] 1 :=
  compact_base ((S3.cm_rotate (k := 1)).matrix_elem i j).continuous x

theorem rot_lip (i j : Fin 3) (x y : Hy S3) :
    ‖S3.rotate x i j - S3.rotate y i j‖ ≲[.base] dist x y :=
  cm_base_lip (S3.cm_rotate.matrix_elem i j) x y

namespace Honed
variable {A μ : Hy ℝ} {f : Hy Tissue} (h : Honed A f)
include h

theorem cont : Ev (Continuous f) := h.cm.mono Cm.continuous

theorem dry : Ev (Dry f) := h.cm.mono dry_cm

theorem ink_cont (i : Fin 3) : Ev (Continuous (ink i f)) := by
  filter_upwards [h.cm, h.q_cont] with _ hf hq using cont_ink hf hq i

theorem stamp (i : Fin 3) (x : Hy S3) : ‖ink i f x‖ ≲[.base] A := by
  refine cost_congr ?_ (h.cm.mono fun hf => (ink_eq hf i x).symm)
  refine cost_sum _ fun j _ => ?_
  simp only [norm_smul]
  exact (rot_base j i x).mul_left (h.first j x)

theorem stamp_lip (i : Fin 3) (x y : Hy S3) :
    ‖ink i f x - ink i f y‖ ≲[.base] A * dist x y := by
  refine cost_congr ?_ (h.cm.mono fun hf => (congrArg₂ (· - ·) (ink_eq hf i x)
    (ink_eq hf i y)).symm)
  simp only [← Finset.sum_sub_distrib]
  refine cost_sum _ fun j _ => ?_
  have e (a b : ℝ) (u v : ℂ) : a • u - b • v = a • (u - v) + (a - b) • v := by
    rw [smul_sub, sub_smul]; abel
  simp only [e]
  refine cost_add ?_ ?_ <;> simp only [norm_smul]
  · exact (rot_base ..).mul_left (h.lip j x y)
  · aprice [rot_lip j i x y, h.first j y]

theorem moll_gap (hm : Ev (μ ∈ Set.Ioc 0 1)) (x : Hy S3) :
    ‖moll μ f x - f x‖ ≲[.base] μ ^ 2 * A := by
  apply moll_second hm h.cont
  intro z hz
  let v : Hy (V 3) := S3.rotate x *ᵥ S3.log z
  let Y : Hy (V 3 → ℝ → S3) := fun w s => S3.exp (s • w) * x
  let g : Hy (ℝ → ℂ) := fun s => f (Y v s) + f (Y (-v) s)
  let g' : Hy (ℝ → ℂ) := fun s => ∑ j,
    v j • (Qderiv j f (Y v s) - Qderiv j f (Y (-v) s))
  have hx : Ev (S3.exp (S3.log z) = z ∧ rad v ≤ 4 * μ ∧ 0 < μ) := by
    filter_upwards [hz, hm] with _ hz hm
    obtain ⟨he, hb⟩ := log_ok (hz.trans hm.2)
    unfold v
    rw [S3.rotate_rad]
    exact ⟨he, by linarith, hm.1⟩
  have he : Ev (g 1 - g 0 = f (x * z) + f (x * z⁻¹) - 2 * f x) := by
    filter_upwards [hx] with _ hx
    have e : S3.exp v = x * z * x⁻¹ := by
      unfold v
      rw [S3.exp_rotate, hx.1]
    unfold g Y
    rw [one_smul, one_smul, zero_smul, zero_smul, S3.exp_zero, one_mul,
      S3.exp_neg, e, inv_mul_cancel_right, mul_inv_rev, mul_inv_rev, inv_inv,
      mul_assoc, mul_assoc, inv_mul_cancel, mul_one, two_mul]
  refine cost_congr (mvt_rate g g' ?_ ?_) he

  · filter_upwards [h.cm] with _ hf
    intro s
    have ha := (cm_exp_path hf x v s).add (cm_exp_path hf x (-v) s)
    simp only [← Finset.sum_add_distrib, Pi.neg_apply, neg_smul, ← sub_eq_add_neg,
      ← smul_sub] at ha
    exact ha
  · intro t ht
    refine cost_sum _ fun j _ => ?_
    simp only [norm_smul]
    have hb : Ev (0 ≤ dist (Y v t) (Y (-v) t) ∧ dist (Y v t) (Y (-v) t) ≤ 8 * μ ∧
        0 ≤ ‖v j‖ ∧ ‖v j‖ ≤ 4 * μ) := by
      filter_upwards [hx, ht] with _ hx ht
      have d (w) : dist (Y w t) x ≤ rad w := by
        calc
          _ ≤ rad ((Y w t).1 - x.1) := norm_le_rad _
          _ = rad ((S3.exp (t • w)).1 - oneQ) := by
            simpa only [one_mul] using! S3.chord_right (S3.exp (t • w)) 1 x
          _ ≤ rad (t • w) := S3.chord_exp_le _
          _ ≤ _ := by
            rw [rad_smul, abs_of_nonneg ht.1]
            exact mul_le_of_le_one_left (rad_nonneg _) ht.2
      have hh := (dist_triangle_right (Y v t) (Y (-v) t) x).trans
        (add_le_add (d v) (d (-v)))
      rw [rad_neg] at hh
      exact ⟨dist_nonneg, by linarith [hx.2.1], norm_nonneg _,
        (norm_le_pi_norm ..).trans ((norm_le_rad _).trans hx.2.1)⟩
    aprice [h.lip j (Y v t) (Y (-v) t), hb]

theorem dab_est (hm : Ev (μ ∈ Set.Ioc 0 1)) (i : Fin 3) :
    (∀ x : Hy S3, ‖dab μ i (moll μ f) x - dab μ i f x‖ ≲[.base] μ ^ 2 * A) ∧
    (∀ j, Slick μ (μ ^ 2 * A) (dab μ j (dab μ i (moll μ f)))) := by
  have hc : Ev (Continuous (dab μ i f)) := by
    filter_upwards [h.ink_cont i] with _ h
    rw [funext (dab_eq μ i f)]
    exact continuous_const.mul h
  have he : Ev (moll μ (dab μ i f) = dab μ i (moll μ f)) := by
    filter_upwards [h.dry, h.cont, h.ink_cont i] with _ hd hc hi using
      (dab_moll hd hc μ i hi).symm
  have hb (x z : Hy S3) (hz : Ev (dist z 1 ≤ μ)) :
      ‖dab μ i f (x * z) - dab μ i f x‖ ≲[.base] μ ^ 2 * A := by
    simp only [dab_eq, ← mul_sub, norm_mul, Complex.norm_real]
    have hd : Ev (0 ≤ dist (x * z) x ∧ dist (x * z) x ≤ 2 * μ) := by
      filter_upwards [hz] with _ hz using ⟨dist_nonneg, by linarith [dist_right x z]⟩
    aprice [hd, h.stamp_lip i (x * z) x]
  obtain ⟨hm₁, hm₂⟩ := moll_osc hm hc hb
  constructor
  · intro x
    refine cost_congr (hm₁ x) ?_
    filter_upwards [he] with _ e
    rw [e]
  · intro j
    exact (hm₂ j).congr (he.mono fun e => by rw [e])

end Honed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
