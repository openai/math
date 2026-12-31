module

public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.LocalTheory
public import OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation.Shift.Dependence
public import OAI.Analysis.Fourier.WeightedSobolev.Gevrey
public import OAI.Analysis.HeatKernel.SobolevEstimates
public import OAI.Analysis.HeatKernel.Kernel

/-! # Smoothing of complex solutions

Among our weights, consider the `Good` ones: order ≥2, sub-exponential.
In absence of drift, we can lift solutions at positive time to any such
weight, as follows:

1. Intertwine the integral identity to Lebesgue spaces chosen according
   to Hölder indices in the product.
2. In the short-time regime controlled only by the initial `maxL2L8Norm`
   (L²∩L⁸ norm), shift this pair of identities. By `AnalyticTranslation.Shift.Dependence`,
   complex shifts give us a holomorphic extension of translations,
   within the Sobolev lifespan.
3. This lifts the solution by recovery from a few imaginary translates.
   We get uniform bounds away from time zero in any `Good` weight,
   hence also existence throughout the short-time regime.

This file treats short times, complex scalars. At the end there's
also a variant: bound even the tensor square in Sobolev after a lag,
with only an L⁴ hypothesis.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory Filter Topology

namespace SobolevSolution
open scoped FastNormed FastVector FastLp FastSob ENNReal Real

/-- Weight for the regularization results: at least two derivatives,
at most a sublinear exponential. -/
def Good (w : Weight) : Prop :=
  2 ≤ w.order ∧ (w.sigma < 1 ∨ w.rho = 0)

theorem good_polynomial {k : ℕ} (hk : 2 ≤ k) : Good (.polynomial k) := ⟨hk, Or.inr rfl⟩

section
variable {𝕜 : Type} [RCLike 𝕜] {w : Weight}

/-- Sobolev solution read in weight `v` (used for a drift-free terminal interval). -/
def solLiftD (v : Weight) (ν c : ℝ) (h : ℝ → R3 → V 3 𝕜)
    (f : HartleySpace w (V 3 𝕜)) (t : ℝ) : HartleySpace v (V 3 𝕜) :=
  HartleySpace.ofFn v (solutionWithDrift ν c h f t)

abbrev solLift (v : Weight) (ν c : ℝ) (f : HartleySpace w (V 3 𝕜)) :=
  solLiftD v ν c 0 f

variable {v : Weight} {ν c t : ℝ} {f : HartleySpace w (V 3 𝕜)}

theorem solLift_eq_ae {g : HartleySpace v (V 3 𝕜)} (h : g =ᵐ[volume] solution ν c f t) :
    solLift v ν c f t = g :=
  HartleySpace.ext_ae ((HartleySpace.ofFn_ae ⟨_, h⟩).trans h.symm)

theorem solLift_eq {g : HartleySpace v (V 3 𝕜)} (h : ∀ x, g x = solution ν c f t x) :
    solLift v ν c f t = g :=
  solLift_eq_ae (Eventually.of_forall h)

theorem solLift_self (ν c) (f : HartleySpace w (V 3 𝕜)) (t) :
    solLift w ν c f t = solution ν c f t :=
  solLift_eq fun _ => rfl

end

/-! ## Lebesgue integral identities -/

namespace Smoothing

section

variable {𝕜 : Type} [RCLike 𝕜] {w : Weight}
variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
variable {ν c t : ℝ}

local notation "X" => HartleySpace w (V 3 𝕜)

abbrev Pair (𝕜 : Type) [RCLike 𝕜] :=
  Leb 2 (V 3 𝕜) × Leb 8 (V 3 𝕜)

/-- Pass from a Sobolev field to L² and L⁸ fields. -/
def pack : X →L[ℝ] Pair 𝕜 :=
  (HartleySpace.toLp 2).prod (HartleySpace.toLp 8)

theorem two_eight : 2 ≤ (8 : ℝ≥0∞) := by norm_num

theorem two (hw : 2 ≤ w.order) (f : X) : f.toLp 2 = f.toL2 :=
  Lp.ext ((HartleySpace.toLp_ae hw le_rfl f).trans (HartleySpace.toL2_ae f).symm)

theorem maxL2L8Norm_le_iff (hw : 2 ≤ w.order) (f : X) {B} :
    maxL2L8Norm f ≤ B ↔ ‖f.toLp 2‖ ≤ B ∧ ‖f.toLp 8‖ ≤ B := by
  rw [maxL2L8Norm, two hw, max_le_iff]

theorem norm_pack (hw : 2 ≤ w.order) (f : X) : ‖pack f‖ = maxL2L8Norm f := by
  rw [maxL2L8Norm, ← two hw]
  rfl

theorem toLp_smul (hw : 2 ≤ w.order) (hp : 2 ≤ p) (c : 𝕜) (f : X) :
    (c • f).toLp p = c • f.toLp p := by
  apply Lp.ext
  refine (HartleySpace.toLp_ae hw hp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul ..).symm)
  rw [funext (HartleySpace.smul_apply hw c f)]
  exact (HartleySpace.toLp_ae hw hp f).symm.const_smul c

theorem pack_diff (hw : 2 ≤ w.order) (f : X) :
    DifferentiableAt 𝕜 pack f :=
  let P : X →L[𝕜] Pair 𝕜 :=
    { toFun := pack
      map_add' := map_add pack
      map_smul' := fun c g =>
        Prod.ext (toLp_smul hw le_rfl c g) (toLp_smul hw two_eight c g)
      cont := pack.continuous }
  P.differentiableAt

theorem outer_ae (hw : 2 ≤ w.order) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : p⁻¹ + q⁻¹ = r⁻¹) (u : X) :
    outerLp p q r 𝕜 (u.toLp p) (u.toLp q) =ᵐ[volume] HartleySpace.outer u u := by
  refine (outerLp_ae h ..).trans ?_
  filter_upwards [HartleySpace.toLp_ae hw hp u, HartleySpace.toLp_ae hw hq u] with x h1 h2
  rw [h1, h2, HartleySpace.outer_apply hw]

theorem heat_diag (hw : 2 ≤ w.order) (hp : 2 ≤ p)
    (ht : 0 ≤ t) (u : X) :
    (HartleySpace.heat t u).toLp p = Shift.linear t (u.toLp p) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [Shift.linear_zero, HartleySpace.heat_zero]
  · have h : 0 < RCLike.re (t : 𝕜) := by rw [RCLike.ofReal_re]; exact ht
    unfold Shift.linear
    apply Lp.ext
    refine (HartleySpace.toLp_ae hw hp _).trans (EventuallyEq.trans ?_ (heatLp_ae le_rfl h _).symm)
    rw [heatTo_eq w ht u, heat_congr h (HartleySpace.toLp_ae hw hp u), heat_ofReal ht]

theorem toLp_free_le (hw : 2 ≤ w.order) (hp : 2 ≤ p)
    (hν : 0 < ν) (f : X) (ht : 0 ≤ t) :
    ‖(free ν f t).toLp p‖ ≤ ‖f.toLp p‖ := by
  have h := mul_nonneg hν.le ht
  rw [free, heat_diag hw hp h]
  exact Shift.linear_le h _

theorem _root_.OAI.MathematicalPhysics.NavierStokes.SobolevSolution.maxL2L8Norm_free
    (hw : 2 ≤ w.order)
    (hν : 0 < ν) (f : X) (ht : 0 ≤ t) :
    maxL2L8Norm (free ν f t) ≤ maxL2L8Norm f :=
  (maxL2L8Norm_le_iff hw _).mpr <|
    let ⟨h₂, h₈⟩ := (maxL2L8Norm_le_iff hw f).mp le_rfl
    ⟨(toLp_free_le hw le_rfl hν f ht).trans h₂, (toLp_free_le hw two_eight hν f ht).trans h₈⟩

theorem stokes (hw : 2 ≤ w.order) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : p⁻¹ + q⁻¹ = r⁻¹) (hr : r ≤ p) (ht : 0 < t) (u : X) :
    (HartleySpace.stokes t (HartleySpace.outer u u)).toLp p =
      stokesLp r p (t : 𝕜) (outerLp p q r 𝕜 (u.toLp p) (u.toLp q)) := by
  have hz : 0 < RCLike.re (t : 𝕜) := by rw [RCLike.ofReal_re]; exact ht
  apply Lp.ext
  refine (HartleySpace.toLp_ae hw hp _).trans (EventuallyEq.trans ?_ (stokesLp_ae hr hz _).symm)
  rw [stokesTo_eq w ht (HartleySpace.outer u u), stokes_congr hz (outer_ae hw hp hq h u)]

theorem term (hw : 2 ≤ w.order) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : p⁻¹ + q⁻¹ = r⁻¹) (hr : r ≤ p) (hν : 0 < ν) (c) {s} (hst : s < t) (u : X) :
    (kernel ν t s (flux c 0 s u)).toLp p =
      Shift.term r ν c (t - s) (u.toLp p) (u.toLp q) := by
  rw [kernel_flux_zero, smul_neg, map_neg, map_smul,
    ← neg_smul, stokes hw hp hq h hr (mul_pos hν (sub_pos.mpr hst))]
  rfl

/-- The solution also satisfies the Lebesgue-space mild identity. -/
theorem formula (hw : 2 ≤ w.order) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : p⁻¹ + q⁻¹ = r⁻¹) (hr : r ≤ p) (hν : 0 < ν)
    {f : X} {T : ℝ} (hT : T < lifespan ν c f) :
    Shift.LpFormula r ν c T (f.toLp p) (fun t => (solution ν c f t).toLp p)
      (fun t => (solution ν c f t).toLp q) := by
  have l := lwp 𝕜 hw hν c
  have hv := (l.formula hT).map (HartleySpace.toLp p)
  exact hv.congr (fun _ ht => heat_diag hw hp (mul_nonneg hν.le ht.1) f)
    (fun _ _ s hs => term hw hp hq h hr hν c hs.2 _)

end

open Shift

/-! ## Recovery from imaginary translates -/

section

variable {v : Weight} {r : ℝ}

def axis (i : Fin 3) (z : ℂ) : C3 := z • ofRealVec ℂ (unitVec i)
def plus (r : ℝ) (i) := axis i (Complex.I * (r / 2))
def minus (r : ℝ) (i) := axis i (-Complex.I * (r / 2))

theorem norm_axis (i z) : ‖axis i z‖ = ‖z‖ := by simp [axis, norm_smul]

theorem plus_lt (hr : 0 < r) (i) : ‖plus r i‖ < r := by
  simpa [plus, norm_axis, abs_of_pos hr] using half_lt_self hr

theorem minus_lt (hr : 0 < r) (i) : ‖minus r i‖ < r := by
  simpa [minus, norm_axis, abs_of_pos hr] using half_lt_self hr

def samples {E : Type} [NormedAddCommGroup E]
    (r : ℝ) (F : C3 → Leb 2 E) (i) := F (plus r i) + F (minus r i)

/-- A fixed bounded linear operation for recovery. -/
structure Lifter (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (r : ℝ) (v : Weight) where
  L : (Fin 3 → Leb 2 E) →L[ℂ] HartleySpace v E
  pos : 0 < r
  recover {R f F} (hf : Extension R f F) (hr : r ≤ R) :
    (L (samples r F)).toL2 = f

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

theorem lifter [FiniteDimensional ℝ E] (hv : Good v) (hr : 0 < r) :
    Nonempty (Lifter E r v) := by
  obtain ⟨L, hL⟩ := HartleySpace.lift_translations E v hv.2 hr
  refine ⟨⟨L, hr, ?_⟩⟩
  intro R f F hf hr'
  refine hL f (fun i z => F (axis i z)) ?_ ?_
  · intro i z hz
    have hz' : ‖axis i z‖ < R :=
      (norm_axis i z).trans_lt ((mem_ball_zero_iff.mp hz).trans_le hr')
    exact ((hf.holo hz').comp z (by unfold axis; fun_prop)).differentiableWithinAt
  · intro i t ht
    have ht' : ‖t • (unitVec i : R3)‖ < R := by simpa [norm_smul] using ht.trans_le hr'
    rw [show axis i t = ofRealVec ℂ (t • unitVec i) by simp [axis], hf.trace _ ht']
    exact translateLp_ae ..

variable {E}

theorem Lifter.bound (A : Lifter E r v) {F} {M : ℝ} (h : ∀ z, ‖z‖ < r → ‖F z‖ ≤ M) :
    ‖A.L (samples r F)‖ ≤ ‖A.L‖ * (2 * M) := by
  refine A.L.le_of_opNorm_le_of_le le_rfl ((pi_norm_le_iff_of_nonempty _).mpr fun i => ?_)
  rw [two_mul]
  exact (norm_add_le ..).trans (add_le_add (h _ (plus_lt A.pos i)) (h _ (minus_lt A.pos i)))

end

/-! ## Shifted equation in L² × L⁸ -/

section Pair

section
variable {X Y U W : Type}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Pair of bilinear maps with shared right input. -/
def pair (B : X →L[ℂ] Y →L[ℂ] U) (C : Y →L[ℂ] Y →L[ℂ] W) :
    X × Y →L[ℂ] X × Y →L[ℂ] U × W :=
  let D : X × Y →L[ℂ] Y →L[ℂ] U × W :=
    (ContinuousLinearMap.prodL ℂ).toContinuousLinearMap.comp (B.prodMap C)
  (D.flip.comp (ContinuousLinearMap.snd ℂ X Y)).flip

end

local notation "r" => (8 / 5 : ℝ≥0∞)

scoped instance : Fact (1 ≤ r) :=
  ⟨(ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mpr (by norm_num)⟩

private theorem r_le : r ≤ 2 :=
  (ENNReal.div_le_iff (by norm_num) (by simp)).mpr (by norm_num)

scoped instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem four_le : 4 ≤ (8 : ℝ≥0∞) := by norm_num

private theorem holder₂ : 2⁻¹ + 8⁻¹ = r⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num

private theorem holder₈ : 8⁻¹ + 8⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  norm_num

abbrev Tensor := Leb r (Mat 3 3 ℂ) × Leb 4 (Mat 3 3 ℂ)

def E : Equation (Pair ℂ) Tensor where
  H z := (heatShiftLp 2 2 z.1 z.2).prodMap (heatShiftLp 8 8 z.1 z.2)
  S z := (stokesShiftLp r 2 z.1 z.2).prodMap (stokesShiftLp 4 8 z.1 z.2)
  Q := pair (outerLp 2 8 r ℂ) (outerLp 8 8 4 ℂ)

variable {a ν t : ℝ} {w : Weight}

/-- Singularity order for Stokes. -/
abbrev order : ℝ := -11 / 16

theorem order_add : order + 1 = 5 / 16 := by norm_num [order]

abbrev Short (ν c t δ C : ℝ) := E.Short ν c t order δ C

/-- Constants of the short-time regime for viscosity at least `a`
and nonlinear coefficient at most `b`. -/
structure Reach (a b : ℝ) where
  δ : ℝ
  C : ℝ
  ha : 0 < a
  hδ : 0 < δ
  hC : 0 < C
  short {ν c t : ℝ} : a ≤ ν → |c| ≤ b → 0 < t → Short ν c t δ C

theorem reach (ha : 0 < a) (b : ℝ) : Nonempty (Reach a b) := by
  have hH : Bounds a 0 E.H := (bounds_heat ha 2).prod (bounds_heat ha 8)
  have hn : order ≤ 0 := by norm_num [order]
  have hS : Bounds a order E.S :=
    (bounds_stokes ha r_le (by norm_num [heatGain, order]) hn).prod
      (bounds_stokes ha four_le (by norm_num [heatGain, order]) hn)
  obtain ⟨δ, hδ, C, hC, h⟩ := E.short ha (by norm_num [order]) hH hS b
  exact ⟨⟨δ, C, ha, hδ, hC, h⟩⟩

theorem free_pair (ν t : ℝ) (q : Params) (s) (x : Pair ℂ) :
    Shift.free E.H ν t q s x =
    (Shift.free (Function.uncurry (heatShiftLp 2 2)) ν t q s x.1,
     Shift.free (Function.uncurry (heatShiftLp 8 8)) ν t q s x.2) := by
  unfold Shift.free
  split <;> rfl

def tr (b : R3) (x : Pair ℂ) : Pair ℂ := (translateLp ℂ b x.1, translateLp ℂ b x.2)

theorem tr_zero (x : Pair ℂ) : tr 0 x = x :=
  Prod.ext (Shift.tr_zero _) (Shift.tr_zero _)

local notation "X" => HartleySpace w C3

theorem free_trace (hw : 2 ≤ w.order) (hν : 0 < ν) (ht : 0 < t) (b : R3) (f : X) :
    Shift.free E.H ν t (real 1 b) t (pack f) = tr b (pack (free ν f t)) := by
  have h := mul_nonneg hν.le ht.le
  have hd : displ t b t = b := by rw [displ, div_self ht.ne', one_smul]
  rewrite [free_pair, free_real hν zero_lt_one b ht.le, free_real hν zero_lt_one b ht.le,
    hd, one_mul]
  exact Prod.ext (congrArg (translateLp ℂ b) (heat_diag hw le_rfl h f).symm)
    (congrArg (translateLp ℂ b) (heat_diag hw two_eight h f).symm)

end Pair

/-! ## The short-time regime -/

section Nice

variable {a b : ℝ}
variable {𝕜 : Type} [RCLike 𝕜] {w : Weight}

theorem maxL2L8Norm_nn (f : HartleySpace w (V 3 𝕜)) : 0 ≤ maxL2L8Norm f :=
  le_max_of_le_left (norm_nonneg _)

/-- Short-time criterion on the data. -/
structure Nice (R : Reach a b) (ν c t : ℝ) (f : HartleySpace w (V 3 𝕜)) : Prop where
  visc : a ≤ ν
  coeff : |c| ≤ b
  pos : 0 < t
  good : Good w
  small : t ^ (order + 1) * maxL2L8Norm f < R.δ

variable {R : Reach a b} {ν c t : ℝ} {f : HartleySpace w (V 3 𝕜)}

namespace Nice

theorem hν (h : Nice R ν c t f) : 0 < ν := R.ha.trans_le h.visc
theorem hw (h : Nice R ν c t f) : 2 ≤ w.order := h.good.1
theorem hs (h : Nice R ν c t f) : Short ν c t R.δ R.C := R.short h.visc h.coeff h.pos

theorem hf (h : Nice R ν c t f) :
    t ^ (order + 1) * ‖pack f‖ < R.δ := by
  rw [norm_pack h.hw]
  exact h.small

theorem mono (h : Nice R ν c t f) {s} (hs : 0 < s) (hst : s ≤ t) :
    Nice R ν c s f :=
  ⟨h.visc, h.coeff, hs, h.good, (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hs.le hst (by norm_num [order])) (maxL2L8Norm_nn f)).trans_lt h.small⟩

theorem eventually (h : Nice R ν c t f) :
    ∀ᶠ g in 𝓝 f, Nice R ν c t g := by
  have hc : Continuous (fun g : HartleySpace w (V 3 𝕜) => t ^ (order + 1) * maxL2L8Norm g) :=
    continuous_const.mul continuous_maxL2L8Norm
  exact (hc.continuousAt.eventually (gt_mem_nhds h.small)).mono fun _ hg =>
    ⟨h.visc, h.coeff, h.pos, h.good, hg⟩

end Nice

end Nice

/-! ## Extensions and lifts -/

section

variable {a b : ℝ} {w v : Weight} {R : Reach a b} {ν c t r : ℝ} {f g : HartleySpace w C3}

/-- Spatial translation (first component), via the shifted equation. -/
def shift (ν c t : ℝ) (f : HartleySpace w C3) (z : C3) : Leb 2 C3 :=
  (E.eval ν c t (1, z) (pack f)).1

namespace Nice

variable (h : Nice R ν c t f)
include h

theorem estimates {z} (hz : ‖z‖ < √t) :
    E.ShortAt ν c t order R.δ R.C (1, z) (pack f) :=
  h.hs (one_mem hz) h.hf

theorem samples_diff (hr : 0 < r) (hrt : r ≤ √t) :
    DifferentiableAt ℂ (fun g => samples r (shift ν c t g)) f := by
  have hd (z) (hz : ‖z‖ < r) : DifferentiableAt ℂ (fun g => shift ν c t g z) f := by
    have h₁ : DifferentiableAt ℂ (fun g => (((1, z) : Params), pack g)) f :=
      (differentiableAt_const _).prodMk (pack_diff h.hw _)
    exact (diff_comp h₁ (h.estimates (hz.trans_le hrt)).holo).fst
  exact differentiableAt_pi.mpr fun i => (hd _ (plus_lt hr i)).add (hd _ (minus_lt hr i))

/-- Identification of the shifted equation in the case of real
translation, as long as the Sobolev solution exists. -/
theorem trace {x : R3} (hx : ‖x‖ < √t) (ht' : t < lifespan ν c f) :
    E.eval ν c t (real 1 x) (pack f) = tr x (pack (solution ν c f t)) := by
  let u (s : ℝ) := (solution ν c f s).toLp 2
  let v (s : ℝ) := (solution ν c f s).toLp 8
  have he : (along t 1 x u t, along t 1 x v t) = tr x (pack (solution ν c f t)) := by
    rw [along_end h.pos, along_end h.pos, one_mul]
    rfl
  have hlt : ↑(1 * t : ℝ) < lifespan ν c f := by rw [one_mul]; exact ht'
  have h₂ := (formula h.hw le_rfl two_eight holder₂ r_le h.hν hlt).shift
    holder₂ r_le h.hν zero_lt_one x
  have h₈ := (formula h.hw two_eight two_eight holder₈ four_le h.hν hlt).shift
    holder₈ four_le h.hν zero_lt_one x
  refine Eq.trans ((h.hs (one_real hx) h.hf).eq_of_formula
    (u := fun s => (along t 1 x u s, along t 1 x v s)) ?_) he
  exact (h₂.prod h₈).congr (fun _ _ => (free_pair _ _ _ _ (pack f)).symm)
    (fun _ _ _ _ => rfl)

theorem extension (ht : t < lifespan ν c f) :
    Extension √t ((solution ν c f t).toLp 2) (shift ν c t f) := by
  refine ⟨fun hz => (h.estimates hz).holo_space.fst, ?_⟩
  intro x hx
  have he := h.trace hx ht
  rw [real, Complex.ofReal_one] at he
  exact congrArg Prod.fst he

/-- Representation in the higher weight via imaginary translates.
It applies as long as the solution in the original weight exists. -/
theorem rep (A : Lifter C3 r v) (hrt : r ≤ √t) (ht : t < lifespan ν c f) :
    solLift v ν c f t = A.L (samples r (shift ν c t f)) ∧
    (solLift v ν c f t : R3 → C3) = solution ν c f t := by
  have he := A.recover (h.extension ht) hrt
  have he' : A.L (samples r (shift ν c t f)) =ᵐ[volume] solution ν c f t := by
    refine (HartleySpace.toL2_ae _).symm.trans ?_
    rw [he]
    exact HartleySpace.toLp_ae h.hw le_rfl _
  rw [solLift_eq_ae he']
  exact ⟨rfl, HartleySpace.coe_eq (HartleySpace.continuous h.hw _) he'⟩

theorem bound_complex (A : Lifter C3 r v) (hrt : r ≤ √t) (ht : t < lifespan ν c f) :
    ‖solLift v ν c f t‖ ≤ ‖A.L‖ * (2 * R.C * maxL2L8Norm f) := by
  rw [(h.rep A hrt ht).1]
  rw [mul_assoc 2, ← norm_pack h.hw]
  exact A.bound fun _ hz => (le_max_left ..).trans (h.estimates (hz.trans_le hrt)).bound

/-- No earlier loss of existence in the original Sobolev space. -/
theorem lifespan_complex : t < lifespan ν c f := by
  have l := lwp ℂ h.hw h.hν c
  obtain ⟨s, hs, hs'⟩ := EReal.exists_between_coe_real (l.lifespan_pos f)
  have hs0 : 0 < s := EReal.coe_lt_coe_iff.mp hs
  obtain ⟨B, hB⟩ := (l.solves hs').bdd
  obtain ⟨A⟩ := lifter C3 h.good (Real.sqrt_pos_of_pos hs0)
  apply l.continue_of_bound (max B (‖A.L‖ * (2 * R.C * maxL2L8Norm f)))
  intro u hu hu'
  rcases le_total u s with hle | hle
  · exact le_max_of_le_left (hB ⟨hu.1, hle⟩)
  · have hn := h.mono (hs0.trans_le hle) hu.2
    have hb := hn.bound_complex A (Real.sqrt_le_sqrt hle) hu'
    rw [solLift_self] at hb
    exact le_max_of_le_right hb

theorem holo (hv : Good v) :
    DifferentiableAt ℂ (fun g => solLift v ν c g t) f := by
  obtain ⟨A⟩ := lifter C3 hv (Real.sqrt_pos_of_pos h.pos)
  have hd := diff_comp (h.samples_diff A.pos le_rfl) A.L.differentiableAt
  exact hd.congr_of_eventuallyEq
    (h.eventually.mono fun _ k => (k.rep A le_rfl k.lifespan_complex).1)

theorem apply_complex (hv : Good v) :
    (solLift v ν c f t : R3 → C3) = solution ν c f t :=
  let ⟨A⟩ := lifter C3 hv (Real.sqrt_pos_of_pos h.pos)
  (h.rep A le_rfl h.lifespan_complex).2

theorem lip_complex (k : Nice R ν c t g)
    (A : Lifter C3 r v) (hrt : r ≤ √t) :
    ‖solLift v ν c f t - solLift v ν c g t‖ ≤ ‖A.L‖ * (2 * R.C * maxL2L8Norm (f - g)) := by
  rw [(h.rep A hrt h.lifespan_complex).1, (k.rep A hrt k.lifespan_complex).1, ← map_sub]
  have e : samples r (shift ν c t f) - samples r (shift ν c t g) =
      samples r (shift ν c t f - shift ν c t g) :=
    funext fun _ => add_sub_add_comm ..
  rw [e, mul_assoc 2, ← norm_pack h.hw, map_sub]
  exact A.bound fun _ hz => (le_max_left ..).trans ((h.estimates (hz.trans_le hrt)).lip k.hf)

theorem dwell_complex :
    maxL2L8Norm (solution ν c f t - free ν f t) ≤ R.C * maxL2L8Norm f ^ 2 * t ^ (5 / 16 : ℝ) := by
  have hz : ‖(0 : R3)‖ < √t := by rw [norm_zero]; exact Real.sqrt_pos_of_pos h.pos
  have hd := (h.hs (one_real hz) h.hf).dwell
  rw [h.trace hz h.lifespan_complex, free_trace h.hw h.hν h.pos,
    tr_zero, tr_zero, ← map_sub, norm_pack h.hw, norm_pack h.hw, order_add] at hd
  exact hd

end Nice

end

/-! ## A variant for L⁴

Here we recover not the velocity but its tensor square in high Sobolev
after a lag. This is useful when passing to limits in the Duhamel formula.
-/

end Smoothing

open Smoothing Shift

variable {𝕜 : Type} [RCLike 𝕜] {w : Weight} {ν : ℝ}

theorem two_four : (2 : ℝ≥0∞) ≤ 4 := by norm_num

private theorem holder : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp)]
  norm_num

theorem outer_four (hw : 2 ≤ w.order) (f : HartleySpace w (V 3 𝕜)) :
    (HartleySpace.outer f f).toL2 = outerLp 4 4 2 𝕜 (f.toLp 4) (f.toLp 4) :=
  Lp.ext ((HartleySpace.toL2_ae _).trans (outer_ae hw two_four two_four holder f).symm)

local notation "Q" => outerLp 4 4 2 ℂ

/-- Estimates on holomorphic translates in L⁴ of `u`
translate to Sobolev estimates on its outer square. -/
private theorem bound_outer_of_extension (hw : Good w) {r} (hr : 0 < r) (M : ℝ) :
    ∃ B, ∀ (u : HartleySpace w C3) F, Extension r (u.toLp 4) F → (∀ z, ‖z‖ < r → ‖F z‖ ≤ M) →
      ‖HartleySpace.outer u u‖ ≤ B := by
  obtain ⟨A⟩ := lifter (Mat 3 3 ℂ) hw hr
  refine ⟨‖A.L‖ * (2 * (‖Q‖ * M * M)), ?_⟩
  intro u F h hF
  let G z := Q (F z) (F z)
  have hg : Extension r (HartleySpace.outer u u).toL2 G := by
    rw [outer_four hw.1]
    refine ⟨fun hz => (diff_comp (h.holo hz) (Q).differentiableAt).clm_apply (h.holo hz), ?_⟩
    intro x hx
    dsimp [G]; rw [h.trace _ hx, outer_tr holder]
  rw [← HartleySpace.toL2_injective (A.recover hg le_rfl)]
  exact A.bound fun _ hz => (Q).le_of_opNorm₂_le_of_le le_rfl (hF _ hz) (hF _ hz)

theorem flux_short_complex (hw : Good w) (hν : 0 < ν) (c B : ℝ) :
    ∃ d ∈ Ioo 0 (1 : ℝ), ∃ A, ∀ f : HartleySpace w C3,
      ‖f.toLp 4‖ ≤ B → d < lifespan ν c f →
      ‖HartleySpace.outer (solution ν c f d) (solution ν c f d)‖ ≤ A := by
  have hs : -1 < (-7 / 8 : ℝ) := by norm_num
  obtain ⟨δ, hδ, C, hC, h⟩ := single_short hν two_four (by norm_num [heatGain]) (by norm_num) hs c
  obtain ⟨d, hd, hb⟩ := Equation.exists_time hs B hδ zero_lt_one
  obtain ⟨A, hA⟩ := bound_outer_of_extension hw (Real.sqrt_pos_of_pos hd.1) (C * B)
  refine ⟨d, hd, A, fun f hf ht => ?_⟩
  have hf' : d ^ (-7 / 8 + 1 : ℝ) * ‖f.toLp 4‖ < δ :=
    (mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hd.1.le _)).trans_lt hb
  have he := formula hw.1 two_four two_four holder two_four hν ht
  exact hA _ _ (single_extension holder two_four hν hd.1 (h d hd.1) hf' he)
    (fun _ hz => (h d hd.1 (one_mem hz) hf').bound.trans (mul_le_mul_of_nonneg_left hf hC.le))

end SobolevSolution

end

end OAI.MathematicalPhysics.NavierStokes
