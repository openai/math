module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Compare
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Energy localization

* Basic Sobolev estimates: the kinetic form in Fourier variables,
  and that the multiplier `(1+|p|²/2)⁻¹` gives the free resolvent.
* A localization estimate (`localized`): compose with a position cutoff,
  to cut into the domain of the full Hamiltonian. The kinetic commutator
  is controlled directly by product rule and integration by parts.
* `exists_lift`: lifting energy symbols on phase space to the Hamiltonian
  graph. Useful for the long-time energy resolution and uncertainty results.
  Instead of a pseudodifferential cutoff we use the above elementary localization
  and approximate intertwining with packet transforms.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic

open Filter MeasureTheory Topology
open scoped FastWave FastNormed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

@[expose] public section

/-! ## Statement of the estimate -/

/-- Free resolvent multiplier `(1 + |p|² / 2)⁻¹`. -/
def weight (p : E) : ℝ := (1 + ‖p‖ ^ 2 / 2)⁻¹

def free (h : ℝ) : Wave E →L[ℂ] Wave E :=
  (fourierH h).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mult (fun p => weight p)).comp
      (fourierH h).toContinuousLinearEquiv.toContinuousLinearMap)

theorem free_apply (h : ℝ) (v : Wave E) :
    free h v = (fourierH h).symm (mult (fun p => weight p) (fourierH h v)) := rfl

def cut (χ : E → ℝ) (r : ℝ) : Wave E →L[ℂ] Wave E :=
  mult (fun x => χ (r⁻¹ • x))

def cutPot (S : System E) (χ : E → ℝ) (r : ℝ) : Wave E →L[ℂ] Wave E :=
  mult (fun x => (χ (r⁻¹ • x) * S.pot x : ℝ))

/-- For smooth `χ` supported on a compact subset of regular position space. -/
structure Localized (S : System E) (χ : E → ℝ) : Prop where
  /-- Product rule modulo a bounded operator. -/
  graph_bound :
    ∃ C : ℝ, ∀ {h r : ℝ}, 0 < h → 1 ≤ r →
      ∃ err : Wave E →L[ℂ] Wave E, ‖err‖ ≤ C * (h + h ^ 2) ∧
        ∀ v, Hamilton.graph S.pot h (cut χ r (free h v))
          (cut χ r (v - free h v) - cutPot S χ r (free h v) + err v)
  /-- Cut potential is a compactly supported continuous multiplier. -/
  pot_reg {r : ℝ} (hr : 1 ≤ r) :
    Continuous (fun x => χ (r⁻¹ • x) * S.pot x) ∧
      HasCompactSupport (fun x => χ (r⁻¹ • x) * S.pot x)
  /-- It tends to zero in operator norm as the spatial scale grows. -/
  pot_vanish : Tendsto (cutPot S χ) atTop (𝓝 0)

end

public section

/-! ## Properties of `weight` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_nonneg (p : E) : 0 ≤ weight p := by
  unfold weight; positivity

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_le_one (p : E) : weight p ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_weight : Continuous (weight : E → ℝ) := by
  unfold weight
  fun_prop (disch := intro; positivity)

omit [MeasurableSpace E] [BorelSpace E] in
theorem weight_vanish : Tendsto (weight : E → ℝ) (cocompact E) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ <|
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop).atTop_div_const
      (by norm_num))

theorem norm_free (h : ℝ) (v : Wave E) : ‖free h v‖ ≤ ‖v‖ := by
  have hle (p : E) : ‖(weight p : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _)]
    exact weight_le_one p
  rw [free_apply, LinearIsometryEquiv.norm_map]
  exact ((mult _).le_opNorm _).trans <| by
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (norm_mult_le zero_le_one (Eventually.of_forall hle))

open Hamilton Set
open scoped SchwartzMap LineDeriv InnerProductSpace ComplexConjugate

local notation "X" => Wave E
local notation "ι" => Fin (Module.finrank ℝ E)
local notation "e" => stdOrthonormalBasis ℝ E

variable {h : ℝ} {x y : Wave E} {dx dy : Grad E}

/-! ## Free resolvent

We use coordinates indexed by `ι`, in the fixed orthonormal basis `e`.
The Fourier transform below is the semiclassical one on the wave Hilbert
space `X`. We need kinetic identities and first derivatives; we don't
need to separately identify the free Hamiltonian operator domain.
-/

/-- Gradient via closure from the unrestricted Schwartz core. We use this for
the analysis of the free resolvent (Schwartz inputs and outputs make Fourier
analysis particularly convenient). We don't need equivalence with `HasGrad`:
clearly `HasGrad` implies it, while for the converse direction we use
`Deriv.cut_hasGrad` (cut to compact support; the product rule holds
with `Deriv` for the data and `HasGrad` for the output). -/
@[expose] def Deriv (x : X) (dx : Grad E) : Prop :=
  (x, dx) ∈ closure (range (fun f : 𝓢(E, ℂ) => (f.toLp 2 volume, grad f)))

lemma deriv_of_hasGrad (hx : HasGrad x dx) : Deriv x dx :=
  closure_mono (image_subset_range _ _) hx

def symbol (h : ℝ) (i : ι) (p : E) : ℂ := Complex.I * (⟪e i, p⟫_ℝ / h : ℝ)

private theorem fourier_test (hh : 0 < h) (i) (f : 𝓢(E, ℂ)) :
    ∀ᵐ p ∂volume, fourierH h (grad f i) p = symbol h i p * fourierH h (f.toLp 2 volume) p :=
  fourierH_deriv hh f (e i)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma le_symbol (hh : 0 < h) (i : ι) (p : E) :
    ‖(weight p : ℂ) * symbol h i p‖ ≤ h⁻¹ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg p), symbol, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hh,
    ← mul_div_assoc, ← one_div]
  apply div_le_div_of_nonneg_right _ hh.le
  rw [weight, inv_mul_le_iff₀ (by positivity), mul_one]
  have hl := abs_real_inner_le_norm (e i) p
  rw [(e).norm_eq_one, one_mul] at hl
  exact hl.trans (by nlinarith [sq_nonneg (‖p‖ - 1)])

open scoped ENNReal in
lemma weight_memLp : MemLp (fun p : E => (weight p : ℂ)) ∞ :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp continuous_weight).aestronglyMeasurable 1
    (.of_forall fun p => by
      rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _)]
      exact weight_le_one p)

open scoped ENNReal in
private lemma weighted_memLp (hh : 0 < h) (i : ι) :
    MemLp (fun p => (weight p : ℂ) * symbol h i p) ∞ := by
  have hs : Continuous (symbol h i) := by unfold symbol; fun_prop
  exact memLp_top_of_bound
    ((Complex.continuous_ofReal.comp continuous_weight).mul hs).aestronglyMeasurable _
    (.of_forall (le_symbol hh i))

/-- Fourier characterization (one direction suffices). Extend from Schwartz
by multiplying through by `weight`, to have only bounded operators. -/
lemma Deriv.fourier (hx : Deriv x dx) (hh : 0 < h) (i) :
    ∀ᵐ p ∂volume, fourierH h (dx i) p = symbol h i p * fourierH h x p := by
  let T := mult (fun p : E => (weight p : ℂ))
  let U := mult (fun p => (weight p : ℂ) * symbol h i p)
  have hc : IsClosed {z : X × Grad E |
      T (fourierH h (z.2 i)) = U (fourierH h z.1)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hEq : T (fourierH h (dx i)) = U (fourierH h x) := by
    refine closure_minimal ?_ hc hx
    rintro _ ⟨f, rfl⟩
    apply Lp.ext
    refine (mult_ae weight_memLp _).trans (EventuallyEq.trans ?_
      (mult_ae (weighted_memLp hh i) _).symm)
    filter_upwards [fourier_test hh i f] with p hp
    simp only [hp, mul_assoc]
  have ha := mult_ae weight_memLp (fourierH h (dx i))
  rw [hEq] at ha
  filter_upwards [ha.symm.trans (mult_ae (weighted_memLp hh i) _)] with p hp
  rw [mul_assoc] at hp
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by unfold weight; positivity)) hp

/-- Fourier image of a Sobolev gradient. -/
lemma _root_.OAI.MathematicalPhysics.NewtonianGravity.Five.Hamilton.HasGrad.fourier (hx :
    HasGrad x dx) (hh : 0 < h) (i : ι) :
    ∀ᵐ p ∂volume, fourierH h (dx i) p =
      Complex.I * (⟪e i, p⟫_ℝ / h : ℝ) * fourierH h x p :=
  (deriv_of_hasGrad hx).fourier hh i

private lemma Deriv.ibp (hx : Deriv x dx) (hy : Deriv y dy) (i : ι) :
    ⟪dx i, y⟫_ℂ = -⟪x, dy i⟫_ℂ := by
  rw [← (fourierH 1).inner_map_map, ← (fourierH 1).inner_map_map x,
    Wave.inner_eq, Wave.inner_eq, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hx.fourier zero_lt_one i, hy.fourier zero_lt_one i] with p hp hq
  rw [hp, hq]
  unfold symbol
  vector

private lemma Deriv.kinetic (hx : Deriv x dx) (hy : Deriv y dy) (hh : 0 < h) :
    Integrable (fun p => (‖p‖ ^ 2 : ℝ) * ⟪fourierH h x p, fourierH h y p⟫_ℂ) ∧
    (∫ p, (‖p‖ ^ 2 : ℝ) * ⟪fourierH h x p, fourierH h y p⟫_ℂ) =
      (h ^ 2 : ℝ) * ⟪dx, dy⟫_ℂ := by
  let f (i) (p) := ⟪fourierH h (dx i) p, fourierH h (dy i) p⟫_ℂ
  have hi i : Integrable (f i) := L2.integrable_inner ..
  have hae : ∀ᵐ p ∂volume, (‖p‖ ^ 2 : ℝ) * ⟪fourierH h x p, fourierH h y p⟫_ℂ =
      (h ^ 2 : ℝ) * ∑ i, f i p := by
    filter_upwards [ae_all_iff.mpr (hx.fourier hh), ae_all_iff.mpr (hy.fourier hh)] with p hp hq
    rw [← (e).sum_sq_inner_right, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [hp, hq, ← smul_eq_mul (symbol ..), ← smul_eq_mul (symbol ..),
      inner_smul_left, inner_smul_right]
    unfold symbol
    vector [hh]
  refine ⟨((integrable_finsetSum _ fun i _ => hi i).const_mul _).congr
    (EventuallyEq.symm hae), ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, integral_finsetSum _ (fun i _ => hi i),
    PiLp.inner_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (L2.inner_def ..).symm.trans ((fourierH h).inner_map_map ..)

lemma Deriv.moment (hx : Deriv x dx) (hh : 0 < h) :
    Integrable (fun p => ‖p‖ ^ 2 * ‖fourierH h x p‖ ^ 2) ∧
    (∫ p, ‖p‖ ^ 2 * ‖fourierH h x p‖ ^ 2) = h ^ 2 * ‖dx‖ ^ 2 := by
  obtain ⟨hi, he⟩ := hx.kinetic hx hh
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul] at hi he
  rw [integral_complex_ofReal, Complex.ofReal_inj] at he
  exact ⟨hi.re, he⟩

lemma fourier_free (v : X) (h : ℝ) :
    ∀ᵐ p ∂volume, fourierH h (free h v) p = weight p * fourierH h v p := by
  rw [free_apply, LinearIsometryEquiv.apply_symm_apply]
  exact mult_ae weight_memLp _

open ContinuousLinearMap in
def part (h : ℝ) (i : ι) : X →L[ℂ] X :=
  (fourierH h).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    mult (fun p => weight p * symbol h i p) ∘L
    (fourierH h).toContinuousLinearEquiv.toContinuousLinearMap

lemma norm_part (hh : 0 < h) (i : ι) : ‖part h i‖ ≤ h⁻¹ := by
  refine (part h i).opNorm_le_bound (by positivity) fun v => ?_
  change ‖(fourierH h).symm (mult _ (fourierH h v))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, ← (fourierH h).norm_map v]
  exact norm_mult_apply_le (weighted_memLp hh i) (.of_forall (le_symbol hh i)) _

private def parts (h : ℝ) : X →L[ℂ] Grad E :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (.pi (part h))

open scoped FourierTransform Real ContDiff in
private lemma free_schwartz (hh : 0 < h) (v : X) (f : E → ℂ)
    (hf : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (hv : (𝓕 v : X) =ᵐ[volume] f) :
    ∃ g : 𝓢(E, ℂ), g.toLp 2 volume = free h v := by
  let r : ℝ := 2 * π * h
  let b (q) := (weight (r • q) : ℂ) * f q
  have hb : HasCompactSupport b := hf.mul_left
  have hc : ContDiff ℝ ∞ b := by
    have hw : ContDiff ℝ ∞ (fun q : E => weight (r • q)) := by
      unfold weight
      refine ContDiff.inv ?_ (fun q => by positivity)
      simp_rw [← real_inner_self_eq_norm_sq]
      let A : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
      change ContDiff ℝ _ (fun q => 1 + A (r • q) (r • q) / 2)
      fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hw).mul hs
  let u := hb.toSchwartzMap hc
  refine ⟨𝓕⁻ u, (fourierH h).injective (Lp.ext ?_)⟩
  refine EventuallyEq.trans ?_ (EventuallyEq.symm (fourier_free _ _))
  rw [fourierH_apply, SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  have hr : 0 < r := by unfold r; positivity
  refine (dilate_rep hr _ (u.coeFn_toLp 2 volume)).trans ?_
  simp only [fourierH_apply]
  filter_upwards [dilate_rep hr _ hv] with p hp
  rw [hp]
  change _ * ((weight _ : ℂ) * f _) = _
  rw [smul_inv_smul₀ hr.ne', mul_left_comm]

/-- First derivatives of `free` are the bounded Fourier multipliers `part`.
Use density of waves with compact smooth Fourier transform; the resolvent
maps those waves into Schwartz space. -/
lemma deriv_free (hh : 0 < h) (v : X) :
    Deriv (free h v) (WithLp.toLp 2 (fun i => part h i v)) := by
  have hc : IsClosed {w : X | Deriv (free h w) (parts h w)} :=
    isClosed_closure.preimage ((free (E := E) h).continuous.prodMk (parts h).continuous)
  let F := Lp.fourierTransformₗᵢ E ℂ
  have hd := (Lp.dense_hasCompactSupport_contDiff (by norm_num) :
    Dense (_ : Set (Wave E))).preimage F.toHomeomorph.isOpenMap
  refine closure_minimal ?_ hc (hd v)
  rintro w ⟨f, hf, hs, ht⟩
  obtain ⟨g, hg⟩ := free_schwartz hh w f hs ht hf
  exact subset_closure ⟨g, Prod.ext hg (by
    change grad g = parts h w
    ext1 i
    apply (fourierH h).injective
    change _ = fourierH h ((fourierH h).symm (mult _ (fourierH h w)))
    rw [LinearIsometryEquiv.apply_symm_apply]
    refine Lp.ext (EventuallyEq.trans ?_ (mult_ae (weighted_memLp hh i) _).symm)
    filter_upwards [fourier_test hh i g, fourier_free w h] with p hp hq
    rw [hp, hg, hq, ← mul_assoc, mul_comm (symbol ..)])⟩

/-- The free resolvent identity in form sense (immediate multiplier calculation). -/
lemma Deriv.free_resolvent (hx : Deriv x dx) (hh : 0 < h) (v : X) :
    (h ^ 2 / 2 : ℝ) * ⟪dx, WithLp.toLp 2 (fun i => part h i v)⟫_ℂ =
      ⟪x, v - free h v⟫_ℂ := by
  rw [Complex.ofReal_div, div_mul_eq_mul_div, ← (hx.kinetic (deriv_free hh v) hh).2,
    ← integral_div, ← (fourierH h).inner_map_map, L2.inner_def, map_sub]
  apply integral_congr_ae
  filter_upwards [fourier_free v h, Lp.coeFn_sub (fourierH h v) (fourierH h (free h v))]
    with p hp hq
  rw [hq, Pi.sub_apply, hp, inner_sub_right, ← smul_eq_mul (weight p : ℂ), inner_smul_right]
  unfold weight
  vector [show (0 : ℝ) < 1 + ‖p‖ ^ 2 / 2 by positivity]

/-! ## Spatial cutoff calculus -/

open scoped ContDiff

section
variable {Y : Type} [MeasureSpace Y] {f g : Y → ℂ} {u v : Wave Y}

lemma ae_add (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] g) :
    ↑↑(u + v) =ᵐ[volume] fun x => f x + g x :=
  (Lp.coeFn_add ..).trans (hu.add hv)

lemma ae_real (c : ℝ) (hu : u =ᵐ[volume] f) :
    ↑↑(c • u) =ᵐ[volume] fun x => c • f x :=
  (Lp.coeFn_smul ..).trans (hu.const_smul c)

end

lemma grad_ae (f : 𝓢(E, ℂ)) (i : ι) :
    grad f i =ᵐ[volume] fun q => fderiv ℝ f q (e i) :=
  ((∂_{e i} f).coeFn_toLp 2 volume).trans
    (.of_forall fun _ => SchwartzMap.lineDerivOp_apply_eq_fderiv ..)

lemma hasGrad_of_smooth {f : E → ℂ} (hk : HasCompactSupport f) (hs : ContDiff ℝ ∞ f)
    (hx : x =ᵐ[volume] f)
    (hd : ∀ i, dx i =ᵐ[volume] fun q => fderiv ℝ f q (e i)) : HasGrad x dx := by
  let g := hk.toSchwartzMap hs
  refine subset_closure ⟨g, hk, Prod.ext (Lp.ext ((g.coeFn_toLp 2 volume).trans hx.symm)) ?_⟩
  change grad g = dx
  ext1 i
  exact Lp.ext ((grad_ae g i).trans (hd i).symm)

/-- A real compactly supported smooth cutoff. -/
@[expose] def Test (χ : E → ℝ) : Prop := ContDiff ℝ ∞ χ ∧ HasCompactSupport χ

@[expose] def diff (i : ι) (χ : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ χ x (e i)

namespace Test

variable {χ : E → ℝ} (hc : Test χ)
include hc

section
omit [MeasurableSpace E] [BorelSpace E]

lemma deriv (i : ι) : Test (diff i χ) := by
  refine ⟨(hc.1.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  have := (hc.2.fderiv ℝ).comp_left (g := fun A => A (e i)) rfl
  exact this

omit [FiniteDimensional ℝ E] in
lemma scale {r : ℝ} (hr : 0 < r) : Test (fun x => χ (r⁻¹ • x)) :=
  ⟨hc.1.comp (by fun_prop),
   hc.2.comp_homeomorph (.smul (Units.mk0 r hr.ne')⁻¹)⟩

omit [FiniteDimensional ℝ E] in
lemma bound : ∃ C, ∀ x, ‖χ x‖ ≤ C :=
  hc.2.exists_bound_of_continuous hc.1.continuous

end

open scoped ENNReal in
lemma memLp (r : ℝ) : MemLp (fun x => (χ (r⁻¹ • x) : ℂ)) (⊤ : ENNReal) := by
  obtain ⟨C, hC⟩ := hc.bound
  have hm : Continuous (fun x => (χ (r⁻¹ • x) : ℂ)) :=
    Complex.continuous_ofReal.comp (hc.1.continuous.comp (by fun_prop))
  exact memLp_top_of_bound hm.aestronglyMeasurable C (.of_forall fun x => by
    rw [Complex.norm_real]; exact hC _)

lemma cut_ae (r : ℝ) (x : X) :
    cut χ r x =ᵐ[volume] fun p => χ (r⁻¹ • p) * x p :=
  mult_ae (hc.memLp r) x

lemma cut_rep (r : ℝ) {f : E → ℂ} (hx : x =ᵐ[volume] f) :
    cut χ r x =ᵐ[volume] fun q => χ (r⁻¹ • q) * f q :=
  (hc.cut_ae r x).trans (hx.mono fun _ he => congrArg (_ * ·) he)

lemma symmetry (r : ℝ) (x y : X) : ⟪cut χ r x, y⟫_ℂ = ⟪x, cut χ r y⟫_ℂ := by
  unfold cut
  rw [mult_inner (hc.memLp _)]
  simp only [Complex.conj_ofReal]

lemma bound_cut : ∃ C, 0 ≤ C ∧ ∀ r, ‖cut χ r‖ ≤ C := by
  obtain ⟨C, hC⟩ := hc.bound
  have hn := (norm_nonneg _).trans (hC 0)
  exact ⟨C, hn, fun _ => norm_mult_le hn (.of_forall fun x => by
    rw [Complex.norm_real]; exact hC _)⟩

end Test

/-- Product-rule gradient after a cutoff. -/
def cutGrad (χ : E → ℝ) (r : ℝ) (x : X) (dx : Grad E) : Grad E :=
  WithLp.toLp 2 fun i => cut χ r (dx i) + (r⁻¹ : ℝ) • cut (diff i χ) r x

lemma cutGrad_apply (χ : E → ℝ) (r : ℝ) (x : X) (dx : Grad E) (i) :
    cutGrad χ r x dx i = cut χ r (dx i) + (r⁻¹ : ℝ) • cut (diff i χ) r x := by rfl

variable {χ : E → ℝ} {r : ℝ}

lemma Deriv.cut_hasGrad (hx : Deriv x dx) (hc : Test χ) (hr : 0 < r) :
    HasGrad (cut χ r x) (cutGrad χ r x dx) := by
  have hm : Continuous (fun z : X × Grad E => (cut χ r z.1, cutGrad χ r z.1 z.2)) := by
    unfold cutGrad
    fun_prop
  refine closure_minimal ?_ (isClosed_closure.preimage hm) hx
  rintro _ ⟨f, rfl⟩
  let a (x : E) := (χ (r⁻¹ • x) : ℂ)
  have ha : HasCompactSupport a := by
    have := (hc.scale hr).2.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    exact this
  have has : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp (hc.scale hr).1
  have hf := f.coeFn_toLp 2 volume
  refine hasGrad_of_smooth (f := a * (⇑f)) ha.mul_right (has.mul f.smooth')
    (hc.cut_rep r hf) (fun i => ?_)
  refine (ae_add (hc.cut_rep r (grad_ae f i)) (ae_real r⁻¹
    ((hc.deriv i).cut_rep r hf))).trans (.of_forall fun p => ?_)
  let L : E →L[ℝ] E := r⁻¹ • .id ..
  let D := fderiv ℝ χ (r⁻¹ • p)
  have da : HasFDerivAt a (Complex.ofRealCLM ∘L D ∘L L) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p
      (((hc.1.differentiable (by simp)) (L p)).hasFDerivAt.comp p L.hasFDerivAt)
  have df := (f.differentiableAt (x := p)).hasFDerivAt
  beta_reduce
  rw [(da.mul df).fderiv]
  refine congrArg₂ (· + ·) rfl ?_
  change _ = f p * (D (r⁻¹ • e i) : ℂ)
  rw [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul,
    mul_comm (f p), mul_assoc]
  rfl

private lemma coe_smul (r : ℝ) (x : X) : (r : ℂ) • x = r • x :=
  IsScalarTower.algebraMap_smul ℂ r x

/-- First commutator in the kinetic form. -/
lemma cut_comm (hc : Test χ) (r) (x y : X) (dx dy : Grad E) :
    ⟪dx, cutGrad χ r y dy⟫_ℂ - ⟪cutGrad χ r x dx, dy⟫_ℂ =
      (r⁻¹ : ℝ) • ∑ i, (⟪dx i, cut (diff i χ) r y⟫_ℂ - ⟪cut (diff i χ) r x, dy i⟫_ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cutGrad_apply, cutGrad_apply, inner_add_left, inner_add_right,
    hc.symmetry, add_sub_add_left_eq_sub, smul_sub,
    ← coe_smul, inner_smul_right,
    ← coe_smul, inner_smul_left, Complex.conj_ofReal]
  rfl

/-! ## Resolvent localization

With `u = free h v`, `a(x) = χ(x/r)`, expand formally
`−h²Δ(au)/2 = a(v − u) − h²/2 (2 ∇a · ∇u + (Δa)u)`.
Take the remainder as the explicit operator `errOp`. We verify this
in the kinetic form; then we use regularity and pair homogeneity
to handle the potential (`localized` below).
-/

section Localization

open ContinuousLinearMap

private def first (χ : E → ℝ) (h r : ℝ) (i : ι) : X →L[ℂ] X :=
  cut (diff i χ) r ∘L part h i

private def second (χ : E → ℝ) (h r : ℝ) (i : ι) : X →L[ℂ] X :=
  cut (diff i (diff i χ)) r ∘L free h

private def bracket (χ : E → ℝ) (h r : ℝ) (i : ι) : X →L[ℂ] X :=
  -(first χ h r i + ((r⁻¹ : ℝ) : ℂ) • second χ h r i) - first χ h r i

private def errOp (χ : E → ℝ) (h r : ℝ) : X →L[ℂ] X :=
  ((h ^ 2 / 2 : ℝ) : ℂ) • ((r⁻¹ : ℝ) : ℂ) • ∑ i, bracket χ h r i

private lemma kinetic_cut (hx : Deriv x dx) (hc : Test χ) (hh : 0 < h) (hr : 0 < r) (v : X) :
    (h ^ 2 / 2 : ℝ) * ⟪dx, cutGrad χ r (free h v) (parts h v)⟫_ℂ =
      ⟪x, cut χ r (v - free h v)⟫_ℂ + ⟪x, errOp χ h r v⟫_ℂ := by
  have hy : Deriv (free h v) (parts h v) := deriv_free hh v
  have he : _ * ⟪cutGrad χ r x dx, parts h v⟫_ℂ = ⟪cut χ r x, v - free h v⟫_ℂ :=
    (deriv_of_hasGrad (hx.cut_hasGrad hc hr)).free_resolvent hh v
  rw [← hc.symmetry, ← he, ← sub_eq_iff_eq_add', ← mul_sub, cut_comm hc,
    errOp, smul_apply, smul_apply, inner_smul_right, inner_smul_right, Complex.real_smul]
  refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
  rw [sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := hc.deriv i
  rw [hx.ibp (deriv_of_hasGrad (hy.cut_hasGrad hd hr)) i, hd.symmetry,
    cutGrad_apply, bracket, sub_apply, neg_apply, add_apply, smul_apply,
    coe_smul, inner_sub_right, inner_neg_right]
  rfl

private lemma err_bound (hc : Test χ) :
    ∃ C : ℝ, ∀ {h r}, 0 < h → 1 ≤ r → ‖errOp χ h r‖ ≤ C * (h + h ^ 2) := by
  choose A hA ha using fun i => (hc.deriv i).bound_cut
  choose B hB hb using fun i => ((hc.deriv i).deriv i).bound_cut
  refine ⟨∑ i, (A i + B i / 2), ?_⟩
  intro h r hh hr
  have hur : ‖((r⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hr))]
    exact inv_le_one_of_one_le₀ hr
  rw [errOp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_smul]
  have hp : 0 ≤ h ^ 2 / 2 := by positivity
  refine ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hur) hp).trans
    (mul_le_mul_of_nonneg_left (norm_sum_le ..) hp)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hf : ‖first χ h r i‖ ≤ A i * h⁻¹ :=
    (opNorm_comp_le ..).trans (mul_le_mul (ha i r) (norm_part hh i) (norm_nonneg _) (hA i))
  have hn : ‖free (E := E) h‖ ≤ 1 :=
    (free h).opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact norm_free h v
  have hs : ‖second χ h r i‖ ≤ B i :=
    (opNorm_comp_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (hb i r))
  have hle : ‖bracket χ h r i‖ ≤ (A i * h⁻¹ + B i) + A i * h⁻¹ := by
    refine (norm_sub_le ..).trans (add_le_add ?_ hf)
    rw [norm_neg]
    refine (norm_add_le ..).trans (add_le_add hf ?_)
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hur).trans hs
  refine (mul_le_mul_of_nonneg_left hle hp).trans ?_
  calc
    _ = A i * h + B i / 2 * h ^ 2 := by vector [hh]
    _ ≤ (A i + B i / 2) * (h + h ^ 2) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (hA i))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hh.le) (div_nonneg (hB i) zero_le_two))

variable {d : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma pair_cont (hc : Test χ) (P : Pair E d)
    (hs : ∀ x ∈ tsupport χ, P.Q x ≠ 0) :
    Continuous (fun x => χ x * P.pot x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · unfold Pair.pot
    exact hc.1.continuous.continuousAt.mul (continuousAt_const.mul
      (P.Q.continuous.norm.continuousAt.rpow_const
        (.inl (norm_ne_zero_iff.mpr (hs x hx)))))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.eventually_mem hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma pair_scale (P : Pair E d) (hr : 1 ≤ r) (x : E) :
    χ (r⁻¹ • x) * P.pot x =
      r ^ (-P.alpha) * (χ (r⁻¹ • x) * P.pot (r⁻¹ • x)) := by
  have hp := zero_lt_one.trans_le hr
  conv_lhs => rhs; rw [← smul_inv_smul₀ hp.ne' x]
  rw [Pair.pot, Pair.pot, map_smul, norm_smul, Real.norm_of_nonneg hp.le,
    Real.mul_rpow hp.le (norm_nonneg _)]
  vector

variable {S : System E}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma pot_reg (hc : Test χ) (hs : tsupport χ ⊆ S.reg) (hr : 1 ≤ r) :
    Continuous (fun x => χ (r⁻¹ • x) * S.pot x) ∧
    HasCompactSupport (fun x => χ (r⁻¹ • x) * S.pot x) := by
  refine ⟨?_, (hc.scale (zero_lt_one.trans_le hr)).2.mul_right⟩
  simp only [System.pot, Finset.mul_sum]
  refine continuous_finsetSum _ fun i _ => ?_
  conv => arg 1; ext x; rw [pair_scale _ hr]
  exact continuous_const.mul ((pair_cont hc (S.pair i) (fun _ h => hs h i)).comp (by fun_prop))

private lemma pot_vanish (hc : Test χ) (hs : tsupport χ ⊆ S.reg) :
    Tendsto (cutPot S χ) atTop (nhds 0) := by
  choose C hC using fun i =>
    hc.2.mul_right.exists_bound_of_continuous
      (pair_cont hc (S.pair i) (fun _ h => hs h i))
  have hp i := (norm_nonneg _).trans (hC i 0)
  let b i (r : ℝ) := ‖r ^ (-(S.pair i).alpha)‖ * C i
  have ht i : Tendsto (b i) atTop (nhds 0) := by
    have ht := (tendsto_rpow_neg_atTop (S.pair i).alpha_pos).norm.mul_const (C i)
    rwa [norm_zero, zero_mul] at ht
  have hsum : Tendsto (fun r => ∑ i, b i r) atTop (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  refine norm_mult_le
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hp i)) (.of_forall fun x => ?_)
  rw [Complex.norm_real, System.pot, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [pair_scale _ hr, norm_mul]
  exact mul_le_mul_of_nonneg_left (hC i _) (norm_nonneg _)

theorem localized (hc : Test χ) (hs : tsupport χ ⊆ S.reg) : Localized S χ := by
  refine ⟨?_, pot_reg hc hs, pot_vanish hc hs⟩
  obtain ⟨C, hC⟩ := err_bound hc
  refine ⟨C, fun {h r} hh hr => ⟨errOp χ h r, hC hh hr, fun v => ?_⟩⟩
  have hp := zero_lt_one.trans_le hr
  obtain ⟨hf, hfk⟩ := pot_reg hc hs hr
  obtain ⟨M, hM⟩ := hfk.exists_bound_of_continuous hf
  have hm : MemLp (fun p => ((χ (r⁻¹ • p) * S.pot p : ℝ) : ℂ)) ⊤ :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp hf).aestronglyMeasurable M
      (.of_forall fun p => by rw [Complex.norm_real]; exact hM p)
  refine ⟨cutGrad χ r (free h v) (parts h v),
    (deriv_free hh v).cut_hasGrad hc hp, fun x dx hx => ?_⟩
  rw [form, kinetic_cut (deriv_of_hasGrad hx) hc hh hp, inner_add_right, inner_sub_right,
    add_sub_right_comm]
  congr 2
  rw [cutPot, inner_mult hm]
  apply integral_congr_ae
  filter_upwards [hc.cut_ae r (free h v)] with p he
  rw [he, RCLike.inner_apply, Complex.ofReal_mul]
  vector

end Localization

end

/-!
## Lifting energy symbols into the Hamiltonian graph

An approximate lifting test useful for identifying the classical
energy (large time energy resolution, sharp energy uncertainty). The
symbols are localized in position near a regular point and regularized
by the free kinetic resolvent. Packet synthesis after multiplication
lifts into the graph, up to uniform small errors.
-/

open scoped OnePoint

variable {ι : Type*}

/-- Pull back a symbol by the position scaling, then multiply in phase space. -/
@[expose] public def smbl (r : ℝ) (d : C(K E, ℝ)) :
    Wave (E × E) →L[ℂ] Wave (E × E) :=
  mult (fun z => ↑(d (K.scaleEmb r z)))

/-- An asymptotic lift. `u` and `g` map phase-space waves into the graph,
approximating synthesis after multiplication by `D` resp. `N`. On finite
phase space, `N/D` gives the limiting energy wherever `D` is nonzero
(in particular at position x). At infinite momentum above x the symbols
are normalized to 0 and 1 respectively. -/
public structure Lift (S : System E) (l : Filter ι) (h r : ι → ℝ)
    (w : ι → Wave E) (V : E → ℝ) (x : E) where
  D : C(K E, ℝ)
  N : C(K E, ℝ)
  D_nonneg (y p : E) : 0 ≤ D (K.emb (y, p))
  D_at (p : E) : D (K.emb (x, p)) = weight p
  N_eq (y p : E) : N (K.emb (y, p)) = (‖p‖ ^ 2 / 2 - V y) * D (K.emb (y, p))
  D_infty : D (x, ∞) = 0
  N_infty : N (x, ∞) = 1
  u : ι → Wave (E × E) →L[ℂ] Wave E
  g : ι → Wave (E × E) →L[ℂ] Wave E
  graph : ∀ᶠ i in l, ∀ v, Hamilton.graph S.pot (h i) (u i v) (g i v)
  approxD : Tendsto (fun i => u i -
    dag (Packet.transform (h i) (w i)) ∘L smbl (r i) D) l (𝓝 0)
  approxN : Tendsto (fun i => g i -
    dag (Packet.transform (h i) (w i)) ∘L smbl (r i) N) l (𝓝 0)

variable {S : System E} {l : Filter ι} {h r : ι → ℝ} {w : ι → Wave E} {V : E → ℝ} {x : E}

open MeasureTheory ContinuousLinearMap

section Pull
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {X : Type*} [MeasureSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem pull_le (f : C(K, ℝ)) (p : X → K) :
    ∀ᵐ x ∂volume, ‖(f (p x) : ℂ)‖ ≤ ‖f‖ :=
  Eventually.of_forall fun _ => (Complex.norm_real _).le.trans (f.norm_coe_le_norm _)

theorem pull_mem (f : C(K, ℝ)) {p : X → K} (hp : Continuous p) :
    MemLp (fun x => (f (p x) : ℂ)) ⊤ :=
  memLp_top_of_bound (Complex.continuous_ofReal.comp
    (f.continuous.comp hp)).aestronglyMeasurable _ (pull_le f p)

theorem pull_adj (f : C(K, ℝ)) {p : X → K} (hp : Continuous p) :
    (mult (fun x => ↑(f (p x)))).adjoint = mult (fun x => ↑(f (p x))) := by
  refine ((eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simpa only [Complex.conj_ofReal] using mult_inner (pull_mem f hp) x y

end Pull

public theorem smbl_norm (r : ℝ) (d : C(K E, ℝ)) : ‖smbl r d‖ ≤ ‖d‖ :=
  norm_mult_le (norm_nonneg _) (pull_le _ _)

public theorem smbl_mem (r : ℝ) (d : C(K E, ℝ)) :
    MemLp (fun z => (d (K.scaleEmb r z) : ℂ)) ⊤ :=
  pull_mem _ (K.continuous_scaleEmb r)

public theorem smbl_adjoint (r : ℝ) (d : C(K E, ℝ)) :
    (smbl r d).adjoint = smbl r d :=
  pull_adj d (K.continuous_scaleEmb r)

public theorem smbl_zero (r : ℝ) : smbl r (0 : C(K E, ℝ)) = 0 :=
  norm_le_zero_iff.mp ((smbl_norm _ _).trans (norm_zero.le))

public theorem smbl_sub (r : ℝ) (d e : C(K E, ℝ)) :
    smbl r (d - e) = smbl r d - smbl r e := by
  simp only [smbl, ContinuousMap.sub_apply, Complex.ofReal_sub]
  exact ContinuousLinearMap.ext (mult_sub (smbl_mem r d) (smbl_mem r e))

public theorem smbl_mul (r : ℝ) (d e : C(K E, ℝ)) :
    smbl r (d * e) = smbl r d ∘L smbl r e := by
  simp only [smbl, ContinuousMap.mul_apply, Complex.ofReal_mul]
  exact ContinuousLinearMap.ext (mult_mul (smbl_mem r d) (smbl_mem r e))

namespace Lift

section
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ Z]
  {a : ι → Y →L[ℂ] Z} {b : ι → X →L[ℂ] Y}

theorem comp_left (ha : Tendsto a l (𝓝 0))
    (hb : l.IsBoundedUnder (· ≤ ·) (fun i => ‖b i‖)) :
    Tendsto (fun i => a i ∘L b i) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hb
  change ∀ᶠ i in l, ‖b i‖ ≤ C at hC
  refine squeeze_zero_norm' (hC.mono fun i hi =>
    (opNorm_comp_le (a i) (b i)).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))) ?_
  simpa only [norm_zero, zero_mul] using ha.norm.mul_const C

theorem comp_right (ha : l.IsBoundedUnder (· ≤ ·) (fun i => ‖a i‖))
    (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun i => a i ∘L b i) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := ha
  change ∀ᶠ i in l, ‖a i‖ ≤ C at hC
  refine squeeze_zero_norm' (hC.mono fun i hi =>
    (opNorm_comp_le (a i) (b i)).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) ?_
  simpa only [norm_zero, mul_zero] using hb.norm.const_mul C

end

/-- Approximate intertwining with packet synthesis. -/
def Pred (l : Filter ι) (h r : ι → ℝ) (w : ι → Wave E)
    (a : ι → Wave E →L[ℂ] Wave E) (d : C(K E, ℝ)) :=
  Tendsto (fun i =>
    let R := dag (Packet.transform (h i) (w i))
    a i ∘L R - R ∘L smbl (r i) d) l (𝓝 0)

variable {a b : ι → Wave E →L[ℂ] Wave E} {d e : C(K E, ℝ)}

theorem Pred.sub (ha : Pred l h r w a d) (hb : Pred l h r w b e) :
    Pred l h r w (fun i => a i - b i) (d - e) := by
  have q := Tendsto.sub ha hb
  rw [sub_self] at q
  refine q.congr fun i => ?_
  simp only [smbl_sub, sub_comp, comp_sub]
  exact sub_sub_sub_comm ..

theorem Pred.mul (ha : Pred l h r w a d) (hb : Pred l h r w b e)
    (hc : l.IsBoundedUnder (· ≤ ·) (fun i => ‖a i‖)) :
    Pred l h r w (fun i => a i ∘L b i) (d * e) := by
  have bd : l.IsBoundedUnder (· ≤ ·) (fun i => ‖smbl (r i) e‖) :=
    ⟨‖e‖, show ∀ᶠ i in l, _ from Eventually.of_forall fun i => smbl_norm _ _⟩
  have q := (comp_right hc hb).add (comp_left ha bd)
  rw [add_zero] at q
  refine q.congr fun i => ?_
  simp only [smbl_mul, comp_sub, sub_comp, comp_assoc, sub_add_sub_cancel]

theorem pred_small (hw : Packet.Suitable l h r (fun _ => 1) w)
    (ha : Tendsto a l (𝓝 0)) : Pred l h r w a 0 := by
  simp only [Pred, smbl_zero, comp_zero, sub_zero]
  refine comp_left ha ⟨1, ?_⟩
  rw [eventually_map]
  filter_upwards [hw.good 1 one_pos] with i hi
  rw [dag, LinearIsometryEquiv.norm_map]
  exact opNorm_le_bound _ zero_le_one fun v => by rw [Packet.norm_transform, hi.norm]

theorem pred_adjoint (hs : ∀ i, (a i).adjoint = a i)
    (ha : Tendsto (fun i =>
      let T := Packet.transform (h i) (w i)
      smbl (r i) d ∘L T - T ∘L a i) l (𝓝 0)) :
    Pred l h r w a d := by
  have q := (adjoint.continuous.tendsto _).comp ha.neg
  simp only [Function.comp_def, neg_sub, map_sub, adjoint_comp, hs, smbl_adjoint, neg_zero,
    map_zero] at q
  exact q

def extend {f : E → ℝ} (hf : Continuous f)
    (hf0 : Tendsto f (coclosedCompact E) (𝓝 0)) : C(OnePoint E, ℝ) :=
  ⟨OnePoint.rec (C := fun _ => ℝ) 0 f, (OnePoint.continuous_iff _).2 ⟨hf0, hf⟩⟩

theorem pred_cut (hw : Packet.Suitable l h r (fun _ => 1) w)
    {χ : E → ℝ} (hc : Continuous χ) (hs : HasCompactSupport χ) :
    ∃ d : C(K E, ℝ), (∀ y : E, ∀ p, d (y, p) = χ y) ∧
      Pred l h r w (fun i => cut χ (r i)) d ∧
      l.IsBoundedUnder (· ≤ ·) (fun i => ‖cut χ (r i)‖) := by
  let f := extend hc (tendsto_const_nhds.congr' (hasCompactSupport_iff_eventuallyEq.mp hs).symm)
  refine ⟨⟨fun z => f z.1, f.continuous.comp continuous_fst⟩, fun _ _ => rfl,
    pred_adjoint (fun i => pull_adj f (Packet.continuous_spot (r i))) (hw.pos f), ‖f‖, ?_⟩
  rw [eventually_map]
  exact Eventually.of_forall fun i =>
    norm_mult_le (norm_nonneg _) (pull_le f (Packet.spot (r i)))

theorem pred_free (hw : Packet.Suitable l h r (fun _ => 1) w) :
    ∃ d : C(K E, ℝ), (∀ y (p : E), d (y, p) = weight p) ∧ (∀ y, d (y, ∞) = 0) ∧
      Pred l h r w (fun i => free (h i)) d := by
  let f : C(OnePoint E, ℝ) := extend continuous_weight (by
    rw [coclosedCompact_eq_cocompact]
    exact weight_vanish)
  refine ⟨⟨fun z => f z.2, f.continuous.comp continuous_snd⟩, fun _ _ => rfl, fun _ => rfl,
    pred_adjoint ?_ ?_⟩
  · have hM := (eq_adjoint_iff _ _).mp (pull_adj f OnePoint.continuous_coe).symm
    intro i
    refine ((eq_adjoint_iff _ _).mpr fun x y => ?_).symm
    rw [free_apply, free_apply, LinearIsometryEquiv.inner_map_eq_flip,
      ← (fourierH (h i)).inner_map_eq_flip]
    exact hM _ _
  · have g := hw.mom f
    simp only [Packet.spot, inv_one, one_smul] at g
    exact g

theorem pred_pot (hw : Packet.Suitable l h r (fun _ => 1) w)
    (hr : (r = (fun _ => 1) ∧ V = S.pot) ∨ (Tendsto r l atTop ∧ V = 0))
    {χ : E → ℝ} (hl : Localized S χ) :
    ∃ d : C(K E, ℝ), (∀ y : E, ∀ p, d (y, p) = χ y * V y) ∧
      Pred l h r w (fun i => cutPot S χ (r i)) d ∧
      l.IsBoundedUnder (· ≤ ·) (fun i => ‖cutPot S χ (r i)‖) := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨hr, rfl⟩
  · have g := hl.pot_reg le_rfl
    simp only [inv_one, one_smul] at g
    have he : cutPot S χ 1 = cut (fun y => χ y * S.pot y) 1 := by
      simp only [cutPot, cut, inv_one, one_smul]
    simp only [he]
    exact pred_cut hw g.1 g.2
  · have g := hl.pot_vanish.comp hr
    exact ⟨0, fun _ _ => (mul_zero _).symm, pred_small hw g, g.norm.isBoundedUnder_le⟩

/-- Localized graph formula with a small operator subtracted. -/
theorem graph_err (hh : Tendsto h l (𝓝 0)) (hev : ∀ᶠ i in l, 0 < h i ∧ 1 ≤ r i)
    {χ : E → ℝ} (hl : Localized S χ) :
    ∃ e : ι → Wave E →L[ℂ] Wave E, Tendsto e l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ v, Hamilton.graph S.pot (h i) (cut χ (r i) (free (h i) v))
        (cut χ (r i) v - cut χ (r i) (free (h i) v) -
          cutPot S χ (r i) (free (h i) v) - e i v) := by
  obtain ⟨C, hC⟩ := hl.graph_bound
  choose! e he using fun i (hi : 0 < h i ∧ 1 ≤ r i) => hC hi.1 hi.2
  refine ⟨fun i => -e i, squeeze_zero_norm' (hev.mono fun i hi =>
    (norm_neg _).le.trans (he i hi).1) ?_, hev.mono fun i hi v => ?_⟩
  · simpa using (hh.add (hh.pow 2)).const_mul C
  · simpa only [map_sub, neg_apply, sub_neg_eq_add] using (he i hi).2 v

end Lift

open Lift

/-- Lift at any regular position; `V` is the limiting potential term, zero
if the spatial scale goes to infinity. -/
public theorem exists_lift (hx : x ∈ S.reg)
    (hh : Tendsto h l (𝓝 0)) (hw : Packet.Suitable l h r (fun _ => 1) w)
    (hr : (r = (fun _ => 1) ∧ V = S.pot) ∨ (Tendsto r l atTop ∧ V = 0)) :
    Nonempty (Lift S l h r w V x) := by
  -- Choose regular cutoff fitting the point.
  obtain ⟨χ, hreg, hs, hc, hpos, heq⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (S.isOpen_reg.mem_nhds hx)
  have hl := localized ⟨hc, hs⟩ hreg
  have hev : ∀ᶠ i in l, 1 ≤ r i := by
    rcases hr with ⟨rfl, _⟩ | ⟨ht, _⟩
    · exact Eventually.of_forall fun _ => le_rfl
    · exact ht.eventually (eventually_ge_atTop 1)
  obtain ⟨err, herr, hg⟩ := graph_err hh ((hw.hh.mono fun _ hi => hi.1).and hev) hl
  -- Symbols of the three operators (cut, cut potential, free resolvent).
  obtain ⟨C, hC, pC, bC⟩ := pred_cut hw hc.continuous hs
  obtain ⟨P, hP, pP, bP⟩ := pred_pot hw hr hl
  obtain ⟨F, hF, hFi, pF⟩ := pred_free hw
  -- Predict symbols for the input and output of the graph.
  have u := pC.mul pF bC
  have g := ((pC.sub u).sub (pP.mul pF bP)).sub (pred_small hw herr)
  rw [sub_zero] at g
  refine ⟨{
    D := C * F
    N := C - C * F - P * F
    u := _
    g := _
    approxD := u
    approxN := g
    D_nonneg := ?_
    D_at := ?_
    N_eq := ?_
    D_infty := ?_
    N_infty := ?_
    graph := ?_
  }⟩
  · intro y p
    rw [K.emb, ContinuousMap.mul_apply, hC, hF]
    exact mul_nonneg (hpos ⟨y, rfl⟩).1 (weight_nonneg _)
  · intro p
    rw [K.emb, ContinuousMap.mul_apply, hC, hF, heq, one_mul]
  · intro y p
    simp only [K.emb, ContinuousMap.mul_apply, ContinuousMap.sub_apply, hC, hF, hP, weight]
    have hid := sub_eq_zero.mpr (mul_inv_cancel₀
      (show 1 + ‖p‖ ^ 2 / 2 ≠ 0 by positivity))
    linear_combination -χ y * hid
  · rw [ContinuousMap.mul_apply, hFi, mul_zero]
  · simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, hFi, hC, heq, mul_zero, sub_zero]
  · exact hg.mono fun i hi v => hi (dag (Packet.transform (h i) (w i)) v)

end OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic
