module

public import OAI.Analysis.Fourier.WeightedSobolev.Affine
public import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.HeatKernel.YoungInequality

/-!
# Pointwise bilinear maps on Sobolev spaces

Split the second input into its even and odd parts on physical space.
On each part the product is one convolution on the Hartley side,
reflecting the first input for the odd part (see `Product.conv_apply`).
The weighted estimates and support properties then follow immediately
from the convolution bounds.

Public estimates: `bilinear_apply`, `bilinear_bound`, `hartL1_bilinear` and
`hart_bilinear_ball` near the end. Also the specialization `Fourier.WeightedSobolev.HartleySpace.outer`.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob

section

/-!
## Weighted convolution estimate

Split the output weight by paying the polynomial part with one input;
charge only the exponential weight to the other input. For that input
we can use L¹ instead of L² (controlled with two extra polynomial orders).
Apply Young's convolution inequality. We give this argument for a general
pair of weights (`Product.Pair.raw_bound`), reapplied also in the Wiener bound
and for the frequency weights of Paper V.
-/

namespace Product

variable {E : Type} [NormedAddCommGroup E]

/-- An Lᵖ estimate. -/
structure Bound (p : ENNReal) (f : R3 → E) (A : ℝ) : Prop where
  mem : MemLp f p volume
  le : (eLpNorm f p volume).toReal ≤ A

namespace Bound
variable {p q r : ENNReal} {f g : R3 → E} {A B : ℝ}

theorem add (hf : Bound p f A) (hg : Bound p g B) (hp : 1 ≤ p) :
    Bound p (f + g) (A + B) := by
  have hf' := hf.mem.eLpNorm_ne_top
  have hg' := hg.mem.eLpNorm_ne_top
  refine ⟨hf.mem.add hg.mem, (ENNReal.toReal_mono (by finiteness)
    (eLpNorm_add_le hp)).trans ?_⟩
  rw [ENNReal.toReal_add hf' hg']
  exact add_le_add hf.le hg.le

theorem congr (hf : Bound p f A) (he : f =ᵐ[volume] g) : Bound p g A :=
  ⟨hf.mem.ae_eq he, by rw [← eLpNorm_congr_ae he]; exact hf.le⟩

theorem comp (hf : Bound p f A) {T : R3 → R3} (h : MeasurePreserving T volume volume) :
    Bound p (fun x => f (T x)) A :=
  ⟨hf.mem.comp_measurePreserving h, by
    rw [← Function.comp_def, eLpNorm_comp_measurePreserving hf.mem.aestronglyMeasurable h]
    exact hf.le⟩

theorem smul [NormedSpace ℝ E] (hf : Bound p f A) (c : ℝ) :
    Bound p (c • f) (‖c‖ * A) := by
  refine ⟨hf.mem.const_smul _, ?_⟩
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm]
  exact mul_le_mul_of_nonneg_left hf.le (norm_nonneg c)

theorem mul {f : R3 → ℝ} (hf : Bound p f A) {c : ℝ} (hc : 0 ≤ c) :
    Bound p (fun x => c * f x) (c * A) := by
  simpa only [Real.norm_of_nonneg hc] using! hf.smul c

theorem norm (hf : Bound p f A) : Bound p (fun x => ‖f x‖) A :=
  ⟨hf.mem.norm, by rw [eLpNorm_norm _ hf.mem.aestronglyMeasurable]; exact hf.le⟩

variable {F : Type} [NormedAddCommGroup F]

theorem mono {g : R3 → F}
    (hf : Bound p f A) (hg : AEStronglyMeasurable g volume)
    (h : ∀ᵐ x ∂volume, ‖g x‖ ≤ ‖f x‖) : Bound p g A :=
  ⟨hf.mem.mono hg h,
    (ENNReal.toReal_mono hf.mem.eLpNorm_ne_top (eLpNorm_mono_ae hg h)).trans hf.le⟩

theorem one (hf : Integrable f) :
    Bound 1 f A ↔ ∫ x, ‖f x‖ ≤ A := by
  rw [integral_norm_eq_lintegral_enorm hf.1, ← eLpNorm_one_eq_lintegral_enorm hf.1]
  exact ⟨fun h => h.le, fun h => ⟨memLp_one_iff_integrable.mpr hf, h⟩⟩

private theorem young {f g : R3 → ℝ}
    (hf : Bound p f A) (hg : Bound q g B) (h : YoungTriple p q r) :
    (∀ᵐ x ∂volume, Integrable (fun y => f y * g (x - y))) ∧
    Bound r (fun x => ∫ y, f y * g (x - y)) (A * B) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  refine ⟨ae_convolution_exists L h hf.mem hg.mem, ?_⟩
  have hf' := hf.mem.eLpNorm_ne_top
  have hg' := hg.mem.eLpNorm_ne_top
  refine ⟨memLp_convolution L h hf.mem hg.mem, (ENNReal.toReal_mono (by finiteness)
    (eLpNorm_convolution_le L h hf.mem.aestronglyMeasurable hg.mem.aestronglyMeasurable)).trans ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm, ContinuousLinearMap.opNorm_mul,
    one_mul]
  exact mul_le_mul hf.le hg.le ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hf.le)

end Bound

/-- Compatible weights for the tame estimate. Same exponential, possibly
lower polynomial order for one input. -/
structure Tame (v w : Weight) : Prop where
  lower : 2 ≤ v.order
  order : v.order ≤ w.order
  same : expPart v = expPart w

variable {v w : Weight}

namespace Tame

theorem refl (hw : 2 ≤ w.order) : Tame w w := ⟨hw, le_rfl, rfl⟩

variable (h : Tame v w)
include h

theorem two : 2 ≤ w.order := h.lower.trans h.order

theorem le : v ≤ w := by
  simpa only [expPart_up] using Weight.up_mono h.order h.same.le

end Tame

/-- Output weight split into high × low + low × high. -/
structure Pair (a b : R3 → ℝ) (C : ℝ) : Prop where
  meas : Measurable a
  even : ∀ ξ, a (-ξ) = a ξ
  even_low : ∀ ξ, b (-ξ) = b ξ
  nonneg : 0 ≤ C
  split : ∀ ξ η, ‖a (ξ + η)‖ ≤ C * (‖a ξ‖ * ‖b η‖ + ‖b ξ‖ * ‖a η‖)

theorem Pair.weight (w : Weight) : Pair w (expPart w) (2 ^ w.order) := by
  refine ⟨w.continuous.measurable, w.neg, (expPart w).neg, by positivity, fun ξ η => ?_⟩
  simp only [Real.norm_of_nonneg (Weight.pos _ _).le]
  exact weight_add_le w ξ η
    (le_add_of_nonneg_right (mul_nonneg (Weight.pos ..).le (w.pos _).le))
    (le_add_of_nonneg_left (mul_nonneg (w.pos _).le (Weight.pos ..).le))

variable [NormedSpace ℝ E]

/-- An Lᵖ bound with frequency weight. -/
abbrev Weighs (a : R3 → ℝ) (p : ENNReal) (f : HartleySpace w E) (A : ℝ) :=
  Bound p (fun ξ => a ξ • f.hartleyTransform ξ) A

theorem high (f : HartleySpace w E) : Weighs w 2 f ‖f‖ :=
  Bound.congr ⟨Lp.memLp _, (norm_coeff f).le⟩ (coeff_ae f)

theorem low (h : Tame v w) (f : HartleySpace w E) :
    Weighs (expPart w) 1 f (embedConstant * ‖toWeight v f‖) := by
  obtain ⟨hi, he⟩ := L1_control (toWeight v f) (g := fun ξ => expPart w ξ • f.hartleyTransform ξ)
    ((expPart w).continuous.aestronglyMeasurable.smul (Lp.memLp f.hartleyTransform).aestronglyMeasurable) (fun ξ => by
      rw [hartleyTransform_toWeight h.le, norm_weight, ← mul_assoc, weight_eq v ξ, h.same]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Weight.le_def.mp (Weight.polynomial_mono h.lower) ξ) (Weight.pos ..).le) (norm_nonneg _))
  exact (Bound.one hi).mpr he

theorem wiener (hw : 2 ≤ w.order) (f : HartleySpace w E) {A : ℝ} :
    Weighs (fun _ => 1) 1 f A ↔ f.hartL1 ≤ A := by
  simp only [Weighs, one_smul]
  exact Bound.one (integrable_hartleyTransform hw f)

/-- Tame product constant before accounting for parity split. -/
def K (n : ℕ) := 2 ^ n * embedConstant

theorem K_nn (n : ℕ) : 0 ≤ K n := mul_nonneg (by positivity) embedConstant_nonneg

variable {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) (f : HartleySpace w E) (g : HartleySpace w F)

/-- Frequency convolution. -/
def raw : R3 → G := convolution f.hartleyTransform g.hartleyTransform L volume

theorem raw_integrable (hw : 2 ≤ w.order) : Integrable (raw L f g) :=
  (integrable_hartleyTransform hw f).integrable_convolution L (integrable_hartleyTransform hw g)

/-- Majorize weighted convolution by a sum of high×low and low×high
convolutions of amplitudes, each estimated by Young. -/
theorem Pair.raw_bound {a b : R3 → ℝ} {C A A' B B' : ℝ} {p : ENNReal}
    {f : HartleySpace w E} {g : HartleySpace w F} (hw : 2 ≤ w.order) (h : Pair a b C) (hp : 1 ≤ p)
    (hf : Weighs a p f A) (hf' : Weighs b 1 f B)
    (hg : Weighs a p g A') (hg' : Weighs b 1 g B') :
    Bound p (fun x => a x • raw L f g x) (C * ‖L‖ * (A * B' + B * A')) := by
  obtain ⟨h1, h1'⟩ := hf.norm.young hg'.norm (.symm (.one hp))
  obtain ⟨h2, h2'⟩ := hf'.norm.young hg.norm (.one hp)
  refine ((h1'.add h2' hp).mul (mul_nonneg h.nonneg (norm_nonneg L))).mono
    (h.meas.aestronglyMeasurable.smul (raw_integrable L f g hw).1) ?_
  filter_upwards [h1, h2] with x h1 h2
  refine le_trans ?_ (le_abs_self _)
  rw [raw, convolution_def, ← integral_smul, Pi.add_apply, ← integral_add h1 h2,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h1.add h2).const_mul _) (Eventually.of_forall fun y => ?_)
  simp only [norm_smul]
  have hh := h.split y (x - y)
  rw [add_sub_cancel] at hh
  refine (mul_le_mul hh (L.le_opNorm₂ ..) (norm_nonneg _) ((norm_nonneg _).trans hh)).trans ?_
  exact le_of_eq (by ring)

/-- Frequency convolution as a Sobolev field. -/
def conv : HartleySpace w G := ofHart w (raw L f g)

theorem hart_conv (hw : 2 ≤ w.order) : HasHartleyTransform (conv L f g) (raw L f g) :=
  HasHartleyTransform.ofHart ((Pair.weight w).raw_bound L hw one_le_two
    (high f) (low (Tame.refl hw) f) (high g) (low (Tame.refl hw) g)).mem

/-- Frequency support in a ball. -/
def Band (R : ℝ) (f : HartleySpace w E) : Prop := ∀ᵐ x ∂volume, R < ‖x‖ → f.hartleyTransform x = 0

namespace Band
variable {R S : ℝ} {f f' : HartleySpace w E} {g : HartleySpace w F}

theorem of_hart {h : R3 → E} (hf : HasHartleyTransform f h)
    (hb : ∀ᵐ x ∂volume, R < ‖x‖ → h x = 0) : Band R f := by
  filter_upwards [hf.ae, hb] with x e hx hR using e.trans (hx hR)

theorem add (hf : Band R f) (hg : Band R f') : Band R (f + f') := by
  refine of_hart (f.hasHart.add f'.hasHart) ?_
  filter_upwards [hf, hg] with x h h' hR
  rw [h hR, h' hR, zero_add]

theorem smul (hf : Band R f) (c : ℝ) : Band R (c • f) := by
  refine of_hart (f.hasHart.smul c) ?_
  filter_upwards [hf] with x h hR
  rw [h hR, smul_zero]

theorem reflect (hf : Band R f) : Band R (reflect f) := by
  refine of_hart f.hasHart.reflect ?_
  filter_upwards [aeNeg hf] with x h hR
  exact h (by rwa [norm_neg])

theorem conv (hw : 2 ≤ w.order) (hf : Band R f) (hg : Band S g) :
    Band (R + S) (conv L f g) := by
  refine of_hart (hart_conv L f g hw) (Eventually.of_forall fun x hx => ?_)
  rw [raw, convolution_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf, (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hg]
    with y h h'
  change L _ _ = 0
  by_cases hy : R < ‖y‖
  · rw [h hy, map_zero]
    rfl
  · have : S < ‖x - y‖ := by
      by_contra! hn
      have ht := norm_add_le y (x - y)
      rw [add_sub_cancel] at ht
      exact hx.not_ge (ht.trans (add_le_add (le_of_not_gt hy) hn))
    rw [h' this, map_zero]

end Band

/-! ## Physical side

If the second field is even or odd, the frequency convolution corresponds
to a product in physical space (with reflection on the first field in
the odd case). Indeed, after Fubini the inner integral is given by a
frequency shift on the second field, which on the physical side only
mixes values at `x` and `-x`; by parity it simplifies to multiplication
by a Hartley kernel.
-/

variable {ε : ℝ}

theorem phase (hε : ε = 1 ∨ ε = -1) (x η : R3) :
    Shift.c (-η) x - Shift.s (-η) x * ε = cas (ε • x) η := by
  unfold Shift.c Shift.s cas
  rcases hε with rfl | rfl <;> simp [sub_eq_add_neg]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem parity_integral (hw : 2 ≤ w.order) (hε : ε = 1 ∨ ε = -1) (x η : R3)
    (hg : g (-x) = ε • g x) :
    hartleyIntegral (fun ξ => g.hartleyTransform (ξ - η)) x = cas (ε • x) η • g x := by
  have hi := integrable_hartleyTransform hw g
  simp only [sub_eq_add_neg]
  rw [Shift.integral_shift _ hi, integral_eq hi, hg, smul_smul, ← sub_smul, phase hε]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem eval_conv (hw : 2 ≤ w.order) (x : R3) :
    conv L f g x = ∫ η, ∫ ξ, cas x ξ • L (f.hartleyTransform η) (g.hartleyTransform (ξ - η)) := by
  have hi := (integrable_hartleyTransform hw f).convolution_integrand L
    (integrable_hartleyTransform hw g)
  rw [← integral_eq (integrable_hartleyTransform hw (conv L f g)), hartleyIntegral]
  trans ∫ ξ, ∫ η, cas x ξ • L (f.hartleyTransform η) (g.hartleyTransform (ξ - η))
  · refine integral_congr_ae ?_
    filter_upwards [(hart_conv L f g hw).ae] with ξ e
    rw [e, raw, convolution_def, integral_smul]
  · exact integral_integral_swap (hi.bdd_smul 2
      ((continuous_cas x).comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun _ => cas_le ..))

theorem conv_apply (hw : 2 ≤ w.order) (hε : ε = 1 ∨ ε = -1) (x : R3)
    (hg : g (-x) = ε • g x) :
    conv L f g x = L (f (ε • x)) (g x) := by
  rw [eval_conv L f g hw]
  trans hartleyIntegral (fun η => L.flip (g x) (f.hartleyTransform η)) (ε • x)
  · refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    refine (hartleyIntegral_map (L (f.hartleyTransform η))
      ((integrable_hartleyTransform hw g).comp_sub_right η) x).trans ?_
    rw [parity_integral g hw hε x η hg, map_smul]
    rfl
  · rw [hartleyIntegral_map _ (integrable_hartleyTransform hw f),
      integral_eq (integrable_hartleyTransform hw f)]
    rfl

end Product

end

/-! ## The product via convolution -/

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {v w : Weight}

theorem weight_self (f : HartleySpace w E) : toWeight w f = f :=
  hartleyTransform_injective (hartleyTransform_toWeight le_rfl f)

namespace Product

/-! ## The L¹ norm in frequency space -/

theorem L1_nn (f : HartleySpace w E) : 0 ≤ f.hartL1 := integral_nonneg fun _ => norm_nonneg _

theorem L1_add (hw : 2 ≤ w.order) (f g : HartleySpace w E) :
    (f + g).hartL1 ≤ f.hartL1 + g.hartL1 := by
  unfold hartL1
  rw [← integral_add (integrable_hartleyTransform hw f).norm (integrable_hartleyTransform hw g).norm]
  refine integral_mono_ae (integrable_hartleyTransform hw _).norm
    ((integrable_hartleyTransform hw f).norm.add (integrable_hartleyTransform hw g).norm) ?_
  filter_upwards [(f.hasHart.add g.hasHart).ae] with ξ e
  rw [e]
  exact norm_add_le ..

theorem L1_smul (c : ℝ) (f : HartleySpace w E) : (c • f).hartL1 = ‖c‖ * f.hartL1 := by
  unfold hartL1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(f.hasHart.smul c).ae] with ξ e
  rw [e, norm_smul]

theorem L1_reflect (f : HartleySpace w E) : (reflect f).hartL1 = f.hartL1 :=
  (integral_congr_ae (f.hasHart.reflect.ae.mono fun _ e => congrArg norm e)).trans
    (integral_neg_eq_self (fun ξ => ‖f.hartleyTransform ξ‖) volume)

/-! ## Parity projections -/

/-- Parity projection (for `ε = ±1`). -/
def part (ε : ℝ) (f : HartleySpace w E) := (2 : ℝ)⁻¹ • (f + ε • reflect f)

variable {ε : ℝ}

theorem parts (f : HartleySpace w E) : part 1 f + part (-1) f = f := by
  rw [part, part, ← smul_add, add_add_add_comm, neg_smul, add_neg_cancel, add_zero,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem sign_sq (h : ε = 1 ∨ ε = -1) : ε * ε = 1 := by rcases h with rfl | rfl <;> simp

theorem part_parity [FiniteDimensional ℝ E]
    (hw : 2 ≤ w.order) (h : ε = 1 ∨ ε = -1) (f : HartleySpace w E) (x : R3) :
    part ε f (-x) = ε • part ε f x := by
  simp only [part, HartleySpace.smul_apply hw,
    HartleySpace.add_apply hw, HartleySpace.reflect_apply hw, neg_neg]
  rw [smul_comm ε (2 : ℝ)⁻¹, smul_add ε, smul_smul ε, sign_sq h, one_smul, add_comm]

variable {a b : R3 → ℝ} {C A A' B B' : ℝ} {p : ENNReal}

namespace Weighs

variable {f g : HartleySpace w E}

theorem add (hf : Weighs a p f A) (hg : Weighs a p g B) (hp : 1 ≤ p) :
    Weighs a p (f + g) (A + B) := by
  refine (Bound.add hf hg hp).congr ?_
  filter_upwards [(f.hasHart.add g.hasHart).ae] with ξ e
  rw [Pi.add_apply, e, smul_add]

theorem smul (hf : Weighs a p f A) (c : ℝ) :
    Weighs a p (c • f) (‖c‖ * A) := by
  refine (Bound.smul hf c).congr ?_
  filter_upwards [(f.hasHart.smul c).ae] with ξ e
  rw [Pi.smul_apply, e, smul_comm]

theorem reflect (hf : Weighs a p f A) (h : ∀ ξ, a (-ξ) = a ξ) :
    Weighs a p (HartleySpace.reflect f) A := by
  refine (hf.comp (Measure.measurePreserving_neg volume)).congr ?_
  filter_upwards [f.hasHart.reflect.ae] with ξ e
  rw [e, h]

theorem part (hf : Weighs a p f A) (hp : 1 ≤ p) (h : ∀ ξ, a (-ξ) = a ξ)
    (he : ε = 1 ∨ ε = -1) : Weighs a p (Product.part ε f) A := by
  have hh := (hf.add ((hf.reflect h).smul ε) hp).smul (2 : ℝ)⁻¹
  have : ‖ε‖ = 1 := by rcases he with rfl | rfl <;> simp
  rw [this, one_mul, ← two_mul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)] at hh
  exact hh

end Weighs

theorem Band.part {R : ℝ} {f : HartleySpace w E} (hf : Band R f) (ε : ℝ) : Band R (part ε f) :=
  (hf.add (hf.reflect.smul _)).smul _

/-! ## The product -/

variable (L : E →L[ℝ] F →L[ℝ] G) (f : HartleySpace w E) (g : HartleySpace w F)

/-- Product as the sum of two convolutions. -/
def op : HartleySpace w G := conv L f (part 1 g) + conv L (reflect f) (part (-1) g)

theorem op_apply [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (hw : 2 ≤ w.order) (x : R3) :
    op L f g x = L (f x) (g x) := by
  rw [op, HartleySpace.add_apply hw,
    conv_apply L _ _ hw (.inl rfl) x (part_parity hw (.inl rfl) g x),
    conv_apply L _ _ hw (.inr rfl) x (part_parity hw (.inr rfl) g x),
    HartleySpace.reflect_apply hw, neg_smul, neg_neg,
      one_smul, ← map_add, ← HartleySpace.add_apply hw, parts]

theorem Band.op (hw : 2 ≤ w.order) {R S : ℝ} (hf : Band R f) (hg : Band S g) :
    Band (R + S) (op L f g) :=
  (hf.conv L hw (hg.part _)).add (hf.reflect.conv L hw (hg.part _))

section
variable {f : HartleySpace w E} {g : HartleySpace w F}
  (hw : 2 ≤ w.order) (h : Pair a b C) (hp : 1 ≤ p)
  (hf : Weighs a p f A) (hf' : Weighs b 1 f B)
  (hg : Weighs a p g A') (hg' : Weighs b 1 g B')
include hw h hp hf hf' hg hg'

theorem Pair.conv_bound :
    Weighs a p (conv L f g) (C * ‖L‖ * (A * B' + B * A')) :=
  (h.raw_bound L hw hp hf hf' hg hg').congr
    ((hart_conv L f g hw).ae.symm.mono fun _ e => congrArg (_ • ·) e)

/-- General weighted product estimate by parity decomposition. -/
theorem Pair.op_bound :
    Weighs a p (op L f g) (2 * C * ‖L‖ * (A * B' + B * A')) := by
  rw [mul_assoc 2, mul_assoc 2, two_mul]
  exact (h.conv_bound L hw hp hf hf'
    (hg.part hp h.even (.inl rfl)) (hg'.part le_rfl h.even_low (.inl rfl))).add
    (h.conv_bound L hw hp (hf.reflect h.even) (hf'.reflect h.even_low)
      (hg.part hp h.even (.inr rfl)) (hg'.part le_rfl h.even_low (.inr rfl))) hp

end

theorem op_L1 (hw : 2 ≤ w.order) :
    (op L f g).hartL1 ≤ 2 * ‖L‖ * f.hartL1 * g.hartL1 := by
  have h : Pair (fun _ => 1) (fun _ => 1) (1 / 2) :=
    ⟨measurable_const, fun _ => rfl, fun _ => rfl, by positivity, by intros; norm_num⟩
  have hf := (wiener hw f).mpr le_rfl
  have hg := (wiener hw g).mpr le_rfl
  exact ((wiener hw _).mp (h.op_bound L hw le_rfl hf hf hg hg)).trans_eq (by ring)

theorem op_bound (h : Tame v w) :
    ‖op L f g‖ ≤ 2 * K w.order * ‖L‖ *
      (‖f‖ * ‖toWeight v g‖ + ‖toWeight v f‖ * ‖g‖) := by
  rw [(op L f g).hasHart.norm_eq]
  exact ((Pair.weight w).op_bound L h.two one_le_two
    (high f) (low h f) (high g) (low h g)).le.trans_eq (by unfold K; ring)

theorem op_bound' (hw : 2 ≤ w.order) :
    ‖op L f g‖ ≤ (2 * K w.order * ‖L‖ * 2) * ‖f‖ * ‖g‖ := by
  have h := op_bound L f g (Tame.refl hw)
  rwa [weight_self, weight_self, ← two_mul, ← mul_assoc, ← mul_assoc] at h

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

def opLinear (hw : 2 ≤ w.order) : HartleySpace w E →ₗ[ℝ] HartleySpace w F →ₗ[ℝ] HartleySpace w G := by
  refine LinearMap.mk₂ ℝ (op L) ?_ ?_ ?_ ?_ <;>
    refine fun _ _ _ => HartleySpace.ext (fun x => ?_) <;>
    simp only [op_apply L _ _ hw, HartleySpace.add_apply hw,
      HartleySpace.smul_apply hw, map_add, map_smul] <;> rfl

theorem bilinear_eq (hw : 2 ≤ w.order) : bilinear L f g = op L f g := by
  have h : ∀ f g, (bilinear (w := w) L f g : R3 → G) =ᵐ[volume] fun x => L (f x) (g x) :=
    realizeFrom (bilinear L) rfl
      ((opLinear L hw).mkContinuous₂ _ (fun f g => op_bound' L f g hw))
      (fun f g => Eventually.of_forall (op_apply L f g hw))
  exact HartleySpace.ext_ae ((h f g).trans (Eventually.of_forall fun x => (op_apply L f g hw x).symm))

end Product

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

section
open Product

theorem bilinear_apply (hw : 2 ≤ w.order) (L : E →L[ℝ] F →L[ℝ] G)
    (f : HartleySpace w E) (g : HartleySpace w F) (x : R3) :
    bilinear L f g x = L (f x) (g x) := by
  rw [bilinear_eq L f g hw]
  exact op_apply L f g hw x

/-- Wiener norm estimate. -/
theorem hartL1_bilinear (hw : 2 ≤ w.order) (L : E →L[ℝ] F →L[ℝ] G)
    (f : HartleySpace w E) (g : HartleySpace w F) :
    (bilinear L f g).hartL1 ≤ 2 * ‖L‖ * f.hartL1 * g.hartL1 := by
  rw [bilinear_eq L f g hw]
  exact op_L1 L f g hw

/-- Frequency supports add (ball version). -/
theorem hart_bilinear_ball (L : E →L[ℝ] F →L[ℝ] G) (hw : 2 ≤ w.order)
    {R S : ℝ} {f : HartleySpace w E} {g : HartleySpace w F} (hf : Band R f) (hg : Band S g) :
    Band (R + S) (bilinear L f g) := by
  rw [bilinear_eq L f g hw]
  exact Band.op L f g hw hf hg

/-- Tame estimate; constant uniform in the Gevrey weight and targets. -/
theorem bilinear_bound (h : Tame v w) (L : E →L[ℝ] F →L[ℝ] G)
    (f : HartleySpace w E) (g : HartleySpace w F) :
    ‖bilinear L f g‖ ≤ 2 * K w.order * ‖L‖ *
      (‖f‖ * ‖toWeight v g‖ + ‖toWeight v f‖ * ‖g‖) := by
  rw [bilinear_eq L f g h.two]
  exact op_bound L f g h

end

/-! ## Outer product -/

variable {𝕜 : Type} [RCLike 𝕜]

variable (𝕜) in
theorem outer_eq : HartleySpace.outer (𝕜 := 𝕜) (w := w) =
    bilinear ((outerCLM 𝕜).bilinearRestrictScalars ℝ) := rfl

variable (hw : 2 ≤ w.order)
include hw

theorem outer_apply (f g : HartleySpace w (V 3 𝕜)) (x : R3) :
    HartleySpace.outer f g x = VectorCalculus.outer (f x) (g x) := by
  rw [outer_eq]
  exact bilinear_apply hw ((outerCLM 𝕜).bilinearRestrictScalars ℝ) f g x

theorem outer_smul_left (c : 𝕜) (f g : HartleySpace w (V 3 𝕜)) :
    HartleySpace.outer (c • f) g = c • HartleySpace.outer f g :=
  HartleySpace.ext fun x => by
    rw [outer_apply hw, smul_apply hw, smul_apply hw, outer_apply hw]
    exact map_smul ((outerCLM 𝕜).flip (g x)) c (f x)

theorem outer_smul_right (c : 𝕜) (f g : HartleySpace w (V 3 𝕜)) :
    HartleySpace.outer f (c • g) = c • HartleySpace.outer f g :=
  HartleySpace.ext fun x => by
    rw [outer_apply hw, smul_apply hw, smul_apply hw, outer_apply hw]
    exact map_smul (outerCLM 𝕜 (f x)) c (g x)

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
