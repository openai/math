module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
public import Mathlib.Probability.Kernel.CondDistrib
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereCasimir
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

/-!
# Scalar quartet calculus for the device formula (V K6)

We work in spatial dimension three with ordered pairs of frequencies on
the unit sphere and the sum and difference channels (sign s). Pair
momentum `w = -d-sd'` has density `m(w) = 2π/|w|` on the ball of radius 2
(area inputs). We prove this using polar integration, height projection
and rotations. The quartet measure `Channel.quart` is from `m²` and two
independent conditional samples at w (no fiber parameterization needed).

* `Channel.dens`, `Channel.cross`: the pair-pair pairing in frequency
  space from the quartet integral.
* `Spec`, `Resolvent`: spectral limits including near zeros of
  the Helmholtz symbol.
* `Channel.scalar_device`: the scalar scattering law once
  pair spectra and physical convergence hypotheses hold.
* `Closing`, `Matched`: bookkeeping of integrals in the law.
* `beam`, `Channel.Emit`: pair synthesis.
* `Channel.patch_le`, `Channel.patch_lower`: mass inequalities via
  Plancherel.

## Pairs and channels
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section
open HasIntegral.Extensions
open scoped Price
open Filter Set _root_.MeasureTheory ProbabilityTheory
open scoped ENNReal Accelerate
open scoped Real

abbrev Dir := ↥(shell 3)
abbrev Pair := Dir × Dir
abbrev Quad := X 3 × Pair × Pair

set_option backward.isDefEq.respectTransparency.types false in
/-- Sum or difference channel. -/
inductive Channel
  | plus
  | minus
  deriving DecidableEq, Fintype

namespace Channel

def sign : Channel → ℝ
  | plus => 1
  | minus => -1

/-- Temporal harmonic. -/
def k : Channel → ℤ
  | plus => 2
  | minus => 0

/-- Multiplicity for a real integral: conjugate harmonic counted too. -/
def mult : Channel → ℝ
  | plus => 2
  | minus => 1

variable (s : Channel)

def mom (p : Pair) : X 3 := -(p.1.val + s.sign • p.2.val)

def denom (w : X 3) : ℝ := len w ^ 2 - (s.k : ℝ) ^ 2

@[fun_prop] lemma continuous_mom : Continuous s.mom := by unfold mom; fun_prop
@[fun_prop] lemma continuous_denom : Continuous s.denom := by unfold denom; fun_prop

end Channel

def sep (p : Pair) : ℝ := len (p.1.val - p.2.val)

lemma len_dir (d : Dir) : len d.val = 1 := len_of_mem_shell d.property

namespace Channel
variable (s : Channel)

lemma len_mom_sq (p : Pair) : len (s.mom p) ^ 2 = 2 + 2 * ((s.sign • p.1.val) ⬝ᵥ p.2.val) := by
  have e (d : Dir) : d.val ⬝ᵥ d.val = 1 := by rw [← len_sq_dot, len_dir, one_pow]
  simp only [mom, len_neg, len_sq_dot, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, e, dotProduct_comm p.2.val p.1.val]
  cases s <;> simp only [sign] <;> ring

lemma len_mom_minus (p : Pair) : len (minus.mom p) = sep p := by
  rw [mom, len_neg, sign, neg_one_smul, sep, sub_eq_add_neg]

lemma denom_mom (p : Pair) : s.denom (s.mom p) = -s.sign * sep p ^ 2 := by
  rw [← len_mom_minus, denom, len_mom_sq, len_mom_sq]
  simp only [smul_dotProduct, smul_eq_mul]
  cases s <;> simp only [sign, k] <;> push_cast <;> ring

end Channel

/-! ## Direction measure -/

def solid : Measure Dir := Measure.comap Subtype.val (area 3)

instance : IsFiniteMeasure solid := by unfold solid; infer_instance

lemma solid_val : MeasurePreserving Subtype.val solid (area 3) := by
  simpa [solid, Measure.restrict_eq_self_of_ae_mem (ae_area 3)] using
    (measurePreserving_subtype_coe (μa := area 3) (isCompact_shell 3).measurableSet)

instance : Nonempty Dir := ⟨axis (X 3) 0, len_axis _⟩

instance : CompactSpace Dir := isCompact_iff_compactSpace.mp (isCompact_shell 3)

def board : Measure Pair := solid.prod solid

instance : IsFiniteMeasure board := by unfold board; infer_instance

/-! ## Momentum distribution -/

namespace Channel

private lemma radius_change (g : ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioo (-1 : ℝ) 1, g (Real.sqrt (2 + 2 * z)) =
      ∫⁻ r in Ioo (0 : ℝ) 2, ENNReal.ofReal r * g r := by
  let f (r : ℝ) := (r^2-2)/2
  have im : f '' Ioo 0 2 = Ioo (-1) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; unfold f; price
    · intro hy
      let x := Real.sqrt (2 + 2*y)
      have hx : 0 < x := Real.sqrt_pos_of_pos (by price)
      have e : x^2 = 2 + 2*y := Real.sq_sqrt (by price)
      exact ⟨x, by price, by unfold f; price⟩
  have hm : MonotoneOn f (Ioo 0 2) := by intro x hx y hy h; unfold f; price
  have hd (x) (_ : x ∈ Ioo 0 2) : HasDerivWithinAt f x (Ioo 0 2) x := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [f] using (((hasDerivAt_id' x).pow 2).sub_const 2).div_const 2
  rw [← im, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hd hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [show 2+2*f r = r^2 by unfold f; ring, Real.sqrt_sq hr.1.le]

variable (s : Channel)

lemma radius_lintegral (d : Dir) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ e, g (len (s.mom (d, e))) ∂solid =
      ∫⁻ r in Ioo (0 : ℝ) 2, ENNReal.ofReal (2*π*r) * g r := by
  have hm : s.sign • d.val ∈ shell 3 := by
    rw [mem_shell, len_smul, len_dir]
    cases s <;> simp [sign]
  have eq (e : Dir) :
      len (s.mom (d, e)) = Real.sqrt (2 + 2 * ((s.sign • d.val) ⬝ᵥ e.val)) := by
    rw [← Real.sqrt_sq (len_nonneg _), len_mom_sq]
  simp_rw [eq]
  have h := ((measurePreserving_height hm).comp solid_val).lintegral_comp
    (f := fun z => g (Real.sqrt (2 + 2*z))) (by fun_prop)
  refine h.trans ?_
  rw [lintegral_smul_measure, radius_change, smul_eq_mul, ← lintegral_const_mul _ (by fun_prop)]
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*π), mul_assoc]

private lemma rotate_lintegral {f : X 3 → ℝ≥0∞} (hf : Measurable f)
    {q : X 4} (hq : q ∈ shell 4) :
    ∫⁻ p, f (Spin.act q (s.mom p)) ∂board = ∫⁻ p, f (s.mom p) ∂board := by
  let A := Spin.actL q
  simp_rw [show Spin.act q = A from rfl, mom, map_neg, map_add, map_smul]
  have h1 := solid_val
  have h2 := (area_preserving A (Spin.len_act_of_mem hq)).comp solid_val
  have hm : Measurable (fun p : X 3 × X 3 => f (-(p.1 + s.sign • p.2))) := by fun_prop
  exact ((h2.prod h2).lintegral_comp hm).trans ((h1.prod h1).lintegral_comp hm).symm

private lemma spin_lintegral {f : X 3 → ℝ≥0∞} (hf : Measurable f) (w : X 3) :
    ∫⁻ q, f (Spin.act q w) ∂areaProb 4 = ∫⁻ d, f (len w • d) ∂areaProb 3 := by
  change ∫⁻ q, f (Spin.actL q w) ∂_ = _
  by_cases hw : w = 0
  · simp [hw]
  have h := Spin.lintegral_act (ang_mem hw)
    (f := fun d => f (len w • d)) (by fun_prop)
  change ∫⁻ q, f (len w • Spin.actL q (ang w)) ∂_ = _ at h
  simpa only [← map_smul, len_smul_ang] using h

lemma annular {f : X 3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f (s.mom p) ∂board =
      ∫⁻ r in Ioo (0 : ℝ) 2, ENNReal.ofReal (2*π*r) * ∫⁻ d, f (r • d) ∂area 3 := by
  let g (r : ℝ) := ∫⁻ d, f (r • d) ∂areaProb 3
  have hg : Measurable g := by unfold g; fun_prop
  calc
    _ = ∫⁻ q, ∫⁻ p, f (Spin.act q (s.mom p)) ∂board ∂areaProb 4 := by
      rw [lintegral_congr_ae ((ae_areaProb 4).mono fun _ h => s.rotate_lintegral hf h)]
      simp
    _ = ∫⁻ p, g (len (s.mom p)) ∂board := by
      rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
      simp_rw [spin_lintegral hf]; rfl
    _ = _ := by
      rw [board, lintegral_prod _ (by fun_prop)]
      simp_rw [s.radius_lintegral _ hg, lintegral_const]
      rw [mul_comm, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun r => ?_
      have hmass : solid univ = area 3 univ :=
        solid_val.measure_preimage MeasurableSet.univ.nullMeasurableSet
      dsimp only [g]
      rw [mul_left_comm, hmass, areaProb, lintegral_smul_measure, smul_eq_mul, ← mul_assoc (area 3 univ),
        ENNReal.mul_inv_cancel (area_univ_pos (by decide)).ne' (measure_ne_top _ _), one_mul]

end Channel

/-- Pair density. -/
def mass (w : X 3) : ℝ := if len w < 2 then 2*π / len w else 0

@[fun_prop] lemma measurable_mass : Measurable mass := by
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

lemma mass_nonneg (w) : 0 ≤ mass w := by unfold mass; split <;> positivity

private lemma mass_radial {r} (hr : 0 < r) {d} (hd : d ∈ shell 3) :
    mass (r • d) = if r < 2 then 2*π/r else 0 := by
  rw [mass, len_smul, abs_of_pos hr, len_of_mem_shell hd, mul_one]

def bed : Measure (X 3) := volume.withDensity fun w => ENNReal.ofReal (mass w)
def bedSq : Measure (X 3) := bed.withDensity fun w => ENNReal.ofReal (mass w)

lemma lintegral_bed {f : X 3 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂bed =
      ∫⁻ r in Ioo (0 : ℝ) 2, ENNReal.ofReal (2*π*r) * ∫⁻ d, f (r • d) ∂area 3 := by
  rw [bed, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by decide) (by fun_prop)]
  rw [← Ioi_inter_Iio, inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
    ← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, show 3 - 1 = 2 from rfl]
  rw [lintegral_congr_ae ((ae_area 3).mono fun d hd =>
      show _ = ENNReal.ofReal (if r < 2 then 2*π/r else 0) * _ by rw [mass_radial hr hd]),
    lintegral_const_mul _ (by fun_prop), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  by_cases h : r < 2
  · rw [ite_eq_left h, indicator_of_mem (mem_Iio.mpr h), show r^2*(2*π/r) = 2*π*r by field_simp]
  · simp [h]

lemma Channel.preserving (s : Channel) : MeasurePreserving s.mom board bed := by
  refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf (by fun_prop), s.annular hf, lintegral_bed hf]

instance : IsFiniteMeasure bed := by rw [← Channel.plus.preserving.map_eq]; infer_instance

instance : IsFiniteMeasure bedSq := by
  constructor
  rw [bedSq, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_bed (by fun_prop)]
  have e (r) (hr : r ∈ Ioo (0 : ℝ) 2) :
      ENNReal.ofReal (2*π*r) * (∫⁻ d, ENNReal.ofReal (mass (r • d)) ∂area 3) =
      ENNReal.ofReal ((2*π)^2) * area 3 univ := by
    have h0 := hr.1
    rw [lintegral_congr_ae ((ae_area 3).mono fun _ hd =>
        congrArg _ (mass_radial h0 hd)), lintegral_const, ite_eq_left hr.2, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), show 2*π*r*(2*π/r) = (2*π)^2 by field_simp]
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono e), lintegral_const]
  finiteness

lemma ae_bed_iff {p : X 3 → Prop} :
    (∀ᵐ w ∂bed, p w) ↔ ∀ᵐ w ∂volume, 0 < mass w → p w := by
  simp [bed, ae_withDensity_iff (measurable_mass.ennreal_ofReal)]

lemma ae_bedSq : ae bedSq ≤ ae bed := (withDensity_absolutelyContinuous _ _).ae_le

lemma mass_radius {w} (h : 0 < mass w) : len w ∈ Ioo 0 2 := by
  unfold mass at h; split at h <;> price [len_nonneg w]

section Weight
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X 3 → E} {x : E}

private lemma liftWeight {μ : Measure (X 3)}
    (h : HasIntegral (μ.withDensity fun w => ENNReal.ofReal (mass w)) f x) :
    HasIntegral μ (fun w => mass w • f w) x := by
  obtain ⟨hi, he⟩ := h
  have hm := measurable_mass.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  simp only [ENNReal.toReal_ofReal (mass_nonneg _)] at hi he
  exact ⟨hi, he⟩

lemma readBed (h : HasIntegral bed f x) :
    HasIntegral volume (fun w => mass w • f w) x := liftWeight h

lemma readBedSq (h : HasIntegral bedSq f x) :
    HasIntegral volume (fun w => (mass w)^2 • f w) x := by
  simpa only [sq, smul_smul] using readBed (liftWeight h)

end Weight

lemma memLp_mass : MemLp mass 2 := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  simpa using (readBedSq (.const (μ := bedSq) (1 : ℝ))).int

/-! ## Disintegration -/

abbrev Quad.w (q : Quad) : X 3 := q.1
abbrev Quad.l (q : Quad) : Pair := q.2.1
abbrev Quad.r (q : Quad) : Pair := q.2.2

def Quad.flip (q : Quad) : Quad := (q.w, q.r, q.l)

namespace Channel
variable (s : Channel)

/-- Conditional on momentum. -/
def table : Kernel (X 3) Pair := condDistrib id s.mom board

instance : IsMarkovKernel s.table := by unfold table; infer_instance

lemma joint : bed ⊗ₘ s.table = board.map (fun p => (s.mom p, p)) := by
  rw [table, ← s.preserving.map_eq]
  exact compProd_map_condDistrib s.preserving.measurable.aemeasurable measurable_id.aemeasurable

lemma ae_table :
    ∀ᵐ w ∂bed, ∀ᵐ p ∂s.table w, s.mom p = w := by
  have h : ∀ᵐ q ∂bed ⊗ₘ s.table, s.mom q.2 = q.1 := by
    rw [s.joint, ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact Eventually.of_forall fun _ => rfl
  exact (Measure.ae_ae_of_ae_compProd h :)

/-- Quartet measure. -/
def quart : Measure Quad := bedSq ⊗ₘ (s.table ×ₖ s.table)

instance : IsFiniteMeasure s.quart := by unfold quart; infer_instance

structure Shell (q : Quad) : Prop where
  left : s.mom q.l = q.w
  right : s.mom q.r = q.w
  radius : len q.w ∈ Ioo 0 2

lemma ae_shell : ∀ᵐ q ∂s.quart, s.Shell q := by
  suffices h : ∀ᵐ q ∂s.quart,
      s.mom q.2.1 = q.1 ∧ s.mom q.2.2 = q.1 ∧ len q.1 ∈ Ioo 0 2 from
    h.mono fun _ e => ⟨e.1, e.2.1, e.2.2⟩
  refine Measure.ae_compProd_of_ae_ae
    ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
        (measurableSet_Ioo.preimage (by fun_prop)))) ?_
  apply ae_bedSq
  have h : ∀ᵐ w ∂bed, 0 < mass w := ae_bed_iff.mpr (Eventually.of_forall fun _ => id)
  filter_upwards [s.ae_table, h] with w he hw
  rw [Kernel.prod_apply]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with p hl hr
  exact ⟨hl, hr, mass_radius hw⟩

lemma flip_preserving : MeasurePreserving Quad.flip s.quart s.quart := by
  change MeasurePreserving (Prod.map id Prod.swap) _ _
  refine ⟨by fun_prop, ?_⟩
  rw [quart, ← Measure.compProd_map (by fun_prop)]
  congr 1
  ext w : 1
  rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply]
  exact Measure.measurePreserving_swap.map_eq

/-! ## Pair- and quartet-level integration identities -/

open scoped ComplexConjugate

private lemma iterated {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} {κ : Kernel α β} [SFinite μ] [IsSFiniteKernel κ]
    {f : α × β → E} {x} (h : HasIntegral (μ ⊗ₘ κ) f x) :
    HasIntegral μ (fun a => ∫ b, f (a, b) ∂(κ a)) x := by
  refine ⟨?_, (Measure.integral_compProd h.int).symm.trans h.eq⟩
  have hi := h.int
  rw [Measure.compProd] at hi
  simpa using hi.integral_compProd

private lemma condition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X 3 × Pair → E} (hf : Continuous f) {x}
    (h : HasIntegral board (fun p => f (s.mom p, p)) x) :
    HasIntegral bed (fun w => ∫ p, f (w, p) ∂s.table w) x := by
  apply iterated
  rw [s.joint]
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr h.int,
    (integral_map (by fun_prop) hf.aestronglyMeasurable).trans h.eq⟩

/-- Density with symbol. -/
def dens (f : Pair → ℂ) (w : X 3) : ℂ := mass w • ∫ p, f p ∂s.table w

variable {f g : Pair → ℂ} {k : X 3 → ℂ} {x : ℂ}

lemma measurable_dens (hf : Measurable f) : Measurable (s.dens f) :=
  measurable_mass.smul hf.stronglyMeasurable.integral_kernel.measurable

/-- Integrating a sesquilinear symbol against the quartet measure amounts
to integrating the product of its two densities, with the same multiplier k.
We state this as transport of `HasIntegral`, convenient with singular k. -/
lemma cross
    (h : HasIntegral s.quart (fun q => k q.w * (conj (f q.l) * g q.r)) x) :
    HasIntegral volume (fun w => k w * (conj (s.dens f w) * s.dens g w)) x := by
  refine (readBedSq (iterated h)).congr (Eventually.of_forall fun w => ?_)
  dsimp only [Quad.w, Quad.l, Quad.r]
  rw [Kernel.prod_apply, integral_const_mul, integral_prod_mul (fun p => conj (f p)) g]
  simp only [integral_conj, dens, Complex.real_smul, Complex.ofReal_pow,
    map_mul, Complex.conj_ofReal]
  ring

/-! ### Gains and division of densities -/

/-- Gain by a momentum weight. -/
structure Gain {E : Type*} [NormedAddCommGroup E]
    (H : X 3 → ℝ) (a : Pair → E) : Prop where
  cont : Continuous a
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖a p‖ ≤ C * |H (s.mom p)|

lemma gain_one {E : Type*} [NormedAddCommGroup E] {a : Pair → E}
    (ha : Continuous a) : s.Gain 1 a := by
  obtain ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  exact ⟨ha, |C|, abs_nonneg _, fun p => (h p trivial).trans (by simpa using le_abs_self C)⟩

lemma dens_bound {C : X 3 → ℝ} (h : ∀ p, ‖f p‖ ≤ C (s.mom p)) :
    ∀ᵐ w ∂volume, ‖s.dens f w‖ ≤ mass w * C w := by
  filter_upwards [ae_bed_iff.mp s.ae_table] with w hw
  rw [dens, norm_smul, Real.norm_of_nonneg (mass_nonneg w)]
  rcases (mass_nonneg w).eq_or_lt with h0 | hp
  · simp [← h0]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hm := (hw hp).mono fun p e => show ‖f p‖ ≤ C w from e ▸ h p
  simpa using norm_integral_le_of_norm_le_const hm

lemma Gain.mem {s : Channel} {D : X 3 → ℝ} (hf : s.Gain D f) (hD : Continuous D) :
    MemLp (fun w => s.dens f w / D w) 2 := by
  obtain ⟨hf, C, hC, h⟩ := hf
  have hm := s.measurable_dens hf.measurable
  refine (memLp_mass.mul_const C).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [s.dens_bound (C := fun w => C * |D w|) h] with w hw
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  price [mass_nonneg w]

end Channel

/-! ## Pair phases: Lipschitz gain in the minus channel -/

lemma sky_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 3 → E} (h : COn ⊤ f (shell 3)) :
    Continuous (fun d : Dir => f d.val) := h.continuousOn.domRestrict

lemma sky_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 3 → E} (h : COn ⊤ f (shell 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Pair, ‖f p.1 - f p.2‖ ≤ C * sep p := by
  have l : LocallyLipschitzOn (shell 3) f := by
    intro d hd
    obtain ⟨K, t, ht, k⟩ := ((h d hd).lower (show 1 ≤ (⊤ : ℕ∞) from le_top)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, k⟩
  obtain ⟨K, k⟩ := l.exists_lipschitzOnWith_of_compact (isCompact_shell 3)
  refine ⟨K, K.coe_nonneg, fun p => ?_⟩
  have e := k.dist_le_mul _ p.1.property _ p.2.property
  rw [dist_eq_norm, dist_eq_norm] at e
  exact e.trans (mul_le_mul_of_nonneg_left (norm_le_len _) K.coe_nonneg)

namespace Channel

variable (s : Channel)

/-- Pair phase (or more generally pair test), from a sky test. -/
def phase {E : Type*} [AddCommGroup E] [Module ℝ E] (y : X 3 → E) (p : Pair) : E :=
  y p.1.val + s.sign • y p.2.val

lemma phase_cont (s : Channel) {f} (h : COn ⊤ f (shell 3)) :
    Continuous (s.phase (E := ℝ) f) :=
  ((sky_cont h).comp continuous_fst).add
    ((continuous_const (y := s.sign)).smul ((sky_cont h).comp continuous_snd))

lemma minus_phase_gain {f} (h : COn ⊤ f (shell 3)) :
    minus.Gain len (minus.phase (E := ℝ) f) := by
  obtain ⟨C, hC, e⟩ := sky_lip h
  refine ⟨minus.phase_cont h, C, hC, fun p => ?_⟩
  rw [abs_of_nonneg (len_nonneg _), len_mom_minus, phase, sign, neg_one_smul]
  exact e p

lemma denom_minus : minus.denom = len * len := by
  funext w
  simp [denom, k, sq]

end Channel

/-! ## Fourier normalization and finite energy identities -/

open Torus
open scoped ComplexConjugate Topology

abbrev Profile3 := X 3 → ℂ

def factor : ℝ := (2 * π)^3

lemma factor_pos : 0 < factor := by unfold factor; positivity

/-- Function together with normalized spectral density (we only use
densities in both L¹ and L²). -/
structure Spec (f F : Profile3) : Prop where
  mem : MemLp F 2
  repr (x : X 3) : HasIntegral volume (fun w => wave w x * F w) (f x)

def energy (f : Profile3) : ℝ := ∫ x, ‖f x‖ ^ 2

variable {f g F G : Profile3}

private lemma sq_int (hf : MemLp f 2) : Integrable (fun x => ‖f x‖ ^ 2) :=
  hf.norm.integrable_sq

lemma prod_int (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => conj (f x) * g x) :=
  (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf).integrable_mul hg

namespace Spec

lemma integrable (h : Spec f F) : Integrable F := by simpa using (h.repr 0).int

lemma rep (h : Spec f F) : f = factor • ift F := by
  funext x
  rw [Pi.smul_apply, ift, (h.repr x).eq]
  exact (smul_inv_smul₀ factor_pos.ne' _).symm

lemma phys (h : Spec f F) : MemLp f 2 := by
  rw [h.rep]; exact (memLp_ift h.integrable h.mem).const_smul _

lemma cont (h : Spec f F) : Continuous f := by
  rw [h.rep]; exact (continuous_ift h.integrable).const_smul _

lemma parseval (h : Spec f F) (k : Spec g G) :
    ∫ x, conj (f x) * g x = factor • ∫ w, conj (F w) * G w := by
  rw [h.rep, k.rep]
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  simp_rw [mul_mul_mul_comm (factor : ℂ) _ (factor : ℂ), integral_const_mul]
  rw [parseval_ift h.integrable h.mem k.integrable k.mem, show cvol 3 = factor⁻¹ from rfl,
    Complex.real_smul, Complex.ofReal_inv]
  have hn : (factor : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr factor_pos.ne'
  field_simp

lemma energy_eq (h : Spec f F) : energy f = factor * energy F := by
  rw [h.rep, energy, energy]
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg factor_pos.le, mul_pow,
    integral_const_mul]
  rw [plancherel_ift h.integrable h.mem, show cvol 3 = factor⁻¹ from rfl]
  have := factor_pos
  field_simp

lemma zero : Spec 0 0 :=
  ⟨.zero, fun _ => by simp only [Pi.zero_apply, mul_zero]; exact .zero⟩

lemma sub (h : Spec f F) (k : Spec g G) : Spec (f - g) (F - G) :=
  ⟨h.mem.sub k.mem, fun x => by
    simp only [Pi.sub_apply, mul_sub]; exact (h.repr x).sub (k.repr x)⟩

lemma smul (c : ℝ) (h : Spec f F) : Spec (c • f) (c • F) :=
  ⟨h.mem.const_smul _, fun x => by
    simp only [Pi.smul_apply, mul_smul_comm]; exact (h.repr x).smul _⟩

lemma sum {ι : Type*} [Fintype ι] {u U : ι → Profile3} (h : ∀ i, Spec (u i) (U i)) :
    Spec (fun x => ∑ i, u i x) (fun w => ∑ i, U i w) := by
  constructor
  · exact memLp_finsetSum _ fun i _ => (h i).mem
  intro x
  simp only [Finset.mul_sum]
  exact HasIntegral.sum fun i _ => (h i).repr x

end Spec

lemma Channel.spec (s : Channel) {b : Pair → ℂ} (hb : Continuous b)
    (h : ∀ x, HasIntegral board (fun p => wave (s.mom p) x * b p) (f x)) :
    Spec f (s.dens b) := by
  constructor
  · simpa using (s.gain_one hb).mem continuous_const
  intro x
  have hf : Continuous (fun p : X 3 × Pair => wave p.1 x * b p.2) :=
    (continuous_wave continuous_fst continuous_const).mul (hb.comp continuous_snd)
  simpa only [integral_const_mul, Channel.dens, mul_smul_comm] using
    readBed (s.condition hf (h x))

def freq (f : Profile3) : Profile3 := cvol 3 • ft f

/-- Smooth compact support. -/
structure TestFn (f : Profile3) : Prop where
  reg : ContDiff ℝ (⊤ : ℕ∞) f
  compact : HasCompactSupport f

namespace TestFn

lemma integrable (h : TestFn f) : Integrable f :=
  h.reg.continuous.integrable_of_hasCompactSupport h.compact

lemma spec (h : TestFn f) : Spec f (freq f) := by
  constructor
  · exact (memLp_ft h.integrable (h.reg.continuous.memLp_of_hasCompactSupport h.compact)).const_smul _
  intro x
  simp only [freq, Pi.smul_apply, mul_smul_comm]
  constructor
  · simp_rw [wave_comm _ x]
    have hi := integrable_ft_compact (h.reg.of_le (WithTop.coe_le_coe.mpr le_top)) h.compact
    exact (integrable_wave hi x).smul (cvol 3)
  rw [integral_smul]
  exact congrFun (ift_ft_compact (h.reg.of_le (WithTop.coe_le_coe.mpr le_top)) h.compact) x

lemma diff (h : TestFn f) (i : Fin 3) : TestFn (pd i f) :=
  ⟨contDiff_iff_contDiffAt.mpr fun _ => CAt.pd h.reg.contDiffAt _ le_top,
    CBd.compact_pds h.compact [i]⟩

lemma diff_freq (h : TestFn f) (i : Fin 3) (w : X 3) :
    freq (pd i f) w = Complex.I * w i * freq f w := by
  simp only [freq, Pi.smul_apply, ft_pd (h.reg.differentiable (by simp))
    h.integrable _ (h.diff i).integrable, mul_smul_comm]

lemma spec_hel (h : TestFn f) (k : ℝ) :
    Spec (-hel k f) (fun w => (len w ^ 2 - k ^ 2) • freq f w) := by
  have h1 := Spec.sum fun i => ((h.diff i).diff i).spec
  have hh := (h.spec.smul (-(k^2))).sub h1
  convert! hh using 1
  · funext x
    simp [hel, sub_eq_add_neg]
  · funext w
    simp only [Pi.sub_apply, Pi.smul_apply, len_sq,
      (h.diff _).diff_freq, h.diff_freq, Complex.real_smul]
    push_cast
    have e (z a : ℂ) : Complex.I*z*(Complex.I*z*a) = -(z^2*a) := by
      linear_combination z^2*a*Complex.I_sq
    simp only [e, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring

lemma energy_grad (h : TestFn f) :
    MemLp (fun w => len w • freq f w) 2 ∧
    ∑ i : Fin 3, energy (pd i f) = factor * energy (fun w => len w • freq f w) := by
  have h1 : HasIntegral volume (fun w => ‖len w • freq f w‖ ^ 2)
      (∑ i : Fin 3, energy (freq (pd i f))) := by
    refine (HasIntegral.sum (s := Finset.univ)
      (fun i _ => (sq_int (h.diff i).spec.mem).hasIntegral)).congr ?_
    apply Eventually.of_forall; intro w
    simp only [h.diff_freq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      one_mul, norm_smul, mul_pow, sq_abs, len_sq, Finset.sum_mul]
  constructor
  · exact (memLp_two_iff_integrable_sq_norm
      (continuous_len.aestronglyMeasurable.smul h.spec.mem.aestronglyMeasurable)).mpr h1.int
  · simp only [(h.diff _).spec.energy_eq, ← Finset.mul_sum, ← h1.eq]; rfl

end TestFn

/-! ## Bookkeeping of integral limits -/

private lemma compareIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {x y : ℝ} (h : HasIntegral μ f x) (k : HasIntegral μ g y)
    (he : f ≤ᵐ[μ] g) : x ≤ y := by
  rw [← h.eq, ← k.eq]
  exact integral_mono_ae h.int k.int he

section Closing

variable {α E E' : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A value reached in the R → ∞ limit of integrals. -/
structure Closing (μ : Measure α) (f : ℝ → α → E) (x : E) : Prop where
  int : ∀ᶠ R in atTop, Integrable (f R) μ
  lim : Tendsto (fun R => ∫ a, f R a ∂μ) atTop (𝓝 x)

namespace Closing

variable {μ : Measure α} {p q : ℝ → α → E} {x y : E}

lemma unique (h : Closing μ p x) (k : Closing μ p y) : x = y :=
  tendsto_nhds_unique h.lim k.lim

lemma same (h : Closing μ p x) (e : ∀ R a, p R a = q R a) (he : x = y) :
    Closing μ q y :=
  he ▸ (funext fun R => funext (e R)) ▸ h

lemma of_match {a : ℝ → E} (ha : Tendsto a atTop (𝓝 x))
    (he : ∀ᶠ R in atTop, HasIntegral μ (p R) (a R)) :
    Closing μ p x :=
  ⟨he.mono fun _ h => h.int, ha.congr' (he.mono fun _ h => h.eq.symm)⟩

lemma smul (h : Closing μ p x) (c : ℝ) : Closing μ (fun R a => c • p R a) (c • x) :=
  of_match (h.lim.const_smul c) (h.int.mono fun _ i => i.hasIntegral.smul _)

lemma add (h : Closing μ p x) (k : Closing μ q y) :
    Closing μ (fun R a => p R a + q R a) (x+y) :=
  of_match (h.lim.add k.lim) ((h.int.and k.int).mono
    fun _ m => m.1.hasIntegral.add m.2.hasIntegral)

lemma sub (h : Closing μ p x) (k : Closing μ q y) :
    Closing μ (fun R a => p R a - q R a) (x-y) :=
  of_match (h.lim.sub k.lim) ((h.int.and k.int).mono
    fun _ m => m.1.hasIntegral.sub m.2.hasIntegral)

lemma sum {ι : Type*} [Fintype ι] {v : ι → ℝ → α → E} {w : ι → E}
    (h : ∀ i, Closing μ (v i) (w i)) :
    Closing μ (fun R a => ∑ i, v i R a) (∑ i, w i) :=
  of_match (tendsto_finsetSum _ (fun i _ => (h i).lim))
    ((eventually_all.mpr fun i => (h i).int).mono fun _ m =>
      HasIntegral.sum fun i _ => (m i).hasIntegral)

lemma clm [CompleteSpace E] [CompleteSpace E']
    (h : Closing μ p x) (A : E →L[ℝ] E') :
    Closing μ (fun R a => A (p R a)) (A x) :=
  of_match ((A.continuous.tendsto _).comp h.lim) (h.int.mono fun _ i => i.hasIntegral.clm _)

lemma zero : Closing μ (fun _ _ => (0 : E)) 0 :=
  of_match tendsto_const_nhds (.of_forall fun _ => .zero)

end Closing
end Closing

/-- Quartet total with Plancherel normalization. -/
def tally (k : Channel → Quad → ℝ) : ℝ :=
  ∑ s, s.mult * (factor * ∫ q, k s q ∂s.quart)

/-- An integral in physical space paid for by a tally of quartet integrals. -/
def Matched (p : ℝ → X 3 → ℝ) (k : Channel → Quad → ℝ) : Prop :=
  ∃ v : Channel → ℝ, (∀ s, HasIntegral s.quart (k s) (v s)) ∧
    Closing volume p (∑ s, s.mult * (factor * v s))

namespace Matched

variable {p p' : ℝ → X 3 → ℝ} {k k' : Channel → Quad → ℝ}

lemma by_channel {p : Channel → ℝ → X 3 → ℝ}
    (h : ∀ s, ∃ y, HasIntegral s.quart (k s) y ∧ Closing volume (p s) (factor*y)) :
    Matched (fun R x => ∑ s, s.mult * p s R x) k := by
  choose v e a using h
  exact ⟨v, e, Closing.sum fun s => (a s).smul _⟩

lemma congr (h : Matched p k) (e : ∀ R x, p R x = p' R x)
    (g : ∀ s q, k s q = k' s q) : Matched p' k' :=
  (show p = p' from funext fun R => funext (e R)) ▸
    (show k = k' from funext fun s => funext (g s)) ▸ h

lemma mul (h : Matched p k) (c : ℝ) :
    Matched (fun R x => c*p R x) (fun s q => c*k s q) := by
  obtain ⟨v, e, a⟩ := h
  refine ⟨fun s => c*v s, fun s => (e s).smul c, ?_⟩
  have h := a.smul c
  simp only [smul_eq_mul, Finset.mul_sum] at h
  simp_rw [mul_left_comm factor c, mul_left_comm (Channel.mult _) c]
  exact h

lemma add (h : Matched p k) (h' : Matched p' k') :
    Matched (fun R x => p R x + p' R x) (fun s q => k s q + k' s q) := by
  obtain ⟨v, e, a⟩ := h
  obtain ⟨v', e', a'⟩ := h'
  refine ⟨fun s => v s + v' s, fun s => (e s).add (e' s), ?_⟩
  simp only [mul_add, Finset.sum_add_distrib]
  exact a.add a'

lemma sum {ι : Type*} [Fintype ι] {p : ι → ℝ → X 3 → ℝ} {k : ι → Channel → Quad → ℝ}
    (h : ∀ i, Matched (p i) (k i)) :
    Matched (fun R x => ∑ i, p i R x) (fun s q => ∑ i, k i s q) := by
  unfold Matched at h
  choose v e a using h
  refine ⟨fun s => ∑ i, v i s, fun s => HasIntegral.sum fun i _ => e i s, ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Closing.sum a

lemma close (h : Matched p k) : Closing volume p (tally k) := by
  obtain ⟨v, e, a⟩ := h
  simp only [tally, (e _).eq]
  exact a

end Matched

/-! ## Testing a truncated solution against a finite-energy field

`Resolvent u D F` means a family u(R), usually an expanding
cutoff times a solution, has compact support and after application
of Fourier multiplier D has an L² limit with spectrum F.
In the natural pairing the test g has spectrum G in L² even after
division by D. But we also need to allow division by just the length
instead of D, provided we have bounded gradient energy (`GradBound`) of
u(R) in this case. See `closing` (we ask integrability of F/D against G,
which will already hold by other arguments).
-/

def weighted (f : Profile3) (D : X 3 → ℝ) : Profile3 :=
  fun w => D w • freq f w

structure Resolvent (u : ℝ → Profile3) (D : X 3 → ℝ) (F : Profile3) : Prop where
  cont : Continuous D
  nonzero : ∀ᵐ w ∂volume, D w ≠ 0
  field (R : ℝ) : TestFn (u R)
  spec (R : ℝ) : MemLp (weighted (u R) D) 2
  target : MemLp F 2
  small : Tendsto (fun R => energy (weighted (u R) D - F)) atTop (𝓝 0)

def GradBound (u : ℝ → Profile3) : Prop :=
  ∃ C, ∀ᶠ R in atTop, ∑ i : Fin 3, energy (pd i (u R)) ≤ C

/-- Two ways to uniformly control the H-weighted spectrum in L². -/
def Guard (u : ℝ → Profile3) (D H : X 3 → ℝ) : Prop :=
  H = D ∨ (H = len ∧ GradBound u)

lemma ae_len_sq (r : ℝ) : ∀ᵐ w : X 3 ∂volume, len w ≠ |r| := by
  have h : ∀ᵐ s ∂radVol 3, s ≠ |r| := by
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (by simp [ae_iff]))
  exact (measurePreserving_polar (by decide)).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst.ae h)

lemma Channel.ae_denom (s : Channel) : ∀ᵐ w ∂volume, s.denom w ≠ 0 := by
  filter_upwards [ae_len_sq s.k] with w h
  unfold denom
  price [len_nonneg w]

namespace Resolvent
open scoped VPrice

variable {u v : ℝ → Profile3} {D H : X 3 → ℝ}

private lemma of_phys (hc : Continuous D) (hn : ∀ᵐ w ∂volume, D w ≠ 0)
    (hu : ∀ R, TestFn (u R))
    (hv : ∀ R, Spec (v R) (weighted (u R) D)) (hf : Spec f F)
    (h : Tendsto (fun R => energy (v R - f)) atTop (𝓝 0)) :
    Resolvent u D F := by
  refine ⟨hc, hn, hu, fun R => (hv R).mem, hf.mem, ?_⟩
  simp only [((hv _).sub hf).energy_eq] at h
  simpa only [mul_div_cancel_left₀ _ factor_pos.ne', zero_div] using h.div_const factor

lemma direct (hu : ∀ R, TestFn (u R)) (hf : Spec f F)
    (h : Tendsto (fun R => energy (u R - f)) atTop (𝓝 0)) :
    Resolvent u (fun _ => 1) F :=
  of_phys continuous_const (Eventually.of_forall fun _ => one_ne_zero) hu
    (fun R => by unfold weighted; simpa using (hu R).spec) hf h

lemma helm (s : Channel) (hu : ∀ R, TestFn (u R)) (hf : Spec f F)
    (h : Tendsto (fun R => energy (-hel s.k (u R) - f)) atTop (𝓝 0)) :
    Resolvent u s.denom F :=
  of_phys s.continuous_denom s.ae_denom hu
    (fun R => (hu R).spec_hel _) hf h

private lemma energy_le (hf : MemLp f 2) (hg : MemLp g 2) :
    energy f ≤ 2 * energy (f - g) + 2 * energy g := by
  let A := (sq_int (hf.sub hg)).hasIntegral.smul 2
  let B := (sq_int hg).hasIntegral.smul 2
  refine compareIntegral (sq_int hf).hasIntegral (A.add B) (.of_forall ?_)
  intro x
  simp only [Pi.sub_apply, smul_eq_mul]
  have t : ‖f x‖ ≤ ‖f x - g x‖ + ‖g x‖ := by vprice only
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) t 2, sq_nonneg (‖f x - g x‖ - ‖g x‖)]

private lemma energy_bound (hu : Resolvent u D F) (h : Guard u D H) :
    (∀ᵐ w ∂volume, H w ≠ 0) ∧
    ∃ C, ∀ᶠ R in atTop, MemLp (weighted (u R) H) 2 ∧ energy (weighted (u R) H) ≤ C := by
  rcases h with rfl | ⟨rfl, C, hC⟩
  · refine ⟨hu.nonzero, 2+2*energy F, ?_⟩
    filter_upwards [hu.small.eventually (ge_mem_nhds zero_lt_one)] with R hr
    exact ⟨hu.spec R, (energy_le (hu.spec R) hu.target).trans (by price)⟩
  · refine ⟨by simpa using ae_len_sq 0, C/factor, ?_⟩
    filter_upwards [hC] with R h1
    obtain ⟨hm, he⟩ := (hu.field R).energy_grad
    exact ⟨hm, (le_div_iff₀' factor_pos).mpr (he.symm.le.trans h1)⟩

private lemma young (a b : ℂ) {k : ℝ} (hk : 0 < k) :
    ‖conj a * b‖ ≤ k * ‖a‖^2 + k⁻¹ * ‖b‖^2 := by
  rw [norm_mul, RCLike.norm_conj, inv_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ hk]
  nlinarith only [sq_nonneg (k*‖a‖-‖b‖), show 0 ≤ k*‖a‖*‖b‖ by positivity]

-- For `closing`: writing a for the spectrum of u(R), the error in the
-- pairing is the LHS below. Pay in two ways. Use δ small against
-- controlled energy (a with weight h), for an integrable remainder
-- bound. Or k large against vanishing energy (da-f), for a pointwise
-- small remainder bound. Combine using positivity.

private lemma residual (a f g : ℂ) {d h δ k : ℝ} (hd : d ≠ 0) (hh : h ≠ 0)
    (hδ : 0 < δ) (hk : 0 < k) :
    ‖conj a*g - conj (f/d)*g‖ ≤
      δ * ‖h • a‖^2 + k * ‖d • a - f‖^2 +
      min (‖conj (f/d)*g‖ + δ⁻¹*‖g/h‖^2) (k⁻¹ * ‖g/d‖^2) := by
  rw [add_min]
  refine le_min ?_ ?_
  · have e : conj a*g = conj (h • a)*(g/h) := by
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
      have : (h : ℂ) ≠ 0 := by exact_mod_cast hh
      field_simp
    apply (norm_sub_le ..).trans
    rw [e]
    linarith only [young (h • a) (g/h) hδ, show 0 ≤ k * ‖d • a - f‖^2 by positivity]
  · have e : conj a*g - conj (f/d)*g = conj (d • a - f)*(g/d) := by
      simp only [Complex.real_smul, map_sub, map_mul, map_div₀, Complex.conj_ofReal]
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd
      field_simp
    rw [e, add_assoc]
    exact (young _ _ hk).trans (le_add_of_nonneg_left (by positivity))

private lemma tiny_min {M N : X 3 → ℝ} (hM : Integrable M)
    (hN : AEStronglyMeasurable N volume) (m : ∀ x, 0 ≤ M x) (n : ∀ x, 0 ≤ N x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ Integrable (fun x => min (M x) (k⁻¹ * N x)) ∧
      (∫ x, min (M x) (k⁻¹ * N x)) < ε := by
  let f (k : ℝ) x := min (M x) (k⁻¹ * N x)
  have hm (k) : AEStronglyMeasurable (f k) volume :=
    hM.1.inf (aestronglyMeasurable_const.mul hN)
  have hb : ∀ᶠ k in atTop, ∀ᵐ x ∂volume, ‖f k x‖ ≤ M x := by
    filter_upwards [eventually_ge_atTop 0] with k hk
    exact Eventually.of_forall fun x => by unfold f; price [m x, n x]
  have h : Tendsto (fun k => ∫ x, f k x) atTop (𝓝 (∫ _x : X 3, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence M (.of_forall hm) hb hM ?_
    refine Eventually.of_forall fun x => ?_
    simpa [m x] using (tendsto_const_nhds (x := M x)).min
      (tendsto_inv_atTop_zero.mul_const (N x))
  rw [integral_zero] at h
  obtain ⟨k, hk, b, e⟩ := ((eventually_gt_atTop 0).and (hb.and (h.eventually (gt_mem_nhds hε)))).exists
  exact ⟨k, hk, hM.mono' (hm k) b, e⟩

/-- Cutoff pairing against a test tolerating division by H. -/
lemma closing (hu : Resolvent u D F) (guard : Guard u D H) (hg : Spec g G)
    (hG : MemLp (fun w => G w / H w) 2) {y}
    (hy : HasIntegral volume (fun w => conj (F w / D w) * G w) y) :
    Closing volume (fun R x => conj (u R x) * g x) (factor • y) := by
  refine ⟨.of_forall fun R => prod_int (hu.field R).spec.phys hg.phys, ?_⟩
  simp_rw [(hu.field _).spec.parseval hg]
  refine tendsto_const_nhds.smul ?_
  obtain ⟨hne, C, hC⟩ := hu.energy_bound guard
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * C < ε/3 :=
    ⟨(ε/3)/(|C|+1), by positivity, by price only [hε]⟩
  have hm : AEStronglyMeasurable (fun w => ‖G w / D w‖ ^ 2) volume :=
    ((hg.mem.aestronglyMeasurable.aemeasurable.div
      (Complex.continuous_ofReal.comp hu.cont).aemeasurable).norm.pow_const _).aestronglyMeasurable
  obtain ⟨k, hk, hi, ht⟩ := tiny_min (hy.int.norm.add ((sq_int hG).const_mul δ⁻¹)) hm
    (fun _ => by simp only [Pi.add_apply]; positivity) (fun _ => by positivity)
    (show 0 < ε/3 by positivity)
  have hsmall := hu.small.const_mul k
  rw [mul_zero] at hsmall
  -- Now the three costs each < ε/3.
  filter_upwards [hC, hsmall.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with R hb hs
  rw [dist_eq_norm]
  have herr := (prod_int (hu.field R).spec.mem hg.mem).hasIntegral.sub hy
  have hw := (((sq_int hb.1).hasIntegral.smul δ).add
    ((sq_int ((hu.spec R).sub hu.target)).hasIntegral.smul k)).add hi.hasIntegral
  refine herr.norm_le.trans_lt <| lt_of_le_of_lt (compareIntegral herr.int.norm.hasIntegral hw ?_) ?_
  · filter_upwards [hu.nonzero, hne] with w h1 h2
    exact residual _ _ _ h1 h2 hδ hk
  · have h1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb.2 hδ.le) hδC
    exact (add_lt_add (add_lt_add h1 hs) ht).trans_eq (by ring)

lemma pairing_zero (hu : Resolvent u D 0) (hg : Spec g G)
    (hG : MemLp (fun w => G w / D w) 2) :
    Closing volume (fun R x => conj (u R x) * g x) 0 := by
  simpa using hu.closing (.inl rfl) hg hG (y := 0)
    (by simp only [Pi.zero_apply, zero_div, map_zero, zero_mul]; exact .zero)

lemma pairing_self (hu : Resolvent u D F) (hf : Spec f F)
    (hF : MemLp (fun w => F w / D w) 2) :
    Closing volume (fun R x => (conj (u R x) * f x).im) 0 := by
  have hi := (prod_int hF hf.mem).hasIntegral
  have e := ((hu.closing (.inl rfl) hf hF hi).clm Complex.imCLM)
  rw [map_smul, ← (hi.clm Complex.imCLM).eq] at e
  have hh (w) : (conj (F w / D w) * F w).im = 0 := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (conj (F w)),
      Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_im]
  simpa only [Complex.imCLM_apply, hh, integral_zero, smul_zero] using e

end Resolvent

/-! ## Notation for scalar laws and applications -/

/-- Multiply by varying cutoff. -/
def shade {E : Type*} [SMul ℝ E] (χ : ℝ → X 3 → ℝ) (f : X 3 → E) : ℝ → X 3 → E :=
  fun R x => χ R x • f x

/-- Field and its variation (keyed by false and true). -/
abbrev Line := Bool → Profile3

/-- Infinitesimal phase rotation in direction p (value false, derivative true). -/
def trem (v : Bool) (p : ℝ) := if v then Complex.I * p else 1

/-- Physical pairing at the variation key. -/
def twine (u g : Bool → ℂ) : ℝ :=
  (conj (u false) * g true + conj (u true) * g false).re

/-! ## Scalar device law for a pair symbol and response -/

/-- Variation of a pair symbol, with phase y. -/
def tap (y : Pair → ℝ) (b : Pair → ℂ) : Pair → ℂ := fun p => Complex.I * y p * b p

/-- Scalar contribution; integrating over the quartet measure and
multiplying by the normalization will account for testing the
phase-varied response. The symmetric form has a difference for
each test. -/
def charge (D : X 3 → ℝ) (c : ℝ) (b : Pair → ℂ) (y z : Pair → ℝ)
    (q : Quad) : ℝ :=
  -(c / D q.w) / 2 * (conj (b q.l) * b q.r).re *
    (y q.l - y q.r) * (z q.l - z q.r)

namespace Channel

variable {s : Channel} {D H L : X 3 → ℝ} {a b : Pair → ℂ} {y z : Pair → ℝ}

lemma Gain.tap_mul (hy : s.Gain L y) (hb : s.Gain H b) :
    s.Gain (L*H) (tap y b) := by
  obtain ⟨cy, C, hC, hy⟩ := hy
  obtain ⟨cb, B, hB, hb⟩ := hb
  refine ⟨by unfold tap; fun_prop, C*B, by positivity, fun p => ?_⟩
  rw [tap, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, one_mul,
    Pi.mul_apply, abs_mul, mul_mul_mul_comm C B]
  exact mul_le_mul (hy p) (hb p) (by positivity) (by positivity)

lemma Gain.tap_left (hy : s.Gain H y) (hb : Continuous b) :
    s.Gain H (tap y b) := by simpa using hy.tap_mul (s.gain_one hb)

lemma Gain.tap_right (hb : s.Gain H b) (hy : Continuous y) :
    s.Gain H (tap y b) := by simpa using (s.gain_one hy).tap_mul hb

/-- Oriented contribution to the charge; from symbol a to symbol b. -/
private def edge (D : X 3 → ℝ) (c : ℝ) (a b : Pair → ℂ) (q : Quad) : ℂ :=
  (c / D q.w : ℝ) * (conj (a q.l)*b q.r)

private lemma edge_int (c : ℝ) (hD : Continuous D) (fac : D = L * H)
    (ha : s.Gain L a) (hb : s.Gain H b) :
    Integrable (edge D c a b) s.quart := by
  obtain ⟨ca, A, hA, ha⟩ := ha
  obtain ⟨cb, B, hB, hb⟩ := hb
  have hm : Measurable (edge D c a b) := by
    unfold edge Quad.w Quad.l Quad.r; fun_prop
  refine Integrable.of_bound hm.aestronglyMeasurable (|c| * (A*B)) ?_
  filter_upwards [s.ae_shell] with q hq
  rw [edge, norm_mul, Complex.norm_real, norm_mul, Complex.norm_conj, Real.norm_eq_abs, abs_div]
  have h1 := ha q.l
  have h2 := hb q.r
  rw [hq.left] at h1
  rw [hq.right] at h2
  rw [fac, Pi.mul_apply, abs_mul]
  price +logs only [hA, hB, h1, h2]

variable {u du : ℝ → Profile3} {c : ℝ}

-- Factor the multiplier: a pays L; b pays H (which must come with a uniform bound).

private lemma edge_pair
    (hu : Resolvent u D (c • s.dens a)) (hg : Spec g (s.dens b))
    (fac : D = L * H) (guard : Guard u D H)
    (ha : s.Gain L a) (hb : s.Gain H b) :
    ∃ v, HasIntegral s.quart (edge D c a b) v ∧
      Closing volume (fun R x => conj (u R x)*g x) (factor • v) := by
  have hi := (edge_int c hu.cont fac ha hb).hasIntegral
  have hH : Continuous H := by
    rcases guard with rfl | ⟨rfl, -⟩
    · exact hu.cont
    · exact continuous_len
  refine ⟨_, hi, hu.closing guard hg (hb.mem hH) ?_⟩
  refine (s.cross (k := fun w => (c/D w : ℝ)) (f := a) (g := b) hi).congr
    (Eventually.of_forall fun w => ?_)
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_div, map_div₀, map_mul, Complex.conj_ofReal]
  ring

private lemma edge_sum (q : Quad) :
    edge D c b (tap y (tap z b)) q + edge D c (tap y b) (tap z b) q =
      ((c / D q.w * (y q.l - y q.r) * z q.r : ℝ) : ℂ) * (conj (b q.l)*b q.r) := by
  simp only [edge, tap, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_mul, Complex.ofReal_sub]
  linear_combination
    ((c / D q.w : ℝ) : ℂ) * (y q.r - (y q.l : ℂ)) * (z q.r : ℂ) *
      (conj (b q.l)*b q.r) * Complex.I_sq

/-- Vary by input test y, and pair against the probe variation
given by z (pair-level phases). Here b is a pair symbol
and u the cutoff response with source spectrum c·dens(b);
du responds to the y-differentiated source. -/
lemma scalar_device
    (hu : Resolvent u D (c • s.dens b))
    (hdu : Resolvent du D (c • s.dens (tap y b)))
    (hg : Spec g (s.dens (tap z b)))
    {dg : Profile3} (hdg : Spec dg (s.dens (tap y (tap z b))))
    (fac : D = L * H) (guard : Guard du D H)
    (hy : s.Gain L y) (hb : Continuous b) (hz : s.Gain H (tap z b)) :
    ∃ v, HasIntegral s.quart (charge D c b y z) v ∧
      Closing volume (fun R x => (conj (u R x)*dg x + conj (du R x)*g x).re) (factor*v) := by
  have ha := hy.tap_mul hz
  rw [← fac] at ha
  obtain ⟨v, h1, h2⟩ := edge_pair hu hdg (one_mul D).symm (.inl rfl) (s.gain_one hb) ha
  obtain ⟨w, k1, k2⟩ := edge_pair hdu hg fac guard (hy.tap_left hb) hz
  have hp := h2.add k2
  rw [← smul_add] at hp
  have hh := hp.clm Complex.reCLM
  rw [map_smul] at hh
  refine ⟨_, ?_, hh⟩
  have e := (h1.add k1).clm Complex.reCLM
  have expand (t : ℝ) (z : ℂ) : ((t : ℂ)*z).re = t*z.re := by simp
  simp only [Complex.reCLM_apply, edge_sum, expand] at e
  -- Symmetrize to get differences of both tests.
  refine (((e.add (e.comp s.flip_preserving)).smul (1/2)).trans ?_).congr ?_
  · rw [smul_eq_mul, Complex.reCLM_apply]; ring
  refine Eventually.of_forall fun q => ?_
  have sym : (conj (b q.2.2)*b q.2.1).re = (conj (b q.2.1)*b q.2.2).re := by
    rw [← Complex.conj_re (conj _ * _), map_mul, Complex.conj_conj, mul_comm]
  dsimp only [charge, Quad.flip, Quad.l, Quad.r, Quad.w]
  rw [sym, smul_eq_mul]
  ring

end Channel

/-! ## Beam calculus -/

def beam (a : Dir → ℂ) (x : X 3) := ∫ d, wave (-d.val) x * a d ∂solid

lemma beam_integral {a} (ha : Continuous a) (x) :
    HasIntegral solid (fun d => wave (-d.val) x * a d) (beam a x) :=
  (((continuous_wave continuous_subtype_val.neg continuous_const).mul ha)
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)).hasIntegral

section
open Finset

private lemma pd_integrand (i) (d : Dir) (z : ℂ) :
    pd i (fun x => wave (-d.val) x * z) =
      fun x => wave (-d.val) x * (-Complex.I * d.val i * z) := by
  funext x
  have hd : DifferentiableAt ℝ (wave (-d.val)) x :=
    ((contDiff_wave_right (k := 1) _).differentiable (by simp)) x
  rw [pd_mul i hd (differentiableAt_const z), pd_wave, pd_const]
  rw [Pi.neg_apply]
  push_cast
  ring

private lemma integrand_bound (d : Dir) (z : ℂ) (w) (x) :
    ‖pds w (fun x => wave (-d.val) x * z) x‖ ≤ ‖z‖ := by
  induction w using List.reverseRecOn generalizing z with
  | nil => simp
  | append_singleton w i ih =>
    rw [pds_append, pds_cons, pds_nil, pd_integrand]
    apply (ih _).trans
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (norm_le_pi_norm d.val i).trans ((norm_le_len _).trans_eq (len_dir d))

variable {a b : Dir → ℂ}

private lemma beam_jet (ha : Continuous a) (x) :
    IntJet ⊤ solid (fun x d => wave (-d.val) x * a d) x := by
  apply intJet_dominated Filter.univ_mem
  · exact fun _ _ => (beam_integral ha _).int.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ _ _ =>
      (contDiff_wave_right _).contDiffAt.mul contDiffAt_const
  · exact fun _ _ => ⟨fun d => ‖a d‖,
      ha.norm.integrable_of_hasCompactSupport (.of_compactSpace _),
      Filter.Eventually.of_forall fun _ _ _ => integrand_bound ..⟩

lemma beam_reg (ha : Continuous a) (x) : CAt ⊤ (beam a) x :=
  (beam_jet ha x).reg

lemma pd_beam (ha : Continuous a) (i) :
    pd i (beam a) = beam (fun d => -Complex.I * d.val i * a d) := by
  funext x
  have h := (beam_jet ha x).pds [i] le_top
  simp only [pds_cons, pds_nil, pd_integrand] at h
  exact h

/-- The field u has beam spectrum a. -/
structure Plays (a : Dir → ℂ) (u : X 3 → ℂ) : Prop where
  cont : Continuous a
  eq : u = beam a

namespace Plays

variable {u v : X 3 → ℂ}

lemma pd (h : Plays a u) (i) :
    Plays (fun d => -Complex.I * d.val i * a d) (pd i u) := by
  have := h.cont
  exact ⟨(continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_apply i).comp continuous_subtype_val))).mul this, by rw [h.eq, pd_beam h.cont]⟩

lemma congr (h : Plays a u) (hab : ∀ d, a d = b d) (huv : ∀ x, u x = v x) :
    Plays b v := funext hab ▸ funext huv ▸ h

lemma vanishes (h : Plays a u) (hz : ∀ d, a d = 0) (x) : u x = 0 := by
  rw [h.eq]
  simp [beam, hz]

lemma mul (h : Plays a u) (c : ℂ) :
    Plays (fun d => c * a d) (fun x => c * u x) := by
  refine ⟨continuous_const.mul h.cont, ?_⟩
  funext x
  rw [h.eq, beam, ← integral_const_mul]
  simp_rw [mul_left_comm c (wave _ x)]
  rfl

lemma add (h : Plays a u) (k : Plays b v) :
    Plays (fun d => a d + b d) (fun x => u x + v x) := by
  refine ⟨h.cont.add k.cont, ?_⟩
  funext x
  simp only [h.eq, k.eq, beam, mul_add]
  exact (integral_add (beam_integral h.cont x).int (beam_integral k.cont x).int).symm

lemma sub (h : Plays a u) (k : Plays b v) :
    Plays (fun d => a d - b d) (fun x => u x - v x) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma sum {ι : Type} [Fintype ι] {a : ι → Dir → ℂ} {u : ι → X 3 → ℂ}
    (h : ∀ i, Plays (a i) (u i)) :
    Plays (fun d => ∑ i, a i d) (fun x => ∑ i, u i x) := by
  refine ⟨continuous_finsetSum _ (fun i _ => (h i).cont), ?_⟩
  funext x
  simp only [fun i => (h i).eq, beam, mul_sum]
  exact (integral_finsetSum _ (fun i _ => (beam_integral (h i).cont x).int)).symm

lemma hel (h : Plays a u) (x) : hel 1 u x = 0 := by
  rw [Quartic.hel, one_pow, one_smul]
  apply ((sum (fun i => (h.pd i).pd i)).add h).vanishes _ x
  intro d
  have he : d.val ⬝ᵥ d.val = 1 := by rw [← len_sq_dot, len_dir, one_pow]
  calc
    _ = Complex.I ^ 2 * ↑(d.val ⬝ᵥ d.val) * a d + a d := by
      simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum, sum_mul]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [he, Complex.I_sq]; simp

end Plays
end

/-! ## Beam products and quartet mass estimates -/

namespace Channel
variable (s : Channel)

def bar : Channel → ℂ →+* ℂ
  | plus => RingHom.id _
  | minus => conj

@[simp] lemma bar_real (a : ℝ) : s.bar a = a := by cases s <;> simp [bar]

lemma bar_I : s.bar Complex.I = s.sign * Complex.I := by cases s <;> simp [bar, sign]

@[fun_prop] lemma bar_cont : Continuous s.bar := by
  cases s
  · exact continuous_id
  · exact Complex.continuous_conj

/-- Pair synthesis at one point. -/
def Emit (x : X 3) (b : Pair → ℂ) (z : ℂ) : Prop :=
  HasIntegral board (fun p => wave (s.mom p) x * b p) z

lemma emit_beam {a b : Dir → ℂ} (ha : Continuous a) (hb : Continuous b) (x) :
    s.Emit x (fun p => a p.1 * s.bar (b p.2)) (beam a x * s.bar (beam b x)) := by
  have h : Continuous (fun p : Pair => wave (s.mom p) x * (a p.1 * s.bar (b p.2))) :=
    (continuous_wave s.continuous_mom continuous_const).mul
      ((ha.comp continuous_fst).mul (s.bar_cont.comp (hb.comp continuous_snd)))
  refine ⟨h.integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  have e (p : Pair) :
      wave (s.mom p) x * (a p.1 * s.bar (b p.2)) =
        wave (-p.1.val) x*a p.1 * s.bar (wave (-p.2.val) x * b p.2) := by
    rw [map_mul, mom, neg_add, wave_add_left, mul_mul_mul_comm]
    cases s
    · simp [bar, sign]
    · simp [bar, sign, conj_wave]
  simp_rw [e]
  rw [board, integral_prod_mul (fun d : Dir => wave (-d.val) x * a d)
    (fun d => s.bar (wave (-d.val) x * b d))]
  cases s
  · rfl
  · simp only [bar, beam, integral_conj]

namespace Emit

variable {s} {x : X 3} {a b : Pair → ℂ} {z w : ℂ}

lemma add (h : s.Emit x a z) (k : s.Emit x b w) :
    s.Emit x (fun p => a p + b p) (z+w) := by
  simp only [Emit, mul_add]
  exact HasIntegral.add h k

lemma mul (h : s.Emit x a z) (c : ℂ) : s.Emit x (fun p => c * a p) (c*z) := by
  simp only [Emit, mul_left_comm _ c]
  exact HasIntegral.clm (c • ContinuousLinearMap.id ℝ ℂ) h

lemma congr (h : s.Emit x a z) (e : ∀ p, a p = b p) (e' : z = w) :
    s.Emit x b w := funext e ▸ e' ▸ h

lemma sum {ι : Type*} [Fintype ι] {b : ι → Pair → ℂ} {z : ι → ℂ}
    (h : ∀ i, s.Emit x (b i) (z i)) :
    s.Emit x (fun p => ∑ i, b i p) (∑ i, z i) := by
  simp only [Emit, Finset.mul_sum]
  exact HasIntegral.sum (fun i _ => h i)

end Emit

end Channel

/-! ### Patch estimates

Test the quartet measure on products of two doublets, called patches.
The mass of such a patch can be written as a physical-space pairing.
For two equal doublets, this lets us transfer between channels, getting
a good upper bound even in the minus channel where the density can be
large. For two distinct nonnegative doublets, in the minus channel, we
bound below directly in physical space: our pairing is of nonnegative
terms; for narrow caps, phases line up on a large box.
-/

def doublet (a : Dir → ℝ) (p : Pair) : ℝ := a p.1 * a p.2

def patch (a b : Dir → ℝ) (q : Quad) : ℝ := doublet a q.l * doublet b q.r

namespace Channel
variable (s : Channel) {a b : Dir → ℝ}

lemma patch_int (ha : Continuous a) (hb : Continuous b) : Integrable (patch a b) s.quart := by
  have h : Continuous (fun p : Pair × Pair => doublet a p.1 * doublet b p.2) := by
    unfold doublet; fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound (h.comp continuous_snd).aestronglyMeasurable C
    (.of_forall fun q => hC q.2 trivial)

private def flash (a : Dir → ℝ) (x : X 3) : ℂ :=
  beam (fun d => a d) x * s.bar (beam (fun d => a d) x)

private def ink (a : Dir → ℝ) : Profile3 := s.dens (fun p => doublet a p)

private lemma flash_spec (ha : Continuous a) : Spec (s.flash a) (s.ink a) := by
  apply s.spec (by unfold doublet; fun_prop)
  intro x
  have h := s.emit_beam (Complex.continuous_ofReal.comp ha) (Complex.continuous_ofReal.comp ha) x
  exact Emit.congr h (by simp [doublet]) rfl

private lemma patch_spectrum (ha : Continuous a) (hb : Continuous b) :
    HasIntegral volume (fun w => conj (s.ink a w) * s.ink b w)
      (↑(∫ q, patch a b q ∂s.quart)) := by
  have h := (s.patch_int ha hb).hasIntegral.clm Complex.ofRealCLM
  have k := s.cross (f := fun p => doublet a p) (g := fun p => doublet b p) (k := fun _ => 1)
    (h.congr (Eventually.of_forall fun _ => by simp [patch]))
  simp only [one_mul] at k
  exact k

private lemma patch_phys (ha : Continuous a) (hb : Continuous b) :
    HasIntegral volume (fun x => conj (s.flash a x) * s.flash b x)
      (↑(factor * ∫ q, patch a b q ∂s.quart)) := by
  have h := s.flash_spec ha
  have k := s.flash_spec hb
  exact ⟨prod_int h.phys k.phys, by
    rw [h.parseval k, (s.patch_spectrum ha hb).eq, Complex.ofReal_mul]; rfl⟩

lemma patch_transfer (ha : Continuous a) :
    ∫ q, patch a a q ∂s.quart = ∫ q, patch a a q ∂plus.quart := by
  have e (x) : conj (s.flash a x) * s.flash a x = conj (plus.flash a x) * plus.flash a x := by
    cases s
    · rfl
    · simp only [flash, bar, RingHom.id_apply, map_mul, Complex.conj_conj]
      ring
  have h := ((s.patch_phys ha ha).congr (.of_forall e)).unique (plus.patch_phys ha ha)
  exact mul_left_cancel₀ factor_pos.ne' (Complex.ofReal_injective h)

/-- Upper bound on total quartet weight in a cap. -/
lemma patch_le (ha : Continuous a) {A : ℝ} (h0 : ∀ d, 0 ≤ a d) (hA : ∀ d, a d ≤ A)
    (hc : ∀ d e, a d ≠ 0 → a e ≠ 0 → 1 ≤ len (d.val + e.val)) :
    ∫ q, patch a a q ∂s.quart ≤ (2*π*A^2) * (∫ d, a d ∂solid)^2 := by
  -- Transfer to plus, where mass is small on the support.
  rw [s.patch_transfer ha]
  have ct : Continuous (doublet a) := by unfold doublet; fun_prop
  have he : HasIntegral board (doublet a) ((∫ d, a d ∂solid)^2) := by
    exact ⟨ct.integrable_of_hasCompactSupport (.of_compactSpace _),
      (integral_prod_mul a a).trans (sq _).symm⟩
  refine compareIntegral (liftWeight (iterated (plus.patch_int ha ha).hasIntegral))
    ((plus.condition (ct.comp continuous_snd) he).smul (2*π*A^2)) ?_
  filter_upwards [plus.ae_table] with w hw
  dsimp only [smul_eq_mul, Function.comp_apply, patch, Quad.l, Quad.r]
  rw [Kernel.prod_apply, integral_prod_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => mul_nonneg (h0 _) (h0 _))
  rw [← integral_const_mul]
  refine (integral_mono_ae
    ((ct.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (integrable_const (2*π*A^2)) ?_).trans_eq (by simp)
  filter_upwards [hw] with p hp
  rw [doublet]
  by_cases h : a p.1 * a p.2 = 0
  · rw [h, mul_zero]; positivity
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  have hw : 1 ≤ len w := by
    rw [← hp, mom, sign, one_smul, len_neg]
    exact hc _ _ h1 h2
  unfold mass
  split <;> price +logs only [hw, h0 p.1, h0 p.2, hA p.1, hA p.2, Real.pi_pos]

private lemma beam_lower (ha : Continuous a) (h0 : ∀ d, 0 ≤ a d)
    {r : ℝ} {u : X 3} (hc : ∀ d, a d ≠ 0 → len (d.val-u) ≤ r)
    (x) (hx : r * len x ≤ 1/4) :
    1/2 * (∫ d, a d ∂solid) ≤ ‖beam (fun d => a d) x‖ := by
  have h := ((beam_integral (Complex.continuous_ofReal.comp ha) x).clm
    (wave u x • ContinuousLinearMap.id ℝ ℂ)).clm Complex.reCLM
  have k := (ha.integrable_of_hasCompactSupport (μ := solid) (.of_compactSpace _)).hasIntegral.smul (1/2)
  have e : _ ≤ ‖beam (fun d => a d) x‖ :=
    (Complex.re_le_norm (wave u x * beam (fun d => a d) x)).trans_eq (by simp)
  refine le_trans (compareIntegral k h (.of_forall ?_)) e
  intro d
  change 1/2 * a d ≤ (wave u x * (wave (-d.val) x * a d)).re
  rw [← mul_assoc, ← wave_add_left, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  by_cases hd : a d = 0
  · rw [hd, mul_zero, mul_zero]
  apply mul_le_mul_of_nonneg_right _ (h0 d)
  rw [show u + -d.val = -(d.val-u) by abel]
  unfold wave
  have hm : ‖Complex.I * ((-(d.val-u) ⬝ᵥ x : ℝ) : ℂ)‖ ≤ 1/4 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, neg_dotProduct, abs_neg]
    exact (abs_dot_le _ _).trans ((mul_le_mul_of_nonneg_right (hc d hd) (len_nonneg _)).trans hx)
  have t := Complex.norm_exp_sub_one_le (hm.trans (by norm_num))
  have v := (Complex.abs_re_le_norm _).trans t
  rw [Complex.sub_re, Complex.one_re] at v
  linarith only [(abs_le.mp v).1, hm]

/-- Lower bound for the mixed, small-transfer patch weight. -/
lemma patch_lower (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ d, 0 ≤ a d) (hb0 : ∀ d, 0 ≤ b d)
    {u v : X 3} {r : ℝ} (hr : 0 < r)
    (hac : ∀ d, a d ≠ 0 → len (d.val-u) ≤ r)
    (hbc : ∀ d, b d ≠ 0 → len (d.val-v) ≤ r) :
    (8*r)⁻¹^3 * ((1/2 * (∫ d, a d ∂solid))^2 * (1/2 * (∫ d, b d ∂solid))^2) ≤
      factor * ∫ q, patch a b q ∂minus.quart := by
  let t := (8*r)⁻¹
  let S : Set (X 3) := Icc 0 (fun _ => t)
  have ht : 0 < t := by unfold t; positivity
  have vol : volume.real S = t^3 := by
    unfold S; rw [measureReal_def, Real.volume_Icc_pi]
    simp [ht.le]
  have h := (minus.patch_phys ha hb).clm Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re, flash, bar, Complex.mul_conj,
    ← Complex.sq_norm, Complex.conj_ofReal, ← Complex.ofReal_mul] at h
  rw [← vol, ← smul_eq_mul (volume.real S), ← setIntegral_const, ← h.eq]

  refine (setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    h.int.integrableOn measurableSet_Icc ?_).trans
    (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => by dsimp; positivity) h.int)
  intro x hx
  have hn : ‖x‖ ≤ t := by
    refine (pi_norm_le_iff_of_nonneg ht.le).mpr fun i => ?_
    rw [Real.norm_of_nonneg (hx.1 i)]
    exact hx.2 i
  have hx' : r * len x ≤ 1/4 := by
    have hx := len_le x
    norm_num at hx
    unfold t at hn
    price +logs only [hx, hn, hr, norm_nonneg x]
  have h1 := beam_lower ha ha0 hac x hx'
  have h2 := beam_lower hb hb0 hbc x hx'
  have ha1 : 0 ≤ ∫ d, a d ∂solid := integral_nonneg ha0
  have hb1 : 0 ≤ ∫ d, b d ∂solid := integral_nonneg hb0
  gcongr

end Channel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
