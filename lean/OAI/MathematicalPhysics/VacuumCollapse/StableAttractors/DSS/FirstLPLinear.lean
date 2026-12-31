module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSteps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid -- internal
import Mathlib.MeasureTheory.Group.Integral -- internal
import Mathlib.MeasureTheory.Measure.Haar.Unique -- internal
import Mathlib.Analysis.Normed.Module.HahnBanach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Absolute convergence and torus expansion of punctured operators

Here absolute convergence refers to the
**iterated** integral (first in the spatial variable, then in the
frequency variable), not joint absolute integrability. The `LPCore`
namespace is auxiliary (used in later LP files).

The idea:

* At a point x, a local input (`snippet x f`) is masked around x; on Has inputs it
  comes from a masked translate/dilate of one torus-Sobolev field.
* Its Euclidean transform can thus be written as a sum of tiles (torus coefficient
  times modulated Fourier transform of mask). At Ready regularity this expansion
  is absolutely integrable against any symbol of the stipulated growth.
* The quantization integral uses a real-part kernel and permits vector fields.
  Against a complex-valued real-linear probe, the inner integral uses transforms at
  both signs of frequency. Use this for absolute convergence. Under symbol reality,
  after outer integration one obtains the usual complex-linear Fourier formula.
* This proves the match with torus operators: each tile picks up a factor of the
  masked symbol. It also permits reading derivatives directly by polynomial
  symbols (Fourier inversion). And it justifies soft algebra/limit laws.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

set_option autoImplicit false

open LPCore -- internal

open PDO (Symb)
open Filter MeasureTheory Set
open scoped Topology ContDiff ComplexConjugate
open Torus hiding Has Bd Per hnorm
open scoped Accelerate FastAdditive

variable {d k : ℕ} {m s C : ℝ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Symb d} {f g : X d → E}
variable {B : ℝ} {x : X d}

/-! ### The local input to quantization

`snippet` is the field as seen from `x`, including the kernel cutoff.
-/

-- begin internal

def kern (A : X d → ℂ) (ξ z : X d) : ℝ :=
  (A ξ * wave (-ξ) z).re

def inside (A : X d → ℂ) (h : X d → E) (ξ : X d) : E :=
  ∫ z, kern A ξ z • h z

def quant (A : X d → ℂ) (h : X d → E) : E :=
  cvol d • ∫ ξ, inside A h ξ

lemma op_eq (hx : x ≠ 0) (a : Symb d) (f : X d → E) :
    op a f x = quant (fun ξ => a (x, ξ)) (snippet x f) := by
  rw [op, ite_eq_right hx]
  simp only [quant, inside, kern, snippet, mul_smul]

lemma snippet_congr (h : ∀ y, len (y-x) ≤ len x / 1000 → f y = g y) :
    snippet x f = snippet x g := by
  funext z
  unfold snippet
  by_cases hz : mask z = 0
  · rw [hz, zero_smul, zero_smul]
  rw [h _ (mask_shift x (mask_len hz))]

lemma snippet_dilate (f : X d → E) {t : ℝ} (ht : 0 < t) (x : X d) :
    snippet (t • x) f = snippet x (fun y => f (t • y)) :=
  funext fun z => by
    dsimp only [snippet]
    rw [len_smul, abs_of_pos ht, mul_smul, smul_add]

-- end internal

public lemma op_zero (a : Symb d) (f : X d → E) : op a f 0 = 0 := /-impl-/ ite_eq_left rfl

/-- Locality. -/
public lemma op_congr {x : X d} (h : ∀ y, len (y-x) ≤ len x / 1000 → f y = g y) :
    op a f x = op a g x := /-impl-/ by
  obtain rfl | hx := eq_or_ne x 0
  · rw [op_zero, op_zero]
  rw [op_eq hx, op_eq hx, snippet_congr h]

public lemma op_dilate (a : Symb d) (f : X d → E) {t : ℝ} (ht : 0 < t) (x : X d) :
    op a f (t • x) = op (fun z => a (t • z.1, z.2)) (fun y => f (t • y)) x := /-impl-/ by
  obtain rfl | hx := eq_or_ne x 0
  · rw [smul_zero, op_zero, op_zero]
  rw [op_eq (smul_ne_zero ht.ne' hx), op_eq hx, snippet_dilate f ht]

public lemma Per.op (hf : Per k f) (ha : echoSym k a) : Per k (op a f) := /-impl-/ by
  intro x
  rw [op_dilate a f (by positivity)]
  congr
  · exact funext fun z => ha z.2 z.1
  · exact funext hf

public lemma Ready.room (hs : Ready d m s) :
    (d : ℝ) / 2 < s ∧ d / 2 + m < s := /-impl-/ by
  unfold Ready at hs
  constructor <;> linarith [le_max_left m 0, le_max_right m 0, Nat.cast_nonneg (α := ℝ) d]

/-! ### Fourier expansion against the mask -/

public lemma LPCore.has_fc (hf : Torus.Has s f) (L : E →L[ℝ] ℂ) :
    (tor d).Has s (fc (L ∘ f)) := /-impl-/ by
  let re := Complex.reCLM.comp L
  let im := Complex.imCLM.comp L
  rw [show L ∘ f = fun x => (re (f x) : ℂ) + Complex.I * (im (f x) : ℂ) from
    funext fun x => by rw [mul_comm]; exact (Complex.re_add_im _).symm,
    fc_add, fc_const_mul]
  · exact (hf.proj re).add ((hf.proj im).smul _)
  · exact integrable_μ (Complex.continuous_ofReal.comp (re.continuous.comp hf.cont))
  · exact integrable_μ (continuous_const.mul (Complex.continuous_ofReal.comp
      (im.continuous.comp hf.cont)))

-- begin internal

def tile (x : X d) (u : D d) (ξ : X d) (l : Z d) : ℂ :=
  wave (lat l) x * u l * hat (ξ - len x • lat l)

lemma swap {T : Z d → X d → ℂ} {g : X d → ℝ}
    (ht : ∀ l, Continuous (T l)) (hg : Integrable g)
    (hb : ∀ z, SumBd (fun l => T l z) (g z)) :
    (∫ z, ∑' l, T l z) = ∑' l, ∫ z, T l z :=
  ((Mass.of_integrable hg).massSeries (fun l => (ht l).aestronglyMeasurable)
    (.of_forall fun z => (hb z).weaken (le_abs_self _))).interchange

lemma tile_eq (hf : Torus.Has s f) (hs : (d : ℝ) / 2 < s)
    (L : E →L[ℝ] ℂ) (x ξ : X d) :
    ft (L ∘ snippet x f) ξ = ∑' l, tile x (fc (L ∘ f)) ξ l := by
  let u := fc (L ∘ f)
  have hu : Summable u := (has_fc hf L).tor_summable hs
  have e : syn u = L ∘ f :=
    syn_fc (fun y k => congrArg L (hf.per y k)) (L.continuous.comp hf.cont) hu
  let g (z : X d) := wave (-ξ) z * mask z
  let T (l : Z d) (z : X d) := g z * (wave (lat l) (x + len x • z) * u l)
  have et (z) : wave (-ξ) z * (L ∘ snippet x f) z = ∑' l, T l z := by
    dsimp only [Function.comp_apply, snippet, T, g]
    rw [tsum_mul_left]
    rw [show (∑' l, _) = _ from congrFun e (x + len x • z), map_smul, Complex.real_smul, mul_assoc]
    rfl
  have hi : Integrable (mask (d := d)) :=
    mask_smooth.continuous.integrable_of_hasCompactSupport mask_compact
  rw [ft, funext et, swap _ (hi.norm.mul_const (∑' l, ‖u l‖))]
  · refine tsum_congr fun l => ?_
    change _ = wave (lat l) x * u l * ft _ _
    rw [ft, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun z => by
      dsimp only [T, g]
      rw [wave_add, wave_smul, neg_sub, wave_sub_left]
      ring
  · exact fun z => (SumBd.of_abs hu.norm).scale (norm_nonneg _) (fun _ => by simp [T, g])
  · have : Continuous (mask (d := d)) := mask_smooth.continuous
    intro l; unfold T g; fun_prop

lemma hat_shift (x : X d) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K : ℝ, 0 < K ∧ ∀ l : Z d, ∀ ξ,
      ‖hat (ξ - len x • lat l)‖ ≤ K * br ξ ^ (-t) * wt l ^ t := by
  obtain ⟨K, hK, h⟩ := hat_decay d (-t)
  refine ⟨K * (2 * max 1 |len x|)^t, by positivity, fun l ξ => ?_⟩
  apply (h _).trans
  apply (mul_le_mul_of_nonneg_left (br_shift _ ξ _) hK.le).trans
  rw [abs_neg, abs_of_nonneg ht, sub_right_comm, sub_self, zero_sub, br_neg]
  calc
    _ ≤ K * ((2 * (max 1 |len x| * wt l)) ^ t * br ξ ^ (-t)) := by
      gcongr; exact br_smul_le _ _
    _ = _ := by rw [← mul_assoc 2, Real.mul_rpow (by positivity) (by positivity)]; ring

lemma tile_bound (x : X d) {t : ℝ} (ht : 0 ≤ t) (hs : t + d / 2 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : D d} {B : ℝ}, (tor d).Bd s u B → ∀ ξ,
      SumBd (tile x u ξ) (K * B * br ξ ^ (-t)) := by
  obtain ⟨K, hK, h⟩ := hat_shift x ht
  obtain ⟨M, hM, h'⟩ := sumBd_of_bd d hs
  refine ⟨K * M, by positivity, fun {u B} hu ξ => ?_⟩
  rw [mul_assoc K, mul_right_comm K]
  apply (h' hu).scale (by positivity)
  intro l
  simp only [tile, norm_mul, norm_wave, one_mul]
  rw [norm_norm, Real.norm_of_nonneg (by positivity), mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h l ξ) (norm_nonneg _)

-- Enough decay to integrate against symbols of order m.

lemma budget (hs : Ready d m s) : ∃ t : ℝ, 0 ≤ t ∧ t + d / 2 < s ∧ m + -t < -(d : ℝ) := by
  refine ⟨d + max m 0 + 1/2, by positivity, ?_, ?_⟩
  · unfold Ready at hs
    linarith [Nat.cast_nonneg (α := ℝ) d]
  · linarith [le_max_left m 0]

lemma tile_major (x : X d) (hs : Ready d m s) (B : ℝ) :
    ∃ g : X d → ℝ, Integrable (fun ξ => br ξ ^ m * g ξ) ∧
      (∀ ξ, g (-ξ) = g ξ) ∧
      ∀ {u : D d}, (tor d).Bd s u B → ∀ ξ, SumBd (tile x u ξ) (g ξ) := by
  obtain ⟨t, ht, h1, h2⟩ := budget hs
  obtain ⟨K, _, hk⟩ := tile_bound x ht h1
  refine ⟨fun ξ => K * B * br ξ ^ (-t), ?_, fun ξ => by simp only [br_neg], fun hu => hk hu⟩
  simp_rw [mul_left_comm _ (K * B), ← Real.rpow_add (br_pos _)]
  exact (integrable_br h2).const_mul _

lemma snippet_cont (hf : Continuous f) (x : X d) : Continuous (snippet x f) :=
  mask_smooth.continuous.smul (hf.comp (by fun_prop))

lemma snippet_int (hf : Continuous f) (x : X d) : Integrable (snippet x f) :=
  (snippet_cont hf x).integrable_of_hasCompactSupport (snippet_compact x f)

lemma weighted (hf : Torus.Has s f) (hs : Ready d m s) (L : E →L[ℝ] ℂ) (x : X d) :
    Integrable (fun ξ => br ξ ^ m * ‖ft (L ∘ snippet x f) ξ‖) := by
  have hc : Continuous (ft (L ∘ snippet x f)) :=
    continuous_ft (L.integrable_comp (snippet_int hf.cont x))
  let hb := (has_fc hf L).bd
  obtain ⟨g, hi, _, hg⟩ := tile_major x hs ((tor d).norm s (fc (L ∘ f)))
  refine hi.mono' (.mul ?_ hc.norm.aestronglyMeasurable) (.of_forall fun ξ => ?_)
  · exact (continuous_br.rpow_const fun _ => .inl (br_pos _).ne').aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), tile_eq hf hs.room.1]
    exact mul_le_mul_of_nonneg_left (hg hb ξ).le (by positivity)

structure Growth (m C : ℝ) (A : X d → ℂ) : Prop where
  cont : Continuous A
  bound (ξ : X d) : ‖A ξ‖ ≤ C * br ξ ^ m

variable {A : X d → ℂ}

lemma at_x (ha : Temper m C a) (hx : x ≠ 0) : Growth m C (fun ξ => a (x, ξ)) where
  cont := continuous_iff_continuousAt.mpr fun ξ => (ha.cont _ hx).comp (by fun_prop)
  bound ξ := ha.bound _ hx

/-! ### Justifying integration -/

variable {h : X d → E}

lemma norm_kern (A : X d → ℂ) (ξ z : X d) : ‖kern A ξ z‖ ≤ ‖A ξ‖ := by
  simpa only [kern, Real.norm_eq_abs, norm_mul, norm_wave, mul_one] using
    Complex.abs_re_le_norm (A ξ * wave (-ξ) z)

lemma inner_int (hi : Integrable h) (A : X d → ℂ) (ξ : X d) :
    Integrable (fun z => kern A ξ z • h z) :=
  hi.bdd_smul _ (by unfold kern; fun_prop) (.of_forall (norm_kern A ξ))

lemma inside_meas (hh : Continuous h) (ha : Continuous A) :
    AEStronglyMeasurable (inside A h) volume := by
  have hc : Continuous (fun z : X d × X d => kern A z.1 z.2 • h z.2) := by
    unfold kern; fun_prop
  exact hc.aestronglyMeasurable.integral_prod_right'

-- end internal

variable [FiniteDimensional ℝ E]

-- begin internal

lemma inside_dual (hi : Integrable h) (A : X d → ℂ) (ξ : X d) (L : E →L[ℝ] ℂ) :
    L (inside A h ξ) =
      (A ξ * ft (L ∘ h) ξ + conj (A ξ) * ft (L ∘ h) (-ξ)) / 2 := by
  have := FiniteDimensional.complete ℝ E
  have hj (η) := integrable_wave (L.integrable_comp hi) η
  rw [inside, ← L.integral_comp_comm (inner_int hi A ξ), ft, ft, Function.comp_def,
    ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((hj _).const_mul _) ((hj _).const_mul _), ← integral_div]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [map_smul, kern, Complex.real_smul]
  rw [← conj_wave (-ξ), ← mul_assoc, ← mul_assoc, ← map_mul, ← add_mul, Complex.add_conj,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

variable (E) in
lemma inside_dom (x : X d) (hs : Ready d m s) (B C : ℝ) :
    ∃ g : X d → ℝ, Integrable g ∧ ∀ {A f}, Growth m C A →
      Torus.Bd s f B → ∀ ξ, ‖(inside A (snippet x f) ξ : E)‖ ≤ g ξ := by
  obtain ⟨g, hi, he, hg⟩ := tile_major x hs B
  refine ⟨_, hi.const_mul C, ?_⟩
  intro A f ha hf ξ
  obtain ⟨ℓ, hℓ, e⟩ := exists_dual_vector'' ℝ (inside A (snippet x f) ξ)
  let L := Complex.ofRealCLM.comp ℓ
  have hb (η) : ‖ft (L ∘ snippet x f) η‖ ≤ g η := by
    rw [tile_eq hf.has hs.room.1]
    exact (hg (u := fc (L ∘ f)) (hf.proj_unit hℓ) η).le
  have en : ‖L (inside A (snippet x f) ξ)‖ = ‖inside A (snippet x f) ξ‖ := by
    change ‖(ℓ _ : ℂ)‖ = _
    rw [e, Complex.norm_real]
    exact norm_norm _
  rw [← en, inside_dual (snippet_int hf.has.cont x), norm_div, Complex.norm_ofNat,
    div_le_iff₀ (by norm_num), mul_two, ← mul_assoc]
  have nn := (norm_nonneg _).trans (ha.bound ξ)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (ha.bound ξ) (hb ξ) (norm_nonneg _) nn
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (ha.bound ξ) ((hb _).trans_eq (he ξ)) (norm_nonneg _) nn

lemma inside_int (hf : Torus.Has s f) (hs : Ready d m s) (x : X d) (ha : Growth m C A) :
    Integrable (inside A (snippet x f)) := by
  obtain ⟨g, hi, hg⟩ := inside_dom E x hs (Torus.hnorm s f) C
  exact hi.mono' (inside_meas (snippet_cont hf.cont x) ha.cont) (.of_forall (hg ha hf.bd))

lemma quant_dual (hf : Torus.Has s f) (hs : Ready d m s) (x : X d) (ha : Growth m C A)
    (hr : ∀ ξ, A (-ξ) = conj (A ξ)) (L : E →L[ℝ] ℂ) :
    L (quant A (snippet x f)) = cvol d • ∫ ξ, A ξ * ft (L ∘ snippet x f) ξ := by
  have := FiniteDimensional.complete ℝ E
  have hi := snippet_int hf.cont x
  let g (ξ) := A ξ * ft (L ∘ snippet x f) ξ
  have hg : Integrable g := by
    refine ((weighted hf hs L x).const_mul C).mono' ?_ (.of_forall fun ξ => ?_)
    · exact (ha.cont.mul (continuous_ft (L.integrable_comp hi))).aestronglyMeasurable
    · dsimp only [g]
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha.bound ξ) (norm_nonneg _)
  have e (ξ) : L (inside A (snippet x f) ξ) = (g ξ + g (-ξ)) / 2 := by
    rw [inside_dual hi, ← hr]
  rw [quant, map_smul, ← L.integral_comp_comm (inside_int hf hs x ha),
    funext e, integral_div, integral_add hg hg.comp_neg, integral_neg_eq_self,
    add_self_div_two]

/-! ### The local symbol -/

lemma expand (hf : Torus.Has s f) (hs : Ready d m s) (x : X d) (ha : Growth m C A)
    (hr : ∀ ξ, A (-ξ) = conj (A ξ)) (L : E →L[ℝ] ℂ) :
    L (quant A (snippet x f)) =
      cvol d • ∑' l, ∫ ξ, A ξ * tile x (fc (L ∘ f)) ξ l := by
  rw [quant_dual hf hs x ha hr]
  simp_rw [tile_eq hf hs.room.1, ← tsum_mul_left]
  obtain ⟨g, hi, _, hg⟩ := tile_major x hs ((tor d).norm s (fc (L ∘ f)))
  rw [swap _ (hi.const_mul C)]
  · intro ξ
    rw [← mul_assoc]
    exact (hg (has_fc hf L).bd ξ).scale ((norm_nonneg _).trans (ha.bound ξ)) (fun l => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha.bound ξ) (norm_nonneg _))
  · intro l
    exact ha.cont.mul (continuous_const.mul (continuous_hat.comp (by fun_prop)))

omit [FiniteDimensional ℝ E] in
lemma snippet_patch (i : ℤ) (x : X d) (f : X d → E) :
    snippet ((2 : ℝ)^i • x) f = snippet x (patch i f) :=
  snippet_dilate f (by positivity) x

-- end internal

/-- When locally we have a torus input, the operator is computed by
summing waves against the masked symbol. -/
public lemma LPCore.patch_expansion (ha : Temper m C a) (hr : realSym a) (hs : Ready d m s)
    (hf : Torus.Has s f) (L : E →L[ℝ] ℂ) (hx : x ≠ 0) (i : ℤ)
    (e : ∀ y, len (y-x) ≤ len x / 1000 → f y = patch i g y) :
    L (patch i (op a g) x) = ∑' l, wave (lat l) x *
      masked a ((2 : ℝ)^i • x, len x • lat l) * fc (L ∘ f) l := /-impl-/ by
  have hy : (2 : ℝ)^i • x ≠ 0 := smul_ne_zero (by positivity) hx
  rw [patch, op_eq hy, snippet_patch, ← snippet_congr e, expand hf hs x (at_x ha hy) (hr _ hy),
    Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← integral_add_left_eq_self _ (len x • lat l)]
  change _ = _ * (cvol d • ∫ η, hat η * a ((2 : ℝ)^i • x, len x • lat l + η)) * _
  rw [Complex.real_smul]
  simp only [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  exact .of_forall fun η => by
    simp only [tile, add_sub_cancel_left]
    ring

/-! ### Obtaining a torus input -/

section
omit [FiniteDimensional ℝ E]

namespace LPCore

variable {φ ψ : X d → ℝ}

/-- One window fits within another with room for the mask. -/
public structure Fits (φ ψ : X d → ℝ) : Prop where
  outer : Window ψ
  room : ∀ x, φ x ≠ 0 → ∀ y, len (y-x) ≤ len x / 1000 → ∀ᶠ z in 𝓝 y, ψ z = 1

public lemma Fits.one (h : Fits φ ψ) (hx : φ x ≠ 0) : ψ x = 1 := /-impl-/
  (h.room x hx x (by rw [sub_self, len_zero]; positivity)).self_of_nhds

public lemma Fits.loc (h : Fits φ ψ) (i : ℤ) (f : X d → E) (x : X d) (hx : φ x ≠ 0)
    (y : X d) (hy : len (y-x) ≤ len x / 1000) :
    loc ψ i f y = patch i f y := /-impl-/
  (h.outer.loc_eq_patch i f (h.room x hx y hy)).self_of_nhds

public lemma fits_mid : ∃ ψ : X d → ℝ, Fits χ ψ ∧ Fits ψ χBig := /-impl-/ by
  let K : Set (X d) := len ⁻¹' Icc (0.45:ℝ) 2.1
  let U : Set (X d) := len ⁻¹' Ioo (0.4:ℝ) 2.2
  have e : K ⊆ U := fun _ h => Icc_subset_Ioo (by norm_num) (by norm_num) h
  have push {x y : X d} {a b c d : ℝ} (hx : len x ∈ Ioo a b)
      (hy : len (y-x) ≤ len x / 1000) (ha : c ≤ a - a/1000) (hb : b + b/1000 ≤ d) :
      len y ∈ Icc c d := by
    have := abs_le.mp ((abs_len_sub_len_le y x).trans hy)
    exact ⟨by linarith only [hx.1, ha, this], by linarith only [hx.2, hb, this]⟩
  have room (x) (hx : x ∈ U) (y) (hy : len (y-x) ≤ len x / 1000) :=
    χBig_one (push hx hy (by norm_num) (by norm_num))
  have i : U ⊆ tsupport χBig := fun x hx => subset_tsupport _
    ((room x hx x (by rw [sub_self, len_zero]; positivity)).self_of_nhds.trans_ne one_ne_zero)
  obtain ⟨ψ, h, _, hs, h₁⟩ := exists_window_bump (window_χBig.compact.of_isClosed_subset
    (isClosed_Icc.preimage continuous_len) (e.trans i)) (isOpen_Ioo.preimage continuous_len) e
  exact ⟨ψ, ⟨⟨h, hs.trans (i.trans window_χBig.supp)⟩, fun _ hx y hy =>
      h₁ y (push (tsupport_χ (subset_tsupport _ hx)) hy (by norm_num) (by norm_num))⟩,
    ⟨window_χBig, fun _ hx => room _ (hs (subset_tsupport _ hx))⟩⟩

public lemma fits : Fits χ (χBig (d := d)) := /-impl-/ by
  obtain ⟨_, h, g⟩ := fits_mid (d := d)
  exact ⟨g.outer, fun x hx => g.room x (by rw [h.one hx]; exact one_ne_zero)⟩

end LPCore

-- begin internal

variable (E) in
lemma cover (hx : x ≠ 0) : ∃ i : ℤ, ∃ y : X d, ∀ f : X d → E,
    snippet x f = snippet y (loc χBig i f) := by
  obtain ⟨j, hj⟩ := exists_patch_χ hx
  let y := (2 : ℝ)^j • x
  have hy : χ y ≠ 0 := ((by norm_num : (0 : ℝ) < 1/2).trans_le hj).ne'
  have e : (2 : ℝ)^(-j) • y = x := by rw [zpow_neg, inv_smul_smul₀ (by positivity)]
  exact ⟨-j, y, fun f => by rw [← e, snippet_patch, ← snippet_congr (fits.loc _ _ _ hy)]⟩

lemma cover_has (hf : Has k s f) (hx : x ≠ 0) :
    ∃ y : X d, ∃ g, Torus.Has s g ∧ snippet x f = snippet y g := by
  obtain ⟨i, y, e⟩ := cover E hx
  exact ⟨y, _, hf.loc window_χBig i, e f⟩

-- end internal

end

/-! ### Linearity

A pointwise linear relation between the integrands implies one
between the results. We need only absolute convergence of the RHSs.
Use for sums in either input and for linear maps on values.
-/

variable {ι : Type*} [Fintype ι]

-- begin internal

section

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma int_combination {p : X d → F} {u : ι → X d → E}
    (hu : ∀ i, Integrable (u i)) (L : ι → E →L[ℝ] F) (he : ∀ z, p z = ∑ i, L i (u i z)) :
    (∫ z, p z) = ∑ i, L i (∫ z, u i z) := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ F
  rw [funext he, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => (L i).integral_comp_comm (hu i)
  · exact fun i _ => (L i).integrable_comp (hu i)

lemma op_combination {v : X d → F} {u : ι → X d → E} {b : ι → Symb d}
    (hb : ∀ i, ∃ m C, Temper m C (b i) ∧ Ready d m s) (hu : ∀ i, Has k s (u i))
    (L : ι → E →L[ℝ] F) (he : x ≠ 0 → ∀ ξ z,
      kern (fun η => a (x, η)) ξ z • snippet x v z =
        ∑ i, L i (kern (fun η => b i (x, η)) ξ z • snippet x (u i) z)) :
    op a v x = ∑ i, L i (op (b i) (u i) x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [op_zero]
  let B i := fun η => b i (x, η)
  have hi (i) : Integrable (snippet x (u i)) ∧ Integrable (inside (B i) (snippet x (u i))) := by
    obtain ⟨m, C, ht, hs⟩ := hb i
    obtain ⟨y, g, hg, e⟩ := cover_has (hu i) hx
    rw [e]
    exact ⟨snippet_int hg.cont y, inside_int hg hs y (at_x ht hx)⟩
  simp only [op_eq hx, quant, map_smul, ← Finset.smul_sum]
  exact congrArg _ (int_combination (fun i => (hi i).2) L fun ξ =>
    int_combination (fun i => inner_int (hi i).1 (B i) ξ) L (he hx ξ))

end

-- end internal

namespace Temper

public lemma op_sum (ha : Temper m C a) (hs : Ready d m s)
    {u : ι → X d → E} (hf : ∀ i, Has k s (u i)) :
    op a (∑ i, u i) = ∑ i, op a (u i) := /-impl-/ by
  funext x
  rw [Finset.sum_apply]
  exact op_combination (fun _ => ⟨_, _, ha, hs⟩) hf (fun _ => .id ℝ E) fun _ ξ z => by
    simp [snippet, Finset.sum_apply, Finset.smul_sum]

/-- A linear combination on a single fiber in the base. -/
public lemma sum_at {p : ι → Symb d}
    (hp : ∀ i, ∃ m C, Temper m C (p i) ∧ Ready d m s)
    (hf : Has k s f) (c : ι → ℝ) (he : x ≠ 0 → ∀ ξ, a (x, ξ) = ∑ i, c i • p i (x, ξ)) :
    op a f x = ∑ i, c i • op (p i) f x := /-impl-/
  op_combination hp (fun _ => hf)
    (fun i => c i • ContinuousLinearMap.id ℝ E) fun hx ξ z => by
      simp only [kern, he hx, Finset.sum_mul, Complex.re_sum, smul_mul_assoc,
        Complex.smul_re, Finset.sum_smul, smul_eq_mul, mul_smul]
      rfl

public lemma sum_op {p : ι → Symb d}
    (hp : ∀ i, ∃ m C, Temper m C (p i) ∧ Ready d m s) (hf : Has k s f) :
    op (∑ i, p i) f = ∑ i, op (p i) f := /-impl-/ by
  funext x
  rw [sum_at hp hf (fun _ => 1) (fun _ _ => by simp [Finset.sum_apply])]
  simp [Finset.sum_apply]

public lemma op_add (ha : Temper m C a) (hs : Ready d m s) (hf : Has k s f) (hg : Has k s g) :
    op a (f + g) = op a f + op a g := /-impl-/ by
  simpa using op_sum ha hs (u := fun i : Bool => cond i f g) (by
    rintro (_|_)
    · exact hg
    · exact hf)

public lemma op_sub (ha : Temper m C a) (hs : Ready d m s) (hf : Has k s f) (hg : Has k s g) :
    op a (f - g) = op a f - op a g := /-impl-/ by
  rw [eq_sub_iff_add_eq, ← op_add ha hs (hf.sub hg) hg, sub_add_cancel]

public lemma op_clm [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (ha : Temper m C a) (hs : Ready d m s) (hf : Has k s f) (L : E →L[ℝ] F) :
    op a (L ∘ f) = L ∘ op a f := /-impl-/ by
  funext x
  have h : op a (L ∘ f) x = ∑ _ : Unit, L (op a f x) :=
    op_combination (fun _ => ⟨_, _, ha, hs⟩) (fun _ => hf) (fun _ => L)
      fun _ _ _ => by simp [snippet]
  simpa only [Fintype.sum_unique, Function.comp_apply] using h

-- begin internal

lemma add_smul_op {b : Symb d} (ha : Temper m C a) (hb : Temper m B b)
    (hs : Ready d m s) (hf : Has k s f) (r : ℝ) :
    op (a + r • b) f = op a f + r • op b f := by
  funext x
  rw [Pi.add_apply, Pi.smul_apply]
  rw [sum_at (p := fun i : Bool => cond i a b) _ hf (fun i => cond i 1 r)]
  · simp
  · intro _ _; simp
  · rintro (_|_)
    · exact ⟨_, _, hb, hs⟩
    · exact ⟨_, _, ha, hs⟩

-- end internal

public lemma add_op {D : ℝ} {b : Symb d} (ha : Temper m C a) (hb : Temper m D b)
    (hs : Ready d m s) (hf : Has k s f) :
    op (a+b) f = op a f + op b f := /-impl-/ by
  simpa only [one_smul] using add_smul_op ha hb hs hf 1

public lemma sub_op {D : ℝ} {b : Symb d} (ha : Temper m C a) (hb : Temper m D b)
    (hs : Ready d m s) (hf : Has k s f) :
    op (a-b) f = op a f - op b f := /-impl-/ by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using add_smul_op ha hb hs hf (-1)

end Temper

/-! ### Weak continuity -/

/-- Bounded pointwise convergence on both inputs gives pointwise
convergence of the output. -/
public lemma op_tendsto {α : Type} (l : Filter α) [l.IsCountablyGenerated]
    {a' : α → Symb d} {f' : α → X d → E} (hs : Ready d m s)
    (ha : ∀ x, x ≠ 0 → ∀ ξ, Tendsto (fun i => a' i (x, ξ)) l (𝓝 (a (x, ξ))))
    (hf : ∀ x, x ≠ 0 → Tendsto (fun i => f' i x) l (𝓝 (f x)))
    (ha' : ∀ᶠ i in l, Temper m C (a' i))
    (hf' : ∃ D, ∀ᶠ i in l, Ub s (f' i) D) :
    Tendsto (fun i => op (a' i) (f' i)) l (𝓝 (op a f)) := /-impl-/ by
  obtain ⟨D, hD⟩ := hf'
  refine tendsto_pi_nhds.mpr fun x => ?_
  obtain rfl | hx := eq_or_ne x 0
  · simp only [op_zero]; exact tendsto_const_nhds
  obtain ⟨j, y, e⟩ := cover E hx
  obtain ⟨K, _, hk⟩ := (window_χBig (d := d)).loc_ub E s
  obtain ⟨g, hi, hg⟩ := inside_dom E y hs (K*D) C
  simp_rw [op_eq hx, quant]
  apply tendsto_const_nhds.smul
  refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hi (.of_forall fun ξ => ?_)
  · filter_upwards [ha', hD] with n hn h
    rw [e]
    exact inside_meas (snippet_cont (hk h j).has.cont y) (at_x hn hx).cont
  · filter_upwards [ha', hD] with n hn h
    rw [e]
    exact .of_forall (hg (at_x hn hx) (hk h j))
  unfold inside
  obtain ⟨M, _, hm⟩ := ub_eval d E s hs.room.1
  have hmask : Integrable (mask (d := d)) :=
    mask_smooth.continuous.integrable_of_hasCompactSupport mask_compact
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((hmask.norm.mul_const (M*D)).const_mul (C * br ξ ^ m)) (.of_forall fun z => ?_)
  · filter_upwards [hD] with n h
    rw [e]
    exact (inner_int (snippet_int (hk h j).has.cont y) _ ξ).aestronglyMeasurable
  · filter_upwards [ha', hD] with n hn h
    refine .of_forall fun z => ?_
    rw [norm_smul, snippet, norm_smul]
    have hp := (norm_kern (fun ξ => a' n (x, ξ)) ξ z).trans ((at_x hn hx).bound ξ)
    refine mul_le_mul hp ?_ (by positivity) ((norm_nonneg _).trans hp)
    by_cases hz : mask z = 0
    · simp only [hz, norm_zero, zero_mul, le_refl]
    exact mul_le_mul_of_nonneg_left (hm h (mask_shift_ne hx (mask_len hz))) (norm_nonneg _)
  apply Tendsto.smul
  · exact Complex.continuous_re.continuousAt.tendsto.comp ((ha x hx ξ).mul_const _)
  · unfold snippet
    by_cases hz : mask z = 0
    · simp only [hz, zero_smul]; exact tendsto_const_nhds
    exact tendsto_const_nhds.smul (hf _ (mask_shift_ne hx (mask_len hz)))

/-! ### Polynomial symbols -/

-- begin internal

omit [FiniteDimensional ℝ E] in
lemma snippet_jet (w : List (Fin d)) (hf : CAt w.length f x)
    (L : E →L[ℝ] ℂ) :
    pds w (L ∘ snippet x f) 0 = L (len x ^ w.length • pds w f x) := by
  let a := fun y => x + len x • y
  have hd (y) : HasFDerivAt a (len x • .id ℝ (X d)) y :=
    ((hasFDerivAt_id y).const_smul (len x)).const_add x
  have eq : (L ∘ snippet x f) =ᶠ[𝓝 0] fun y => L (f (a y)) :=
    mask_one.mono fun y hy => by rw [Function.comp_apply, snippet, hy, one_smul]
  have h0 : a 0 = x := by simp [a]
  rw [pds_congr w eq, pds_steps_clm L id (fun _ => len x) (fun y => (hd y).differentiableAt)
    (fun y i => pd_of i (hd y)) w (by rwa [h0]), h0, List.map_id, List.map_const',
    List.prod_replicate, map_smul]

lemma growth_freq (w : List (Fin d)) : Growth w.length 1 (pdsSymbol w) where
  cont := (contDiff_pdsSymbol (k := 0) w).continuous
  bound ξ := by simpa only [one_mul, Real.rpow_natCast] using norm_pdsSymbol_br w ξ

lemma poly_dual (hf : Torus.Has s f) (w : List (Fin d)) (hs : Ready d w.length s)
    (x : X d) (L : E →L[ℝ] ℂ) :
    L (quant (pdsSymbol w) (snippet x f)) = pds w (L ∘ snippet x f) 0 := by
  let u := L ∘ snippet x f
  have hi : Integrable u := L.integrable_comp (snippet_int hf.cont x)
  have hc := continuous_ft hi
  have hw : Integrable (fun ξ => br ξ ^ w.length * ‖ft u ξ‖) := by
    simpa only [Real.rpow_natCast] using weighted hf hs L x
  have hj : Integrable (ft u) :=
    hw.mono' hc.aestronglyMeasurable (.of_forall fun ξ =>
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_br ξ)))
  have hp : Integrable (fun ξ => br ξ ^ w.length • ft u ξ) :=
    hw.mono' ((continuous_br.pow _).smul hc).aestronglyMeasurable (.of_forall fun ξ => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)])
  change _ = pds w u 0
  rw [← ift_ft hi hj (L.continuous.comp (snippet_cont hf.cont x)), pds_ift w hp,
    quant_dual hf hs x (growth_freq w) (fun ξ => (conj_pdsSymbol w ξ).symm)]
  simp only [ift, wave_zero, one_mul]
  rfl

lemma quant_freq (hf : Has k s f) (w : List (Fin d)) (hs : Ready d w.length s)
    (hx : x ≠ 0) :
    quant (pdsSymbol w) (snippet x f) = len x ^ w.length • pds w f x := by
  have h : CAt w.length f x := hf.cOn hs.room.2 x hx
  obtain ⟨y, g, hg, e⟩ := cover_has hf hx
  have q (L : E →L[ℝ] ℂ) :
      L (quant (pdsSymbol w) (snippet x f)) = L (len x ^ w.length • pds w f x) := by
    rw [← snippet_jet w h, e, poly_dual hg w hs]
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ℓ =>
    Complex.ofReal_injective (q (Complex.ofRealCLM.comp ℓ))

-- end internal

public lemma op_freq (w : List (Fin d)) (hs : Ready d w.length s) (hf : Has k s f)
    {x : X d} (hx : x ≠ 0) (ha : ∀ ξ, a (x, ξ) = Complex.I ^ w.length * (w.map ξ).prod) :
    op a f x = len x ^ w.length • pds w f x := /-impl-/ by
  have e : (fun ξ => a (x, ξ)) = pdsSymbol w := funext fun ξ => by rw [pdsSymbol_eq, ha]
  rw [op_eq hx, e, quant_freq hf w hs hx]

/-- Polynomial symbol ↦ differential operator. The unit length
here is the local spatial scale (`len x`). -/
public lemma op_diffpoly {ι : Type} [Fintype ι] (w : ι → List (Fin d)) (c : ι → ℝ)
    (hs : ∀ i, Ready d (w i).length s) (hf : Has k s f) {x : X d} (hx : x ≠ 0)
    (ha : ∀ ξ, a (x, ξ) = ∑ i, c i * (Complex.I ^ (w i).length * ((w i).map ξ).prod)) :
    op a f x = ∑ i, c i • (len x ^ (w i).length • pds (w i) f x) := /-impl-/ by
  let p (i) : Symb d := fun z => pdsSymbol (w i) z.2
  have ht (i) : Temper (w i).length 1 (p i) :=
    ⟨fun _ _ => ((growth_freq (w i)).cont.comp continuous_snd).continuousAt,
      fun _ _ => (growth_freq (w i)).bound _⟩
  rw [Temper.sum_at (fun i => ⟨_, _, ht i, hs i⟩) hf c]
  · exact Finset.sum_congr rfl fun i _ => by rw [op_freq _ (hs i) hf hx (pdsSymbol_eq (w i))]
  · intro _ ξ
    simp only [p, pdsSymbol_eq, Complex.real_smul, ha]

public lemma op_id (hs : Ready d 0 s) (hf : Has k s f) {x : X d} (hx : x ≠ 0) :
    op 1 f x = f x := /-impl-/ by
  have ht : Ready d (([] : List (Fin d)).length) s := by simpa using hs
  simpa using! op_freq (a := 1) [] ht hf hx (fun _ => by simp)

public lemma op_id' (hs : Ready d 0 s) (hf : Has k s f) (h : f 0 = 0) : op 1 f = f := /-impl-/ by
  funext x
  obtain rfl | hx := eq_or_ne x 0
  · rw [h, op_zero]
  exact op_id hs hf hx

-- begin internal

/-! ### Extending to all inputs -/

lemma extension (ha : Temper m C a) : ∃ T : (X d → E) →ₗ[ℝ] (X d → E),
    ∀ {k s}, Ready d m s → ∀ f, Has k s f → T f = op a f := by
  let t : ℝ := 2*d + 1 + max m 0
  have ht : Ready d m t := le_refl _
  obtain ⟨T, e⟩ := Hamel.exists_extend ℝ (fun f : X d → E => op a f) (Has 0 t)
    (DSS.has_zero _ _) Has.add (fun r {_} hf => Has.smul hf r)
    (ha.op_add ht) (fun r {_} _ => op_smul_right a r _)
  refine ⟨T, ?_⟩
  intro k s hs f hf
  exact e f { hf.lower hs with per := per_zero_length f }

-- end internal

/-! ### Low-pass and band-pass operators -/

public lemma sum_dy (hs : Ready d 0 s) (hf : Has k s f) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), dy j f = low (level n) f := /-impl-/ by
  induction n with
  | zero => simp [dy, dySym, low, level]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, dy, dySym, low, low,
      (low_temp _ (level_one _)).sub_op (low_temp _ (level_one _)) hs hf]
    exact add_sub_cancel _ _

public lemma loPass_eq {p : ℝ} (hp : 1 ≤ p) (hs : Ready d 0 s) (hf : Has k s f) :
    loPass p f = low p f := /-impl-/ by
  exact Classical.epsilon_spec (extension (low_temp p hp)) hs f hf

public lemma dyPass_eq (j : ℕ) (hs : Ready d 0 s) (hf : Has k s f) :
    dyPass j f = dy j f := /-impl-/ by
  exact Classical.epsilon_spec (extension (dy_temp j)) hs f hf

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
