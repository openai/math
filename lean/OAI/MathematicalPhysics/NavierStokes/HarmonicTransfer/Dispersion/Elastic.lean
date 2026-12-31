module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AffineVacuumImpedance
public import OAI.Analysis.AsymptoticField.CauchyTransform.BoundaryValue
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symb
public import OAI.Analysis.AsymptoticField.Integral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Scalar response of the elastically loaded radial interval

For Paper II A9. On the spin bank of the layer there is (in this model) one
speed distribution, shared across the normalized radial depth. In the frozen
linear model at a fixed frequency, the density moment is therefore
`γ` times the pressure at each depth. Elasticity sends this back to a
pressure change `ζ` times a radial primitive of tail averages. Here we
eliminate that coupling: relative to a pressure constant across the
layer, the total moment acquires a factor `transfer (ζ * γ)`.

The factor is analytic on the open valuation unit disk (we use a
Neumann series and the resulting symbol estimates; see also
`Response` declaring how to construct the symbol from speed density,
vacuum impedance and this elastic transfer).
-/

open OAI.Analysis.AsymptoticField.CauchyTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Dispersion

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

section

/-- Integrated tail average on unit normalized depth. -/
def load (m : 𝓡 → 𝓒) (y : 𝓡) : 𝓒 :=
  intervalIntegral 0 y fun v => intervalIntegral 0 1 fun r => m (v + (1 - v) * r)

/-- Coefficients of the scalar response. -/
def elasticCoeff (n : ℕ) : 𝓒 :=
  intervalIntegral 0 1 ((load^[n]) 1)

/-- Scalar transfer factor for the total moment. -/
def transfer (t : 𝓒) : 𝓒 :=
  ∑' n : ℕ, t ^ n * elasticCoeff n

local notation "depth" => yBand.dom
variable {m f g : 𝓡 → 𝓒} {A : ℝ} {y : 𝓡}

private def tail (f : 𝓡 → 𝓒) (v : 𝓡) : 𝓒 :=
  intervalIntegral 0 1 fun r => f (v + (1 - v) * r)

lemma tail_mem {v r : 𝓡} (hv : v ∈ depth) (hr : r ∈ uIcc 0 1) :
    v + (1 - v) * r ∈ depth := by
  rw [mul_comm]
  rw [uIcc_of_le zero_le_one] at hr
  exact yBand.ordConnected.uIcc_subset hv one_mem_yBand (lerp_uIcc hr v 1)

lemma du (hy : y ∈ depth) : uIcc 0 y ⊆ depth :=
  yBand.ordConnected.uIcc_subset yBand.lo_mem hy

private lemma ni_tail_input (hf : NearlyInternalOn f depth) {v : 𝓡} (hv : v ∈ depth) :
    NearlyInternalOn (fun r => f (v + (1 - v) * r)) (uIcc 0 1) :=
  hf.comp ((NearlyInternalOn.const v).add
    ((NearlyInternalOn.const _).mul .id)) fun _ hr => tail_mem hv hr

private lemma ni_tail (hf : NearlyInternalOn f depth) : NearlyInternalOn (tail f) depth := by
  apply NearlyInternalOn.intervalIntegral_const
  exact hf.comp
    (NearlyInternalOn.id.fst.add
      (((NearlyInternalOn.const 1).sub NearlyInternalOn.id.fst).mul NearlyInternalOn.id.snd))
    (fun _ h => tail_mem h.1 h.2)

lemma ni_load (hf : NearlyInternalOn f depth) : NearlyInternalOn (load f) depth :=
  (ni_tail hf).intervalIntegral_right yBand.ordConnected zero_mem_yBand

private lemma norm_primitive (hf : NearlyInternalOn f depth) (hb : ∀ y ∈ depth, ‖f y‖ ≤ A)
    {y} (hy : y ∈ depth) : ‖intervalIntegral 0 y f‖ ≤ A :=
  norm_intervalIntegral_le_short (hf.mono (du hy)) (by rw [sub_zero]; exact yBand.norm_le hy)
    fun _ h => hb _ (du hy h)

lemma norm_load (hf : NearlyInternalOn f depth) (hb : ∀ y ∈ depth, ‖f y‖ ≤ A) {y}
    (hy : y ∈ depth) : ‖load f y‖ ≤ A :=
  norm_primitive (ni_tail hf) (fun _ hv =>
    norm_intervalIntegral_le_unit (ni_tail_input hf hv) (fun _ hr => hb _ (tail_mem hv hr))) hy

lemma load_approx (hf : NearlyInternalOn f depth) {c : 𝓒}
    (hb : ∀ y ∈ depth, ‖f y - c‖ ≤ A) (hy : y ∈ depth) :
    ‖load f y - y * c‖ ≤ A := by
  have he : load f y - y * c = load (fun r => f r - c) y := by
    have h : (y : 𝓒) * c = intervalIntegral 0 y fun
      _ => c := by rw [intervalIntegral_const, sub_zero, Algebra.smul_def]
    change intervalIntegral 0 y (tail f) - _ = intervalIntegral 0 y (tail (fun r => f r - c))
    rw [h, ← intervalIntegral_sub ((ni_tail hf).mono (du hy)) (.const c)]
    apply intervalIntegral_congr
    intro v hv
    simpa only [tail, intervalIntegral_const, sub_zero, one_smul] using
      (intervalIntegral_sub (ni_tail_input hf (du hy hv)) (.const c)).symm
  rw [he]
  exact norm_load (hf.sub (.const c)) hb hy

private def iter (f : 𝓡 → 𝓒) (n : ℕ) := intervalIntegral 0 1 ((load^[n]) f)

private lemma norm_iter (hf : NearlyInternalOn f depth) (hb : ∀ y ∈ depth, ‖f y‖ ≤ A)
    (n : ℕ) : ‖iter f n‖ ≤ A := by
  induction n generalizing f with
  | zero => exact norm_primitive hf hb yBand.hi_mem
  | succ n ih => exact ih (ni_load hf) (fun _ => norm_load hf hb)

private lemma intervalIntegral_map (L : 𝓒 × 𝓒 →L[𝓡] 𝓒) {S}
    (hf : NearlyInternalOn f S) (hg : NearlyInternalOn g S)
    (h : ∀ y ∈ S, m y = L (f y, g y)) (hy : uIcc 0 y ⊆ S) :
    intervalIntegral 0 y m = L (intervalIntegral 0 y f, intervalIntegral 0 y g) := by
  have hf' := hf.mono hy
  have hg' := hg.mono hy
  rw [← intervalIntegral_prod hf' hg', ← intervalIntegral_clm (hf'.prod hg') L]
  exact intervalIntegral_congr (fun _ hv => h _ (hy hv))

private lemma iter_map (L : 𝓒 × 𝓒 →L[𝓡] 𝓒)
    (hf : NearlyInternalOn f depth) (hg : NearlyInternalOn g depth)
    (h : ∀ y ∈ depth, m y = L (f y, g y)) (n : ℕ) :
    iter m n = L (iter f n, iter g n) := by
  induction n generalizing f g m with
  | zero => exact intervalIntegral_map L hf hg h (du yBand.hi_mem)
  | succ n ih =>
    refine ih (m := load m) (ni_load hf) (ni_load hg) ?_
    intro y hy
    exact intervalIntegral_map L (ni_tail hf) (ni_tail hg) (m := tail m) (fun _ hv =>
      intervalIntegral_map L (ni_tail_input hf hv) (ni_tail_input hg hv)
        (fun _ hr => h _ (tail_mem hv hr)) Subset.rfl) (du hy)

lemma norm_elasticCoeff (n : ℕ) : ‖elasticCoeff n‖ ≤ 1 :=
  norm_iter (.const 1) (fun _ _ => norm_one.le) n

lemma star_elasticCoeff (n : ℕ) : star (elasticCoeff n) = elasticCoeff n := by
  let L : 𝓒 × 𝓒 →L[𝓡] 𝓒 :=
    (starL' 𝓡).toContinuousLinearMap.comp (.fst 𝓡 _ _)
  exact (iter_map (m := 1) L (.const 1) (.const 1)
    (fun _ _ => (star_one (R := 𝓒)).symm) n).symm

lemma transfer_star (t : 𝓒) : transfer (star t) = star (transfer t) := by
  simp only [transfer, tsum_star, star_mul', star_pow, star_elasticCoeff]

lemma transfer_zero : transfer 0 = 1 := by
  rw [transfer, tsum_eq_single 0 fun n hn => by rw [zero_pow hn, zero_mul]]
  rw [pow_zero, one_mul]
  change (intervalIntegral 0 1 fun _ => (1 : 𝓒)) = 1
  rw [intervalIntegral_const, sub_zero, one_smul]

private def partialSum (n : ℕ) (t : 𝓒) : 𝓒 :=
  ∑ i ∈ Finset.range n, t ^ i * elasticCoeff i

private lemma unif_partial {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    TendstoUniformlyOn partialSum transfer Filter.atTop {t | ‖t‖ ≤ r} :=
  tendstoUniformlyOn_tsum_nat (summable_geometric_of_lt_one hr hr') (fun n t ht => by
    rw [norm_mul, norm_pow]
    simpa only [mul_one] using mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg t) ht n) (norm_elasticCoeff n) (norm_nonneg _) (pow_nonneg hr n))

open Filter Topology in
private lemma tendsto_partial {t : 𝓒} (ht : ‖t‖ < 1) :
    Tendsto (fun n => partialSum n t) atTop (𝓝 (transfer t)) :=
  (unif_partial (norm_nonneg _) ht).tendsto_at (le_refl ‖t‖)

lemma transfer_regularOn_cjet {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    RegularOn transfer {t | ‖t‖ ≤ r} ∧
      ∀ t : 𝓒, ‖t‖ ≤ r → JetBound {t | ‖t‖ ≤ r} transfer t 1 := by
  let S := {t : 𝓒 | ‖t‖ ≤ r}
  have hreg : ∀ n, RegularOn (partialSum n) S := fun _ =>
    .sum (fun _ _ => (RegularOn.id.pow _).mul (.const _))
  have hj : ∀ n, ∀ t ∈ S, JetBound S (partialSum n) t 1 := by
    intro n t ht
    have hid : JetBound S (fun t => t) t 1 :=
      (JetBound.id ht fun _ h => h).mono hr'.le
    apply JetBound.sum zero_le_one
    intro i hi
    simpa only [one_pow, mul_one] using
      (hid.pow i).mul ((JetBound.const _).mono (norm_elasticCoeff i))
  obtain ⟨reg, jet, _⟩ := regularOn_limit_cjet (S := S) (um_box_isOpen hr) (um_box_mem_nhds hr)
    (JetThick.box _).step hreg hj (unif_partial hr.le hr')
  exact ⟨reg, jet⟩

lemma transfer_lip {s t : 𝓒} (hs : ‖s‖ < 1) (ht : ‖t‖ < 1) :
    ‖transfer s - transfer t‖ ≤ ‖s - t‖ := by
  have hp (n : ℕ) : ‖s ^ n - t ^ n‖ ≤ ‖s - t‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← sub_add_sub_cancel _ (t ^ n * s), ← sub_mul, ← mul_sub]
      trop [ih, hs, ht, pow_le_one₀ (norm_nonneg t) ht.le (n := n)]
  refine le_of_tendsto' ((tendsto_partial hs).sub (tendsto_partial ht)).norm fun n => ?_
  change ‖partialSum n s - partialSum n t‖ ≤ _
  unfold partialSum
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  rw [← sub_mul]
  trop [hp i, norm_elasticCoeff i]

lemma transfer_close {t : 𝓒} (ht : ‖t‖ < 1) : ‖transfer t - 1‖ ≤ ‖t‖ := by
  simpa [transfer_zero] using transfer_lip ht (show ‖(0 : 𝓒)‖ < 1 by simp)

open Filter Topology in
/-- Eliminate the elastic coupling along one Fourier line. Here `b` is
the constant-pressure response (`γ` times input), and `t = ζ*γ` the
feedback gain. -/
lemma total_eq {b t : 𝓒} (ht : ‖t‖ < 1)
    (hm : NearlyInternalOn m depth) (hb : ∀ y ∈ depth, ‖m y‖ ≤ A)
    (h : ∀ y ∈ depth, m y = b + t * load m y) :
    intervalIntegral 0 1 m = b * transfer t := by
  let L : 𝓒 × 𝓒 →L[𝓡] 𝓒 :=
    b • ContinuousLinearMap.fst 𝓡 _ _ + t • ContinuousLinearMap.snd 𝓡 _ _
  have step (n : ℕ) : iter m n = b * elasticCoeff n + t * iter m (n + 1) := by
    refine iter_map (m := m) L (.const 1) (ni_load hm) (fun y hy => ?_) n
    change m y = b * 1 + t * _
    rw [mul_one]
    exact h y hy
  have eqn (n : ℕ) : b * partialSum n t + t ^ n * iter m n = intervalIntegral 0 1 m := by
    induction n with
    | zero => simp [partialSum, iter]
    | succ n ih =>
      rw [← ih, step n, pow_succ]
      unfold partialSum
      rw [Finset.sum_range_succ, mul_add, add_assoc, mul_left_comm b (t ^ n), mul_assoc, ← mul_add]
  have ht' : Tendsto (fun n => t ^ n * iter m n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).zero_mul_isBoundedUnder_le
      ⟨A, eventually_map.mpr (.of_forall (norm_iter hm hb))⟩
  have hlim := ((tendsto_partial ht).const_mul b).add ht'
  rw [add_zero] at hlim
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun n => (eqn n).symm)) hlim

/-- Close the radial feedback at a fixed frequency.
`U` = input pressure, `P` = level pressure,
`F` = spinning-bank moment. -/
lemma feedback {U γ ζ : 𝓒} (hg : ‖γ‖ ≤ 1) (hz : ‖ζ‖ < 1)
    {P F : 𝓡 → 𝓒} (hf : NearlyInternalOn F depth) {A : ℝ}
    (hb : ∀ y ∈ depth, ‖F y‖ ≤ A)
    (he : ∀ y ∈ depth, F y = γ * P y)
    (hp : ∀ y ∈ depth, P y = U + ζ * load F y) :
    (∀ y ∈ depth, ‖P y‖ ≤ ‖U‖) ∧ intervalIntegral 0 1 F = γ * U * transfer (ζ * γ) := by
  refine ⟨?_, total_eq (by trop [hz, hg]) hf hb (fun y hy => ?_)⟩
  · let r : depth → ℝ := fun y => ‖F y‖
    let s := ⨆ y, r y
    have hs (y) (hy : y ∈ depth) : ‖F y‖ ≤ s :=
      le_ciSup (f := r) ⟨A, by rintro _ ⟨z, rfl⟩; exact hb _ z.property⟩ ⟨y, hy⟩
    have hs' : s ≤ ‖U‖ := by
      have : Nonempty depth := ⟨⟨_, zero_mem_yBand⟩⟩
      have h : s ≤ max ‖U‖ (‖ζ‖ * s) := by
        refine ciSup_le fun y => ?_
        change ‖F y‖ ≤ _
        rw [he y y.property, hp y y.property]
        trop [norm_load hf hs y.property, hg]
      trop [h, hz]
    intro y hy
    rw [hp y hy]
    trop [norm_load hf hs hy, hs', hz]
  · rw [he y hy, hp y hy, mul_add, mul_left_comm γ ζ, mul_assoc]

end

/-! ## Response equations -/

open Label

def pressureFactor (l : Label) (ξ : 𝓡) : 𝓡 :=
  K * (ξ ^ 2 + (m l : 𝓡) ^ 2)

variable [Capacity] [KPop] [Data]

/-- Equations for the dispersion symbol in the frozen model,
including radial elasticity on the spin bank. -/
class Response : Prop where
  gamma_eq {l} (hl : isK l) (s : Bank) (ξ : 𝓡) :
    gamma s l ξ = pressureFactor l ξ *
      densityResponse (recipDensity (ω l) (popK s)) ξ
  symb_eq {l} (hl : isK l) (ξ : 𝓡) :
    symb l ξ = Frozen.impA l ξ + gamma .core l ξ +
      gamma .spin l ξ * transfer (loadFactor ξ * gamma .spin l ξ)

end HarmonicTransfer.Dispersion

end

end OAI.MathematicalPhysics.NavierStokes
