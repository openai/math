module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Regularize
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Integral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.TimeAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobIntegralDom
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSteps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCompactDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassUniform

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance Price
open scoped Accelerate FastAdditive

/-!
# Packet tools

Shared between positive quantization (Wick) and regularization.

* Rescaling in coordinates
* Small boxes
* Jets on scaled supports
* Integration with bounded support
-/

section

open Torus Gauge RuleAux
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

open MeasureTheory Set Filter Topology

abbrev Phase (d : ℕ) := X d × X d

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option synthInstance.maxSize 512 in
lemma phase_haar : Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

attribute [local instance] phase_haar

section Dilation

def dilX (c : Fin d → ℝ) : X d →ₗ[ℝ] X d :=
  .pi fun i => (c i • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ .proj i

lemma dilX_det (c : Fin d → ℝ) :
    LinearMap.det (dilX c) = ∏ i, c i := by
  rw [dilX, LinearMap.det_pi]
  simp

def dil (c : Letter d → ℝ) : Phase d →ₗ[ℝ] Phase d :=
  (dilX (fun i => c (.inl i))).prodMap (dilX fun i => c (.inr i))

lemma dil_det (c : Letter d → ℝ) :
    LinearMap.det (dil c) = ∏ i, c i := by
  rw [dil, LinearMap.det_prodMap, dilX_det, dilX_det, Fintype.prod_sum_type]

lemma dilation_int {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [Measure.IsAddHaarMeasure (volume : Measure V)]
    (p : V) {L : V →ₗ[ℝ] V} {J : ℝ} (hL : LinearMap.det L = J) (hJ : 0 < J)
    {f : V → E} (hf : Continuous f) :
    (∫ x, J • f (L (x - p))) = ∫ x, f x := by
  have hn : LinearMap.det L ≠ 0 := hL ▸ hJ.ne'
  rw [integral_smul, integral_sub_right_eq_self (fun x => f (L x)),
    ← integral_map L.continuous_of_finiteDimensional.aemeasurable hf.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hn,
    hL, abs_of_pos (inv_pos.mpr hJ),
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_inv_smul₀ hJ.ne']

lemma rescale_int (z : Phase d) {c : Letter d → ℝ} (hc : ∀ i, 0 < c i)
    {f : Phase d → E} (hf : Continuous f) :
    (∫ w, (∏ i, c i) • f (rescale c (w - z))) = ∫ w, f w :=
  dilation_int z (dil_det c) (Finset.prod_pos fun i _ => hc i) hf

end Dilation

section Box

/-- A box of half-width 1/2 on scaled coordinates. -/
def boxX (x : X d) (c : Fin d → ℝ) : Set (X d) :=
  Icc (fun i => x i - (c i)⁻¹ / 2) (fun i => x i + (c i)⁻¹ / 2)

lemma boxX_compact (x : X d) (c) : IsCompact (boxX x c) := isCompact_Icc

lemma boxX_vol (x : X d) {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) :
    volume.real (boxX x c) = (∏ i, c i)⁻¹ := by
  rw [boxX, Measure.real, Real.volume_Icc_pi_toReal, ← Finset.prod_inv_distrib]
  · exact Finset.prod_congr rfl (by intros; ring)
  · intro i
    change x i - (c i)⁻¹ / 2 ≤ x i + (c i)⁻¹ / 2
    price only [hc i]

lemma mem_boxX {x y : X d} {c : Fin d → ℝ} (hc : ∀ i, 0 < c i) :
    y ∈ boxX x c ↔ ∀ i, |c i * (y i - x i)| ≤ 1 / 2 := by
  change ((∀ i, x i - (c i)⁻¹ / 2 ≤ y i) ∧ (∀ i, y i ≤ x i + (c i)⁻¹ / 2)) ↔ _
  rw [← forall_and]
  exact forall_congr' (by intro i; price +props only [hc i])

lemma boxX_near {T : Type} [TopologicalSpace T] {t : T}
    {p : T → X d} {c : T → Fin d → ℝ}
    (hp : ∀ i, ContinuousAt (fun u => p u i) t)
    (hc : ∀ i, ContinuousAt (fun u => c u i) t) (hc' : ∀ i, 0 < c t i) :
    ∀ᶠ u in 𝓝 t, ∀ y : X d, (∀ i, |c u i * (y i - p u i)| ≤ 1 / 4) →
      y ∈ boxX (p t) (c t) := by
  have he : ∀ᶠ u in 𝓝 t, ∀ i, |c t i * (p u i - p t i)| < 1 / 8 ∧ 3 / 4 * c t i < c u i := by
    rw [eventually_all]
    intro i
    apply Eventually.and
    · exact (((continuousAt_const.mul ((hp i).sub continuousAt_const)).abs).eventually
        (gt_mem_nhds (by norm_num)))
    · exact (hc i).eventually (lt_mem_nhds (by price only [hc' i]))
  filter_upwards [he] with u hu y hy
  apply (mem_boxX hc').mpr
  intro i
  price only [hu i, hc' i, hy i]

def phaseBox (z : Phase d) (c : Letter d → ℝ) : Set (Phase d) :=
  boxX z.1 (fun i => c (.inl i)) ×ˢ boxX z.2 (fun i => c (.inr i))

lemma phaseBox_compact (z : Phase d) (c) : IsCompact (phaseBox z c) :=
  (boxX_compact ..).prod (boxX_compact ..)

lemma phaseBox_vol (z : Phase d) {c : Letter d → ℝ} (hc : ∀ i, 0 < c i) :
    volume.real (phaseBox z c) = (∏ i, c i)⁻¹ := by
  rw [Measure.volume_eq_prod, Measure.real, phaseBox, Measure.prod_prod, ENNReal.toReal_mul,
    ← Measure.real, ← Measure.real, boxX_vol _ (fun i => hc _), boxX_vol _ (fun i => hc _),
    Fintype.prod_sum_type, mul_inv]

lemma phaseBox_coord {z w : Phase d} {c : Letter d → ℝ} (hc : ∀ i, 0 < c i)
    (h : w ∈ phaseBox z c) (i : Letter d) :
    |c i * Axes.coord i (w - z)| ≤ 1 / 2 := by
  cases i with
  | inl i => exact (mem_boxX (fun j => hc (.inl j))).mp h.1 i
  | inr i => exact (mem_boxX (fun j => hc (.inr j))).mp h.2 i

end Box

section Packet

open scoped ContDiff

lemma base_diff : ContDiff ℝ ∞ (packetBase (d := d)) := by
  unfold packetBase dotProduct
  exact expNegInvGlue.contDiff.comp (by fun_prop)

lemma packet_diff : ContDiff ℝ ∞ (packet (d := d)) :=
  base_diff.div_const _

lemma base_supp {x : X d} (h : packetBase x ≠ 0) (i : Fin d) :
    |x i| ≤ 1 / 4 := by
  have h₁ : 0 < 1 - 16 * dotProduct x x := not_le.mp (fun hh =>
    h (expNegInvGlue.zero_of_nonpos hh))
  have h₂ : x i * x i ≤ dotProduct x x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  price only [h₁, h₂]

lemma packet_supp {x : X d} (h : packet x ≠ 0) (i : Fin d) :
    |x i| ≤ 1 / 4 := by
  refine base_supp (fun hh => h ?_) i
  rw [packet, hh, zero_div]

lemma packet_even (x : X d) : packet (-x) = packet x := by
  simp [packet, packetBase]

lemma packet_norm : (∫ x : X d, packet x ^ 2) = 1 := by
  have hc : Continuous (fun x : X d => packetBase x ^ 2) := base_diff.continuous.pow 2
  have hk : HasCompactSupport (fun x : X d => packetBase x ^ 2) := by
    refine .of_support_subset_isCompact (boxX_compact 0 (fun _ => 1)) (fun x hx =>
      (mem_boxX (fun _ => zero_lt_one)).mpr fun i => ?_)
    have hn : packetBase x ≠ 0 := fun he => hx (by simp [he])
    simp only [Pi.zero_apply, sub_zero, one_mul]
    exact (base_supp hn i).trans (by norm_num)
  have hz : 0 < packetBase (0 : X d) := expNegInvGlue.pos_of_pos (by simp)
  have hp := integral_pos_of_integrable_nonneg_nonzero (μ := volume) hc
    (hc.integrable_of_hasCompactSupport hk) (fun _ => sq_nonneg _) (pow_ne_zero _ hz.ne')
  simp_rw [packet, div_pow, Real.sq_sqrt hp.le]
  rw [integral_div, div_self hp.ne']

end Packet

section Geometry

variable {P : Plan d} {m : ℝ} {s : ℋ ℝ} {a : ℋ (Symb d E)}
  {k : ℕ∞} {z : ℋ (Phase d)} {ξ : ℋ (X d)}

/-- A sublinear displacement costs nothing in frequency weights. -/
lemma jet_near_freq (ha : P.S m s a k) {b : ℝ} (hb : b < 1)
    (h : ∀ i, P.g.Dom (z.2 i - ξ i) (P.L ξ ^ b)) :
    P.g.Sym k a z (P.cap ξ) (s * P.L ξ ^ m) := by
  have hp := P.one_le_L ξ
  have hp' := P.one_le_L z.2
  have h₁ : P.g.Dom (z.2 - ξ) (P.L ξ ^ b) := Dom.pi h
  have h₂ : P.g.Dom (ξ - z.2) (P.L ξ ^ b) := h₁.neg.congr (Ev.all (neg_sub ..))
  have h₃ : P.g.Dom (P.L ξ) (P.L z.2) := by
    rcases dom_L_or P h₂ with g | g
    · exact g
    dominance only [g, hb, hp, hp']
  have h₄ : P.g.Dom (P.L z.2) (P.L ξ) := by
    rcases dom_L_or P h₁ with g | g
    · exact g
    dominance only [g, hb, hp, hp']
  refine ((ha.jet z).mono ?_).cost (fun i => ?_)
  · dominance only [h₃, h₄, hp, hp']
  unfold Plan.cap
  dominance only [h₃, h₄, hp, hp']

variable {e : Letter d → ℝ}

/-- Coordinate displacement jet from membership of the base point in the scaled box. -/
lemma jet_shift {i : Letter d} {p : ℋ ℝ}
    (h : Ev (|P.L z.2 ^ e i * (p - Axes.coord i z)| ≤ 1 / 2)) :
    P.g.Sym ⊤ (fun v => p - Axes.coord i v) z (fun j => P.L z.2 ^ e j)
      (P.L z.2 ^ (- e i)) := by
  refine ((Drift.const p).sub (Drift.coord_self i ?_)).sym ?_
  · dominance only [P.L_pos z.2]
  · change P.g.Dom (p - Axes.coord i z) _
    dominance only [P.L_pos z.2, h]

lemma jet_weight (P : Plan d) (z : ℋ (Phase d)) (he : ∀ i, P.cost i ≤ e i) (m : ℝ) :
    P.g.Sym ⊤ (fun v => P.L v.2 ^ m) z (fun j => P.L z.2 ^ e j)
      (P.L z.2 ^ m) := by
  refine (((P.s_weight m).jet z).mono (by dominance only)).cost (fun i => ?_)
  unfold Plan.cap
  dominance only [P.one_le_L z.2, he i]

lemma jet_arg (he : ∀ i, P.cost i ≤ e i) {i : Letter d} {p : ℋ ℝ}
    (h : Ev (|P.L z.2 ^ e i * (p - Axes.coord i z)| ≤ 1 / 2)) :
    P.g.Sym ⊤ (fun v => P.L v.2 ^ e i * (p - Axes.coord i v)) z
      (fun j => P.L z.2 ^ e j) 1 := by
  refine ((jet_weight P z he _).mul (jet_shift h)).mono ?_
  dominance only [P.L_pos z.2]

lemma jet_post {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Gauge} {c : ℋ (Letter d → ℝ)}
    {f : ℋ (Symb d F)} {g : F → E}
    (hf : G.Sym ⊤ f z c 1) (hb : Ev (‖f z‖ ≤ 1 / 2))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    G.Sym ⊤ (fun v => g (f v)) z c 1 := by
  refine hf.smooth (fun _ _ => hg.contDiffAt) (.of_compact (isCompact_closedBall 0 (1 / 2)) ?_)
  simpa only [Metric.mem_closedBall, dist_zero_right]

end Geometry

section Integration

variable {G : Gauge} [CompleteSpace E]
  {Y : Type} [Nonempty Y] [MeasureSpace Y] [TopologicalSpace Y]
  [T2Space Y] [BorelSpace Y] [IsFiniteMeasureOnCompacts (volume : Measure Y)]
  {f : ℋ (Y → Symb d E)} {z : ℋ (Phase d)} {c : ℋ (Letter d → ℝ)}
  {s : ℋ ℝ} {K : ℋ (Set Y)} {U : ℋ (Set (Phase d))}

variable [SecondCountableTopology Y]

/-- Integrate with support in a compact `K` locally, uniform jets on a neighborhood
`U`: costs the volume. Only continuity required in the integration variable. -/
lemma jet_integral (hK : Ev (IsCompact K)) (hU : Ev (U ∈ 𝓝 z))
    (hsupp : Ev (∀ᶠ v in 𝓝 z, ∀ y ∉ K, f y v = 0))
    (hc : Ev (∀ v, Continuous (fun y => f y v)))
    (h : ∀ (v : ℋ (Phase d)), Ev (v ∈ U) →
      ∀ y : ℋ Y, Ev (y ∈ K) → G.Sym ⊤ (f y) v c s) :
    G.Sym ⊤ (fun v => ∫ y, f y v) z c (volume.real K * s) := by
  have hf : Ev (IsFiniteMeasure (volume.restrict K)) := by
    evt [hK]
    exact isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hae : Ev (∀ᵐ y ∂volume.restrict K, y ∈ K) := by
    evt [hK]
    exact ae_restrict_mem hK.measurableSet
  have hm : G.MassDom (volume.restrict K) (fun _ => s) (volume.real K * s) := by
    simpa [Measure.real] using MassDom.finite hf (Ev.all aestronglyMeasurable_const)
      (fun _ => Dom.refl (G := G) (a := s))
  refine (sym_integral_uniform hU (f := fun v y => f y v)
    (hc.mono fun c v _ => (c v).aestronglyMeasurable) hae hm h).2.congr ?_
  evt [hsupp]
  exact hsupp.mono fun _ hv => (setIntegral_eq_integral_of_forall_compl_eq_zero hv).symm

/-- When jet estimates hold everywhere with scales given by powers of `L`. -/
lemma jet_integral_L (P : Plan d) (m : ℝ) {e : Letter d → ℝ} (hK : Ev (IsCompact K))
    (hsupp : Ev (∀ᶠ v in 𝓝 z, ∀ y ∉ K, f y v = 0))
    (hc : Ev (∀ v, Continuous (fun y => f y v)))
    (h : ∀ (v : ℋ (Phase d)) (y : ℋ Y), Ev (y ∈ K) →
      P.g.Sym ⊤ (f y) v (fun i => P.L v.2 ^ e i) (s * P.L v.2 ^ m)) :
    P.g.Sym ⊤ (fun v => ∫ y, f y v) z (fun i => P.L z.2 ^ e i)
      (volume.real K * (s * P.L z.2 ^ m)) := by
  have hU : Ev ({v : Phase d | P.L z.2 ≤ 2 * P.L v.2 ∧ P.L v.2 ≤ 2 * P.L z.2} ∈ 𝓝 z) := by
    evt [P.L_pos z.2] with hp
    have hl : ContinuousAt (fun v : Phase d => P.L v.2) z :=
      ((continuous_brR P.R).comp continuous_snd).continuousAt
    filter_upwards [hl (Icc_mem_nhds (a := P.L z.2 / 2) (b := 2 * P.L z.2) (by price) (by price))]
      with v hv
    obtain ⟨hl, hr⟩ := hv
    exact ⟨by price, hr⟩
  refine jet_integral hK hU hsupp hc fun v hv y hy => ?_
  obtain ⟨hl, hr⟩ := Ev.and_iff.mp hv
  refine ((h v y hy).mono ?_).cost (fun i => ?_) <;>
    dominance only [hl, hr, P.L_pos v.2, P.L_pos z.2]

end Integration

open scoped ContDiff

lemma diff_weight {r : ℝ} (hr : 0 < r) (m : ℝ) :
    ContDiff ℝ ∞ (fun x : X d => brR r x ^ m) := by
  refine ContDiff.rpow_const_of_ne ?_ (fun x => (brR_pos hr x).ne')
  unfold brR dotProduct
  simp_rw [Real.sqrt_eq_rpow]
  refine ContDiff.rpow_const_of_ne (by fun_prop) (fun x => ?_)
  exact (add_pos_of_pos_of_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).ne'

end

/-!
# Regularizing with phase-space moments

Through depth r the raw symbol is smoothed on boxes of exponents
cᵢ = sharp.cost i + gap. The mollifier reproduces polynomials through
degree r. At the point under test subtract the Taylor polynomial: the
residual has a size gain r*gap throughout the box. Thus its regularization
has small full jet since differentiating the kernel only costs cᵢ.
-/

open Torus Gauge RuleAux
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {d : ℕ}

open MeasureTheory Set Filter Topology
open scoped ContDiff

attribute [local instance] phase_haar

namespace Smooth

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Kernel

lemma moll_diff (n : ℕ) : ContDiff ℝ ∞ (moll (d := d) n) := by
  induction n with
  | zero =>
    exact ((packet_diff.comp contDiff_fst).pow 2).mul ((packet_diff.comp contDiff_snd).pow 2)
  | succ n ih =>
    rw [moll]
    have h := ih.comp ((contDiff_const (c := (2 : ℝ))).smul contDiff_id)
    exact ((contDiff_const.mul h).sub ih).div_const _

lemma moll_supp {n : ℕ} {z : Phase d} (h : moll n z ≠ 0) (i : Letter d) :
    |Axes.coord i z| ≤ 1 / 4 := by
  induction n generalizing z with
  | zero =>
    cases i with
    | inl i => exact packet_supp (x := z.1) (fun he => h (by simp [moll, he])) i
    | inr i => exact packet_supp (x := z.2) (fun he => h (by simp [moll, he])) i
  | succ n ih =>
    by_cases hz : moll n z = 0
    · have h' := ih (z := (2 : ℝ) • z)
        (fun he => h (by simp only [moll, hz, he, mul_zero, sub_self, zero_div]))
      rw [map_smul, smul_eq_mul] at h'
      price only [h']
    exact ih hz

def K (n : ℕ) (c : Letter d → ℝ) (z w : Phase d) :=
  (∏ i, c i) * moll n (rescale c (w - z))

variable {c : Letter d → ℝ} {n : ℕ} {z w : Phase d}

lemma K_cont (n : ℕ) (c : Letter d → ℝ) (z : Phase d) : Continuous (K n c z) :=
  continuous_const.mul ((moll_diff _).continuous.comp
    ((dil c).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)))

lemma K_supp (h : K n c z w ≠ 0) (i : Letter d) :
    |c i * Axes.coord i (w - z)| ≤ 1 / 4 := by
  have hh := moll_supp (right_ne_zero_of_mul h) i
  cases i <;> exact hh

lemma K_switch {p : Phase d → Letter d → ℝ} (n : ℕ)
    (hp : ∀ i, ContinuousAt (fun v => p v i) z) (hp' : ∀ i, 0 < p z i) :
    ∀ᶠ v in 𝓝 z, ∀ w ∉ phaseBox z (p z), K n (p v) v w = 0 := by
  have hf := boxX_near (p := Prod.fst) (c := fun v i => p v (.inl i))
    (fun i => by fun_prop) (fun _ => hp _) (fun _ => hp' _)
  have hs := boxX_near (p := Prod.snd) (c := fun v i => p v (.inr i))
    (fun i => by fun_prop) (fun _ => hp _) (fun _ => hp' _)
  filter_upwards [hf, hs] with v hv hv' w hw
  by_contra hn
  exact hw ⟨hv _ (fun i => K_supp hn (.inl i)), hv' _ (fun i => K_supp hn (.inr i))⟩

lemma K_compact (hc : ∀ i, 0 < c i) : HasCompactSupport (K n c z) := by
  refine .of_support_subset_isCompact (phaseBox_compact z c) fun w hw => ?_
  by_contra hn
  exact hw ((K_switch n (p := fun _ => c) (fun _ => continuousAt_const) hc).self_of_nhds w hn)

lemma K_int (hc : ∀ i, 0 < c i) {f : Symb d E} (hf : Continuous f) :
    Integrable (fun w => K n c z w • f w) :=
  ((K_cont ..).smul hf).integrable_of_hasCompactSupport (K_compact hc).smul_right

lemma K_zero_mass (hc : ∀ i, 0 < c i) : (∫ w, K 0 c z w) = 1 := by
  refine (rescale_int z hc (moll_diff 0).continuous).trans ?_
  rw [Measure.volume_eq_prod]
  exact (integral_prod_mul (fun y => packet y ^ 2) (fun y => packet y ^ 2)).trans
    (by rw [packet_norm, one_mul])

def aff (z : Phase d) (a : ℝ) (w : Phase d) := z + a • (w - z)

lemma aff_diff (z : Phase d) (a : ℝ) : ContDiff ℝ ∞ (aff z a) := by unfold aff; fun_prop

lemma K_rec : (2 ^ (n + 1) - 1) * K (n + 1) c z w + K n c z w =
    2 ^ (2 * d) * (2 ^ (n + 1) * K n c z (aff z 2 w)) := by
  unfold K
  rw [show rescale c (aff z 2 w - z) = (2 : ℝ) • rescale c (w - z) from
    (by rw [aff, add_sub_cancel_left]; exact (dil c).map_smul _ _), moll]
  have hp : 1 < (2 : ℝ) ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
  dsimp only
  rw [mul_left_comm, mul_div_cancel₀ _ (sub_ne_zero.mpr hp.ne')]
  ring

lemma aff_two_int (z : Phase d) {f : Symb d E} (hf : Continuous f) :
    (∫ w, (2 : ℝ) ^ (2 * d) • f (aff z 2 w)) = ∫ w, f w := by
  refine Eq.trans ?_ (integral_add_left_eq_self f z)
  have h := rescale_int z (c := fun _ => 2) (fun _ => by norm_num)
    (hf.comp (continuous_const.add continuous_id) (f := fun v => z + v))
  simpa [two_mul] using! h

/-- Richardson extrapolation in integral form. On a test polynomial of degree
`n+1`, the term inside on the RHS is a polynomial of degree at most `n`. -/
lemma K_ric (hc : ∀ i, 0 < c i) {f : Symb d E} (hf : Continuous f) :
    ((2 : ℝ) ^ (n + 1) - 1) • (∫ w, K (n + 1) c z w • f w) =
    ∫ w, K n c z w • ((2 : ℝ) ^ (n + 1) • f (aff z (1 / 2) w) - f w) := by
  have hg : Continuous (fun w => (2 : ℝ) ^ (n + 1) • f (aff z (1 / 2) w)) :=
    continuous_const.smul (hf.comp (aff_diff ..).continuous)
  simp_rw [smul_sub]
  rw [integral_sub (K_int hc hg) (K_int hc hf), eq_sub_iff_add_eq, ← integral_smul,
    ← integral_add]
  case hf => exact (K_int hc hf).smul _
  case hg => exact K_int hc hf
  refine Eq.trans ?_ (aff_two_int z ((K_cont ..).smul hg))
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [show aff z (1 / 2) (aff z 2 w) = w by unfold aff; module,
    smul_smul, ← add_smul, K_rec]
  module

end Kernel

section Reproduce

variable {f : Symb d E} {c : Letter d → ℝ} {n : ℕ}

lemma diff_pds (hf : ContDiff ℝ ∞ f) (w : List (Letter d)) : Differentiable ℝ (pds w f) :=
  fun _ => CAt.diff1 (CAt.pds hf.contDiffAt w le_top)

lemma pds_dilate (hf : ContDiff ℝ ∞ f) (z : Phase d) (a b : ℝ) (w : List (Letter d)) :
    pds w (fun y => b • f (aff z a y)) =
      fun y => (b * a ^ w.length) • pds w f (aff z a y) := by
  funext y
  have ha x : HasFDerivAt (aff z a) (a • ContinuousLinearMap.id ℝ (Phase d)) x :=
    (((hasFDerivAt_id x).sub_const z).const_smul a).const_add z
  simpa [smul_smul, mul_comm] using pds_steps_clm (b • ContinuousLinearMap.id ℝ E)
    id (fun _ => a) (x := y) (fun x => (ha x).differentiableAt) (fun x i => pd_of i (ha x))
    w (CAt.lower hf.contDiffAt le_top)

lemma top_const (hf : ContDiff ℝ ∞ f)
    (hh : ∀ w : List (Letter d), w.length = n + 1 → ∀ y, pds w f y = 0)
    (w : List (Letter d)) (hw : w.length = n) (x y : Phase d) :
    pds w f x = pds w f y := by
  refine is_const_of_fderiv_eq_zero (diff_pds hf w) (fun z => ?_) x y
  have hp (i) : pd i (pds w f) z = 0 := hh (i::w) (by simp [hw]) z
  refine ContinuousLinearMap.ext (fun u => ?_)
  rw [fderiv_eq_sum]
  simp [hp]

/-- Richardson extrapolation reproduces polynomials. -/
lemma K_poly [CompleteSpace E] (hc : ∀ i, 0 < c i) (z : Phase d)
    (hf : ContDiff ℝ ∞ f)
    (hh : ∀ w : List (Letter d), w.length = n + 1 → ∀ y, pds w f y = 0) :
    (∫ w, K n c z w • f w) = f z := by
  induction n generalizing f with
  | zero =>
    have he (w) : f w = f z := top_const hf hh [] rfl w z
    calc
      _ = ∫ w, K 0 c z w • f z := integral_congr_ae (Eventually.of_forall fun w =>
        congrArg _ (he w))
      _ = _ := by rw [integral_smul_const, K_zero_mass hc, one_smul]
  | succ n ih =>
    have hg : ContDiff ℝ ∞ (fun y => (2 : ℝ) ^ (n + 1) • f (aff z (1 / 2) y)) :=
      contDiff_const.smul (hf.comp (aff_diff ..))
    have hp : 1 < (2 : ℝ) ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
    apply smul_right_injective _ (sub_ne_zero.mpr hp.ne')
    refine (K_ric hc hf.continuous).trans ((ih (hg.sub hf) ?_).trans ?_)
    · intro w hw y
      rw [pds_sub w (CAt.lower hg.contDiffAt le_top) (CAt.lower hf.contDiffAt le_top),
        pds_dilate hf, hw, ← mul_pow]
      beta_reduce
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_smul,
        top_const hf hh w hw _ y, sub_self]
    · simp [aff, sub_smul]

end Reproduce

section Exact

variable (r : ℕ) (p : Rates d) (g R : ℝ)

def rate (z : Phase d) (i : Letter d) := brR R z.2 ^ (p.cost i + g)

lemma per_exact {a : Symb d E} (ha : ∀ ξ, Per fun x => a (x, ξ)) (ξ : X d) :
    Per fun x => regularize r p g R a (x, ξ) := by
  intro x k
  dsimp only [regularize]
  rw [← integral_add_right_eq_self _ (step k, 0)]
  have ha' (w : Phase d) : a (w + (step k, 0)) = a w := by
    rcases w with ⟨x, y⟩
    change a (x + step k, y + 0) = _
    rw [add_zero]
    exact ha y x k
  have he (w : Phase d) : w + (step k, 0) - (x + step k, ξ) = w - (x, ξ) := by
    rw [show (x + step k, ξ) = (x, ξ) + (step k, 0) from Prod.ext rfl (add_zero _).symm]
    abel
  simp only [ha', mollKernel, he]

lemma rate_pos (hR : 1 ≤ R) (z : Phase d) (i) : 0 < rate p g R z i :=
  Real.rpow_pos_of_pos (brR_pos (zero_lt_one.trans_le hR) _) _

variable {R} {a b : Symb d E}

lemma kernel_int (hR : 1 ≤ R) (ha : Continuous a) (z : Phase d) :
    Integrable (fun w => mollKernel r p g R z w • a w) :=
  K_int (rate_pos p g R hR z) ha

lemma add_exact (hR : 1 ≤ R) (ha : Continuous a) (hb : Continuous b) :
    regularize r p g R (a + b) = regularize r p g R a + regularize r p g R b := by
  funext z
  simp only [regularize, Pi.add_apply, smul_add]
  exact integral_add (kernel_int r p g hR ha z) (kernel_int r p g hR hb z)

lemma map_exact [CompleteSpace E] [CompleteSpace F]
    (hR : 1 ≤ R) (ha : Continuous a) (L : E →L[ℝ] F) :
    regularize r p g R (L ∘ a) = L ∘ regularize r p g R a := by
  funext z
  simp only [regularize, Function.comp_apply, ← L.map_smul]
  exact L.integral_comp_comm (kernel_int r p g hR ha z)

lemma poly_exact [CompleteSpace E] (hR : 1 ≤ R)
    (hf : ContDiff ℝ ∞ a)
    (hh : ∀ w : List (Letter d), w.length = r + 1 → ∀ y, pds w a y = 0) :
    regularize r p g R a = a :=
  funext fun z => K_poly (rate_pos p g R hR z) z hf hh

end Exact

section Jets

variable (B : Bridge d)

def e (i : Letter d) : ℝ := B.sharp.cost i + B.gap

def total : ℝ := ∑ i, e B i

def cap [Cur] (z : Phase d) (i : Letter d) : ℝ := B.L z.2 ^ e B i

def support [Cur] (z : Phase d) := phaseBox z (cap B z)

def ker [Cur] (r : ℕ) := mollKernel r B.sharp B.gap B.R

def reg [Cur] (r : ℕ) (a : Symb d E) := regularize r B.sharp B.gap B.R a

lemma e_lower (i : Letter d) : B.raw.cost i ≤ e B i := le_add_of_nonneg_right B.gap_pos.le

lemma prod_cap [Cur] (hR : 1 ≤ B.R) (z : Phase d) :
    (∏ i, cap B z i) = B.L z.2 ^ total B :=
  (Real.rpow_sum_of_pos (zero_lt_one.trans_le (hR.trans (B.R_le_L z.2))) _ _).symm

lemma cap_pos [Cur] (hR : 1 ≤ B.R) (z : Phase d) (i) : 0 < cap B z i :=
  rate_pos B.sharp B.gap B.R hR z i

/-- One fixed box captures the kernel support locally. -/
lemma ker_switch [Cur] (hR : 1 ≤ B.R) (r : ℕ) (z : Phase d) :
    ∀ᶠ v in 𝓝 z, ∀ y ∉ support B z, ker B r v y = 0 :=
  K_switch r (fun i => ((diff_weight (zero_lt_one.trans_le hR) (e B i)).continuous.comp
    continuous_snd).continuousAt) (cap_pos B hR z)

def arg [Cur] (y v : Phase d) := rescale (cap B v) (y - v)

lemma arg_coord [Cur] (y v : Phase d) (i : Letter d) :
    Axes.coord i (arg B y v) = cap B v i * (Axes.coord i y - Axes.coord i v) := by
  cases i <;> rfl

/-- Regularization kernel has a full jet bound. The order pays for the inverse
volume factor. -/
lemma ker_jet (r : ℕ) (y z : ℋ (Phase d)) :
    B.g.Sym ⊤ (fun v => ker B r v y) z (cap B z) (B.L z.2 ^ total B) := by
  by_cases h : Ev (y ∈ support B z)
  · have hb : Ev (∀ i, |cap B z i * (Axes.coord i y - Axes.coord i z)| ≤ 1 / 2) := by
      evt [h, B.one_le_R] with h hR
      simpa only [map_sub] using phaseBox_coord (cap_pos B hR z) h
    have ha : B.g.Sym ⊤ (arg B y) z (cap B z) 1 := by
      refine Sym.of_coord (fun i => ?_)
      simp only [arg_coord]
      exact jet_arg (P := B.raw) (e_lower B) (hb.mono fun hh => hh i)
    have hn : Ev (‖arg B y z‖ ≤ 1 / 2) := by
      evt [hb]
      have h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
      rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg h₀, pi_norm_le_iff_of_nonneg h₀]
      exact ⟨fun i => hb (.inl i), fun i => hb (.inr i)⟩
    have hw : B.g.Sym ⊤ (fun v => B.L v.2 ^ total B) z (cap B z) (B.L z.2 ^ total B) :=
      jet_weight B.raw z (e_lower B) _
    refine ((hw.mul (jet_post ha hn (moll_diff r))).mono (by dominance only)).congr ?_
    evt [B.one_le_R] with hR
    refine Eventually.of_forall fun v => ?_
    exact congrArg (· * moll r (arg B y v)) (prod_cap B hR v)
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr h, B.one_le_R] with hh hR
    exact (ker_switch B hR r z).mono fun _ hv => hv _ hh

/-- Regularized jet bound, from a value bound on the box. -/
lemma reg_jet [CompleteSpace E] (r : ℕ) {z : ℋ (Phase d)} {s : ℋ ℝ}
    {a : ℋ (Symb d E)} (hc : Ev (Continuous a))
    (h : ∀ y : ℋ (Phase d), Ev (y ∈ support B z) → B.g.Dom (a y) s) :
    B.g.Sym ⊤ (reg B r a) z (cap B z) s := by
  refine (jet_integral_L (f := fun y v => ker B r v y • a y) (K := support B z) (s := s)
    B.toPlan (total B) (Ev.all (fun [_] => phaseBox_compact ..)) ?_ ?_ ?_).mono ?_
  · evt [B.one_le_R] with hR
    filter_upwards [ker_switch B hR r z] with v hv y hy
    rw [hv y hy, zero_smul]
  · evt [hc]
    exact fun v => (K_cont ..).smul hc
  · exact fun v y hy =>
      ((ker_jet B r y v).smul (Sym.const (h y hy))).mono (by dominance only)
  · have he : Ev (volume.real (support B z) = (B.L z.2 ^ total B)⁻¹) := by
      evt [B.one_le_R] with hR
      rw [support, phaseBox_vol z (cap_pos B hR z), prod_cap B hR]
    dominance! only [he, B.L_pos z.2]

def poly (r : ℕ) (a : Symb d E) (z : Phase d) : Symb d E :=
  (tape r a z).evalAt z

lemma poly_diff (r : ℕ) (a : Symb d E) (z : Phase d) :
    ContDiff ℝ ∞ (poly r a z) :=
  contDiff_iff_contDiffAt.mpr (Tape.cAt_evalAt _ _ (k := ⊤))

variable {B} {r : ℕ} {m : ℝ} {s : ℋ ℝ} {a : ℋ (Symb d E)} {z y : ℋ (Phase d)}

lemma poly_bound (ha : B.raw.S m s a r) (z : ℋ (Phase d)) (w : List (Letter d)) :
    B.g.Dom (pds w (poly r a z) z) (s * B.L z.2 ^ (m + B.sharp.deg w)) := by
  by_cases hw : w.length ≤ r
  · refine (ha.bound w (by exact_mod_cast hw) z).congr ?_
    evt [(ha.jet z).uc r le_rfl] with h
    exact (congrFun (Tape.tape_evalAt (tape_symm h) z) ⟨_, hw⟩).symm
  · refine Dom.zero.congr ?_
    evt [(ha.jet z).uc r le_rfl] with h
    exact (Tape.pds_evalAt_higher (tape_symm h) (not_le.mp hw) z z).symm

/-- Local Taylor error on the box. -/
lemma poly_err (ha : B.raw.S m s a r) (hy : Ev (y ∈ support B z)) :
    B.g.Dom (a y - poly r a z y) (s * B.L z.2 ^ (m - B.gap * r)) := by
  have hp := B.one_le_L z.2
  have hc (i : Letter d) :
      Ev (|B.L z.2 ^ (B.sharp.cost i + B.gap) * Axes.coord i (y - z)| ≤ 1 / 2) := by
    evt [hy, B.one_le_R] with hy hR
    exact phaseBox_coord (cap_pos B hR z) hy i
  have hv : B.g.Box (B.raw.cap z.2) (y - z) (B.L z.2 ^ (-B.gap)) := by
    intro i
    change B.g.Dom (B.L z.2 ^ B.sharp.cost i * Axes.coord i (y - z)) _
    dominance only [hp, hc i]
  have hs (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) :
      B.g.TopBound r a (z + t • (y - z)) (B.raw.cap z.2) (s * B.L z.2 ^ m) := by
    refine Sym.topBound (jet_near_freq ha (sub_lt_self 1 B.gap_pos) (fun i => ?_))
    change B.g.Dom (z.2 i + t * Axes.coord (.inr i) (y - z) - z.2 i)
      (B.L z.2 ^ (1 - B.gap))
    simp only [add_sub_cancel_left]
    have hnt : Ev (|t| ≤ 1) := ht.mono (fun h => by price only [h.1, h.2])
    dominance! only [hp, hc (.inr i), B.sharp.cost_lb (.inr i), hnt]
  have hz := hs 0 (Ev.all (by simp))
  simp only [zero_smul, add_zero] at hz
  have h₁ := TopBound.taylor (x := z) hs hv
  have h₂ := hz.iter (u := fun _ => y - z) (fun _ => hv)
  have h₃ := h₂.clm ((r.factorial : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E)
  refine ((h₁.sub h₃).trans ?_).congr ?_
  · dominance only [hp]
  · evt [hz.reg] with h
    rw [poly, evalAt_radPoly h, add_sub_cancel]
    rw [radPoly, radPoly, Finset.sum_range_succ, sub_add_eq_sub_sub]
    rfl

/-- From polynomial reproduction and regularized jet bound for the Taylor error. -/
lemma defect_sym [CompleteSpace E] (ha : B.raw.S m s a r) (z : ℋ (Phase d)) :
    B.g.Sym ⊤ (reg B r a - poly r a z) z (cap B z)
      (s * B.L z.2 ^ (m - B.gap * r)) := by
  have hc : Ev (Continuous (a - poly r a z)) := by
    evt [ha.continuous] with h
    exact h.sub (poly_diff ..).continuous
  refine (reg_jet B r hc (fun y hy => poly_err ha hy)).congr ?_
  evt [hc, B.one_le_R, (ha.jet z).uc r le_rfl] with hc hR hr
  apply EventuallyEq.of_eq
  have he : reg B r (poly r a z) = poly r a z :=
    poly_exact _ _ _ hR (poly_diff ..) fun w hw =>
      Tape.pds_evalAt_higher (tape_symm hr) (by omega) z
  have hh := add_exact r B.sharp B.gap hR hc (poly_diff r a z).continuous
  change reg B r _ = reg B r _ + reg B r (poly r a z) at hh
  rw [sub_add_cancel, he] at hh
  exact sub_eq_iff_eq_add.mpr hh

variable (B) in
lemma prod_cap_word [Cur] {z : Phase d} (hp : 0 < B.L z.2) (w : List (Letter d)) :
    (w.map (cap B z)).prod = B.L z.2 ^ (B.sharp.deg w + B.gap * w.length) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, cap, Rates.deg_cons, List.length_cons,
      ← Real.rpow_add hp]
    congr 1
    unfold e
    push_cast
    ring

variable [CompleteSpace E]

lemma reg_uc (ha : B.raw.S m s a r) (z : ℋ (Phase d)) :
    UCAt ⊤ (reg B r a) z := by
  intro j hj
  evt [(defect_sym ha z).uc j hj] with h
  have hp : CAt j (poly r a z) z := CAt.lower (poly_diff ..).contDiffAt le_top
  rw [← sub_add_cancel (reg B r a) (poly r a z)]
  exact h.add hp

/-- Reading off the error for each derivative. Note negative gain after `r`. -/
lemma reg_bound (ha : B.raw.S m s a r) (z : ℋ (Phase d)) (w : List (Letter d)) :
    B.g.Dom (pds w (reg B r a) z - pds w (poly r a z) z)
      (s * B.L z.2 ^ (m + B.sharp.deg w - B.gap * (r - w.length))) := by
  refine (((defect_sym ha z).bound w le_top).congr ?_).congr_right ?_
  · evt [reg_uc ha z w.length le_top] with h
    exact pds_sub w h (Tape.cAt_evalAt _ _ _)
  · evt [B.L_pos z.2] with hp
    rw [prod_cap_word B hp, mul_assoc, ← Real.rpow_add hp]
    congr 2
    ring

lemma reg_low (ha : B.raw.S m s a r) (w : List (Letter d)) (hw : w.length ≤ r)
    (z : ℋ (Phase d)) :
    B.g.Dom (pds w (reg B r a) z - pds w a z)
      (s * B.L z.2 ^ (m + B.sharp.deg w - B.gap * (r - w.length))) := by
  refine (reg_bound ha z w).congr ?_
  evt [(ha.jet z).uc r le_rfl] with h
  exact congrArg _ (congrFun (Tape.tape_evalAt (tape_symm h) z) ⟨w, hw⟩)

/-- Summarize as representation. For `lift`, the error fits thanks to the gap
between derivative costs; note also the polynomial jet is zero after `r`. -/
lemma reg_rep (hgap : ∀ w : List (Letter d), B.gap * w.length ≤ B.deg w - B.sharp.deg w)
    (ha : B.raw.S m s a r) :
    B.Rep r m s a (reg B r a) := by
  refine ⟨ha, fun w hw => Plan.S.of_bound ?_ ?_ (fun v _ z => ?_), reg_low ha⟩
  · evt [ha.per] with hp
    exact per_pds (per_exact _ _ _ _ hp) w
  · intro j _
    refine Ev.forall_iff.mpr fun z => ?_
    evt [reg_uc ha z (j + w.length) le_top] with h
    exact CAt.pds h w (by simp)
  · have hh := reg_bound ha z (v ++ w)
    have hp := poly_bound ha z (v ++ w)
    rw [Rates.deg_append] at hh hp
    refine ((hh.trans ?_).add (hp.trans ?_)).congr ?_
    · rw [List.length_append, Nat.cast_add]
      dominance only [hgap v, hw, B.gap_pos, B.one_le_L z.2]
    · dominance only [hgap v, B.one_le_L z.2, B.gap_pos]
    · exact Ev.all (by intro; rw [sub_add_cancel, pds_append])

end Jets

section Time
open scoped EO

open TimeAux

section

variable [Cur] {B : Bridge d} (hR : 1 ≤ B.R) (r : ℕ) {I : Set ℝ}
  {a b : ℝ → Symb d E} {t : ℝ}

include hR

lemma ker_compact (z : Phase d) : HasCompactSupport (ker B r z) := K_compact (cap_pos B hR z)

lemma reg_cont_time (ha : Joint I a) (z : Phase d) :
    ContinuousOn (fun t => reg B r (a t) z) I := by
  have hc : Continuous (ker B r z) := K_cont ..
  exact continuousOn_integral_of_compact_support (ker_compact hR r z)
    (fun p hp => ((hc.comp continuous_snd).continuousAt.smul (ha _ hp.1 _)).continuousWithinAt)
    (fun _ _ _ hw => smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hw) _)

lemma reg_dt (ho : IsOpen I) (ha : Joint I a) (hb : Joint I b)
    (hab : ∀ t ∈ I, ∀ z, HasDerivAt (a · z) (b t z) t) (ht : t ∈ I) (z : Phase d) :
    HasDerivAt (fun s => reg B r (a s) z) (reg B r (b t) z) t := by
  let S := tsupport (ker B r z)
  have hc : Continuous (ker B r z) := K_cont ..
  have hS : IsCompact S := ker_compact hR r z
  have e (f : Symb d E) : reg B r f z = ∫ w in S, ker B r z w • f w := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => ?_)).symm
    exact smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hw) _
  simp_rw [e]
  refine hasDerivAt_setIntegral_compact hS (ho.mem_nhds ht)
    (g := fun s w => ker B r z w • b s w) ?_ ?_
    (fun s hs w _ => (hab s hs w).const_smul _)
  · exact fun s hs => (hc.smul (continuous_iff_continuousAt.mpr fun w =>
      (ha s hs w).comp (continuousAt_const.prodMk continuousAt_id))).continuousOn
  · exact fun p hp =>
      ((hc.comp continuous_snd).continuousAt.smul (hb _ hp.1 _)).continuousWithinAt

end

variable {B : Bridge d} {r : ℕ} {m : ℝ} {s : ℋ ℝ} {a : ℋ (ℝ → Symb d E)}
  {T : Clock} {q : ℕ∞}

lemma chain (ha : B.raw.TS T q m s a r) (j : ℕ) (hj : (j + 1 : ℕ) ≤ q) :
    Step T (fun t => reg B r (dts j a t)) (fun t => reg B r (dts (j + 1) a t)) := by
  have hl : (j : ℕ∞) ≤ q := by enat_omega
  evt [B.one_le_R, T.isOpen, ha.joint j hl [] (by simp), ha.joint _ hj [] (by simp),
    step_dts ha j hj] with hR ho ha hb h
  exact fun _ ht => reg_dt hR r ho ha hb h ht

end Time
end Smooth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Impl
