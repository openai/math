module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Outer L¹, L² gauges

`Gauge.L1 μ`, `Gauge.L2 μ` on raw functions (`Gauge.L p μ` uniformly). Upon
ae strong measurability, these are the usual L¹ and L², respectively. But
we can estimate without knowing or tracking measurability: they use integrable
majorants.

Both the ball and asymptotic API use dot notation with an `l` prefix.
For the asymptotic API (second half of file), open `SB Gauge Ultra`, and write
`f ≲g[b, L2 μ] r` etc. as in `Gauge.Ultra`. Examples of names:

* `hf.ladd hg`, `hf.lnorm`;
* `hf.ldom h` by asymptotic domination (`h`: pointwise ‖g x‖ ≲ ‖f x‖);
  `ldomOn` to restrict to internal full-measure set;
  `lscale` for ≲ s * ‖f x‖;
  `lpair` for sum of norms; `lcs` for product (Cauchy-Schwarz);
* `hf.lintegral`, `hf.lintegral_sq`, `hf.lsq` (L¹ for norm-square);
* `hf.lmeasure`, `hf.lrestrict`, `hf.lsubset`, `hf.lindicator`,
  `hf.lmap_scale`, `hf.lmp`;
* `GBound.lcover`, `GBound.lcompact` for finite covers;
* `GBound.lbound` from pointwise bound;
  `GBound.luniform` from slice bounds over finite base;
  `hf.lslice`, `lunslice_ae`, `lunsliceOn` general Fubini;
  `lminkowski` for expectation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Filter

section
namespace Gauge

/-- Exponent for outer gauges. -/
inductive OneTwo | one | two

namespace OneTwo

variable {a b : ℝ}

def pow : OneTwo → ℝ → ℝ
  | .one => id
  | .two => fun x => x^2

def root : OneTwo → ℝ → ℝ
  | .one => id
  | .two => Real.sqrt

variable (p : OneTwo)

@[simp] theorem pow_one : one.pow a = a := rfl
@[simp] theorem pow_two : two.pow a = a^2 := rfl
@[simp] theorem root_one : one.root a = a := rfl
@[simp] theorem root_two : two.root a = √a := rfl
@[simp] theorem pow_unit : p.pow 1 = 1 := by cases p <;> simp
@[simp] theorem root_unit : p.root 1 = 1 := by cases p <;> simp
@[simp] theorem pow_zero : p.pow 0 = 0 := by cases p <;> simp
@[simp] theorem root_zero : p.root 0 = 0 := by cases p <;> simp

theorem pow_mono (ha : 0 ≤ a) (h : a ≤ b) : p.pow a ≤ p.pow b := by
  cases p
  · exact h
  · exact pow_le_pow_left₀ ha h 2

theorem root_mono (h : a ≤ b) : p.root a ≤ p.root b := by
  cases p
  · exact h
  · exact Real.sqrt_le_sqrt h

theorem pow_nonneg (ha : 0 ≤ a) : 0 ≤ p.pow a :=
  p.pow_zero.ge.trans (p.pow_mono le_rfl ha)

theorem root_nonneg (ha : 0 ≤ a) : 0 ≤ p.root a :=
  p.root_zero.ge.trans (p.root_mono ha)

theorem pow_mul : p.pow (a*b) = p.pow a * p.pow b := by
  cases p
  · rfl
  · exact mul_pow _ _ 2

theorem root_pow (ha : 0 ≤ a) : p.root (p.pow a) = a := by
  cases p
  · rfl
  · exact Real.sqrt_sq ha

theorem pow_root (ha : 0 ≤ a) : p.pow (p.root a) = a := by
  cases p
  · rfl
  · exact Real.sq_sqrt ha

theorem pow_continuous : Continuous p.pow := by
  cases p
  · exact continuous_id
  · exact continuous_id.pow 2

end OneTwo

variable {α β E F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- Outer Lᵖ gauge. No measurability required; uses an integrable majorant. -/
def L (p : OneTwo) (μ : Measure α) : Gauge (α → E) :=
  ⟨fun f r => 0 ≤ r ∧ ∃ g : α → ℝ, Integrable g μ ∧
    (∀ᵐ x ∂μ, p.pow ‖f x‖ ≤ g x) ∧ ∫ x, g x ∂μ ≤ p.pow r⟩

abbrev L1 (μ : Measure α) : Gauge (α → E) := L .one μ
abbrev L2 (μ : Measure α) : Gauge (α → E) := L .two μ

variable {μ μ' : Measure α} {ν : Measure β} {p : OneTwo} {f f' : α → E} {g : α → F}
  {h : α → G} {r s c : ℝ}

namespace ball

theorem lnonneg (hf : L p μ f r) : 0 ≤ r := hf.1

theorem lmono (hf : L p μ f r) (h : r ≤ s) : L p μ f s :=
  let ⟨hr, g, i, d, l⟩ := hf; ⟨hr.trans h, g, i, d, l.trans (p.pow_mono hr h)⟩

theorem ldom_ae (hf : L p μ f r) (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) : L p μ g r :=
  let ⟨hr, g, i, d, l⟩ := hf
  ⟨hr, g, i, (h.and d).mono fun _ e => (p.pow_mono (norm_nonneg _) e.1).trans e.2, l⟩

theorem ldom (hf : L p μ f r) (h : ∀ x, ‖g x‖ ≤ ‖f x‖) : L p μ g r :=
  hf.ldom_ae (.of_forall h)

theorem lnorm (hf : L p μ f r) : L p μ (fun x => ‖f x‖) r :=
  hf.ldom fun _ => (norm_norm _).le

theorem lcongr (hf : L p μ f r) (h : f =ᵐ[μ] f') : L p μ f' r :=
  hf.ldom_ae (h.mono fun _ e => (congrArg _ e).ge)

theorem lscale_ae (hf : L p μ f r) (hc : 0 ≤ c) (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ c * ‖f x‖) :
    L p μ g (c*r) := by
  obtain ⟨hr, g, i, d, l⟩ := hf
  refine ⟨mul_nonneg hc hr, _, i.const_mul (p.pow c), ?_, ?_⟩
  · filter_upwards [h, d] with x hx dx
    apply (p.pow_mono (norm_nonneg _) hx).trans
    rw [p.pow_mul]
    exact mul_le_mul_of_nonneg_left dx (p.pow_nonneg hc)
  · rw [integral_const_mul, p.pow_mul]
    exact mul_le_mul_of_nonneg_left l (p.pow_nonneg hc)

theorem lscale (hf : L p μ f r) (hc : 0 ≤ c) (h : ∀ x, ‖g x‖ ≤ c * ‖f x‖) :
    L p μ g (c*r) := hf.lscale_ae hc (.of_forall h)

theorem lzero : L p μ (0 : α → E) 0 :=
  ⟨le_rfl, _, integrable_zero .., by simp, by simp⟩

theorem lclosed (h : ∀ s > r, L p μ f s) : L p μ f r := by
  obtain ⟨s, -, hs, ht⟩ := exists_seq_strictAnti_tendsto r
  have hh := fun n => h _ (hs n)
  choose g i d l using fun n => (hh n).2
  let m := fun x => ⨅ n, g n x
  have d' := ae_all_iff.mpr d
  have md : ∀ᵐ x ∂μ, p.pow ‖f x‖ ≤ m x := d'.mono fun _ => le_ciInf
  have ml (n : ℕ) : ∀ᵐ x ∂μ, m x ≤ g n x := by
    filter_upwards [d'] with x hx
    exact ciInf_le ⟨_, Set.forall_mem_range.mpr hx⟩ n
  have mi : Integrable m μ := by
    apply (i 0).mono' (AEMeasurable.iInf fun n => (i n).aemeasurable).aestronglyMeasurable
    filter_upwards [md, ml 0] with x hx lx
    exact (Real.norm_of_nonneg ((p.pow_nonneg (norm_nonneg _)).trans hx)).le.trans lx
  exact ⟨ge_of_tendsto' ht fun n => (hh n).1, _, mi, md,
    ge_of_tendsto' (p.pow_continuous.continuousAt.tendsto.comp ht) fun n =>
      (integral_mono_ae mi (i n) (ml n)).trans (l n)⟩

theorem lpair1 (hf : L1 μ f r) (hg : L1 μ g s)
    (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ + ‖g x‖) : L1 μ h (r+s) := by
  obtain ⟨hr, u, i, d, l⟩ := hf
  obtain ⟨hs, v, i', d', l'⟩ := hg
  refine ⟨add_nonneg hr hs, fun x => u x + v x, i.add i', ?_, ?_⟩
  · filter_upwards [hh, d, d'] with x hx dx dx'
    exact hx.trans (add_le_add dx dx')
  · rw [integral_add i i']
    exact add_le_add l l'

theorem lpow (hf : L p μ f r) :
    L1 μ (fun x => p.pow ‖f x‖) (p.pow r) :=
  let ⟨hr, u, i, d, l⟩ := hf
  ⟨p.pow_nonneg hr, u, i, d.mono fun _ dx =>
    (Real.norm_of_nonneg (p.pow_nonneg (norm_nonneg _))).le.trans dx, l⟩

theorem lsq (hf : L2 μ f r) : L1 μ (fun x => ‖f x‖ ^ 2) (r^2) := hf.lpow

theorem lof_pow (hr : 0 ≤ r) (h : L1 μ (fun x => p.pow ‖f x‖) (p.pow r)) :
    L p μ f r :=
  let ⟨_, u, i, d, l⟩ := h
  ⟨hr, u, i, d.mono fun _ dx => (le_abs_self _).trans dx, l⟩

theorem lof_sq (hr : 0 ≤ r) (h : L1 μ (fun x => ‖f x‖ ^ 2) (r^2)) :
    L2 μ f r := lof_pow hr h

theorem lmul_norm (hf : L p μ f r) (hc : 0 ≤ c) :
    L p μ (fun x => c * ‖f x‖) (c*r) :=
  hf.lscale hc fun _ => (Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))).le

private theorem young {x y : ℝ} (hr : 0 < r) (hs : 0 < s) :
    x*y ≤ s/(2*r)*x^2 + r/(2*s)*y^2 := by
  field_simp
  linarith [sq_nonneg (s*x - r*y)]

private theorem csPos (hf : L2 μ f r) (hg : L2 μ g s) (hr : 0 < r) (hs : 0 < s)
    (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ * ‖g x‖) : L1 μ h (r*s) := by
  have eq : r*s = s/(2*r)*r^2 + r/(2*s)*s^2 := by field_simp; ring
  rw [eq]
  apply (hf.lsq.lmul_norm (by positivity)).lpair1 (hg.lsq.lmul_norm (by positivity))
  filter_upwards [hh] with x hx
  apply (hx.trans (young hr hs)).trans
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact add_le_add (le_abs_self _) (le_abs_self _)

theorem lcs_ae (hf : L2 μ f r) (hg : L2 μ g s)
    (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ * ‖g x‖) : L1 μ h (r*s) := by
  obtain ⟨a, -, ha, ta⟩ := exists_seq_strictAnti_tendsto r
  obtain ⟨b, -, hb, tb⟩ := exists_seq_strictAnti_tendsto s
  refine lclosed fun t ht => ?_
  obtain ⟨n, hn⟩ := ((ta.mul tb).eventually_lt_const ht).exists
  exact (csPos (hf.lmono (ha n).le) (hg.lmono (hb n).le)
    (hf.1.trans_lt (ha n)) (hg.1.trans_lt (hb n)) hh).lmono hn.le

theorem lcs (hf : L2 μ f r) (hg : L2 μ g s)
    (hh : ∀ x, ‖h x‖ ≤ ‖f x‖ * ‖g x‖) : L1 μ h (r*s) :=
  hf.lcs_ae hg (.of_forall hh)

theorem lprod (hf : L2 μ f r) (hg : L2 μ g s) :
    L1 μ (fun x => ‖f x‖ * ‖g x‖) (r*s) :=
  hf.lcs hg fun _ => (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).le

theorem lpair_ae (hf : L p μ f r) (hg : L p μ g s)
    (hh : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ + ‖g x‖) : L p μ h (r+s) := by
  cases p
  · exact hf.lpair1 hg hh
  apply lof_sq (add_nonneg hf.1 hg.1)
  have h₁ : L1 μ (fun x => ‖f x‖^2 + ‖g x‖^2) (r^2+s^2) :=
    hf.lsq.lpair1 hg.lsq (.of_forall fun _ => norm_add_le ..)
  rw [show (r+s)^2 = r^2+s^2 + 2*(r*s) by ring]
  apply h₁.lpair1 ((hf.lprod hg).lmul_norm (by norm_num))
  filter_upwards [hh] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans
  exact le_trans (le_of_eq (by ring)) (add_le_add (le_abs_self _) (le_abs_self _))

theorem lpair (hf : L p μ f r) (hg : L p μ g s)
    (hh : ∀ x, ‖h x‖ ≤ ‖f x‖ + ‖g x‖) : L p μ h (r+s) :=
  hf.lpair_ae hg (.of_forall hh)

theorem ladd (hf : L p μ f r) (hg : L p μ f' s) : L p μ (fun x => f x + f' x) (r+s) :=
  hf.lpair hg fun _ => norm_add_le ..

end ball

theorem L_valid [NormedSpace ℝ E] : (L (E := E) p μ).Valid where
  nonneg _ _ hf := hf.1
  mono _ _ _ hf := hf.lmono
  closed _ _ := ball.lclosed
  zero := ball.lzero
  add _ _ _ _ hf hg := hf.ladd hg
  smul a _ _ hf := hf.lscale (abs_nonneg _) fun _ => (norm_smul a _).le

/-! ## Integration -/

namespace ball

theorem lintegral [NormedSpace ℝ E] (hf : L1 μ f r) : ‖∫ x, f x ∂μ‖ ≤ r :=
  let ⟨_, _, i, d, l⟩ := hf
  (norm_integral_le_of_norm_le i d).trans l

theorem lintegral_pow (hf : L p μ f r) : ∫ x, p.pow ‖f x‖ ∂μ ≤ p.pow r :=
  (le_abs_self _).trans hf.lpow.lintegral

theorem lintegral_sq (hf : L2 μ f r) : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ r^2 := hf.lintegral_pow

theorem lintegrable (hf : L1 μ f r) (m : AEStronglyMeasurable f μ) : Integrable f μ :=
  let ⟨_, _, i, d, _⟩ := hf; i.mono' m d

theorem lintegrable_pow (hf : L p μ f r) (m : AEStronglyMeasurable f μ) :
    Integrable (fun x => p.pow ‖f x‖) μ :=
  hf.lpow.lintegrable (p.pow_continuous.comp_aestronglyMeasurable m.norm)

theorem lintegrable_sq (hf : L2 μ f r) (m : AEStronglyMeasurable f μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  hf.lintegrable_pow m

theorem lof_integrable_pow (hf : Integrable (fun x => p.pow ‖f x‖) μ) :
    L p μ f (p.root (∫ x, p.pow ‖f x‖ ∂μ)) :=
  have h := integral_nonneg (μ := μ) fun x => p.pow_nonneg (norm_nonneg (f x))
  ⟨p.root_nonneg h, _, hf, .of_forall fun _ => le_rfl, (p.pow_root h).ge⟩

theorem lof_integrable (hf : Integrable (fun x => ‖f x‖) μ) :
    L1 μ f (∫ x, ‖f x‖ ∂μ) := lof_integrable_pow hf

theorem lof_integrable_sq (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    L2 μ f (√(∫ x, ‖f x‖ ^ 2 ∂μ)) := lof_integrable_pow hf

end ball

theorem L1_mem (m : AEStronglyMeasurable f μ) : (L1 μ).mem f ↔ Integrable f μ :=
  ⟨fun ⟨_, hf⟩ => hf.lintegrable m, fun h => ⟨_, ball.lof_integrable h.norm⟩⟩

theorem L2_mem (m : AEStronglyMeasurable f μ) : (L2 μ).mem f ↔ MemLp f 2 μ := by
  rw [← integrable_norm_rpow_iff m (by norm_num) (by norm_num)]
  norm_num
  exact ⟨fun ⟨_, hf⟩ => hf.lintegrable_sq m, fun h => ⟨_, ball.lof_integrable_sq h⟩⟩

theorem L_norm [NormedSpace ℝ E] (hf : Integrable (fun x => p.pow ‖f x‖) μ) :
    (L p μ).norm f = p.root (∫ x, p.pow ‖f x‖ ∂μ) := by
  have i := ball.lof_integrable_pow hf
  have h := L_valid.self ⟨_, i⟩
  exact le_antisymm (L_valid.norm_le i)
    ((p.root_mono h.lintegral_pow).trans (p.root_pow h.1).le)

theorem L2_norm_sq [NormedSpace ℝ E] (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    (L2 μ).norm f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [L2, L_norm hf]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-! ## Change measure -/

namespace ball

theorem lmeasure (hf : L p μ f r) (h : μ' ≤ μ) : L p μ' f r :=
  let ⟨hr, _, i, d, l⟩ := hf
  ⟨hr, _, i.mono_measure h, ae_mono h d,
    (integral_mono_measure h
      (d.mono fun _ dx => (p.pow_nonneg (norm_nonneg _)).trans dx) i).trans l⟩

theorem lmeasure_scale (hf : L p μ f r) (hc : 0 ≤ c) (h : μ' ≤ ENNReal.ofReal c • μ) :
    L p μ' f (p.root c * r) := by
  apply lmeasure _ h
  obtain ⟨hr, _, i, d, l⟩ := hf
  refine ⟨mul_nonneg (p.root_nonneg hc) hr, _, i.smul_measure ENNReal.ofReal_ne_top, ?_, ?_⟩
  · exact Measure.ae_smul_measure d _
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, p.pow_mul, p.pow_root hc]
    exact mul_le_mul_of_nonneg_left l hc

theorem lmap {t : β → α} (hf : L p μ f r) (ht : AEMeasurable t ν) (h : ν.map t ≤ μ) :
    L p ν (fun y => f (t y)) r :=
  let ⟨hr, _, i, d, l⟩ := hf.lmeasure h
  ⟨hr, _, i.comp_aemeasurable ht, ae_of_ae_map ht d,
    (integral_map ht i.aestronglyMeasurable).ge.trans l⟩

theorem lmp {t : β → α} (hf : L p μ f r) (ht : MeasurePreserving t ν μ) :
    L p ν (fun y => f (t y)) r := hf.lmap ht.measurable.aemeasurable ht.map_eq.le

theorem lmap_scale {t : β → α} (hf : L p μ f r) (hc : 0 ≤ c) (ht : AEMeasurable t ν)
    (h : ν.map t ≤ ENNReal.ofReal c • μ) :
    L p ν (fun y => f (t y)) (p.root c * r) :=
  (hf.lmeasure_scale hc h).lmap ht le_rfl

variable {u v : Set α}

theorem lrestrict (hf : L p μ f r) : L p (μ.restrict u) f r :=
  hf.lmeasure Measure.restrict_le_self

theorem lsubset (hf : L p (μ.restrict u) f r) (h : v ⊆ u) : L p (μ.restrict v) f r :=
  hf.lmeasure (Measure.restrict_mono h le_rfl)

theorem lindicator (hf : L p (μ.restrict u) f r) (hu : MeasurableSet u) :
    L p μ (u.indicator f) r := by
  obtain ⟨hr, g, i, d, l⟩ := hf
  refine ⟨hr, _, (integrable_indicator_iff hu).mpr i, ?_, (integral_indicator hu).le.trans l⟩
  filter_upwards [(ae_restrict_iff' hu).mp d] with x hx
  by_cases h : x ∈ u
  · simpa [h] using hx h
  · simp [h]

theorem lbound [IsFiniteMeasure μ] (hc : 0 ≤ c) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c) :
    L p μ f (p.root (μ.real Set.univ) * c) := by
  refine ⟨mul_nonneg (p.root_nonneg measureReal_nonneg) hc, _, integrable_const (p.pow c),
    h.mono fun _ => p.pow_mono (norm_nonneg _), ?_⟩
  rw [integral_const, smul_eq_mul, p.pow_mul, p.pow_root measureReal_nonneg]

theorem lunit [IsFiniteMeasure μ] : L p μ (fun _ => (1 : ℝ)) (p.root (μ.real Set.univ)) := by
  rw [← mul_one (p.root _)]
  exact lbound zero_le_one (.of_forall fun _ => (norm_one (α := ℝ)).le)

theorem lto1 [IsFiniteMeasure μ] (hf : L2 μ f r) :
    L1 μ f (√(μ.real Set.univ) * r) :=
  lunit.lcs hf fun x => by rw [norm_one, one_mul]

theorem lprob [IsProbabilityMeasure μ] (hf : L p μ f r) : L1 μ f r := by
  cases p
  · exact hf
  · simpa using hf.lto1

/-! ## Fubini -/

section Prod

variable {v : α × β → E} [SFinite μ] [SFinite ν]

/-- Outer bound implies sliced bounds with a good budget function.
The converse needs joint measurability. -/
theorem lslice (hv : L p (μ.prod ν) v r) :
    ∃ b : α → ℝ, L p μ b r ∧ ∀ᵐ x ∂μ, L p ν (fun y => v (x,y)) (b x) := by
  obtain ⟨hr, g, i, d, l⟩ := hv
  let a := fun x => ∫ y, g (x,y) ∂ν
  have d' := Measure.ae_ae_of_ae_prod d
  have ha : ∀ᵐ x ∂μ, 0 ≤ a x := d'.mono fun _ dx =>
    integral_nonneg_of_ae (dx.mono fun _ dy => (p.pow_nonneg (norm_nonneg _)).trans dy)
  refine ⟨fun x => p.root (a x),
    ⟨hr, _, i.integral_prod_left, ?_, (integral_prod g i).ge.trans l⟩, ?_⟩
  · filter_upwards [ha] with x hx
    rw [Real.norm_of_nonneg (p.root_nonneg hx)]
    exact (p.pow_root hx).le
  · filter_upwards [ha, d', i.prod_right_ae] with x hx dx ix
    exact ⟨p.root_nonneg hx, _, ix, dx, (p.pow_root hx).ge⟩

theorem lunslice (hg : L p μ g r) (m : AEStronglyMeasurable v (μ.prod ν))
    (hv : ∀ᵐ x ∂μ, L p ν (fun y => v (x,y)) ‖g x‖) : L p (μ.prod ν) v r := by
  let w := fun z => p.pow ‖v z‖
  have wp z : 0 ≤ w z := p.pow_nonneg (norm_nonneg _)
  have wm : AEStronglyMeasurable w (μ.prod ν) :=
    p.pow_continuous.comp_aestronglyMeasurable m.norm
  have wa : L1 μ (fun x => ∫ y, w (x,y) ∂ν) (p.pow r) :=
    hg.lpow.ldom_ae (hv.mono fun x hx =>
      (Real.norm_of_nonneg (integral_nonneg fun y => wp (x,y))).le.trans
        (hx.lintegral_pow.trans (le_abs_self _)))
  have wi : Integrable w (μ.prod ν) := by
    refine (integrable_prod_iff wm).mpr ⟨?_, ?_⟩
    · filter_upwards [hv, m.prodMk_left] with x hx mx
      exact hx.lintegrable_pow mx
    · simp only [Real.norm_of_nonneg (wp _)]
      exact wa.lintegrable wm.integral_prod_right'
  exact ⟨hg.1, w, wi, .of_forall fun _ => le_rfl,
    (integral_prod w wi).le.trans ((le_abs_self _).trans wa.lintegral)⟩

theorem lswap (hv : L p (μ.prod ν) v r) :
    L p (ν.prod μ) (fun z => v z.swap) r :=
  hv.lmap measurable_swap.aemeasurable Measure.prod_swap.le

end Prod

theorem luniform {v : α × β → E} [IsFiniteMeasure μ] [SFinite ν]
    (m : AEStronglyMeasurable v (μ.prod ν)) (hr : 0 ≤ r)
    (hv : ∀ᵐ x ∂μ, L p ν (fun y => v (x,y)) r) :
    L p (μ.prod ν) v (p.root (μ.real Set.univ) * r) :=
  (lbound hr (.of_forall fun _ => (Real.norm_of_nonneg hr).le)).lunslice m
    (hv.mono fun _ hx => hx.lmono (le_abs_self _))

theorem lmarginal {v : α × β → E} [SFinite μ] [IsProbabilityMeasure ν]
    [NormedSpace ℝ E] (hv : L p (μ.prod ν) v r) :
    L p μ (fun x => ∫ y, v (x,y) ∂ν) r := by
  obtain ⟨b, hb, h⟩ := hv.lslice
  exact hb.ldom_ae (h.mono fun _ hx => hx.lprob.lintegral.trans (le_abs_self _))

theorem lminkowski {v : α → β → E} [IsProbabilityMeasure μ] [SFinite ν]
    [NormedSpace ℝ E]
    (m : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
    (hv : ∀ᵐ x ∂μ, L p ν (v x) r) : L p ν (fun y => ∫ x, v x y ∂μ) r := by
  obtain ⟨x, hx⟩ := hv.exists
  have h := (luniform m hx.1 hv).lswap.lmarginal
  simp only [probReal_univ, OneTwo.root_unit, one_mul] at h
  exact h

end ball
end Gauge
end

namespace Ultra

/-! ## NSA outer Lᵖ bounds -/

open Gauge

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} {p : OneTwo}
    {r s t : Hy ℝ}

theorem GRel.lpow [GRel R b] (p : OneTwo) (h : R r s) : R (p.pow r) (p.pow s) := by
  cases p
  · exact h
  · simp only [OneTwo.pow_two, pow_two]
    exact GRel.mul_left h (GRel.bound h)

theorem GRel.of_lpow [hr : GRel R b] (p : OneTwo) (h : R (p.pow r) (p.pow s)) : R r s := by
  have hz (hz : Ev (p.pow r = 0)) : Ev (r = 0) := by
    cases p <;> simpa using hz
  rcases hr.either with rfl | rfl
  · by_contra! h'
    have g := GRel.lpow p (show s ≺₀[b] r from .inr h')
    have hh' := GRel.pre h g
    have rz : Ev (r = 0) := hh'.elim hz (fun e => (e (.refl _)).elim)
    exact h' (b.of_bound ((bound_zero_iff.mpr rz).trans .zero))
  · exact h.elim (fun e => .inl (hz e)) (fun g => .inr fun h' => g (GRel.lpow p h'))

variable {α β E F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {μ μ' : Hy (Measure α)} {ν : Hy (Measure β)}
  {f f' : Hy (α → E)} {g : Hy (α → F)} {h : Hy (α → G)}

theorem L_ev [NormedSpace ℝ E] : EvValid (L (E := E) p μ) := .of_forall L_valid

namespace GBound
open scoped FilterAll

/-! ### Basic transfer -/

theorem lle_ae (hf : GBound R (L p μ) f r) (h : Ev (∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖)) :
    GBound R (L p μ) g r :=
  hf.map (filter_all _i => fun _ hx => hx.ldom_ae ¡h)

theorem lle (hf : GBound R (L p μ) f r) (h : Ev (∀ x, ‖g x‖ ≤ ‖f x‖)) :
    GBound R (L p μ) g r :=
  hf.lle_ae (h.mono fun h => .of_forall h)

theorem lnorm (hf : GBound R (L p μ) f r) : GBound R (L p μ) (fun x => ‖f x‖) r :=
  hf.lle (.of_forall fun _ => (norm_norm _).le)

theorem lcongr (hf : GBound R (L p μ) f r) (h : Ev (f =ᵐ[μ] f')) :
    GBound R (L p μ) f' r :=
  hf.map (filter_all _i => fun _ hx => hx.lcongr ¡h)

section Algebra

variable [hr : GRel R b]
include hr

theorem lzero : GBound R (L (E := E) p μ) 0 r :=
  ⟨0, .of_forall ball.lzero, GRel.zero⟩

theorem lpair_ae (hf : GBound R (L p μ) f r) (hg : GBound R (L p μ) g r)
    (hh : Ev (∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ + ‖g x‖)) : GBound R (L p μ) h r :=
  let ⟨a, ha, e⟩ := hf; let ⟨c, hc, d⟩ := hg
  ⟨a+c, filter_all _i => (¡ha).lpair_ae ¡hc ¡hh, GRel.add e d⟩

theorem ladd (hf : GBound R (L p μ) f r) (hg : GBound R (L p μ) f' r) :
    GBound R (L p μ) (fun x => f x + f' x) r :=
  hf.lpair_ae hg (.of_forall (.of_forall fun _ => norm_add_le ..))

theorem lsub (hf : GBound R (L p μ) f r) (hg : GBound R (L p μ) f' r) :
    GBound R (L p μ) (fun x => f x - f' x) r :=
  hf.lpair_ae hg (.of_forall (.of_forall fun _ => norm_sub_le ..))

theorem lsum {ι : Type*} {u : Hy (ι → α → E)} {T : Finset ι}
    (h : ∀ i ∈ T, GBound R (L p μ) (u i) r) :
    GBound R (L p μ) (fun x => ∑ i ∈ T, u i x) r := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact lzero
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).ladd (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

/-! ### Pointwise asymptotic domination -/

theorem lscale_ae (hf : GBound R (L p μ) f r) {c : Hy ℝ}
    (hc : c ≲[b] s) (h : Ev (∀ᵐ x ∂μ, ‖g x‖ ≤ |c| * ‖f x‖)) :
    GBound R (L p μ) g (s*r) :=
  let ⟨a, ha, e⟩ := hf
  ⟨|c| *a, filter_all _i => (¡ha).lscale_ae (abs_nonneg _) ¡h,
    GRel.mul_right (GRel.abs hc) e⟩

variable [Nonempty α]

private theorem coeffOn (P : Hy (α → Prop)) (hp : Ev (∀ᵐ x ∂μ, P x))
    (h : ∀ x : Hy α, Ev (P x) → R ‖g x‖ (s * ‖f x‖)) :
    ∃ c : Hy ℝ, R c s ∧ Ev (∀ᵐ x ∂μ, ‖g x‖ ≤ |c| * ‖f x‖) := by
  obtain ⟨c, hc, hc', h⟩ := GRel.uniform P (fun x => ‖g x‖) (fun x => s * ‖f x‖) h
  refine ⟨_, GRel.scale hc s, ?_⟩
  filter_upwards [hp, hc', h] with i hp hc h
  filter_upwards [hp] with x hx
  simpa only [abs_mul, abs_abs, abs_norm, abs_of_pos hc, mul_assoc] using h x hx

theorem lscaleOn (hf : GBound R (L p μ) f r) (P : Hy (α → Prop))
    (hp : Ev (∀ᵐ x ∂μ, P x)) (h : ∀ x : Hy α, Ev (P x) → ‖g x‖ ≲[b] s * ‖f x‖) :
    GBound R (L p μ) g (s*r) :=
  let ⟨_, hc, h⟩ := coeffOn P hp h; hf.lscale_ae hc h

theorem ldomOn (hf : GBound R (L p μ) f r) (P : Hy (α → Prop))
    (hp : Ev (∀ᵐ x ∂μ, P x)) (h : ∀ x : Hy α, Ev (P x) → ‖g x‖ ≲[b] ‖f x‖) :
    GBound R (L p μ) g r := by
  simpa only [one_mul] using hf.lscaleOn (s := 1) (g := g) P hp (by simpa only [one_mul])

theorem lscaleOn_left (hf : f ≲g[b, L p μ] r) (P : Hy (α → Prop))
    (hp : Ev (∀ᵐ x ∂μ, P x)) (h : ∀ x : Hy α, Ev (P x) → R ‖g x‖ (s * ‖f x‖)) :
    GBound R (L p μ) g (s*r) :=
  let ⟨c, hc, h⟩ := coeffOn P hp h
  (hf.lscale_ae (.refl c) h).trans_rel (GRel.mul_left hc (.refl r))

theorem ldom (hf : GBound R (L p μ) f r)
    (h : ∀ x : Hy α, ‖g x‖ ≲[b] ‖f x‖) : GBound R (L p μ) g r :=
  hf.ldomOn (fun _ => True) (.of_forall (eventually_true _)) fun x _ => h x

theorem lscale (hf : GBound R (L p μ) f r)
    (h : ∀ x : Hy α, ‖g x‖ ≲[b] s * ‖f x‖) : GBound R (L p μ) g (s*r) :=
  hf.lscaleOn (fun _ => True) (.of_forall (eventually_true _)) fun x _ => h x

theorem lscale_left (hf : f ≲g[b, L p μ] r)
    (h : ∀ x : Hy α, R ‖g x‖ (s * ‖f x‖)) : GBound R (L p μ) g (s*r) :=
  hf.lscaleOn_left (fun _ => True) (.of_forall (eventually_true _)) fun x _ => h x

theorem lpair (hf : GBound R (L p μ) f r) (hg : GBound R (L p μ) g r)
    (hh : ∀ x : Hy α, ‖h x‖ ≲[b] ‖f x‖ + ‖g x‖) : GBound R (L p μ) h r :=
  (hf.lnorm.ladd hg.lnorm).ldom fun x => (hh x).trans (b.of_bound (abs_same _).2)

end Algebra

/-! ### Integration -/

theorem lintegrable (hf : GBound R (L1 μ) f r) (m : Ev (AEStronglyMeasurable f μ)) :
    Ev (Integrable f μ) :=
  filter_all _i => (L1_mem ¡m).mp ¡(hf.mem)

theorem lmemLp (hf : GBound R (L2 μ) f r) (m : Ev (AEStronglyMeasurable f μ)) :
    Ev (MemLp f 2 μ) :=
  filter_all _i => (L2_mem ¡m).mp ¡(hf.mem)

section

variable [hr : GRel R b]
include hr

theorem lintegral [NormedSpace ℝ E] (hf : GBound R (L1 μ) f r) :
    R ‖∫ x, f x ∂μ‖ r :=
  gbound_ofNorm_iff.mp (hf.map (.of_forall fun _ hx => hx.lintegral))

theorem lintegral_real {f : Hy (α → ℝ)} (hf : GBound R (L1 μ) f r) :
    R (∫ x, f x ∂μ) r :=
  GRel.pre (b.of_bound (abs_same _).2) hf.lintegral

theorem lpow (hf : GBound R (L p μ) f r) :
    GBound R (L1 μ) (fun x => p.pow ‖f x‖) (p.pow r) :=
  let ⟨_, ha, e⟩ := hf; ⟨_, filter_all _i => (¡ha).lpow, GRel.lpow p e⟩

theorem lsq (hf : GBound R (L2 μ) f r) :
    GBound R (L1 μ) (fun x => ‖f x‖ ^ 2) (r^2) := hf.lpow

theorem lintegral_sq (hf : GBound R (L2 μ) f r) :
    R (∫ x, ‖f x‖ ^ 2 ∂μ) (r^2) := hf.lsq.lintegral_real

theorem lof_pow (h : GBound R (L1 μ) (fun x => p.pow ‖f x‖) (p.pow r)) :
    GBound R (L p μ) f r := by
  obtain ⟨a, ha, e⟩ := h
  refine ⟨p.root a, ?_, GRel.of_lpow p (GRel.pre (b.of_bound ?_) e)⟩
  · exact ha.mono fun ha =>
      ball.lof_pow (p.root_nonneg ha.1) (ha.lmono (p.pow_root ha.1).ge)
  · exact .of_le (ha.mono fun ha => p.pow_nonneg (p.root_nonneg ha.1))
      (ha.mono fun ha => (p.pow_root ha.1).le)

theorem lof_sq (h : GBound R (L1 μ) (fun x => ‖f x‖ ^ 2) (r^2)) :
    GBound R (L2 μ) f r := lof_pow h

omit hr in
theorem lof_integral (m : Ev (Integrable (fun x => ‖f x‖) μ))
    (h : R (∫ x, ‖f x‖ ∂μ) r) : GBound R (L1 μ) f r :=
  ⟨_, m.mono fun m => ball.lof_integrable m, h⟩

theorem lof_integral_sq (m : Ev (Integrable (fun x => ‖f x‖ ^ 2) μ))
    (h : R (∫ x, ‖f x‖ ^ 2 ∂μ) (r^2)) : GBound R (L2 μ) f r := by
  apply lof_sq
  apply lof_integral <;> simp only [Real.norm_of_nonneg (sq_nonneg _)] <;> assumption

theorem lprod (hf : GBound R (L2 μ) f r) (hg : g ≲g[b, L2 μ] s) :
    GBound R (L1 μ) (fun x => ‖f x‖ * ‖g x‖) (r*s) :=
  let ⟨_, ha, e⟩ := hf; let ⟨_, hc, d⟩ := hg
  ⟨_, filter_all _i => (¡ha).lprod ¡hc, GRel.mul_left e d⟩

theorem lcs [Nonempty α] (hf : GBound R (L2 μ) f r) (hg : g ≲g[b, L2 μ] s)
    (hh : ∀ x : Hy α, ‖h x‖ ≲[b] ‖f x‖ * ‖g x‖) :
    GBound R (L1 μ) h (r*s) :=
  (hf.lprod hg).ldom fun x => (hh x).trans (b.of_bound (abs_same _).2)

end

/-! ### Measure -/

theorem lmeasure (hf : GBound R (L p μ) f r) (h : Ev (μ' ≤ μ)) :
    GBound R (L p μ') f r :=
  hf.map (filter_all _i => fun _ hx => hx.lmeasure ¡h)

theorem lmeasure_scale [GRel R b] (hf : GBound R (L p μ) f r) {c : Hy ℝ}
    (hc : Ev (0 ≤ c)) (h : Ev (μ' ≤ ENNReal.ofReal c • μ)) :
    GBound R (L p μ') f (p.root c * r) :=
  let ⟨_, ha, e⟩ := hf
  ⟨_, filter_all _i => (¡ha).lmeasure_scale ¡hc ¡h, GRel.mul_right (.refl _) e⟩

theorem lmap {t : Hy (β → α)} (hf : GBound R (L p μ) f r)
    (ht : Ev (AEMeasurable t ν)) (h : Ev (ν.map t ≤ μ)) :
    GBound R (L p ν) (fun y => f (t y)) r :=
  hf.map (filter_all _i => fun _ hx => hx.lmap ¡ht ¡h)

theorem lmap_scale [GRel R b] {t : Hy (β → α)} (hf : GBound R (L p μ) f r) {c : Hy ℝ}
    (hc : Ev (0 ≤ c)) (ht : Ev (AEMeasurable t ν)) (h : Ev (ν.map t ≤ ENNReal.ofReal c • μ)) :
    GBound R (L p ν) (fun y => f (t y)) (p.root c * r) :=
  (hf.lmeasure_scale hc h).lmap ht (.of_forall le_rfl)

theorem lmp {t : Hy (β → α)} (hf : GBound R (L p μ) f r)
    (ht : Ev (MeasurePreserving t ν μ)) :
    GBound R (L p ν) (fun y => f (t y)) r :=
  hf.map (filter_all _i => fun _ hx => hx.lmp ¡ht)

variable {u v : Hy (Set α)}

theorem lrestrict (hf : GBound R (L p μ) f r) : GBound R (L p (μ.restrict u)) f r :=
  hf.lmeasure (.of_forall Measure.restrict_le_self)

theorem lsubset (hf : GBound R (L p (μ.restrict u)) f r) (h : Ev (v ⊆ u)) :
    GBound R (L p (μ.restrict v)) f r :=
  hf.lmeasure (h.mono fun h => Measure.restrict_mono h le_rfl)

theorem lindicator (hf : GBound R (L p (μ.restrict u)) f r) (h : Ev (MeasurableSet u)) :
    GBound R (L p μ) (u.indicator f) r :=
  hf.map (filter_all _i => fun _ hx => hx.lindicator ¡h)

/-- Assembling a finite cover modulo null sets. -/
theorem lcover [GRel R b] {ι : Type*} (t : Finset ι) (u : Hy (ι → Set α))
    (hu : ∀ i ∈ t, Ev (MeasurableSet (u i))) (hc : Ev (∀ᵐ x ∂μ, ∃ i ∈ t, x ∈ u i))
    (h : ∀ i ∈ t, GBound R (L p (μ.restrict (u i))) f r) : GBound R (L p μ) f r := by
  have hh : GBound R (L p μ) (fun x => ∑ i ∈ t, ‖(u i).indicator f x‖) r :=
    lsum (u := fun i x => ‖(u i).indicator f x‖)
      fun i hi => ((h i hi).lindicator (hu i hi)).lnorm
  apply hh.lle_ae
  filter_upwards [hc] with j hc
  filter_upwards [hc] with x hx
  obtain ⟨i, hi, hx⟩ := hx
  have he : ‖f x‖ = ‖(u i).indicator f x‖ := by rw [Set.indicator_of_mem hx]
  exact he.le.trans ((Finset.single_le_sum (f := fun i => ‖(u i).indicator f x‖)
    (fun _ _ => norm_nonneg _) hi).trans (le_abs_self _))

/-- Localization over a compact base. -/
theorem lcompact [GRel R b] {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (π : Hy (α → X)) (hπ : Ev (∀ᵐ x ∂μ, π x ∈ K))
    (h : ∀ x ∈ K, ∃ U ∈ nhds x, Ev (MeasurableSet (π ⁻¹' U)) ∧
      GBound R (L p (μ.restrict (π ⁻¹' U))) f r) :
    GBound R (L p μ) f r := by
  choose U hU hM hB using h
  obtain ⟨t, ht⟩ := hk.elim_nhds_subcover' U hU
  refine lcover t (fun i => π ⁻¹' U i i.2) (fun i _ => hM i i.2) ?_ fun i _ => hB i i.2
  exact hπ.mono fun e => e.mono fun _ hx =>
    let ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (ht hx); ⟨i, hi, hi'⟩

/-! ### Finite measures and Fubini -/

theorem lto1 [GRel R b] (hf : GBound R (L2 μ) f r) (m : Ev (IsFiniteMeasure μ)) :
    GBound R (L1 μ) f (√(μ.real Set.univ) * r) := by
  obtain ⟨a, ha, e⟩ := hf
  refine ⟨_, ?_, GRel.mul_right (.refl _) e⟩
  filter_upwards [ha,m] with i ha m
  exact ha.lto1

theorem lunit (m : Ev (IsFiniteMeasure μ)) :
    (fun _ => (1 : ℝ)) ≲g[b, L p μ] p.root (μ.real Set.univ) := by
  apply of_ball
  filter_upwards [m] with i m
  exact ball.lunit

theorem lboundOn [Nonempty α] [GRel R b] (m : Ev (IsFiniteMeasure μ))
    (P : Hy (α → Prop)) (hp : Ev (∀ᵐ x ∂μ, P x))
    (h : ∀ x : Hy α, Ev (P x) → R ‖f x‖ r) :
    GBound R (L p μ) f (r * p.root (μ.real Set.univ)) := by
  apply (lunit m).lscaleOn_left P hp
  simpa only [norm_one, mul_one]

theorem lbound [Nonempty α] [GRel R b] (m : Ev (IsFiniteMeasure μ))
    (h : ∀ x : Hy α, R ‖f x‖ r) : GBound R (L p μ) f (r * p.root (μ.real Set.univ)) :=
  lboundOn m (fun _ => True) (.of_forall (eventually_true _)) fun x _ => h x

variable {w : Hy (α × β → E)}

theorem lslice (hw : GBound R (L p (μ.prod ν)) w r)
    (m : Ev (SFinite μ)) (n : Ev (SFinite ν)) :
    ∃ a : Hy (α → ℝ), GBound R (L p μ) a r ∧
      Ev (∀ᵐ x ∂μ, L p ν (fun y => w (x,y)) (a x)) := by
  obtain ⟨c, hc, e⟩ := hw
  have : Ev (∃ a : α → ℝ, L p μ a c ∧ ∀ᵐ x ∂μ, L p ν (fun y => w (x,y)) (a x)) := by
    filter_upwards [m, n, hc] with i m n hc
    exact hc.lslice
  obtain ⟨a, ha⟩ := ev_exists.mp this
  exact ⟨a, ⟨c, ha.mono fun h => h.1, e⟩, ha.mono fun h => h.2⟩

theorem lunslice_ae (hg : GBound R (L p μ) g r)
    (m : Ev (SFinite μ)) (n : Ev (SFinite ν))
    (mw : Ev (AEStronglyMeasurable w (μ.prod ν)))
    (h : Ev (∀ᵐ x ∂μ, L p ν (fun y => w (x,y)) ‖g x‖)) :
    GBound R (L p (μ.prod ν)) w r := by
  apply hg.map
  filter_upwards [m, n, mw, h] with i m n mw h
  exact fun _ hx => hx.lunslice mw h

theorem lswap (hw : GBound R (L p (μ.prod ν)) w r)
    (m : Ev (SFinite μ)) (n : Ev (SFinite ν)) :
    GBound R (L p (ν.prod μ)) (fun z => w z.swap) r := by
  apply hw.map
  filter_upwards [m,n] with i m n
  exact fun _ hx => hx.lswap

variable [Nonempty α] [NormedSpace ℝ E] [hr : GRel R b]
include hr

theorem lunsliceOn (hg : GBound R (L p μ) g r)
    (m : Ev (SFinite μ)) (n : Ev (SFinite ν))
    (mw : Ev (AEStronglyMeasurable w (μ.prod ν)))
    (P : Hy (α → Prop)) (hp : Ev (∀ᵐ x ∂μ, P x))
    (h : ∀ x : Hy α, Ev (P x) → (fun y => w (x,y)) ≲g[b, L p ν] s * ‖g x‖) :
    GBound R (L p (μ.prod ν)) w (s*r) := by
  have hm : Ev (∀ x, P x → (L p ν).mem (fun y => w (x,y))) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).mem
  have hn : GBound R (L p μ) (fun x => (L p ν).norm (fun y => w (x,y))) (s*r) :=
    hg.lscaleOn P hp fun x hx => GRel.abs (L_ev.norm (h x hx))
  exact hn.lunslice_ae m n mw (filter_all _i => (¡hp).mono fun x hx =>
    (L_valid.self ((¡hm) x hx)).lmono (le_abs_self _))

theorem luniformOn (m : Ev (IsFiniteMeasure μ)) (n : Ev (SFinite ν))
    (mw : Ev (AEStronglyMeasurable w (μ.prod ν)))
    (P : Hy (α → Prop)) (hp : Ev (∀ᵐ x ∂μ, P x))
    (h : ∀ x : Hy α, Ev (P x) → GBound R (L p ν) (fun y => w (x,y)) r) :
    GBound R (L p (μ.prod ν)) w (p.root (μ.real Set.univ) * r) := by
  obtain ⟨c, e, hc, h⟩ := L_ev.uniform_const P (fun x y => w (x,y)) r h
  refine ⟨_, ?_, GRel.mul_right (.refl _) e⟩
  filter_upwards [m, n, mw, hp, hc, h] with i m n mw hp hc h
  exact ball.luniform mw hc (hp.mono fun x => h x)

theorem luniform (m : Ev (IsFiniteMeasure μ)) (n : Ev (SFinite ν))
    (mw : Ev (AEStronglyMeasurable w (μ.prod ν)))
    (h : ∀ x : Hy α, GBound R (L p ν) (fun y => w (x,y)) r) :
    GBound R (L p (μ.prod ν)) w (p.root (μ.real Set.univ) * r) :=
  luniformOn m n mw (fun _ => True) (.of_forall (eventually_true _)) fun x _ => h x

theorem lminkowskiOn {w : Hy (α → β → E)}
    (m : Ev (IsProbabilityMeasure μ)) (n : Ev (SFinite ν))
    (mw : Ev (AEStronglyMeasurable (Function.uncurry w) (μ.prod ν)))
    (P : Hy (α → Prop)) (hp : Ev (∀ᵐ x ∂μ, P x))
    (h : ∀ x : Hy α, Ev (P x) → GBound R (L p ν) (w x) r) :
    GBound R (L p ν) (fun y => ∫ x, w x y ∂μ) r := by
  obtain ⟨c, e, -, h⟩ := L_ev.uniform_const P w r h
  refine ⟨c, ?_, e⟩
  filter_upwards [m, n, mw, hp, h] with i m n mw hp h
  exact ball.lminkowski mw (hp.mono fun x => h x)

theorem lminkowski {w : Hy (α → β → E)}
    (m : Ev (IsProbabilityMeasure μ)) (n : Ev (SFinite ν))
    (mw : Ev (AEStronglyMeasurable (Function.uncurry w) (μ.prod ν)))
    (h : ∀ x : Hy α, GBound R (L p ν) (w x) r) :
    GBound R (L p ν) (fun y => ∫ x, w x y ∂μ) r :=
  lminkowskiOn m n mw (fun _ => True) (.of_forall (eventually_true _)) fun x _ => h x

end GBound
end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
