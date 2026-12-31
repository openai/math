module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreVolumeRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Analysis of packets over `K`

Providers for `LinChangeTheory`, `KIPTheory`, `BridgeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

noncomputable section

section
open ZoomCalc
open scoped FastAdd ComplexConjugate

/-! ## Linear change of variables

`LinChangeTheory`. We make use of the rendering of `volumeZ`.
Reducing to coordinate spaces and scalar target, we can choose a
continuous compactly supported representative. We also model
the linear map by raw invertible matrices. Then the claim follows
from change of variables for Lebesgue measure.
-/

namespace LinChange
open Matrix Ultra MeasureTheory

section
variable {ι : Type} [Fintype ι]

theorem real_case [DecidableEq ι] {g : (ι → ℝ) → ℝ} (hg : Integrable g)
    {N : Matrix ι ι ℝ} (hN : N.det ≠ 0) :
    Integrable (fun x ↦ g (N *ᵥ x)) ∧
      (∫ x, g (N *ᵥ x)) = |N.det|⁻¹ * ∫ x, g x := by
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hN
  have h : Integrable g (Measure.map (toLin' N) volume) := by
    rw [hm]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have meas := (toLin' N).continuous_on_pi.measurable
  refine ⟨h.comp_measurable meas, (integral_map meas.aemeasurable h.1).symm.trans ?_⟩
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]

variable [Zoom]

variable [RenderIntegrationTheory]

theorem matrix_case [DecidableEq ι] {f : (ι → K) → K} (hf : IntegrableZ f volumeZ)
    (M : Matrix ι ι K) (hM : M.det ≠ 0) :
    (∫ᶻ x, f (M *ᵥ x)) = |M.det|⁻¹ * ∫ᶻ y, f y := by
  let N : Hy (Matrix ι ι ℝ) := rep M
  have hr : Reads M N := .rep M
  have hN : Ev (N.det ≠ 0) := ev_not.mpr fun h => hM (hr.det.eq .zero h)
  obtain ⟨g,hg,hs,hc⟩ := continuous_readableSupport hf
  have hi : Ev (Integrable g) := hc.mono fun h => h.1.integrable_of_hasCompactSupport h.2
  have model : ModelsOn (fun x ↦ f (M *ᵥ x)) (fun x ↦ g (N *ᵥ x)) Set.univ :=
    fun _ _ _ hx => hg (Set.mem_univ _) (hr.mulVec hx)
  have supp : ReadableSupport (ι → K) (fun x ↦ g (N *ᵥ x)) := by
    intro x hx
    obtain ⟨y,hy⟩ := hs (N *ᵥ x) hx
    refine ⟨_, ((hr.inv_mat hM).mulVec hy).congr (hN.mono fun h => ?_)⟩
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), one_mulVec]
  have raw := (hi.and hN).mono fun h => real_case h.1 h.2
  have d := hr.det.abs.inv (abs_ne_zero.mpr hM)
  exact (reads_volumeZ_pi model supp raw.left).eq (d.mul (reads_volumeZ_pi hg hs hi)) raw.right

theorem pi_case {f : (ι → K) → K} (hf : IntegrableZ f volumeZ)
    (e : (ι → K) ≃ₗ[K] (ι → K)) :
    (∫ᶻ x, f (e x)) = |LinearMap.det e.toLinearMap|⁻¹ * ∫ᶻ y, f y := by
  classical
  have hd : (LinearMap.toMatrix' e.toLinearMap).det ≠ 0 := by
    rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  simpa only [LinearMap.toMatrix'_mulVec, LinearMap.det_toMatrix'] using! matrix_case hf _ hd

end

section
variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable [GenericTheory]

theorem comp {C T : Type} [Reps C T] [Zero C] {f : B → C}
    (hf : IntegrableZ f volumeZ) (e : A ≃ₗ[K] B) :
    IntegrableZ (fun x ↦ f (e x)) volumeZ := by
  refine ⟨(LiftsOn.id.linear e.toLinearMap).post hf.lifts, ?_⟩
  obtain ⟨t,ht,_,h⟩ := hf.support
  refine ⟨_, ht.image (LiftsOn.id.linear e.symm.toLinearMap), Set.subset_univ _, ?_⟩
  exact fun x _ hn => ⟨e x, h _ (Set.mem_univ _) hn, e.symm_apply_apply x⟩

variable [IntegrationTheory] [RenderIntegrationTheory]

theorem scalar {f : A → K} (hf : IntegrableZ f volumeZ) (e : A ≃ₗ[K] A) :
    (∫ᶻ x, f (e x)) = |LinearMap.det e.toLinearMap|⁻¹ * ∫ᶻ y, f y := by
  let := Fintype.ofFinite (Cart.Index A)
  let c := Cart.coord (A:=A)
  have hc : Cart.Reindex c.symm := Cart.reindex_coord.symm
  let M := c.symm.trans (e.trans c)
  have hd : LinearMap.det M.toLinearMap = LinearMap.det e.toLinearMap :=
    LinearMap.det_conj e.toLinearMap c
  rw [← volumeZ_reindex hc (comp hf e), ← volumeZ_reindex hc hf, ← hd,
    ← pi_case (comp hf c.symm) M]
  apply integralZ_congr'
  intro x _
  exact (congrArg f (c.symm_apply_apply _)).symm

theorem vector {f : A → B} (hf : IntegrableZ f volumeZ) (e : A ≃ₗ[K] A) :
    (∫ᶻ x, f (e x)) = |LinearMap.det e.toLinearMap|⁻¹ • ∫ᶻ y, f y := by
  apply pairZ_left_ext
  intro b
  rw [pairZ_integralZ_left, pairZ_smul_left, pairZ_integralZ_left]
  exact scalar (hf.comp (LiftsOn.id.pairZ (.const b)) (pairZ_zero_left b)) e

end

end LinChange

public theorem makeLinChangeTheory [GenericTheory] [IntegrationTheory] [RenderIntegrationTheory] :
    LinChangeTheory where
  comp_linearEquiv := LinChange.comp
  volumeZ_comp_linearEquiv := LinChange.vector

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeLinChangeTheory

/-! ## L² norm

The real Cauchy-Schwarz inequality here follows as usual from positivity
of a quadratic polynomial. We also have definiteness, available because an
integrable nonnegative function on `volumeZ` has *positive* integral if
positive anywhere.

For the complex version we simply rotate and scale one input.
-/

namespace KIPProof

variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {C T : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

section
variable {f g : A → B}

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem int_self (hf : IntegrableZ f volumeZ) :
    IntegrableZ (fun a ↦ pairZ (f a) (f a)) volumeZ :=
  hf.comp (LiftsOn.id.pairZ .id) (pairZ_zero_left _)

variable [IntegrationTheory]

theorem knorm2_sq (hf : IntegrableZ f volumeZ) :
    knorm2 f ^ 2 = ∫ᶻ a, pairZ (f a) (f a) :=
  K.sq_sqrt (volumeZ_nonneg (int_self hf) fun _ => pairZ_self_nonneg _)

theorem knorm2_eq_zero (hf : IntegrableZ f volumeZ) :
    knorm2 f = 0 ↔ f = 0 := by
  refine ⟨fun h => funext fun x => ?_, fun h => h ▸ knorm2_zero⟩
  by_contra hn
  have pos : 0 < pairZ (f x) (f x) := by
    rw [← knorm_sq]
    exact pow_pos (knorm_pos.mpr hn) _
  exact (K.sqrt_pos.mpr (volumeZ_pos (int_self hf) (fun _ => pairZ_self_nonneg _) pos)).ne' h

variable [GenericTheory]

theorem knorm2_mono (hf : IntegrableZ f volumeZ) {g : A → C} (hg : IntegrableZ g volumeZ)
    (h : ∀ a, knorm (f a) ≤ knorm (g a)) : knorm2 f ≤ knorm2 g := by
  rw [← sq_le_sq₀ (knorm2_nonneg _) (knorm2_nonneg _), knorm2_sq hf, knorm2_sq hg]
  refine integralZ_mono (int_self hf) (int_self hg) fun a _ => ?_
  rw [← knorm_sq, ← knorm_sq]
  exact pow_le_pow_left₀ (knorm_nonneg _) (h a) _

theorem expand (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    knorm2 (f+g) ^ 2 = knorm2 f ^ 2 + 2 * (∫ᶻ a, pairZ (f a) (g a)) + knorm2 g ^ 2 := by
  have h : IntegrableZ (f+g) volumeZ := hf.add hg
  rw [knorm2_sq h, knorm2_sq hf, knorm2_sq hg, ← integralZ_const_mul, ← integralZ_add,
    ← integralZ_add]
  refine integralZ_congr' fun a _ => ?_
  rw [Pi.add_apply, pairZ_add_left, pairZ_add_right, pairZ_add_right,
    pairZ_comm (g a) (f a), two_mul, add_assoc, add_assoc, add_assoc]

theorem abs_integralZ_pairZ_le (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    |∫ᶻ a, pairZ (f a) (g a)| ≤ knorm2 f * knorm2 g := by
  let t := ∫ᶻ a, pairZ (f a) (g a)
  have d : discrim (knorm2 f ^ 2) (2*t) (knorm2 g ^ 2) ≤ 0 := by
    refine discrim_le_zero fun x => ?_
    have h : IntegrableZ (x • f) volumeZ := hf.const_smul x
    have h' := sq_nonneg (knorm2 (x • f + g))
    rw [expand h hg, knorm2_smulK, mul_pow, sq_abs] at h'
    simp only [Pi.smul_apply, pairZ_smul_left, integralZ_const_mul] at h'
    rw [← sq, mul_comm, mul_assoc 2, mul_comm t]
    exact h'
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (knorm2_nonneg _) (knorm2_nonneg _)), sq_abs]
  unfold discrim at d
  change t^2 ≤ _
  linear_combination d/4

theorem real_le (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    (∫ᶻ a, pairZ (f a) (g a)) ≤ knorm2 f * knorm2 g :=
  (le_abs_self _).trans (abs_integralZ_pairZ_le hf hg)

theorem knorm2_add_le (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    knorm2 (f+g) ≤ knorm2 f + knorm2 g := by
  rw [← sq_le_sq₀ (knorm2_nonneg _) (add_nonneg (knorm2_nonneg _) (knorm2_nonneg _)),
    expand hf hg, add_sq, mul_assoc]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (real_le hf hg) zero_le_two) _) _

variable [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]

theorem kip2_abs_le (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    (kip2 f g).abs ≤ knorm2 f * knorm2 g := by
  by_cases h : kip2 f g = 0
  · rw [h, KC.abs_zero]
    exact mul_nonneg (knorm2_nonneg _) (knorm2_nonneg _)
  have hi : IntegrableZ (kip2 f g • f) volumeZ :=
    let l := (LinearMap.lsmul KC B (kip2 f g)).restrictScalars K
    hf.comp (.linear .id l) (map_zero l)
  have hh := real_le hi hg
  rw [← kip2_re, kip2_smul_left, mul_comm, KC.mul_conj, KC.ofK_re, knorm2_smul] at hh
  apply le_of_mul_le_mul_left _ (KC.abs_pos.mpr h)
  rw [← sq, KC.sq_abs, ← mul_assoc]
  exact hh

end

/-! ## Price and definiteness -/

section
variable [IntegrationTheory]
variable {f : A → B} {p q b : ℝ}

theorem price_knorm2 (hf : PhaseBand p q f) (hp : Price b f) :
    Price (b - Nat.card (Cart.Index A) * p / 2) (knorm2 f) := by
  have h := price_volumeZ (hf.lifts.pairZ hf.lifts)
    (fun x => price_pairZ_self.mpr (hp x))
    (fun x hx => hf.support x (mt pairZ_self_eq_zero.mpr hx))
  rw [show b - Nat.card (Cart.Index A) * p / 2 =
    (b + b + Nat.card (Cart.Index A) * -p) / 2 by ring]
  exact h.sqrt

variable [Module KC B] [UnitaryCart B]

theorem kip2_self (hf : IntegrableZ f volumeZ) :
    kip2 f f = (knorm2 f ^ 2 : K) := by
  rw [kip2_self_pairZ, knorm2_sq hf]

theorem kip2_ext {g : A → B} (hf : SoftZ f) (hg : SoftZ g)
    (h : ∀ x, SoftZ x → kip2 x f = kip2 x g) : f = g := by
  have hs : SoftZ (f-g) := hf.sub hg
  rw [← sub_eq_zero, ← knorm2_eq_zero hs.integrableZ, ← sq_eq_zero_iff, ← KC.ofK_eq_zero,
    ← kip2_self hs.integrableZ, kip2_sub_right, h _ hs, sub_self]

variable [GenericTheory] [IsScalarTower K KC B]

theorem price_knorm2_iff (hf : PhaseBand p q f) :
    Price b (knorm2 f) ↔
    ∀ g, PhaseBand p q g → Price 0 (knorm2 g) → Price b (kip2 g f) := by
  constructor
  · intro hf' g hg hg'
    rw [← zero_add b, ← price_norm_iff]
    refine (hg'.mul hf').of_abs_le ?_
    rw [abs_of_nonneg (KC.abs_nonneg _)]
    exact (kip2_abs_le hg.integrableZ hf.integrableZ).trans (le_abs_self _)
  · intro h
    by_cases hn : knorm2 f = 0
    · rw [hn]
      exact .zero
    let g := (knorm2 f)⁻¹ • f
    have hg : knorm2 g = 1 := by
      rw [knorm2_smulK, abs_inv, abs_of_nonneg (knorm2_nonneg _), inv_mul_cancel₀ hn]
    have hh := h g (hf.const_smul _) (hg ▸ Price.one)
    rw [kip2_real_left, kip2_self hf.integrableZ, KC.smul_def, ← KC.ofK_mul, sq,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul] at hh
    simpa only [KC.ofK_re] using hh.re

end

/-! The reverse price estimate is via inversion of the Fourier transform
of the nonnegative squared amplitude. It is crucial that this observable
has the same bands, by ultrametricity. -/

section
variable [GenericTheory] [IntegrationTheory]

theorem price_F_of_mass {u : A → KC} (hu : IntegrableZ u volumeZ) {b : ℝ}
    (h : Price b (∫ᶻ a, (u a).abs)) (ξ : A) :
    Price b (fourierZ u ξ) := by
  let χ a := KC.phase (-pairZ ξ a)
  have hl : Lifts χ := ((LiftsOn.const ξ).pairZ .id).neg.phase
  rw [fourierZ_apply, ← zero_add b]
  refine (ExactPrice.fourierScale A).1.smul (price_norm_iff.mp (h.of_abs_le ?_))
  rw [abs_of_nonneg (KC.abs_nonneg _)]
  refine (norm_integralZ_le_integralZ_norm (hu.mul_left hl)).trans ?_
  simp only [χ, KC.abs_mul, KC.abs_phase, one_mul]
  exact le_abs_self _

variable [FourierTheory]

theorem price_of_mass {u : A → KC} {p q b : ℝ}
    (hu : PhaseBand p q u) (h : Price b (∫ᶻ a, (u a).abs)) (a : A) :
    Price (b + Nat.card (Cart.Index A) * -q) (u a) := by
  rw [← hu.softZ.fourierInvZ_fourierZ]
  exact price_fourierZ hu.fourierZ.lifts hu.fourierZ.support
    (price_F_of_mass hu.integrableZ h) (-a)

theorem price_of_price_knorm2 {f : A → B} {p q b : ℝ}
    (hf : PhaseBand p q f) (h : Price b (knorm2 f)) :
    Price (b - Nat.card (Cart.Index A) * q / 2) f := by
  let u a : KC := pairZ (f a) (f a)
  have hu : PhaseBand p q u := (hf.bilinear hf pairZLinear).ofK
  have hp : Price (b+b) (∫ᶻ a, (u a).abs) := by
    simp only [u, KC.abs_ofK, abs_of_nonneg (pairZ_self_nonneg _)]
    rw [← knorm2_sq hf.integrableZ, sq]
    exact h.mul h
  intro a
  refine price_pairZ_self.mp ?_
  rw [show _ + _ = b+b + Nat.card (Cart.Index A) * -q by ring]
  simpa only [u, KC.ofK_re] using (price_of_mass hu hp a).re

end

/-! ## Families and Fubini -/

section
variable [IntegrationTheory] {α : Type} {s : Set α}

theorem support_family {β : Type} [Zero β] {f : α → A → β} {p : ℝ}
    (h : ∀ t ∈ s, ∀ a, f t a ≠ 0 → Price p a) :
    SupportFamilyZ f s Set.univ := by
  have hb : BoundSupportZ (fun a (t : s) => f t a) := by
    refine ⟨p, fun a ha => ?_⟩
    by_contra hn
    exact ha (funext fun t => Classical.byContradiction fun ht => hn (h t t.property a ht))
  obtain ⟨u,hu,hs,hf⟩ := hb.hasCompactSupport
  exact ⟨u,hu,hs, fun t ht a ha hn => hf a ha (fun e => hn (congrFun e ⟨t,ht⟩))⟩

variable [GenericTheory] {W : Type} [Reps α W] {p : ℝ}

theorem lift_vol {f : α → A → B}
    (hl : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (h : ∀ t ∈ s, ∀ a, f t a ≠ 0 → Price p a) :
    LiftsOn (fun t ↦ ∫ᶻ a, f t a) s :=
  hl.integralZ (support_family h)

variable {f g : α → A → B}

theorem liftsOn_knorm2 (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (h : ∀ t ∈ s, ∀ a, f t a ≠ 0 → Price p a) :
    LiftsOn (fun t ↦ knorm2 (f t)) s :=
  (lift_vol (hf.pairZ hf) (fun t ht a hn => h t ht a (mt pairZ_self_eq_zero.mpr hn))).sqrt

variable [Module KC B] [IsScalarTower K KC B]

theorem liftsOn_kip2 (hf : LiftsOn (Function.uncurry f) (s ×ˢ Set.univ))
    (hg : LiftsOn (Function.uncurry g) (s ×ˢ Set.univ))
    (h : ∀ t ∈ s, ∀ a, f t a ≠ 0 → g t a ≠ 0 → Price p a) :
    LiftsOn (fun t ↦ kip2 (f t) (g t)) s := by
  refine lift_vol (hf.kip hg) (fun t ht a hn => h t ht a (fun e => hn ?_) (fun e => hn ?_))
  · rw [e, kip_zero_left]
  · rw [e, kip_zero_right]

theorem kip2_integralZ [UnitaryCart B] {μ : MeasureZ α} [μ.Local] {f : A → B}
    (hf : Lifts f) (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ))
    (hs : SupportZ (Function.uncurry g) (μ.set ×ˢ Set.univ)) :
    kip2 f (fun a ↦ ∫ᶻ t, g t a ∂μ) = ∫ᶻ t, kip2 f (g t) ∂μ := by
  simp only [kip2, kip_integralZ_right]
  symm
  exact integralZ_swap ((LiftsOn.id.snd.post hf).kip hg)
    (hs.of_support fun x _ h => (congrArg (kip (f x.2)) h).trans (kip_zero_right _))

end

theorem int_kip [Module KC B] [IsScalarTower K KC B]
    {α W : Type} [Reps α W] {μ : MeasureZ α} {f g : α → B}
    (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) :
    IntegrableZ (fun x ↦ kip (f x) (g x)) μ :=
  ⟨hf.lifts.kip hg.lifts, hf.support.of_support fun x _ h => by rw [h, kip_zero_left]⟩

section
variable [IntegrationTheory]

theorem kip2_volumeZ_prod [Module KC C] [IsScalarTower K KC C] {f g : A × B → C}
    (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ) :
    kip2 f g = ∫ᶻ a, kip2 (fun b ↦ f (a,b)) (fun b ↦ g (a,b)) :=
  volumeZ_prod (int_kip hf hg)

section
variable [Module KC B] [IsScalarTower K KC B] [UnitaryCart B] {f g : K → A → B}
variable (haf : Arc f) (hag : Arc g) (hf : ∀ t ∈ delta, IntegrableZ (f t) volumeZ)
  (hg : ∀ t ∈ delta, IntegrableZ (g t) volumeZ)
include haf hag hf hg

theorem arc_kip2 : Arc (fun t ↦ kip2 (f t) (g t)) :=
  arc_integralZ (fun a _ => (haf.apply a).bilinear (hag.apply a) kipLinear)
    fun t ht => int_kip (hf t ht) (hg t ht)

theorem hasDifZ_kip2_arc [ArcTheory] {t : K} (ht : t ∈ delta) (w : K) :
    HasDifZ (fun t ↦ kip2 (f t) (g t)) t w
      (kip2 (fun a ↦ difZ (fun t ↦ f t a) t w) (g t) +
        kip2 (f t) (fun a ↦ difZ (fun t ↦ g t a) t w)) := by
  let j t a := kip (f t a) (g t a)
  suffices _ = ∫ᶻ a, difZ (fun t ↦ j t a) t w by
    refine (congrArg (HasDifZ _ t w) this).mpr ?_
    exact hasDifZ_integralZ_arc w (fun a _ => (haf.apply a).bilinear (hag.apply a) kipLinear)
      (fun s hs => int_kip (hf s hs) (hg s hs)) ht
  rw [kip2, kip2, ← integralZ_add]
  exact integralZ_congr' fun a _ =>
    (((haf.apply a).hasDifZ ht w).bilinear ((hag.apply a).hasDifZ ht w) kipLinear).difZ.symm

end

end

/-! ## Fourier transform -/

variable [FourierTheory]

section
variable [Module KC B] [IsScalarTower K KC B] [UnitaryCart B] {f g : A → B}

theorem kip2_fourierZ (hf : SoftZ f) (hg : SoftZ g) :
    kip2 (fourierZ f) (fourierZ g) = kip2 f g := by
  refine (parseval_fourierZ kipLinear ?_ hf.lifts hf.boundSupportZ hg.lifts hg.boundSupportZ
    hf.fourierZ.boundSupportZ).symm
  intro x y
  rw [kipLinear_apply, kipLinear_apply, kip_smul_left, kip_smul_right,
    ← mul_assoc, KC.conj_I, neg_mul, KC.I_mul_I, neg_neg, one_mul]

theorem knorm2_fourierZ (hf : SoftZ f) :
    knorm2 (fourierZ f) = knorm2 f := by
  rw [knorm2, knorm2, ← kip2_re, kip2_fourierZ hf hf, kip2_re]

end

/-! Partial Fourier. Position support after a partial transform is immediate
by taking slices. As partial and full Fourier commute, this implies frequency
support too. -/

variable [Module KC C] [IsScalarTower K KC C]
variable {f g : A × B → C} {p : ℝ}

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem supp_snd (hf : Band p f) (x : A × B) (hx : fourierZSND f x ≠ 0) :
    Price (-p) x := by
  refine Price.pair ?_ ((hf.fix_fst x.1).fourierZ.support x.2 hx)
  by_contra hn
  have h : (fun y ↦ f (x.1,y)) = (fun _ ↦ 0) :=
    funext fun y => by
      by_contra hy
      exact hn (hf.support _ hy).fst
  exact hx (by rw [fourierZSND, h, fourierZ_zero])

theorem band_fourierZSND (hf : Band p f) : Band p (fourierZSND f) := by
  have hl : Lifts (fourierZSND f) :=
    liftsOn_fourierZ ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hf.lifts)
      ⟨-p, fun _ _ _ h => (hf.support _ h).snd⟩ LiftsOn.id.snd
  have hs : BoundSupportZ (fourierZSND f) := ⟨_, supp_snd hf⟩
  have he : fourierZ (fourierZSND f) = fourierZSND (fourierZ f) := by
    funext z
    rw [fourierZ_prod' hl hs]
    simp only [fourierZSND, fourierZ_prod hf.lifts hf.boundSupportZ]
  refine phaseBand_iff_support.mpr ⟨hl, supp_snd hf, ?_⟩
  rw [he]
  exact supp_snd hf.fourierZ

theorem soft_snd (hf : SoftZ f) : SoftZ (fourierZSND f) :=
  let ⟨_,h⟩ := hf
  (band_fourierZSND h).softZ

variable [UnitaryCart C] [IntegrationTheory]

theorem kip2_fourierZSND (hf : SoftZ f) (hg : SoftZ g) :
    kip2 (fourierZSND f) (fourierZSND g) = kip2 f g := by
  rw [kip2_volumeZ_prod (soft_snd hf).integrableZ (soft_snd hg).integrableZ,
    kip2_volumeZ_prod hf.integrableZ hg.integrableZ]
  exact integralZ_congr' fun x _ => kip2_fourierZ (hf.fix_fst x) (hg.fix_fst x)

theorem knorm2_fourierZSND (hf : SoftZ f) :
    knorm2 (fourierZSND f) = knorm2 f := by
  rw [knorm2, knorm2, ← kip2_re, kip2_fourierZSND hf hf, kip2_re]

end KIPProof

public theorem makeKIPTheory [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] :
    KIPTheory where
  knorm2_sq := KIPProof.knorm2_sq
  knorm2_eq_zero := KIPProof.knorm2_eq_zero
  knorm2_mono := KIPProof.knorm2_mono
  knorm2_add_le := KIPProof.knorm2_add_le
  abs_integralZ_pairZ_le := KIPProof.abs_integralZ_pairZ_le
  kip2_abs_le := KIPProof.kip2_abs_le
  price_knorm2 := KIPProof.price_knorm2
  price_of_price_knorm2 := KIPProof.price_of_price_knorm2
  price_knorm2_iff := KIPProof.price_knorm2_iff
  kip2_ext := KIPProof.kip2_ext
  liftsOn_kip2 := KIPProof.liftsOn_kip2
  liftsOn_knorm2 := KIPProof.liftsOn_knorm2
  arc_kip2 := KIPProof.arc_kip2
  hasDifZ_kip2_arc ha hb hf hg _ ht := KIPProof.hasDifZ_kip2_arc ha hb hf hg ht
  kip2_integralZ := KIPProof.kip2_integralZ
  kip2_volumeZ_prod := KIPProof.kip2_volumeZ_prod
  kip2_fourierZ := KIPProof.kip2_fourierZ
  knorm2_fourierZ := KIPProof.knorm2_fourierZ
  band_fourierZSND := KIPProof.band_fourierZSND
  kip2_fourierZSND := KIPProof.kip2_fourierZSND
  knorm2_fourierZSND := KIPProof.knorm2_fourierZSND

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeKIPTheory

end

/-!
# The bridge between raw and symbolic packets

Provider for `BridgeTheory`. Quotienting Schwartz families through the
price field keeps all information modulo flat seminorms. Derivatives
are recovered using transfer; control of the tails uses rapid decay.
For bandlimited packets we have smooth compact renderings, with every
derivative priced at the rate predicted by the band and amplitude.
-/

section
open ZoomCalc Ultra MeasureTheory
open scoped FastAdd ComplexConjugate

/-! ## Reading, differentiating, and uniqueness -/

section
variable [Zoom] [TransferTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
variable {f : A → B} {g : Hy (R → S)}

private theorem rapLift_shadow (h : TameRap g) : RapLift (shadowZ A B g) g :=
  ⟨h,h.tameZ.models_shadowZ⟩

private theorem directional (h : RapLift f g)
    {v : A} {w : Hy R} (hv : Reads v w) :
    RapLift (fun x => difZ f x v) (fun y => fderiv ℝ g y w) :=
  ⟨h.toTameRap.fderiv_apply hv.moderate_norm,
    fun _ _ _ hx => h.models.reads_difZ h.tame .univ hx hv⟩

private theorem spn_of_band (h : RapLift f g)
    {p q a : ℝ} (hb : PhaseBand p q f) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : Price a f) (n : ℕ) :
    spn n g ≲[thin] stepR (a - n*(p+q)) := by
  apply h.spn_thin
  intro k hk z x hx
  -- Find the loss in the polynomial weight. On support use price −p;
  -- if that fails, the packet vanishes locally, so any loss will do.
  obtain ⟨r, hr, hz, loc⟩ : ∃ r ≤ 0, Price r z ∧
      ∀ w ∈ disc q z, Price (a - n*(r+p)) (f w) := by
    by_cases hz : Price (-p) z
    · exact ⟨-p, neg_nonpos.mpr hp, hz, fun w _ => by simpa using ha w⟩
    obtain ⟨r,hr⟩ := exists_price z
    refine ⟨min r 0, min_le_right .., hr.mono (min_le_left ..), fun w hw => ?_⟩
    have e : f w = 0 := by
      by_contra ne
      have hdiff := (High.price hw).mono ((neg_nonpos.mpr hp).trans hq)
      exact hz (by simpa using (hb.support _ ne).sub hdiff)
    rw [e]
    exact .zero

  have m : ModelsOn f g (disc q z) := fun _ _ _ hx => h.reads hx
  have t := m.rate_of_hol (h.tame.mono (Set.subset_univ _)) (hb.hol z) loc
  obtain ⟨d,hd⟩ := (h.tame (Set.mem_univ _) hx k).2.exists_value
  obtain ⟨u,hu⟩ := hx.moderate_norm.exists_value
  have pd := hd.price_iff.mpr (t mem_disc_self hx k).2
  have pw : Price r (1+u) := (Price.one.mono hr).add
    (hu.price_iff.mpr (hx.price_norm_iff.mp hz))
  apply (((Reads.one.add hu).pow n).mul hd).price_iff.mp
  refine ((pw.pow n).mul pd).mono ?_
  have hle : (k : ℝ) ≤ n := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right hle hq]

private theorem eq_iff {f' : A → B} {g' : Hy (R → S)}
    (h : RapLift f g) (h' : RapLift f' g') :
    f = f' ↔ ∀ n, Flat (spn n (g-g')) := by
  have d := h.sub h'
  constructor
  · intro he n
    rw [he, sub_self] at d
    obtain ⟨u,hu⟩ := (d.mod n).exists_value
    have hb : PhaseBand 0 0 (0 : A → B) :=
      ⟨d.lifts, fun _ ne => (ne rfl).elim, fun _ _ _ _ => .const _⟩
    refine hu.flat_iff.mpr (zero_of_price fun p => hu.price_iff.mpr ?_)
    simpa using spn_of_band (a:=p) d hb le_rfl le_rfl .zero n
  · exact fun hn => eq_of_price fun p => d.price_iff.mpr ((hn 0).thin p)

private theorem band_of_spn (h : RapLift f g) {p a : ℝ}
    (hs : ∀ n, spn n g ≲[thin] stepR (a - n*p)) : Band p f where
  lifts := h.lifts
  hol z := by
    have m : ModelsOn f g (disc p z) := fun _ _ _ hx => h.reads hx
    exact m.hol_of_rate (p:=a) fun _ _ x hx n =>
      ⟨(h.tame (Set.mem_univ _) hx n).1, (Budget.Bound.of_le
        (.of_forall (norm_nonneg _))
        (h.rapid.mono fun h => h.norm_iter_le le_rfl x)).trans (hs n)⟩
  support z hz := by
    -- Any support point pays for every power, forcing price ≥ -p.
    have rx := Reads.rep z
    have ry := h.reads rx
    obtain ⟨u,ru⟩ := rx.moderate_norm.exists_value
    obtain ⟨v,rv⟩ := ry.moderate_norm.exists_value
    obtain ⟨c,hc⟩ := exists_exact (fun e => hz (ry.flat_norm_iff.mp (rv.flat_iff.mpr e)))
    apply rx.price_norm_iff.mpr
    apply ru.price_iff.mp
    by_cases hu : u = 0
    · exact hu.symm ▸ Price.zero
    obtain ⟨r,hr⟩ := exists_exact hu
    rw [hr.price_iff]
    by_contra! hlt
    obtain ⟨n,hn⟩ := exists_nat_gt ((c-a) / (-p-r))
    rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hn
    have hp : Price (a-n*p) (u^n * v) := by
      apply ((ru.pow n).mul rv).price_iff.mpr
      refine Budget.Bound.trans ?_ (hs n)
      refine .of_le (.of_forall fun [_] => by positivity) (h.rapid.mono fun h => ?_)
      have b := h.bound n 0 (Nat.zero_le n) (rep z)
      rw [norm_iteratedFDeriv_zero] at b
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg _)).trans b
    rw [((hr.pow n).mul hc).price_iff] at hp
    linarith only [hn,hp]

end

/-! ## Rendering -/

section
variable [FilterTheory]
variable {R S : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

private theorem rapid_render (s : ℝ) (g : R → S) : Rapid (rapRender s g) := by
  unfold rapRender
  exact rapid_of_compact (realizeRaw_spec ..).1 (realizeRaw_spec ..).2

private theorem support_render {s : ℝ} {g : R → S} {x : R}
    (h : rapRender s g x ≠ 0) : ‖x‖ ≤ s⁻¹ + s := by
  by_contra hn
  apply h
  unfold rapRender
  refine (realizeRaw_local (h:=0) ?_).trans (congrFun (realizeRaw_zero _) x)
  intro y hy
  apply Set.indicator_of_notMem
  intro hle
  apply hn
  calc
    ‖x‖ ≤ ‖y‖ + dist y x := by simpa using dist_triangle (0 : R) y x
    _ ≤ _ := add_le_add hle hy

private theorem iter_support_render {s : ℝ} {g : R → S} {x : R} {k : ℕ}
    (h : iteratedFDeriv ℝ k (rapRender s g) x ≠ 0) : ‖x‖ ≤ s⁻¹ + s := by
  have hs : tsupport (rapRender s g) ⊆ {x | ‖x‖ ≤ s⁻¹ + s} :=
    closure_minimal (fun _ ne => support_render ne)
      (isClosed_le continuous_norm continuous_const)
  exact hs (tsupport_iteratedFDeriv_subset (𝕜:=ℝ) k (subset_closure h))

end

section
variable [Zoom] [FilterTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

private theorem lift_render {p : ℝ} {f : A → B} {g : Hy (R → S)}
    (hb : Band p f) (m : ModelsOn f g Set.univ)
    {r : ℝ} {s : Hy ℝ} (hr : max p 0 < r) (hp : Ev (0 < s)) (hs : s ≐[thin] stepR r) :
    RapLift f (rapRender s g) := by
  let := RepsCart.finiteDimensional (A:=A)
  let := RepsCart.finiteDimensional (A:=B)
  obtain ⟨u,ru⟩ := ((Reads.mon r).moderate.of_bound (hs.1.mono thin_le_wide)).exists_value
  have eu := ru.exactPrice_iff.mpr hs
  have ri := ru.inv eu.ne_zero
  -- First truncate the model at large (readable) radius.
  have m' : ModelsOn f ({x | ‖x‖ ≤ s⁻¹}.indicator g) Set.univ := by
    intro z hz x hx
    by_cases e : Ev (x ∈ {x | ‖x‖ ≤ s⁻¹})
    · exact (m hz hx).congr (e.mono fun e => (Set.indicator_of_mem e _).symm)
    have h0 : f z = 0 := by
      by_contra hn
      obtain ⟨v,rv⟩ := hx.moderate_norm.exists_value
      have pv := rv.price_iff.mpr (hx.price_norm_iff.mp (hb.support _ hn))
      have hle := ri.le rv ((ev_not.mpr e).mono fun h => (not_le.mp h).le)
      have hnneg := Reads.zero.le ri (hp.mono fun h => (inv_pos.mpr h).le)
      exact (neg_lt_neg ((le_max_left ..).trans_lt hr)).not_ge
        (eu.inv.price_iff.mp (pv.of_le hnneg hle))
    rw [h0]
    exact Reads.zero.congr ((ev_not.mpr e).mono fun h => (Set.indicator_of_notMem h _).symm)
  obtain ⟨m'',ht⟩ := m'.realizedOn (fun z _ => ⟨Set.subset_univ _, hb.hol z⟩) hr hp hs
  refine ⟨TameRap.of_tests (.of_forall (rapid_render ..)) ?_, m''⟩
  intro n k _ x
  by_cases e : Ev (iteratedFDeriv ℝ k (rapRender s g) x = 0)
  · exact (Moderate.const 0).congr (e.mono fun h => by simp only [h,norm_zero,mul_zero])
  have hx := ((ri.add ru).moderate.of_bound (.of_le (.of_forall (norm_nonneg _))
    ((ev_not.mpr e).mono fun h => iter_support_render h)))
  obtain ⟨v,rv⟩ := hx.exists_value
  exact ((Reads.one.add rv).pow n).moderate.mul
    (ht (Set.mem_univ _) hx.reads_ofZ k).2

end

/-! ## Integration -/

section
variable [Zoom] [IntegrationTheory] [RenderIntegrationTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
  [MeasureSpace R] [BorelSpace R] [Cartesian R] [CartesianVol R] [AlignedCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]

private theorem reads_integral {f : A → B} {g : Hy (R → S)}
    (h : RapLift f g) (hf : SoftZ f) : Reads (integralZ volumeZ f) (∫ x, g x) := by
  have := Cartesian.fd R
  exact reads_of_decays h.models hf.boundSupportZ h.toTameRap.decays
    (h.rapid.mono fun h => h.continuous.aestronglyMeasurable)

variable {f f' : A → KC} {g g' : Hy (R → ℂ)}

private theorem reads_weight (h : RapLift f g) (hf : SoftZ f)
    (m : ModelsOn f' g' Set.univ) (hc : Ev (Continuous g'))
    {C : Hy ℝ} (hb : Moderate C) (hw : Ev (∀ x, ‖g' x‖ ≤ C)) :
    Reads (∫ᶻ x, f' x * f x) (∫ x, g' x * g x) := by
  apply reads_of_decays (fun _ hx _ hv => (m hx hv).mul (h.reads hv))
  · obtain ⟨p,hp⟩ := hf.boundSupportZ
    exact ⟨p,fun x ne => hp x (right_ne_zero_of_mul ne)⟩
  · refine h.toTameRap.decays.weight 0 hb
      (hw.mono fun h => (norm_nonneg _).trans (h 0)) (hw.mono fun h x => ?_)
    rw [pow_zero,one_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
  · exact (hc.and h.rapid).mono fun h => (h.1.mul h.2.continuous).aestronglyMeasurable

private theorem reads_kip2 (h : RapLift f g) (h' : RapLift f' g') (hf' : SoftZ f') :
    Reads (kip2 f f') (ip2 g g') := by
  simp only [kip2, kip_kc, ip2]
  exact reads_weight h' hf' (fun _ _ _ hx => (h.reads hx).conj)
    (h.rapid.mono fun h => h.continuous.star) (h.mod 0)
    (h.rapid.mono fun h x => (Complex.norm_conj _).trans_le (h.norm_le 0 x))

private theorem reads_knorm2 (h : RapLift f g) (hf : SoftZ f) :
    Reads (knorm2 f) (norm2 g) := by
  rw [knorm2, ← kip2_re]
  exact (reads_kip2 h h hf).re.sqrt.congr (.of_forall (fun [_] => by
    rw [ip2_self,Complex.ofReal_re,Real.sqrt_sq (norm2_nonneg g)]))

private theorem lift_sft [SchAPI] (h : RapLift f g) (hf : SoftZ f) :
    RapLift (fourierZ f) (SFT g) := by
  refine ⟨h.toTameRap.map rapOp_SFT, fun z _ y hy => ?_⟩
  rw [fourierZ_apply, KC.smul_def]
  refine reads_sftConst.ofK.mul (reads_weight h hf ?_ ?_ (Moderate.const 1) ?_)
  · exact fun _ _ _ hx => (reads_pairing hy hx).neg.phase.congr (.of_forall
      fun [_] => by rw [Complex.ofReal_neg, neg_mul, mul_comm, ← neg_mul])
  · exact .of_forall fun [_] => Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (pairingL y).continuous))
  · exact .of_forall fun x => by
      rw [neg_mul,mul_comm,← neg_mul, ← Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]

end

public theorem makeBridgeTheory
    [TransferTheory] [FilterTheory] [IntegrationTheory] [RenderIntegrationTheory] [SchAPI] :
    BridgeTheory where
  rapLift_shadow := rapLift_shadow
  eq_iff := eq_iff
  directional := directional
  spn_of_band := spn_of_band
  band_of_spn := band_of_spn
  rapRender_rapid := rapid_render
  rapRender_support _ := support_render
  rapLift_render := lift_render
  reads_integral := reads_integral
  reads_kip2 h h' _ := reads_kip2 h h'
  reads_knorm2 := reads_knorm2
  rapLift_sft := lift_sft

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeBridgeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
