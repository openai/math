module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Characteristic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIPlane

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig

/-!
# The plane logarithm as finite part

An identity for a soft characteristic function. In radial coordinates high
frequencies vanish (outside its visible support); the origin subtraction
produces the mass term. Also radial change of variables for use in the
chord calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge

set_option autoImplicit false

noncomputable section

open ZoomCalc Pack Pack.Plane ZoomCalc.Characteristic Set
open scoped ComplexConjugate

variable [Zoom] {M ρ : Y → KC}

@[expose] public section

/-- Logarithmic moment via characteristic function. -/
def logCF (M : Y → KC) : KC := logPair (density M)

/-- Circular mean. -/
def rad (M : Y → KC) (r : K) : KC := ∫ᶻ θ, M (r • yDir θ) ∂circleZ

/-- Radial integrand defining the finite part. -/
def rad' (M : Y → KC) (r : K) : KC := r⁻¹ • (rad M r - M 0)

theorem arr2_ray (r t : K) : arr2 (r*K.cos t) (r*K.sin t) = r • yDir t := by
  ext i
  fin_cases i <;> rfl

theorem finitePart_rad (B : K) (M : Y → KC) :
    finitePart B M = ∫ᶻ r in 0..B, rad' M r := by
  simp only [finitePart, arr2_ray, rad', rad]

end

public theorem lifts_yDir : Lifts yDir := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact LiftsOn.id.cos
  · exact LiftsOn.id.sin

section

variable [PlaneTheory]

theorem dir_J (r : K) (y : Y) :
    ∫ᶻ θ, ph (r • yDir θ) y ∂circleZ = (J (r * knorm y) : KC) := by
  have e : knorm y = (KC.mk (y 0) (y 1)).abs := by
    simp [knorm, pairZ_y, KC.abs, KC.normSq_apply, sq]
  rw [e, J_eq_exp]
  apply integralZ_congr
  intro θ _
  simp [ph, pairZ_smul_left, pairZ_y, yDir]

variable [IntegrationTheory] [GenericTheory]

theorem rad_cf (h : IntegrableZ ρ volumeZ) (r : K) :
    rad (cf ρ) r = ∫ᶻ y, J (r * knorm y) • ρ y := by
  unfold rad cf push
  refine (integralZ_swap ?_ ?_).trans ?_
  · exact (h.lifts.comp LiftsOn.id.snd (fun _ hz => hz.2)).mul
      (((LiftsOn.const r).smul (lifts_yDir.comp LiftsOn.id.fst (mapsTo_univ _ _))).pairZ
        LiftsOn.id.snd).phase
  · obtain ⟨t,hc,ht,hs⟩ := h.support
    exact ⟨_, CompactZ.prod MeasureZ.Finite.compact_set hc, prod_mono Subset.rfl ht,
      fun _ hz hn => ⟨hz.1, hs _ hz.2 (left_ne_zero_of_mul hn)⟩⟩
  · apply integralZ_congr
    intro y _
    simp only [id_eq]
    rw [integral_cmul _ _ (fun θ => ph (r • yDir θ) y), dir_J, KC.smul_def, mul_comm]

theorem rad'_cf (h : IntegrableZ ρ volumeZ) :
    rad' (cf ρ) = fun r => ∫ᶻ y, lWave (knorm y) r • ρ y := by
  funext r
  rw [rad', rad_cf h, cf_zero, ← integralZ_sub, ← integralZ_smul]
  apply integralZ_congr
  intro y _
  simp only [lWave, div_eq_inv_mul, mul_smul, sub_smul, one_smul]

omit [IntegrationTheory] [GenericTheory] in
theorem lifts_shell (h : Lifts ρ) {S : Set (K × Y)} :
    LiftsOn (fun z => lWave (knorm z.2) z.1 • ρ z.2) S :=
  ((LiftsOn.id.snd.knorm.pair LiftsOn.id.fst).post lifts_lWave).smul
    (LiftsOn.id.snd.post h)

theorem lifts_rad'_cf (h : IntegrableZ ρ volumeZ) : Lifts (rad' (cf ρ)) := by
  rw [rad'_cf h]
  apply LiftsOn.integralZ (lifts_shell h.lifts)
  obtain ⟨t,hc,ht,hs⟩ := h.support
  exact ⟨t,hc,ht,fun _ _ _ hy hn => hs _ hy (right_ne_zero_of_smul hn)⟩

public theorem finitePart_cf (h : IntegrableZ ρ volumeZ) (T : K) :
    finitePart T (cf ρ) =
      (eulerJ - K.log T) • cf ρ 0 -
        ∫ᶻ y, logCut T (knorm y) • ρ y := by
  rw [finitePart_rad, rad'_cf h]
  refine (integralZ_swap (lifts_shell h.lifts) ?_).trans ?_
  · obtain ⟨t,hc,ht,hs⟩ := h.support
    exact ⟨_, CompactZ.prod MeasureZ.Finite.compact_set hc, prod_mono Subset.rfl ht,
      fun _ hz hn => ⟨hz.1, hs _ hz.2 (right_ne_zero_of_smul hn)⟩⟩
  · simp only [integralZ_smul_const, logCut, lCut, cf_zero, sub_smul, add_smul, integralZ_sub,
      integralZ_add, integralZ_smul]
    abel

section

variable [FourierTheory]

omit [PlaneTheory] [GenericTheory] in
public theorem density_integrable (h : SoftZ M) : IntegrableZ (density M) volumeZ :=
  let hd := soft_density h
  integrableZ_volumeZ.mpr ⟨hd.lifts,hd.boundSupportZ⟩

public theorem lifts_rad' (h : SoftZ M) : Lifts (rad' M) := by
  rw [← cf_density h]
  exact lifts_rad'_cf (density_integrable h)

theorem finitePart_density (h : SoftZ M) (T : K) :
    finitePart T M = (eulerJ - K.log T) • M 0 -
      ∫ᶻ y, logCut T (knorm y) • density M y := by
  simpa only [cf_density h] using finitePart_cf (density_integrable h) T

variable [ElemTheory]

theorem finitePart_tail (h : SoftZ M) {B T : K} (hb : 0 < B)
    (hs : ∀ v, M v ≠ 0 → knorm v < B) (ht : B ≤ T) :
    finitePart T M =
      finitePart B M + (K.log T - K.log B) • (-M 0) := by
  have hlog : ∫ᶻ x in B..T, x⁻¹ = K.log T - K.log B := by
    have nz (x) (hx : x ∈ uIcc B T) : x ≠ 0 := by
      rw [uIcc_of_le ht] at hx
      exact (hb.trans_le hx.1).ne'
    exact integralZ_eq_sub (LiftsOn.id.log nz) (LiftsOn.id.inv nz)
      (fun x hx => one_div x ▸ hasDifZ_log (nz x (uIoo_subset_uIcc_self hx)) 1)
  rw [finitePart_rad, finitePart_rad, ← boxZ_add_k (b := B)
    ((lifts_rad' h).mono (subset_univ _)), ← hlog, ← integralZ_smul_const]
  congr 1
  apply integralZ_congr'
  intro r hr
  rw [boxZ_set_k, uIcc_of_le ht] at hr
  have hm (θ) : M (r • yDir θ) = 0 := by
    by_contra hx
    have e := hs _ hx
    rw [knorm_smulK, knorm_yDir, mul_one] at e
    exact (hr.1.trans (le_abs_self _)).not_gt e
  simp only [rad', rad, hm, integralZ_zero, zero_sub]

end

omit [IntegrationTheory] [GenericTheory] in
theorem price_logError {p s : ℝ} {r T : K}
    (hr : Price s r) (hr0 : 0 ≤ r) (ht : Low (2*(s-p) - p) T) (ht0 : 0 < T) :
    Price p (r * logCut T r - r * K.log r) := by
  rw [← mul_sub]
  by_cases h : Price p r
  · exact (h.mul ((price_logCut ht0 r).sub (.log r))).mono (by simp)
  · have hr' := Low.of_not h
    have e := logCut_error ht0 (hr0.lt_of_ne' hr'.ne_zero)
    exact (hr.mul (((Price.ofNat 20).div ((ht.mul hr').sqrt (mul_nonneg ht0.le hr0))).of_abs_le
      (e.trans (le_abs_self _)))).mono (by linarith only)

omit [IntegrationTheory] [PlaneTheory] in
theorem via_limit {μ : MeasureZ K} [μ.Finite] {c : KC} {f : K → KC}
    (approx : ∀ p : ℝ, ∃ g : K → KC, LiftsOn g μ.set ∧
      (∀ x ∈ μ.set, Price p (g x - f x)) ∧ c = integralZ μ g) :
    c = integralZ μ f := by
  have hf : LiftsOn f μ.set := LiftsOn.limit fun p =>
    let ⟨g,hl,hp,_⟩ := approx p
    ⟨g,hl,hp⟩
  obtain ⟨a,ha⟩ := exists_price μ.mass
  apply eq_of_price
  intro p
  obtain ⟨_,hl,hp,e⟩ := approx (p-a)
  rw [e, ← integralZ_sub]
  exact (price_integralZ_finite ha (hl.sub hf) hp).mono (by linarith only)

omit [PlaneTheory] [IntegrationTheory] in
theorem exists_radius (h : IntegrableZ ρ volumeZ) :
    ∃ R, 0 ≤ R ∧ ∀ y, ρ y ≠ 0 → knorm y ≤ R := by
  obtain ⟨t,hc,_,hs⟩ := h.support
  by_cases ht : t.Nonempty
  · obtain ⟨x,_,h⟩ := hc.exists_isMaxOn ht LiftsOn.id.knorm
    exact ⟨_, knorm_nonneg x, fun y hn => h (hs y (mem_univ _) hn)⟩
  · exact ⟨0,le_rfl,fun y hn => (ht ⟨_,hs y (mem_univ _) hn⟩).elim⟩

variable [PolarTheory]

omit [IntegrationTheory] [GenericTheory] [PolarTheory] in
public theorem lifts_logCut {T : K} (ht : 0 < T) : Lifts (logCut T) := by
  have h : Lifts (fun x : K => (T,x)) := (LiftsOn.const T).pair LiftsOn.id
  have z := liftsOn_logCut.comp h (fun _ _ => ht)
  exact z

theorem pair_of_stable (h : IntegrableZ ρ volumeZ) {B : K} {c : KC}
    (hc : ∀ T, B ≤ T → c = ∫ᶻ y, logCut T (knorm y) • ρ y) :
    c = logPair ρ := by
  obtain ⟨R,hR,hs⟩ := exists_radius h
  have hr : Lifts ρ := h.lifts
  rw [logPair_radial hr hR hs]
  let g (r : K) := ∫ᶻ θ in 0..2*K.pi, ρ (r • yDir θ)
  have hg : LiftsOn g (boxZ 0 R).set :=
    LiftsOn.integralZ_finite ((LiftsOn.id.fst.smul (LiftsOn.id.snd.post lifts_yDir)).post hr)
  obtain ⟨s,hrs⟩ := exists_price R
  obtain ⟨a,ha⟩ := CompactZ.exists_price_image MeasureZ.Finite.compact_set hg
  apply via_limit
  intro p
  let q := 2*(s-(p-a)) - (p-a)
  let T := max B (mon q)
  have ht : 0 < T := (mon_pos q).trans_le (le_max_right _ _)
  have hl : Low q T := (ExactPrice.mon q).low.of_abs_le
    (by rw [abs_of_pos ht, abs_of_pos (mon_pos q)]; exact le_max_right _ _)
  have hlc := lifts_logCut ht
  have bound : (boxZ 0 R).set = Icc 0 R := (boxZ_set_k ..).trans (uIcc_of_le hR)
  refine ⟨fun r => (r * logCut T r) • g r,
    (LiftsOn.id.mul (LiftsOn.id.post hlc)).smul hg, ?_, ?_⟩
  · intro r hr
    have hr' : r ∈ Icc 0 R := by rw [←bound]; exact hr
    have hpe := price_logError (p := p-a) (hrs.of_le hr'.1 hr'.2) hr'.1 hl ht
    change Price p ((r * logCut T r) • g r - (r * K.log r) • g r)
    rw [← sub_smul]
    exact (hpe.smul (ha _ hr)).mono (by simp)
  · rw [hc T (le_max_left _ _), volumeZ_radial
      ((LiftsOn.id.knorm.post hlc).smul hr) hR
      (fun y hn => hs y (right_ne_zero_of_smul hn))]
    apply integralZ_congr'
    intro r hr
    rw [bound] at hr
    simp only [knorm_smulK, knorm_yDir, abs_of_nonneg hr.1, mul_one, integralZ_smul, mul_smul, g]

variable [ElemTheory] [FourierTheory]

/-- At a cutoff past frequency support the truncated logarithm is exact. -/
public theorem cut_density (h : SoftZ M) {B : K} (hb : 0 < B)
    (hs : ∀ v, M v ≠ 0 → knorm v < B) :
    ∫ᶻ y, logCut B (knorm y) • density M y = logCF M := by
  refine pair_of_stable (density_integrable h) (B := B) ?_
  intro T ht
  have e := finitePart_tail h hb hs ht
  simp only [finitePart_density h, sub_smul, smul_neg] at e
  linear_combination (norm := abel) e

/-- The finite part is the negative log moment plus an explicit mass term. -/
public theorem finitePart_log (h : SoftZ M) {B : K} (hb : 0 < B)
    (hs : ∀ v, M v ≠ 0 → knorm v < B) :
    finitePart B M = (eulerJ - K.log B) • M 0 - logCF M := by
  rw [finitePart_density h, cut_density h hb hs]

end

/-! ## Substitution for the finite part -/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem chain {u : K → K} {f : K → A} {x y : K} {a : A}
    (hu : HasDifZ u x 1 y) (hf : HasDifZ f (u x) 1 a) :
    HasDifZ (fun t => f (u t)) x 1 (y • a) := by
  have h := hu.limZ_value.sub (.const (u x))
  rw [sub_self] at h
  refine hasDifZ_iff_limZ.mpr
    ((hu.limZ.smul (hf.limZ_slopeZ.comp h.tendsto)).congr
      (Filter.Eventually.of_forall (fun t => ?_)))
  dsimp only
  rw [smul_assoc, smul_slopeZ, smul_eq_mul (u _ - _), mul_one, add_sub_cancel]

variable {S : Type} [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S]

public theorem box_subst [IntegrationTheory] {f : K → A} {g g' : K → K} {a b : K}
    (hf : Lifts f) (hg : LiftsOn g (uIcc a b)) (hg' : LiftsOn g' (uIcc a b))
    (hd : ∀ x ∈ uIoo a b, HasDifZ g x 1 (g' x)) :
    ∫ᶻ x in a..b, g' x • f (g x) = ∫ᶻ y in g a..g b, f y := by
  let F y := integralZ (boxZ 0 y) f
  have hF : Lifts F := liftsOn_boxZ (.const 0) .id (LiftsOn.id.snd.post hf)
  have d y : HasDifZ F y 1 (f y) :=
    hasDifZ_primitive hf (subset_univ _) .univ
  rw [integralZ_eq_sub (hg.post hF) (hg'.smul (hg.post hf))
      (fun x hx => chain (hd x hx) (d (g x))),
    integralZ_eq_sub (hF.restrict _) (hf.restrict _) (fun y _ => d y)]

end

def halfTan (δ x : K) := (K.sin (x/2) / K.cos (x/2)) / δ
def tanDer (δ x : K) := (1 / 2 / K.cos (x/2)^2) / δ

public theorem half_cos_ne (x : K) (hx : x ∈ uIcc 0 (K.pi/2)) :
    K.cos (x/2) ≠ 0 := by
  rw [uIcc_of_le (half_pos K.pi_pos).le] at hx
  have hp : 0 ≤ K.cos x := by
    rw [← K.sin_pi_div_two_sub]
    exact K.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.2)
      ((sub_le_self _ hx.1).trans (half_lt_self K.pi_pos).le)
  intro h
  have e := K.cos_two_mul (x/2)
  rw [mul_div_cancel₀ x two_ne_zero] at e
  have s := K.sin_sq_add_cos_sq (x/2)
  rw [h, zero_pow two_ne_zero, add_zero] at s
  rw [e, h, zero_pow two_ne_zero, s, sub_nonneg] at hp
  exact one_pos.not_ge hp

variable {δ : K}

theorem halfTan_zero : halfTan δ 0 = 0 := by simp [halfTan]

theorem halfTan_end : halfTan δ (K.pi/2) = δ⁻¹ := by
  have h := K.sin_pi_div_two_sub (K.pi/2/2)
  rw [sub_half] at h
  rw [halfTan, h, div_self (half_cos_ne _ right_mem_uIcc), one_div]

theorem lifts_tan (hd : δ ≠ 0) : LiftsOn (halfTan δ) (uIcc 0 (K.pi/2)) ∧
    LiftsOn (tanDer δ) (uIcc 0 (K.pi/2)) := by
  have h : LiftsOn (fun x => x/2) (uIcc 0 (K.pi/2)) :=
    LiftsOn.id.div (.const 2) (fun _ _ => two_ne_zero)
  constructor
  · exact (h.sin.div h.cos half_cos_ne).div (.const δ) (fun _ _ => hd)
  · exact ((LiftsOn.const (1/2)).div (h.cos.pow 2)
      (fun x hx => pow_ne_zero _ (half_cos_ne x hx))).div (.const δ) (fun _ _ => hd)

theorem tan_mul (hd : δ ≠ 0) (x : K) (hx : x ∈ uIcc 0 (K.pi/2)) :
    tanDer δ x * (halfTan δ x)⁻¹ = (K.sin x)⁻¹ := by
  have e := K.sin_two_mul (x/2)
  rw [mul_div_cancel₀ x two_ne_zero] at e
  rw [e, tanDer, halfTan]
  have hc := half_cos_ne x hx
  by_cases hs : K.sin (x/2) = 0
  · simp [hs]
  · field_simp

theorem dif_div_const {x a c : K} {f : K → K} (h : HasDifZ f x 1 a) (hc : c ≠ 0) :
    HasDifZ (fun x => f x / c) x 1 (a/c) := by
  refine (h.div (.const c) hc).congr_value ?_
  rw [mul_zero, sub_zero, sq, mul_div_mul_right _ _ hc]

variable [ElemTheory]

theorem hasDif_tan (hd : δ ≠ 0) (x : K) (hx : x ∈ uIoo 0 (K.pi/2)) :
    HasDifZ (halfTan δ) x 1 (tanDer δ x) := by
  have hc := half_cos_ne x (uIoo_subset_uIcc_self hx)
  have h : HasDifZ (fun x => x/2) x 1 (1/2) :=
    dif_div_const HasDifZ.id two_ne_zero
  have ht : HasDifZ (fun x => K.sin (x/2) / K.cos (x/2)) x 1 (1/2 / K.cos (x/2)^2) := by
    refine (h.sin.div h.cos hc).congr_value ?_
    congr 1
    rw [mul_right_comm, neg_mul, mul_neg, sub_neg_eq_add, ← mul_assoc (K.sin _),
      ← sq, ← sq, ← add_mul, add_comm (_^2), K.sin_sq_add_cos_sq, one_mul]
  exact dif_div_const ht hd

variable [IntegrationTheory] [GenericTheory] [PlaneTheory] [FourierTheory]

/-- Change of variables for folding the mixer plane. -/
public theorem finitePart_tan (h : SoftZ M) (hd : δ ≠ 0) :
    finitePart δ⁻¹ M = ∫ᶻ θ in 0..K.pi/2,
      let v := (K.sin (θ/2) / K.cos (θ/2)) / δ
      (K.sin θ)⁻¹ • ((∫ᶻ φ, M (arr2 (v*K.cos φ) (v*K.sin φ)) ∂circleZ) - M 0) := by
  have e := box_subst (lifts_rad' h) (lifts_tan hd).1 (lifts_tan hd).2 (hasDif_tan hd)
  rw [halfTan_zero,halfTan_end] at e
  rw [finitePart_rad, ← e]
  simp only [arr2_ray]
  apply integralZ_congr'
  intro θ hθ
  rw [boxZ_set_k] at hθ
  rw [rad', ← mul_smul, tan_mul hd θ hθ]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Edge
