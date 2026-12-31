module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Fourier series in a periodic angle

Specialization of the periodic Fourier API to `PeriodicAngle` and
`modeZ`, i.e., using circles of length `2π` as e.g. in ADS hcell.
For liftable periodic functions we have injectivity (`modeZ_inj`).
Holomorphy at each scale is characterized by spectral support.
For bounded spectral support we have exact Fourier inversion via
`synthAngle`. See also `parseval_modeZ` and `bessel_modeZ`.

Use `[FourierTheory] [IntegrationTheory] [GenericTheory]`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped ComplexConjugate

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]
variable {A R : Type}
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : K → A}

private theorem turn_pos : 0 < 2*K.pi := mul_pos (by norm_num) K.pi_pos

section

variable [Module KC A]

/-- Synthesize a function of a periodic angle with given Fourier coefficients. -/
def synthAngle (f : K → A) (θ : K) : A :=
  synthZ f (θ / (2*K.pi))

theorem synthAngle_apply (f : K → A) (θ : K) :
    synthAngle f θ = ∫ᶻ k, KC.phase (k*θ) • f k ∂gridZ := by
  rw [synthAngle, synthZ_apply]
  apply integralZ_congr
  intro k _
  dsimp only
  rw [waveZ, KC.wave, pairZ_k, mul_left_comm, mul_div_cancel₀ _ turn_pos.ne']

theorem synthAngle_turn (f : K → A) (x : K) :
    synthAngle f (2*K.pi*x) = synthZ f x := by
  rw [synthAngle, mul_div_cancel_left₀ _ turn_pos.ne']

theorem periodicAngle_synthAngle (f : K → A) : PeriodicAngle (synthAngle f) := by
  rw [periodicAngle_iff]
  simp only [synthAngle_turn]
  exact periodicZ_synthZ _

end

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {D T : Type} [Reps D T] {s : Set D}

private theorem liftsOn_bilinear {B S C U : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C U] [AddCommGroup U] [Module ℝ U] [RepsCart C U]
    (L : A →ₗ[K] B →ₗ[K] C) {f : D → A} {g : D → B}
    (hf : LiftsOn f s) (hg : LiftsOn g s) :
    LiftsOn (fun x => L (f x) (g x)) s := by
  classical
  let := Fintype.ofFinite (Cart.Index A)
  have e (x : D) :
      ∑ i, Cart.coord (f x) i • Cart.coord.symm (Pi.single i 1) = f x := by
    simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
  simp_rw [fun (x : D) => congrArg L (e x).symm, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  exact .sum fun i _ => (hf.coord.apply i).smul (hg.linear _)

variable [Module KC A] [IsScalarTower K KC A]
variable [IntegrationTheory]

theorem modeZ_eq_coeff (h : LiftsOn f circleZ.set) :
    modeZ f = fourierCoeffZ (fun x => f (2*K.pi*x)) := by
  funext k
  let L : KC →ₗ[K] A →ₗ[K] A := {
    toFun := fun c => (LinearMap.lsmul KC A c).restrictScalars K
    map_add' := fun _ _ => LinearMap.ext fun _ => add_smul _ _ _
    map_smul' := fun _ _ => LinearMap.ext fun _ => smul_assoc _ _ _ }
  have hm : LiftsOn (fun x => KC.phase (-(k*x)) • f x) circleZ.set :=
    liftsOn_bilinear L ((LiftsOn.mul (.const _) .id).neg.phase) h
  rw [modeZ, circleZ_eq_unitZ hm, fourierCoeffZ_apply]
  apply integralZ_congr
  intro x _
  dsimp only
  rw [waveZ, KC.wave, pairZ_k, neg_mul, mul_neg, mul_left_comm k]

omit [IntegrationTheory] in
private theorem turn_maps : Set.MapsTo (fun x => 2*K.pi*x) unitZ.set circleZ.set := by
  rw [unitZ_set_k, circleZ_set]
  exact fun _ hx => ⟨mul_nonneg turn_pos.le hx.1,
    mul_le_of_le_one_right turn_pos.le hx.2⟩

variable [FourierTheory]

theorem lifts_modeZ (hf : Lifts f) : Lifts (modeZ f) := by
  rw [modeZ_eq_coeff (hf.restrict _)]
  exact lifts_fourierCoeffZ ((LiftsOn.mul (.const _) .id).post hf)

theorem liftsOn_modeZ {f : D → K → A} {k : D → K}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ circleZ.set))
    (hk : LiftsOn k s) :
    LiftsOn (fun d => modeZ (f d) (k d)) s := by
  have he : Set.MapsTo (fun p : D × K => (p.1, 2*K.pi*p.2))
      (s ×ˢ unitZ.set) (s ×ˢ circleZ.set) :=
    fun _ hp => ⟨hp.1, turn_maps hp.2⟩
  refine (liftsOn_fourierCoeffZ (f := fun d x => f d (2*K.pi*x))
    (hf.comp (.pair (.fst .id) (.mul (.const _) (.snd .id))) he) hk).congr ?_
  intro d hd
  have : LiftsOn (f d) circleZ.set := hf.comp (.pair (.const _) .id) (fun _ hx => ⟨hd, hx⟩)
  exact congrFun (modeZ_eq_coeff this).symm _

theorem price_modeZ [PriceSMul KC A] {p : ℝ} (hf : LiftsOn f circleZ.set)
    (hp : ∀ x ∈ circleZ.set, Price p (f x)) (k : K) :
    Price p (modeZ f k) := by
  rw [modeZ_eq_coeff hf]
  exact price_fourierCoeffZ (hf.comp (.mul (.const _) .id) turn_maps)
    (fun _ hx => hp _ (turn_maps hx)) _

section
omit [IntegrationTheory]

theorem lifts_synthAngle (hf : LiftsOn f gridZ.set) (hc : GridSupportZ f) :
    Lifts (synthAngle f) :=
  (LiftsOn.id.div (.const _) (fun _ _ => turn_pos.ne')).post (lifts_synthZ hf hc)

theorem liftsOn_synthAngle {f : D → K → A} {x : D → K}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ gridZ.set))
    (hc : ∃ p, ∀ d ∈ s, ∀ k, IntK k → f d k ≠ 0 → Price p k)
    (hx : LiftsOn x s) :
    LiftsOn (fun d => synthAngle (f d) (x d)) s := by
  refine liftsOn_synthZ hf ?_ (hx.div (.const _) (fun _ _ => turn_pos.ne'))
  simpa only [cartInt_k] using hc

theorem price_synthAngle [PriceSMul KC A] {p q : ℝ}
    (hf : LiftsOn f gridZ.set)
    (h : ∀ k, IntK k → f k ≠ 0 → Price q k)
    (hp : ∀ k, IntK k → Price p (f k)) (x : K) :
    Price (p + min q 0) (synthAngle f x) := by
  have hc : Nat.card (Cart.Index K) = 1 := by
    change Nat.card Unit = _
    simp
  simpa only [hc, Nat.cast_one, one_mul, synthAngle] using
    price_synthZ hf (fun _ hk => h _ (cartInt_k.mp hk))
    (fun _ hk => hp _ (cartInt_k.mp hk)) (x/(2*K.pi))

end

theorem modeZ_synthAngle (hf : LiftsOn f gridZ.set) (hc : GridSupportZ f) {k : K} (hk : IntK k) :
    modeZ (synthAngle f) k = f k := by
  rw [modeZ_eq_coeff ((lifts_synthAngle hf hc).restrict _)]
  simp only [synthAngle_turn]
  exact fourierCoeffZ_synthZ hf hc (cartInt_k.mpr hk)

omit [IntegrationTheory] [FourierTheory] in
private theorem lifts_turn {C S : Type} [Reps C S] {f : K → C} (hf : Lifts f) :
    Lifts (fun x => f (2*K.pi*x)) :=
  (LiftsOn.mul (.const _) .id).post hf

theorem synthAngle_modeZ (hf : Lifts f) (hp : PeriodicAngle f)
    (h : GridSupportZ (modeZ f)) : synthAngle (modeZ f) = f := by
  funext x
  rw [modeZ_eq_coeff (hf.restrict _)] at h ⊢
  rw [synthAngle, synthZ_fourierCoeffZ (lifts_turn hf) hp.periodicZ h]
  exact congrArg f (mul_div_cancel₀ _ turn_pos.ne')

theorem modeZ_inj (hf : Lifts f) (hpf : PeriodicAngle f) (hg : Lifts g) (hpg : PeriodicAngle g)
    (h : ∀ k, IntK k → modeZ f k = modeZ g k) : f = g := by
  simp only [modeZ_eq_coeff (hf.restrict _), modeZ_eq_coeff (hg.restrict _)] at h
  have he := fourierCoeffZ_inj (lifts_turn hf) hpf.periodicZ
    (lifts_turn hg) hpg.periodicZ (fun _ hk => h _ (cartInt_k.mp hk))
  funext x
  simpa only [mul_div_cancel₀ _ turn_pos.ne'] using congrFun he (x/(2*K.pi))

theorem modeZ_reflect (hf : Lifts f) (hp : PeriodicAngle f) {k : K} (hk : IntK k) :
    modeZ (fun x => f (-x)) k = modeZ f (-k) := by
  rw [modeZ_eq_coeff (LiftsOn.id.neg.post hf), modeZ_eq_coeff (hf.restrict _)]
  simp_rw [← mul_neg]
  exact fourierCoeffZ_reflect (lifts_turn hf) hp.periodicZ (cartInt_k.mpr hk)

theorem arc_iff_modeZ {f : K → K → A}
    (hf : ∀ t ∈ delta, Lifts (f t)) (hp : ∀ t ∈ delta, PeriodicAngle (f t)) :
    (∀ x, Arc (fun t => f t x)) ↔ ∀ k, IntK k → Arc (fun t => modeZ (f t) k) := by
  refine Iff.trans ?_ ((arc_iff_fourierCoeffZ (fun _ ht => lifts_turn (hf _ ht))
    (fun _ ht => (hp _ ht).periodicZ)).trans ?_)
  · refine ⟨fun h x => h _, fun h x => ?_⟩
    simpa only [mul_div_cancel₀ _ turn_pos.ne'] using h (x/(2*K.pi))
  · refine forall_congr' fun k => ?_
    rw [cartInt_k]
    refine forall_congr' fun _ => ?_
    have h : Set.EqOn (fun t => modeZ (f t) k)
        (fun t => fourierCoeffZ (fun x => f t (2*K.pi*x)) k) delta :=
      fun _ ht => congrFun (modeZ_eq_coeff ((hf _ ht).restrict _)) k
    exact ⟨(·.congr h.symm), (·.congr h)⟩

omit [IntegrationTheory] [FourierTheory] in
private theorem hol_all_scale {C : Type} [Arcs C] {f : K → C} {p : ℝ}
    (h : ∀ x, Hol f (disc p x)) {c : K} (hc : Price 0 c) (x : K) :
    Hol (fun y => f (c*y)) (disc p x) := by
  intro a ha ha'
  refine h (c*x) ((Arc.const c).mul ha) (fun t ht => ?_)
  change High p (c*a t - c*x)
  simpa only [zero_add, mul_sub] using hc.mul_high (show High p (a t - x) from ha' ht)

theorem hol_iff_modeZ {q : ℝ} (hf : Lifts f) (hp : PeriodicAngle f) :
    (∀ x, Hol f (disc q x)) ↔ ∀ k, IntK k → modeZ f k ≠ 0 → Price (-q) k := by
  simp only [modeZ_eq_coeff (hf.restrict _), ← cartInt_k]
  rw [← hol_iff_fourierCoeffZ (lifts_turn hf) hp.periodicZ]
  constructor
  · intro h
    exact hol_all_scale h (by simpa [K.pi, map_ofNat] using Price.real (2*Real.pi))
  · intro h
    have hc : Price 0 (2*K.pi)⁻¹ := by simpa [K.pi, map_ofNat] using Price.real (2*Real.pi)⁻¹
    simpa only [mul_inv_cancel_left₀ turn_pos.ne'] using hol_all_scale h hc

theorem gridSupportZ_modeZ {q : ℝ} (hf : Lifts f) (hp : PeriodicAngle f)
    (h : ∀ x, Hol f (disc q x)) : GridSupportZ (modeZ f) :=
  ⟨_, fun _ hk => (hol_iff_modeZ hf hp).mp h _ (cartInt_k.mp hk)⟩

theorem synthAngle_modeZ_of_hol {q : ℝ} (hf : Lifts f) (hp : PeriodicAngle f)
    (h : ∀ x, Hol f (disc q x)) : synthAngle (modeZ f) = f :=
  synthAngle_modeZ hf hp (gridSupportZ_modeZ hf hp h)

theorem hol_synthAngle {q : ℝ} (hf : LiftsOn f gridZ.set)
    (h : ∀ k, IntK k → f k ≠ 0 → Price (-q) k) :
    ∀ x, Hol (synthAngle f) (disc q x) := by
  have hc : GridSupportZ f := ⟨_, fun _ hk => h _ (cartInt_k.mp hk)⟩
  apply (hol_iff_modeZ (lifts_synthAngle hf hc) (periodicAngle_synthAngle _)).mpr
  intro k hk
  rw [modeZ_synthAngle hf hc hk]
  exact h k hk

theorem arc_synthAngle_iff {f : K → K → A}
    (hf : ∀ t ∈ delta, LiftsOn (f t) gridZ.set)
    (hc : ∀ t ∈ delta, GridSupportZ (f t)) :
    (∀ x, Arc (fun t => synthAngle (f t) x)) ↔
      ∀ k, IntK k → Arc (fun t => f t k) := by
  refine (arc_iff_modeZ (fun _ ht => lifts_synthAngle (hf _ ht) (hc _ ht))
    (fun _ _ => periodicAngle_synthAngle _)).trans ?_
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have h : Set.EqOn (fun t => modeZ (synthAngle (f t)) k) (fun t => f t k) delta :=
    fun _ ht => modeZ_synthAngle (hf _ ht) (hc _ ht) hk
  exact ⟨(·.congr h), (·.congr h.symm)⟩

theorem modeZ_of_hasDifZ (hf : Lifts f) (hp : PeriodicAngle f) (hg : Lifts g)
    (hd : ∀ x, HasDifZ f x 1 (g x)) {k : K} (hk : IntK k) :
    modeZ g k = (KC.I * KC.ofK k) • modeZ f k := by
  rw [modeZ_eq_coeff (hg.restrict _), modeZ_eq_coeff (hf.restrict _)]
  have h (x : K) :
      HasDifZ (fun y => f (2*K.pi*y)) x (2*K.pi)⁻¹ (g (2*K.pi*x)) := by
    have e (t : K) : 2*K.pi*(x + t • (2*K.pi)⁻¹) = 2*K.pi*x + t • 1 := by
      rw [smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (2*K.pi) t, mul_inv_cancel₀ turn_pos.ne']
    simpa only [HasDifZ, e] using hd (2*K.pi*x)
  rw [fourierCoeffZ_of_hasDifZ (lifts_turn hf) hp.periodicZ (lifts_turn hg) h (cartInt_k.mpr hk),
    pairZ_k, mul_left_comm (2*K.pi), mul_inv_cancel₀ turn_pos.ne', mul_one]

omit [IntegrationTheory] in
theorem hasDifZ_synthAngle (hf : LiftsOn f gridZ.set) (hc : GridSupportZ f) (x : K) :
    HasDifZ (synthAngle f) x 1
      (synthAngle (fun k => (KC.I * KC.ofK k) • f k) x) := by
  have h := hasDifZ_synthZ hf hc (x/(2*K.pi)) (2*K.pi)⁻¹
  simp only [pairZ_k, mul_left_comm (2*K.pi), mul_inv_cancel₀ turn_pos.ne', mul_one] at h
  simpa only [HasDifZ, synthAngle, add_mul, smul_eq_mul, mul_one, div_eq_mul_inv] using h

section

variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B]
variable {C U : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C U] [AddCommGroup U] [Module ℝ U] [RepsCart C U]
include U

theorem parseval_modeZ (L : A →ₗ[K] B →ₗ[K] C)
    (hL : ∀ y z, L (KC.I • y) (KC.I • z) = L y z) {f : K → A} {g : K → B}
    (hf : Lifts f) (hpf : PeriodicAngle f) (hg : Lifts g) (hpg : PeriodicAngle g)
    (h : GridSupportZ (modeZ f)) :
    ∫ᶻ x, L (f x) (g x) ∂circleZ = ∫ᶻ k, L (modeZ f k) (modeZ g k) ∂gridZ := by
  rw [circleZ_eq_unitZ ((liftsOn_bilinear L hf hg).restrict _)]
  simp only [modeZ_eq_coeff (hf.restrict _), modeZ_eq_coeff (hg.restrict _)] at *
  exact parseval_fourierCoeffZ L hL (lifts_turn hf) hpf.periodicZ (lifts_turn hg) hpg.periodicZ h

end

theorem parseval_modeZ_kc {f g : K → KC}
    (hf : Lifts f) (hpf : PeriodicAngle f) (hg : Lifts g) (hpg : PeriodicAngle g)
    (h : GridSupportZ (modeZ f)) :
    ∫ᶻ x, conj (f x) * g x ∂circleZ = ∫ᶻ k, conj (modeZ f k) * modeZ g k ∂gridZ := by
  rw [circleZ_eq_unitZ ((hf.conj.mul hg).restrict _)]
  simp only [modeZ_eq_coeff (hf.restrict _), modeZ_eq_coeff (hg.restrict _)] at *
  exact parseval_fourierCoeffZ_kc (lifts_turn hf) hpf.periodicZ (lifts_turn hg) hpg.periodicZ h

theorem modeZ_mul {f g : K → KC}
    (hf : Lifts f) (hpf : PeriodicAngle f) (hg : Lifts g) (hpg : PeriodicAngle g)
    (h : GridSupportZ (modeZ f)) {k : K} (hk : IntK k) :
    modeZ (fun x => f x * g x) k =
      ∫ᶻ l, modeZ f l * modeZ g (k - l) ∂gridZ := by
  rw [modeZ_eq_coeff ((hf.mul hg).restrict _)]
  simp only [modeZ_eq_coeff (hf.restrict _), modeZ_eq_coeff (hg.restrict _)] at *
  exact fourierCoeffZ_mul (lifts_turn hf) hpf.periodicZ (lifts_turn hg) hpg.periodicZ h
    (cartInt_k.mpr hk)

theorem parseval_modeZ_re {f g : K → KC}
    (hf : Lifts f) (hpf : PeriodicAngle f) (hg : Lifts g) (hpg : PeriodicAngle g)
    (h : GridSupportZ (modeZ f)) :
    ∫ᶻ x, (conj (f x) * g x).re ∂circleZ =
      ∫ᶻ k, (conj (modeZ f k) * modeZ g k).re ∂gridZ := by
  have hm := congrArg KC.reₗ (parseval_modeZ_kc hf hpf hg hpg h)
  rw [map_integralZ, map_integralZ] at hm
  exact hm

omit [IntegrationTheory] [FourierTheory] in
private theorem re_self (z : KC) : (conj z * z).re = z.normSq := by
  rw [mul_comm, KC.mul_conj, KC.ofK_re]

theorem parseval_modeZ_normSq {f : K → KC}
    (hf : Lifts f) (hp : PeriodicAngle f) (h : GridSupportZ (modeZ f)) :
    ∫ᶻ x, (f x).normSq ∂circleZ = ∫ᶻ k, (modeZ f k).normSq ∂gridZ := by
  simpa only [re_self] using parseval_modeZ_re hf hp hf hp h

/-! ## Bessel inequality -/

section
omit [IntegrationTheory] [FourierTheory]

private def clip (b k : K) := max 0 (min 1 (b.floor + 1 - k))

private theorem lifts_clip (b : K) : Lifts (clip b) :=
  (LiftsOn.const _).max ((LiftsOn.const _).min ((LiftsOn.const _).sub .id))

private theorem clip_in {b k : K} (hk : IntK k) (h : k ≤ b) : clip b k = 1 := by
  have : 1 ≤ b.floor + 1 - k := by
    rw [le_sub_iff_add_le, add_comm 1]
    exact add_le_add_left (hk.le_floor_iff.mpr h) 1
  rw [clip, min_eq_left this, max_eq_right zero_le_one]

private theorem clip_out {b k : K} (hk : IntK k) (h : b < k) : clip b k = 0 := by
  rw [clip, max_eq_left]
  apply le_trans (min_le_right _ _)
  exact sub_nonpos.mpr ((IntK.floor b).add_one_le hk (b.floor_le.trans_lt h))

private theorem mode_gridSupport_of_box {v : K → KC} {a b : K}
    (h : ∀ k, IntK k → v k ≠ 0 → k ∈ (gridBoxZ a b).set) :
    GridSupportZ v := by
  obtain ⟨p, hp⟩ := exists_price (max (-a) b)
  refine ⟨p, fun k hk hn => hp.of_abs_le (le_trans ?_ (le_abs_self _))⟩
  obtain ⟨_, ha, hb⟩ := mem_gridBoxZ_set_k.mp (h k (cartInt_k.mp hk) hn)
  exact abs_le'.mpr ⟨hb.trans (le_max_right ..), (neg_le_neg ha).trans (le_max_left ..)⟩

end

omit [IntegrationTheory] [FourierTheory] in
private theorem cross_le (y z : KC) :
    (conj y * z).re + (conj y * z).re ≤ (conj y * y).re + z.normSq := by
  rw [re_self, KC.normSq_apply, KC.normSq_apply, KC.mul_re, KC.conj_re, KC.conj_im]
  linarith [sq_nonneg (y.re - z.re), sq_nonneg (y.im - z.im)]

/-- Bessel inequality. No bandwidth assumption is needed. -/
theorem bessel_modeZ [GenericTheory] {f : K → KC} (hf : Lifts f) (hp : PeriodicAngle f)
    (a b : K) :
    ∫ᶻ k, (modeZ f k).normSq ∂gridBoxZ a b ≤ ∫ᶻ x, (f x).normSq ∂circleZ := by
  let v : K → KC := fun k => (clip (-a) (-k) * clip b k) • modeZ f k
  have hv : LiftsOn v gridZ.set :=
    (((LiftsOn.id.neg.post (lifts_clip (-a))).mul (lifts_clip b)).smul (lifts_modeZ hf)).restrict _
  have box (k) (hk : IntK k) (hn : v k ≠ 0) : k ∈ (gridBoxZ a b).set := by
    refine mem_gridBoxZ_set_k.mpr ⟨hk, le_of_not_gt fun ha => hn ?_, le_of_not_gt fun hb => hn ?_⟩
    · simp only [v, clip_out hk.neg (neg_lt_neg ha), zero_mul, zero_smul]
    · simp only [v, clip_out hk hb, mul_zero, zero_smul]
  let g := synthAngle v
  have hg : Lifts g := lifts_synthAngle hv (mode_gridSupport_of_box box)
  have hpg : PeriodicAngle g := periodicAngle_synthAngle v
  have hm (k) (hk : IntK k) : modeZ g k = v k :=
    modeZ_synthAngle hv (mode_gridSupport_of_box box) hk
  have box' (k) (hk : IntK k) (hn : modeZ g k ≠ 0) : k ∈ (gridBoxZ a b).set :=
    box k hk (hm k hk ▸ hn)
  have hcg := mode_gridSupport_of_box box'

  have agrees (k) (hk : k ∈ (gridBoxZ a b).set) : modeZ g k = modeZ f k := by
    obtain ⟨hi, ha, hb⟩ := mem_gridBoxZ_set_k.mp hk
    rw [hm k hi]
    simp only [v, clip_in hi.neg (neg_le_neg ha), clip_in hi hb, mul_one, one_smul]
  let d := ∫ᶻ k, (modeZ f k).normSq ∂gridBoxZ a b
  have eqn {j : K → KC} (hj : Lifts j) (hpj : PeriodicAngle j)
      (he : ∀ k ∈ (gridBoxZ a b).set, modeZ j k = modeZ f k) :
      ∫ᶻ x, (conj (g x) * j x).re ∂circleZ = d := by
    rw [parseval_modeZ_re hg hpg hj hpj hcg]
    refine (gridZ_eq_gridBoxZ (a := a) (b := b)
      ((((lifts_modeZ hg).conj.mul (lifts_modeZ hj)).re).restrict _) ?_).trans ?_
    · intro k hk hn
      refine box' k (cartInt_k.mp hk) (fun hz => hn ?_)
      simp [hz]
    · exact integralZ_congr (fun k hk => by rw [agrees k hk, he k hk, re_self])

  have hc := (hg.conj.mul hf).re
  have h := integralZ_mono (μ := circleZ)
    ((hc.add hc).restrict _).integrableZ
    (((hg.conj.mul hg).re.add hf.normSq).restrict _).integrableZ
    (fun x _ => cross_le (g x) (f x))
  rw [integralZ_add, integralZ_add, eqn hg hpg agrees, eqn hf hp (fun _ _ => rfl)] at h
  exact le_of_add_le_add_left h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
