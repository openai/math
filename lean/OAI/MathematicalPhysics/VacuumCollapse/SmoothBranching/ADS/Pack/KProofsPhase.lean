module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCorePhaseSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory

/-!
# Phase space

Provider for `PhaseTheory` (phase-space toolkit on soft packets).

Organization:

* Wigner transform as partial Fourier of correlation.
* Symplectic covariance, including partial transforms
  and a formula for affine pullbacks.
* Bilinear identities (Moyal), reconstruction with STFT.
* Rules with parameters, e.g. Wigner on an arc remains an arc.
* Generators: infinitesimal Weyl algebra, price bounds,
  Bopp formulas and moment, derivative of Weyl shifts.

These are direct arguments in the zoom analysis (with
integrals and Fourier transform over `K`). In particular we can
use Fourier-covariance to simplify calculations with linear
observables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

noncomputable section

section
namespace Phase

open ZoomCalc
open scoped ComplexConjugate FastAdd

variable [Zoom]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Module KC B] [IsScalarTower K KC B] [UnitaryCart B]
variable {D U : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D U] [AddCommGroup U] [Module ℝ U] [RepsCart D U]
variable {x y : A → B} {p r : ℝ}
variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [FourierTheory] [LinChangeTheory] [KIPTheory]

-- Internal lemmas all deliberately in the setting with contract inputs
-- in scope, even if some are not needed.

set_option linter.unusedSectionVars false

/-! ## Centered correlation

Wigner is a partial Fourier transform. First consider the function
being transformed, the correlation in center/difference coordinates:
its softness, and some elementary algebra.
-/

def corr (x y : A → B) (z : A × A) :=
  kip (y (z.1 - (1/2 : K) • z.2)) (x (z.1 + (1/2 : K) • z.2))

def ends : A × A →ₗ[K] A × A :=
  (LinearMap.fst K A A - (1/2 : K) • LinearMap.snd K A A).prod
    (LinearMap.fst K A A + (1/2 : K) • LinearMap.snd K A A)

theorem sum_half (t : A) : (1/2 : K) • t + (1/2 : K) • t = t := by
  rw [← add_smul, show (1/2 : K) + 1/2 = 1 by norm_num, one_smul]

theorem price_half {t : A} (ht : Price p t) : Price p ((1/2 : K) • t) := by
  have h : Price 0 (1/2 : K) := Price.one.of_le (by positivity) (by norm_num)
  simpa only [zero_add] using h.smul ht

theorem price_ends (z : A × A) : Price p (ends z) ↔ Price p z := by
  constructor
  · intro h
    have hq : Price p (z.1 - (1/2 : K) • z.2) := h.fst
    have hd := (show Price p (z.1 + (1/2 : K) • z.2) from h.snd).sub hq
    rw [sub_sub_eq_add_sub, add_assoc, sum_half, add_sub_cancel_left] at hd
    have hh := hq.add (price_half hd)
    rw [sub_add_cancel] at hh
    exact hh.pair hd
  · intro h
    exact (h.fst.sub (price_half h.snd)).pair (h.fst.add (price_half h.snd))

theorem band_corr (hx : Band p x) (hy : Band p y) : Band p (corr x y) :=
  (hy.tensor hx kipLinear).precomp ends (fun z => (price_ends z).mp) fun z => (price_ends z).mpr

theorem band_kwig (hx : Band p x) (hy : Band p y) : Band p (kwig x y) :=
  (band_corr hx hy).band_fourierZSND.const_smul (fourierScale A)

theorem kwig_corr (x y : A → B) (v : A × A) :
    kwig x y v = fourierScale A • fourierZ (fun t ↦ corr x y (v.1, t)) v.2 := rfl

section
variable (hx : SoftZ x) (hy : SoftZ y)
include hx hy

theorem soft_corr : SoftZ (corr x y) :=
  let ⟨_, hx, hy⟩ := (hx.bands.and hy.bands).exists
  (band_corr hx hy).softZ

theorem soft_kwig : SoftZ (kwig x y) :=
  let ⟨_, hx, hy⟩ := (hx.bands.and hy.bands).exists
  (band_kwig hx hy).softZ

theorem conj_kwig (v : A × A) :
    conj (kwig x y v) = kwig y x v := by
  have h := ((soft_corr hx hy).fix_fst v.1).conj
  rw [kwig_corr, kwig_corr, KC.smul_def, map_mul, KC.conj_ofK, ← KC.smul_def, conj_fourierZ,
    ← fourierZ_reflect h.lifts h.boundSupportZ]
  simp only [corr, smul_neg, neg_neg, kip_conj_symm, sub_eq_add_neg]

theorem kernel_kwig (q t : A) :
    (∫ᶻ p, KC.phase (pairZ p t) * kwig x y (q, p)) = corr x y (q, t) := by
  refine Eq.trans ?_ (congrFun (((soft_corr hx hy).fix_fst q).fourierInvZ_fourierZ) t)
  simp only [kwig_corr, mul_smul_comm, pairZ_comm _ t, fourierInvZ_apply,
    integralZ_smul, smul_eq_mul]

include U in
theorem kwig_comp_linearEquiv (e : D ≃ₗ[K] A) (v : D × D) :
    kwig (fun q ↦ x (e q)) (fun q ↦ y (e q)) v =
      (kAbsDet e)⁻¹ • kwig x y (e v.1, (kAdj e).symm v.2) := by
  have h := (soft_corr hx hy).fix_fst (e v.1)
  rw [kwig_corr, kwig_corr, smul_comm (kAbsDet e)⁻¹,
    ← fourierZ_comp_linearEquiv h.integrableZ, fourierScale_congr e]
  simp only [corr, map_sub, map_add, map_smul]

/-- Shifted parity. Scale the difference variable by two and center
the overlap integral. -/
theorem kwig_eq_kwin (v : A × A) : kwig x y v =
    (2 ^ Nat.card (Cart.Index A) * fourierScale A ^ 2) •
      kwin (fun q ↦ y (-q)) x ((2 : K) • v) := by
  have h : SoftZ (fun t ↦ KC.phase (-pairZ v.2 t) • corr x y (v.1, t)) := by
    simpa only [pairZ_neg_left] using ((soft_corr hx hy).fix_fst v.1).modulate (-v.2)
  have h' : SoftZ (fun q ↦ kip (weylShift ((2 : K) • v) (fun s ↦ y (-s)) q) (x q)) :=
    (hy.reflect.weylShift _).bilinear hx kipLinear
  rw [kwig_corr, fourierZ_apply, ← mul_smul, ← sq, kwin, kip2, mul_comm _ (fourierScale A ^ 2),
    mul_smul, ← volumeZ_scale h.integrableZ two_ne_zero, abs_two,
    ← volumeZ_translate v.1 h'.integrableZ]
  refine congrArg _ (congrArg _ (integralZ_congr' fun t _ => ?_))
  rw [corr, weylShift, Prod.smul_fst, Prod.smul_snd, kip_smul_left, KC.conj_phase]
  dsimp
  simp only [← mul_smul, show (1/2 : K)*2 = 1 by norm_num, one_smul,
    pairZ_smul_left, pairZ_smul_right, add_sub_cancel_right]
  rw [two_smul, ← sub_sub, add_sub_cancel_right, neg_sub, add_comm v.1 t]

theorem kwig_weylShift_left (v w : A × A) :
    kwig (weylShift v x) y w =
      KC.phase (-psPair v w) * kwig x y (w - (1/2 : K) • v) := by
  rw [kwig_eq_kwin (hx.weylShift v) hy, hy.reflect.kwin_weylShift_right hx,
    kwig_eq_kwin hx hy, psPair_smul_left, psPair_swap w v, mul_div_cancel_left₀ _ two_ne_zero,
    smul_sub, ← mul_smul, show (2 : K)*(1/2) = 1 by norm_num, one_smul, mul_smul_comm]

/-- STFT from Wigner. Integrate first in frequency, using the
kernel identity. -/
theorem kwin_eq_integralZ_kwig (v : A × A) :
    kwin y x v = ∫ᶻ w, KC.phase (psPair v w) * kwig x y w := by
  have h : SoftZ (fun w ↦ KC.phase (psPair v w) * kwig x y w) := by
    simp only [← pairZ_psJ]
    exact (soft_kwig hx hy).modulate _
  have h' : SoftZ (fun q ↦ kip (weylShift v y q) (x q)) :=
    (hy.weylShift v).bilinear hx kipLinear
  rw [volumeZ_prod h.integrableZ, kwin, kip2,
    ← volumeZ_translate ((1/2 : K) • v.1) h'.integrableZ]
  refine integralZ_congr' fun q _ => ?_
  rw [weylShift, kip_smul_left, KC.conj_phase, add_sub_cancel_right,
    show q + (1/2 : K) • v.1 - v.1 = q - (1/2 : K) • v.1 by
      rw [sub_eq_sub_iff_add_eq_add, add_assoc, sum_half]]
  change _ * corr x y (q, v.1) = _
  rw [← kernel_kwig hx hy]
  rw [← integralZ_const_mul_c]
  refine integralZ_congr' fun p _ => ?_
  rw [← mul_assoc, ← KC.phase_add, add_comm, pairZ_comm p, ← sub_eq_add_neg]
  rfl

theorem fourierInvZ_kwig (v : A × A) :
    fourierInvZ (kwig x y) (psJ v) = fourierScale (A × A) • kwin y x v := by
  simp only [fourierInvZ_apply, pairZ_psJ, kwin_eq_integralZ_kwig hx hy, smul_eq_mul]

theorem kwig_eq_integralZ_kwin (w : A × A) :
    kwig x y w = (fourierScale (A × A))^2 •
      ∫ᶻ v, KC.phase (-psPair v w) * kwin y x v := by
  have h := soft_kwig hx hy
  have hj := h.fourierInvZ.modulate (-w)
  simp only [pairZ_neg_left] at hj
  rw [← h.fourierZ_fourierInvZ, fourierZ_apply,
    ← kSympl_psJ.integralZ_comp hj.integrableZ]
  simp only [pairZ_comm w, pairZ_psJ, fourierInvZ_kwig hx hy,
    smul_eq_mul, mul_smul_comm, integralZ_smul, sq, mul_smul]

end

theorem band_kwin (hx : Band p x) (hy : Band p y) : Band p (kwin x y) := by
  have e : kwin x y = fun v ↦
      (fourierScale (A × A))⁻¹ • fourierInvZ (kwig y x) (psJ v) := by
    funext
    rw [fourierInvZ_kwig hy.softZ hx.softZ, inv_smul_smul₀ (fourierScale_pos _).ne']
  rw [e]
  refine ((band_kwig hy hx).fourierInvZ.precomp psJ.toLinearMap ?_ ?_).const_smul _
  · intro z hz
    change Price _ (-z.2, z.1) at hz
    exact hz.snd.pair (by simpa only [neg_neg] using hz.fst.neg)
  · exact fun _ h => h.snd.neg.pair h.fst

theorem soft_kwin (hx : SoftZ x) (hy : SoftZ y) : SoftZ (kwin x y) :=
  let ⟨_, hx, hy⟩ := (hx.bands.and hy.bands).exists
  (band_kwin hx hy).softZ

/-! ## Covariance and tensor operations -/

variable {C T : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
  [Module KC C] [IsScalarTower K KC C] [UnitaryCart C]

theorem kwig_sympl' {x' y' : D → C}
    (hx : SoftZ x) (hy : SoftZ y) (hx' : SoftZ x') (hy' : SoftZ y')
    (e : (A × A) ≃ₗ[K] (D×D)) (he : ∀ v w, psPair (e v) (e w) = psPair v w)
    (h : ∀ v, kwin y' x' (e v) = kwin y x v) (w : A × A) :
    kwig x' y' (e w) = kwig x y w := by
  have hs : SoftZ (fun v ↦ KC.phase (-psPair v (e w)) * kwin y' x' v) := by
    simp only [← psPair_swap, ← pairZ_psJ (e w)]
    exact (soft_kwin hy' hx').modulate _
  rw [kwig_eq_integralZ_kwin hx' hy', kwig_eq_integralZ_kwin hx hy,
    fourierScale_congr e, ← volumeZ_comp_sympl hs.integrableZ he]
  simp only [he, h]

theorem fourierZ_weylShift (hx : SoftZ x) (v : A × A) :
    fourierZ (weylShift v x) = weylShift (-psJ v) (fourierZ x) := by
  funext p
  have e : pairZ v.2 (-((1/2 : K) • v.1)) + pairZ (p - v.2) (-v.1) =
      pairZ (-v.1) (p - (1/2 : K) • v.2) := by
    simp only [pairZ_neg_right, pairZ_smul_right, pairZ_sub_left,
      pairZ_neg_left, pairZ_sub_right, pairZ_comm v.1]
    ring
  unfold weylShift
  simp only [psJ_apply, Prod.snd_neg, Prod.fst_neg, neg_neg]
  conv_lhs => simp only [sub_eq_add_neg, pairZ_add_right, KC.phase_add, mul_smul]
  rw [fourierZ_modulate, fourierZ_smul, fourierZ_translate hx.lifts hx.boundSupportZ,
    ← mul_smul, ← KC.phase_add, e]

theorem kwig_fourierZ (hx : SoftZ x) (hy : SoftZ y) (v : A × A) :
    kwig (fourierZ x) (fourierZ y) v = kwig x y (psJ v) := by
  refine (kwig_sympl' hx.fourierZ hy.fourierZ hx hy psJ kSympl_psJ ?_ v).symm
  intro w
  rw [kwin, kwin, ← (hy.weylShift (psJ w)).kip2_fourierZ hx,
    fourierZ_weylShift hy, psJ_psJ, neg_neg]

theorem mass_fourier {f : A → KC} (hf : SoftZ f) :
    (∫ᶻ ξ, fourierScale A • fourierZ f ξ) = f 0 := by
  simpa only [integralZ_smul, fourierInvZ_apply, pairZ_zero_left, KC.phase_zero, one_smul] using
    congrFun hf.fourierInvZ_fourierZ 0

theorem marginal_fst {f : A × D → KC} (hf : SoftZ f) (η : D) :
    (∫ᶻ ξ, fourierScale (A × D) • fourierZ f (ξ, η)) =
      fourierScale D • fourierZ (fun t ↦ f (0, t)) η := by
  simp only [fourierZ_prod hf.lifts hf.boundSupportZ, fourierScale_prod,
    mul_comm (fourierScale A) (fourierScale D), mul_smul]
  rw [integralZ_smul]
  exact congrArg _ (mass_fourier (hf.fourierZSND.fix_snd η))

theorem marginal_snd {f : A × D → KC} (hf : SoftZ f) (ξ : A) :
    (∫ᶻ η, fourierScale (A × D) • fourierZ f (ξ, η)) =
      fourierScale A • fourierZ (fun t ↦ f (t, 0)) ξ := by
  simp only [fourierZ_prod' hf.lifts hf.boundSupportZ, fourierScale_prod, mul_smul]
  rw [integralZ_smul]
  exact congrArg _ (mass_fourier (hf.swap.fourierZSND.fix_snd ξ))

section
variable {x y : A × D → B} (hx : SoftZ x) (hy : SoftZ y)
include hx hy

theorem kwig_prod (v : (A × D) × (A × D)) :
    kwig x y v =
      fourierScale A • fourierZ (fun t ↦
        kwig (fun r ↦ x (v.1.1 + (1/2 : K) • t, r))
             (fun r ↦ y (v.1.1 - (1/2 : K) • t, r)) (v.1.2, v.2.2)) v.2.1 := by
  have h := (soft_corr hx hy).fix_fst v.1
  simp only [kwig_corr, fourierZ_prod h.lifts h.boundSupportZ, fourierScale_prod, mul_smul,
    fourierZ_smul_k]
  rfl

theorem kwig_fourierZSND (v : (A × D) × (A × D)) :
    kwig (fourierZSND x) (fourierZSND y) v =
      kwig x y ((v.1.1, -v.2.2), (v.2.1, v.1.2)) := by
  rw [kwig_prod hx.fourierZSND hy.fourierZSND, kwig_prod hx hy]
  simp only [fourierZSND, kwig_fourierZ (hx.fix_fst _) (hy.fix_fst _), psJ_apply]

theorem marginal_kwig_fst (q : A × D) (η : D) :
    (∫ᶻ ξ, kwig x y (q, (ξ, η))) =
      kwig (fun r ↦ x (q.1, r)) (fun r ↦ y (q.1, r)) (q.2, η) := by
  simp only [kwig_corr, marginal_fst ((soft_corr hx hy).fix_fst q)]
  rcases q with ⟨_, _⟩
  simp [corr]

theorem marginal_kwig_snd (q : A × D) (ξ : A) :
    (∫ᶻ η, kwig x y (q, (ξ, η))) =
      kwig (fun r ↦ x (r, q.2)) (fun r ↦ y (r, q.2)) (q.1, ξ) := by
  simp only [kwig_corr, marginal_snd ((soft_corr hx hy).fix_fst q)]
  rcases q with ⟨_, _⟩
  simp [corr]

end

theorem fourierZ_tensor {f : A → KC} {g : D → KC} (hf : SoftZ f) (hg : SoftZ g)
    (p : A × D) :
    fourierZ (fun t ↦ f t.1 * g t.2) p = fourierZ f p.1 * fourierZ g p.2 := by
  have h : SoftZ (fun t : A × D ↦ f t.1 * g t.2) := hf.tensor hg (LinearMap.mul K KC)
  simp only [fourierZ_prod h.lifts h.boundSupportZ]
  simp only [← smul_eq_mul, fourierZ_smul]
  simp only [smul_eq_mul, mul_comm _ (fourierZ g p.2)]
  exact fourierZ_smul ..

theorem kwig_tensor {E : Type} [AddCommGroup E] [Module K E]
    [Prices E] [Arcs E] [Cart E] [Module KC E] {x' y' : D → C}
    (hx : SoftZ x) (hy : SoftZ y) (hx' : SoftZ x') (hy' : SoftZ y')
    (F : B → C → E) (hF : ∀ a b c d, kip (F a b) (F c d) = kip a c * kip b d)
    (v : (A × D) × (A × D)) :
    kwig (fun q ↦ F (x q.1) (x' q.2)) (fun q ↦ F (y q.1) (y' q.2)) v =
      kwig x y (v.1.1, v.2.1) * kwig x' y' (v.1.2, v.2.2) := by
  rw [kwig_corr x, kwig_corr x', kwig, smul_mul_assoc, mul_smul_comm,
    ← mul_smul, fourierScale_prod,
    ← fourierZ_tensor ((soft_corr hx hy).fix_fst v.1.1)
      ((soft_corr hx' hy').fix_fst v.1.2) v.2]
  simp only [hF]
  rfl

/-! ## Weighted Cayley formula

Given an affine argument `f` with invertible midpoint map, change
variables in position in the pairing against `x ∘ f`. -/

theorem affine_volume {g : A → KC} (hg : IntegrableZ g volumeZ)
    (e : A ≃ₗ[K] A) (a : A) :
    (∫ᶻ q, g q) =
      |LinearMap.det e.toLinearMap| • ∫ᶻ q, g (e (q + -a)) := by
  rw [volumeZ_translate (-a) (hg.comp_linearEquiv e), volumeZ_comp_linearEquiv hg,
    ← kAbsDet_end, smul_inv_smul₀ (kAbsDet_pos _).ne']

theorem corr_mid (x y : A → B) (s t : A) :
    corr x y ((1/2 : K) • (s+t), t-s) = kip (y s) (x t) := by
  simp only [corr, smul_add, smul_sub]
  rw [← sub_add, add_sub_cancel_right, sum_half,
    ← add_sub_assoc, add_assoc, sum_half, add_sub_cancel_left]

theorem kip2_comp_affine {k : A → KC}
    (hx : SoftZ x) (hy : SoftZ y) (hk : Lifts k)
    (f : A → A) (e : A ≃ₗ[K] A) (a : A) (he : ∀ q, e ((1/2 : K) • (q + f q) - a) = q) :
    kip2 y (fun q ↦ k q • x (f q)) =
      |LinearMap.det e.toLinearMap| • ∫ᶻ v,
        let q := e (v.1 - a)
        k q * KC.phase (pairZ v.2 (f q - q)) * kwig x y v := by
  have em (q) : (1/2 : K) • (q + f q) = e.symm q + a :=
    sub_eq_iff_eq_add.mp (e.injective (by rw [he, e.apply_symm_apply]))
  have hf : Lifts f := by
    have : f = fun q => ((e.symm q + a) + (e.symm q + a)) - q := by
      funext q
      rw [← em, sum_half, add_sub_cancel_left]
    rw [this]
    have hl : Lifts (fun q => e.symm q + a) :=
      (LiftsOn.id.linear e.symm.toLinearMap).add (.const a)
    exact (hl.add hl).sub .id
  have h : IntegrableZ (fun q ↦ kip (y q) (k q • x (f q))) volumeZ :=
    ⟨hy.lifts.kip (hk.csmul (hf.post hx.lifts)),
      hy.integrableZ.support.of_support fun _ _ h => by rw [h, kip_zero_left]⟩
  let back (q : A) := e (q - a)
  have hw : IntegrableZ (fun v ↦ k (back v.1) *
      KC.phase (pairZ v.2 (f (back v.1) - back v.1)) * kwig x y v) volumeZ := by
    have hb : Lifts (fun v : A × A => back v.1) :=
      (LiftsOn.id.fst.sub (.const a)).linear e.toLinearMap
    exact (soft_kwig hx hy).integrableZ.mul_left ((hb.post hk).mul
      (LiftsOn.id.snd.pairZ ((hb.post hf).sub hb)).phase)

  rw [kip2, affine_volume h e a, volumeZ_prod hw]
  refine congrArg _ (integralZ_congr' fun q _ => ?_)
  let b := back q
  have hm : q = (1/2 : K) • (b + f b) := by
    rw [em]
    simp only [b, back, e.symm_apply_apply, sub_add_cancel]
  simp only [kip_smul_right, mul_assoc, integralZ_const_mul_c, kernel_kwig hx hy]
  simp only [← sub_eq_add_neg]
  change k b * kip (y b) (x (f b)) = k b * corr x y (q, f b - b)
  rw [hm, corr_mid]

/-! ## Moyal identities

The center/difference coordinates have Jacobian one: an instance
of symplectic invariance. This gives the Moyal identity first
for correlations. Then use the isometry properties of Fourier
and partial Fourier. -/

theorem sympl_ends : KSympl (⇑ends : A × A → A × A) := by
  intro v w
  change pairZ (v.1 - (1/2 : K) • v.2) (w.1 + (1/2 : K) • w.2) -
    pairZ (v.1 + (1/2 : K) • v.2) (w.1 - (1/2 : K) • w.2) = _
  simp only [pairZ_add_left, pairZ_sub_left, pairZ_add_right, pairZ_sub_right,
    pairZ_smul_left, pairZ_smul_right, psPair]
  ring

theorem kip_corr (x y z w : A → KC) (v : A × A) :
    kip (corr x y v) (corr z w v) =
      kip (w (ends v).1) (y (ends v).1) * kip (x (ends v).2) (z (ends v).2) := by
  change kip (kip (y (ends v).1) (x (ends v).2)) (kip (w (ends v).1) (z (ends v).2)) = _
  simp only [kip_kc, map_mul, starRingEnd_self_apply]
  ac_rfl

section
variable {x y z w : A → KC} (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (hw : SoftZ w)
include hx hy hz hw

theorem kip2_corr : kip2 (corr x y) (corr z w) = kip2 x z * kip2 w y := by
  have h : SoftZ (fun v : A × A ↦ kip (w v.1) (y v.1) * kip (x v.2) (z v.2)) :=
    (hw.bilinear hy kipLinear).tensor (hx.bilinear hz kipLinear) (LinearMap.mul K KC)
  simp only [kip2, kip_corr]
  rw [sympl_ends.integralZ_comp h.integrableZ, volumeZ_prod h.integrableZ]
  simp only [integralZ_const_mul_c, integralZ_mul_const_c]
  exact mul_comm ..

theorem kip2_kwig :
    kip2 (kwig x y) (kwig z w) = (fourierScale A ^ 2) • (kip2 x z * kip2 w y) := by
  change kip2 (fourierScale A • fourierZSND (corr x y)) (fourierScale A • fourierZSND (corr z w)) = _
  rw [kip2_real_left, kip2_real_right,
    (soft_corr hx hy).kip2_fourierZSND (soft_corr hz hw), kip2_corr hx hy hz hw, sq, mul_smul]

theorem kip2_kwin :
    kip2 (kwin y x) (kwin w z) = (fourierScale A ^ 2)⁻¹ • (kip2 w y * kip2 x z) := by
  have h := soft_kwig hx hy
  have g := soft_kwig hz hw
  have hi : SoftZ (fun v ↦ kip (fourierInvZ (kwig x y) v) (fourierInvZ (kwig z w) v)) :=
    h.fourierInvZ.bilinear g.fourierInvZ kipLinear
  have m := h.fourierInvZ.kip2_fourierZ g.fourierInvZ
  rw [h.fourierZ_fourierInvZ, g.fourierZ_fourierInvZ, kip2_kwig hx hy hz hw] at m
  have hn := pow_ne_zero 2 (fourierScale_pos A).ne'
  rw [mul_comm (kip2 w y), eq_inv_smul_iff₀ hn]
  apply smul_right_injective _ hn
  dsimp only
  rw [m, kip2, kip2, ← kSympl_psJ.integralZ_comp hi.integrableZ]
  simp only [fourierInvZ_kwig hx hy, fourierInvZ_kwig hz hw,
    kip_real_left, kip_real_right, integralZ_smul, fourierScale_prod, sq]

end

/-! ## Reconstruction -/

theorem synth_band {c : A × A → KC}
    (hx : PhaseBand p r x) (hc : Lifts c)
    (hs : ∀ v, c v ≠ 0 → Price (-p) v.1 ∧ Price (-r) v.2) :
    PhaseBand p r (kwinSynth x c) ∧
      ∀ y, SoftZ y →
        kip2 y (kwinSynth x c) = (fourierScale A ^ 2) • kip2 (kwin x y) c := by
  let g v := c v • weylShift v x
  have hb (v) : PhaseBand p r (g v) := by
    by_cases h : c v = 0
    · unfold g
      rw [h, zero_smul]
      exact .zero
    exact (hx.weylShift (hs v h).1 (hs v h).2).const_smul _
  have hl : LiftsOn (Function.uncurry g) (volumeZ.set ×ˢ Set.univ) := by
    refine (LiftsOn.id.fst.post hc).csmul (LiftsOn.id.fst.weylShift ?_ LiftsOn.id.snd)
    exact LiftsOn.id.snd.post hx.lifts
  have hj : SupportZ (Function.uncurry g) (volumeZ.set ×ˢ Set.univ) := by
    rw [volumeZ_set, Set.univ_prod_univ]
    apply BoundSupportZ.hasCompactSupport
    refine ⟨min (-p) (-r), fun ⟨v, q⟩ hn => ?_⟩
    change g v q ≠ 0 at hn
    have hcv : c v ≠ 0 := fun e => hn (by simp only [g, e, zero_smul, Pi.zero_apply])
    exact (((hs v hcv).1.mono (min_le_left ..)).pair
      ((hs v hcv).2.mono (min_le_right ..))).pair (((hb v).support q hn).mono (min_le_left ..))
  constructor
  · refine (phaseBand_integralZ (fun v _ => hb v) hl ?_).const_smul _
    obtain ⟨t, ht, _, hj⟩ := hj
    exact ⟨_, ht.fst, Set.subset_univ _, fun q hq v hv hn => ⟨(v, q), hj _ ⟨hv, hq⟩ hn, rfl⟩⟩
  · intro y hy
    change kip2 y ((fourierScale A ^ 2) • (fun q => ∫ᶻ v, g v q)) = _
    rw [kip2_real_right, kip2_integralZ hy.lifts hl hj]
    refine congrArg _ (integralZ_congr' fun v _ => ?_)
    rw [kip_kc, kwin, kip2_conj_symm, mul_comm]
    exact kip2_smul_right ..

theorem synth_soft {c : A × A → KC} (hx : SoftZ x) (hc : IntegrableZ c volumeZ) :
    SoftZ (kwinSynth x c) ∧
      ∀ y, SoftZ y →
        kip2 y (kwinSynth x c) = (fourierScale A ^ 2) • kip2 (kwin x y) c := by
  obtain ⟨hl, p, hs⟩ := integrableZ_volumeZ.mp hc
  obtain ⟨q, hq, hx⟩ := ((Filter.eventually_ge_atTop (-p)).and hx.bands).exists
  have h (v) (hne : c v ≠ 0) := (hs v hne).mono (neg_le.mp hq)
  obtain ⟨hb, hi⟩ := synth_band hx hl fun v hn => ⟨(h v hn).fst, (h v hn).snd⟩
  exact ⟨hb.softZ, hi⟩

theorem kwinSynth_kwin {g h x : A → KC} (hg : SoftZ g) (hh : SoftZ h) (hx : SoftZ x) :
    kwinSynth g (kwin h x) = kip2 h g • x := by
  obtain ⟨hs, hi⟩ := synth_soft hg (soft_kwin hh hx).integrableZ
  refine hs.kip2_ext (hx.const_smul (kip2 h g)) (fun y hy => ?_)
  rw [hi y hy, kip2_kwin hy hg hx hh,
    smul_inv_smul₀ (pow_ne_zero _ (fourierScale_pos A).ne'), kip2_smul_right]

/-! ## Parameters -/

section
variable {α W : Type} [Reps α W] {s : Set α} {x y : α → A → B}
variable (hx : LiftsOn (Function.uncurry x) (s ×ˢ Set.univ))
  (hy : LiftsOn (Function.uncurry y) (s ×ˢ Set.univ))
  (hs : ∀ t ∈ s, ∀ q, x t q ≠ 0 → Price p q)
include hx hy hs

theorem lifts_kwig (hs' : ∀ t ∈ s, ∀ q, y t q ≠ 0 → Price p q) :
    LiftsOn (Function.uncurry (fun t ↦ kwig (x t) (y t))) (s ×ˢ Set.univ) := by
  unfold Function.uncurry kwig
  refine (LiftsOn.const (fourierScale A)).smul
    (liftsOn_fourierZ ?_ ⟨p, ?_⟩ LiftsOn.id.snd.snd)
  · exact (hy.comp (.pair (.fst (.fst .id)) (LiftsOn.id.fst.snd.fst.sub
      ((LiftsOn.const (1/2 : K)).smul (.snd .id)))) (fun _ h => ⟨h.1.1, Set.mem_univ _⟩)).kip
      (hx.comp (.pair (.fst (.fst .id)) (LiftsOn.id.fst.snd.fst.add
        ((LiftsOn.const (1/2 : K)).smul (.snd .id)))) (fun _ h => ⟨h.1.1, Set.mem_univ _⟩))
  · intro z hz t hn
    refine ((price_ends (z.2.1, t)).mp ((hs' _ hz.1 (z.2.1 - (1/2 : K) • t) (fun h => hn ?_)).pair
      (hs _ hz.1 (z.2.1 + (1/2 : K) • t) (fun h => hn ?_)))).snd
    · rw [h, kip_zero_left]
    · rw [h, kip_zero_right]

theorem lifts_kwin :
    LiftsOn (Function.uncurry (fun t ↦ kwin (y t) (x t))) (s ×ˢ Set.univ) := by
  unfold Function.uncurry kwin
  refine liftsOn_kip2 ?_ ?_ (fun z hz q _ => hs _ hz.1 q)
  · exact LiftsOn.id.fst.snd.weylShift
      (hy.comp (LiftsOn.id.fst.fst.fst.pair (.snd .id)) (fun _ h => ⟨h.1.1.1, h.2⟩))
      LiftsOn.id.snd
  · exact hx.comp (LiftsOn.id.fst.fst.pair (.snd .id)) (fun _ h => ⟨h.1.1, h.2⟩)

end

section
variable {x y : K → A → B} (ax : Arc x) (ay : Arc y)
  (hx : ∀ t ∈ delta, SoftZ (x t)) (hy : ∀ t ∈ delta, SoftZ (y t))
include ax ay hx hy

theorem along_kwig (v : A × A) :
    Arc (fun t ↦ kwig (x t) (y t) v) ∧
    ∀ t ∈ delta, ∀ r, HasDifZ (fun t ↦ kwig (x t) (y t) v) t r
      (kwig (fun q ↦ difZ (fun t ↦ x t q) t r) (y t) v +
        kwig (x t) (fun q ↦ difZ (fun t ↦ y t q) t r) v) := by
  let j t q := KC.phase (-pairZ v.2 q) * corr (x t) (y t) (v.1, q)
  have ha (q) (_ : q ∈ volumeZ.set) : Arc (fun t ↦ j t q) :=
    (Arc.const _).mul ((ay.apply _).bilinear (ax.apply _) kipLinear)
  have hi (t) (ht : t ∈ delta) : IntegrableZ (j t) volumeZ := by
    simp only [j, ← pairZ_neg_left]
    exact (((soft_corr (hx t ht) (hy t ht)).fix_fst v.1).modulate _).integrableZ
  simp only [kwig_apply]
  refine ⟨(Arc.const _).smul (arc_integralZ ha hi), fun t ht r => ?_⟩
  rw [← smul_add, ← integralZ_add]
  refine HasDifZ.const_smul ?_ _
  refine (congrArg _ (integralZ_congr' ?_)).mp (hasDifZ_integralZ_arc r ha hi ht)
  intro q _
  rw [← mul_add, add_comm (kip ..)]
  exact ((((ay.apply _).hasDifZ ht r).bilinear ((ax.apply _).hasDifZ ht r) kipLinear).linear
    (LinearMap.mul K KC _)).difZ

theorem along_kwin (v : A × A) :
    Arc (fun t ↦ kwin (x t) (y t) v) ∧
    ∀ t ∈ delta, ∀ r, HasDifZ (fun t ↦ kwin (x t) (y t) v) t r
      (kwin (fun q ↦ difZ (fun t ↦ x t q) t r) (y t) v +
        kwin (x t) (fun q ↦ difZ (fun t ↦ y t q) t r) v) := by
  have ha : Arc (fun t ↦ weylShift v (x t)) :=
    fun _ => (Arc.const _).smul' (ax.apply _)
  have i t ht := ((hx t ht).weylShift v).integrableZ
  have i' t ht := (hy t ht).integrableZ
  refine ⟨arc_kip2 ha ay i i', fun t ht r => ?_⟩
  have e : (fun q ↦ difZ (fun t ↦ weylShift v (x t) q) t r) =
      weylShift v (fun q ↦ difZ (fun t ↦ x t q) t r) :=
    funext fun q => (((ax.apply _).hasDifZ ht r).linear (smulBilinearZ KC B _)).difZ
  simpa only [e] using! hasDifZ_kip2_arc ha ay i i' ht r

end

theorem along_shift {x : K → A → B} {v : K → A × A}
    (av : Arc v) (ax : Arc x) (hx : ∀ t ∈ delta, PhaseBand p r (x t))
    (hv : ∀ t ∈ delta, Price (-p) (v t).1 ∧ Price (-r) (v t).2)
    (hd : ∀ t ∈ delta, Price r (v t - v 0).1 ∧ Price p (v t - v 0).2) :
    Arc (fun t ↦ weylShift (v t) (x t)) := by
  intro q
  by_cases hq : Price (-p) q
  swap
  · exact (Arc.const 0).congr fun _ ht =>
      ((hx _ ht).weylShift (hv _ ht).1 (hv _ ht).2).eq_zero hq |>.symm
  have hy : Arc (fun t ↦ x t (q - (v t).1)) := by
    have hc := (Arc.const q).sub av.fst
    refine arc_diag (fun t s => x t (q - (v s).1))
      (fun t ht => (hx t ht).hol (q - (v 0).1) hc fun s hs => ?_)
      (fun _ _ => ax.apply _)
    exact hc.high_sub_zero (fun u hu => by
      rw [sub_sub_sub_cancel_left, ← neg_sub]
      exact (hd u hu).1.neg) hs
  let a (t) := q - (1/2 : K) • (v t).1
  have ha : Arc a := (Arc.const q).sub ((Arc.const (1/2 : K)).smul av.fst)
  have he : Arc (fun t ↦ pairZ (v t).2 (a t)) :=
    av.snd.bilinear ha pairZLinear
  refine (he.phase ?_).smul' hy
  intro t ht
  rw [← sub_add_sub_cancel _ (pairZ (v 0).2 (a t)), ← pairZ_sub_left, ← pairZ_sub_right]
  apply Price.add
  · rw [← add_neg_cancel p]
    exact (hd _ ht).2.pairZ (hq.sub (price_half (hv _ ht).1))
  · rw [← neg_add_cancel r]
    refine (hv _ zero_mem_delta).2.pairZ ?_
    unfold a
    rw [sub_sub_sub_cancel_left, ← smul_sub, ← neg_sub]
    exact price_half (hd _ ht).1.neg

/-! ## Infinitesimal Weyl algebra

We prove Fourier covariance. Then in many steps it suffices to
compute the generator identity for multiplication by position.
This approach even avoids second derivatives in the commutation
relations.
-/

theorem ofK_smul (a : K) (b : B) : (a : KC) • b = a • b :=
  IsScalarTower.algebraMap_smul KC a b

theorem fourierZ_weylGen (hx : SoftZ x) (v : A × A) :
    fourierZ (weylGen v x) = weylGen (-psJ v) (fourierZ x) := by
  funext q
  unfold weylGen
  have h := fourierZ_of_hasDifZ hx.lifts hx.boundSupportZ (hx.difZ v.1).lifts
    (fun t => hx.hasDifZ t v.1) q
  simp only [psJ_apply, Prod.fst_neg, Prod.snd_neg, neg_neg, pairZ_neg_left]
  rw [fourierZ_sub, fourierZ_smul, h, (hasDifZ_fourierZ hx.lifts hx.boundSupportZ q v.2).difZ]
  simp only [pairZ_comm _ v.2, ← neg_mul, mul_smul, ofK_smul, fourierZ_smul]
  rw [pairZ_comm q v.1, ← mul_smul, ← mul_smul, neg_mul_neg, neg_mul, KC.I_mul_I,
    neg_neg, one_smul, neg_one_smul, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]

theorem phase_split (P : A × A → Prop)
    (ha : ∀ v w, P v → P w → P (v + w))
    (hp : ∀ t, P (0, -t)) (hm : ∀ t, P (t, 0)) (v : A × A) : P v := by
  simpa using ha _ _ (hp (-v.2)) (hm v.1)

theorem J_mom (t : A) : -psJ (t, 0) = (0, -t) := by simp [psJ_apply]

theorem psPair_J (v w : A × A) : psPair (-psJ v) (-psJ w) = psPair v w := by
  rw [psPair_neg_left, psPair_neg_right, neg_neg]
  exact kSympl_psJ ..

theorem kip2_gen_pos (x y : A → B) (t : A) :
    kip2 (weylGen (0, -t) x) y = kip2 x (weylGen (0, -t) y) := by
  simp only [weylGen_position, kip2, kip_real_left, kip_real_right]

theorem kip2_weylGen (hx : SoftZ x) (hy : SoftZ y) :
    ∀ v, kip2 (weylGen v x) y = kip2 x (weylGen v y) := by
  refine phase_split _ ?_ (kip2_gen_pos _ _) ?_
  · intro v w hv hw
    rw [hx.weylGen_add_left, hy.weylGen_add_left, kip2_add_left, kip2_add_right, hv, hw]
  · intro t
    rw [← (hx.weylGen _).kip2_fourierZ hy, ← hx.kip2_fourierZ (hy.weylGen _),
      fourierZ_weylGen hx, fourierZ_weylGen hy, J_mom, kip2_gen_pos]

theorem F_ext (hx : SoftZ x) (hy : SoftZ y)
    (e : fourierZLinear x = fourierZLinear y) : x = y :=
  fourierZ_inj hx.lifts hx.boundSupportZ hy.lifts hy.boundSupportZ e

theorem psPair_pos (t : A) (w : A × A) : psPair (0, -t) w = pairZ t w.1 := by simp [psPair]

theorem gen_shift_pos (x : A → B) (t : A) (w : A × A) :
    weylGen (0, -t) (weylShift w x) =
      weylShift w (weylGen (0, -t) x) + psPair (0, -t) w • weylShift w x := by
  funext
  simp only [weylGen_position, psPair_pos, Pi.add_apply, Pi.smul_apply, weylShift]
  rw [pairZ_sub_right t,
    smul_comm _ (pairZ _ _ - _), ← add_smul, sub_add_cancel]

theorem weylGen_weylShift (hx : SoftZ x) :
    ∀ v w, weylGen v (weylShift w x) =
      weylShift w (weylGen v x) + psPair v w • weylShift w x := by
  refine phase_split _ ?_ (gen_shift_pos x) ?_
  · intro v u hv hu w
    rw [(hx.weylShift w).weylGen_add_left, hx.weylGen_add_left, weylShift_add,
      psPair_add_left, add_smul, hv, hu, add_add_add_comm]
  · intro t w
    refine F_ext ((hx.weylShift _).weylGen _) ?_ ?_
    · exact ((hx.weylGen _).weylShift _).add ((hx.weylShift _).const_smul (psPair _ _))
    rw [map_add, LinearMap.map_smul_of_tower]
    simp only [fourierZLinear_apply]
    rw [fourierZ_weylGen (hx.weylShift _), fourierZ_weylShift hx,
      fourierZ_weylShift (hx.weylGen _), fourierZ_weylGen hx, ← psPair_J, J_mom, gen_shift_pos]

theorem comm_pos (hx : SoftZ x) (t : A) (w : A × A) :
    weylGen (0, -t) (weylGen w x) - weylGen w (weylGen (0, -t) x) =
      KC.I • psPair (0, -t) w • x := by
  funext q
  have hd : difZ (fun q ↦ pairZ t q • x q) q w.1 =
      pairZ t w.1 • x q + pairZ t q • difZ x q w.1 :=
    ((HasDifZ.id.linear (pairZLinear t)).smul (hx.hasDifZ _ _)).difZ
  rw [weylGen_position, weylGen_position, psPair_pos]
  simp only [weylGen, Pi.sub_apply, Pi.smul_apply, hd, smul_add, smul_sub]
  rw [smul_comm (pairZ t q) (-KC.I), smul_comm (pairZ t q) (pairZ w.2 q),
    sub_sub_sub_cancel_right, sub_add_eq_sub_sub_swap, sub_self, zero_sub, neg_smul, neg_neg]

theorem weylGen_comm (hx : SoftZ x) :
    ∀ v w, weylGen v (weylGen w x) - weylGen w (weylGen v x) =
      KC.I • psPair v w • x := by
  refine phase_split _ ?_ (comm_pos hx) ?_
  · intro v u hv hu w
    rw [(hx.weylGen w).weylGen_add_left, hx.weylGen_add_left,
      (hx.weylGen v).weylGen_add (hx.weylGen u), add_sub_add_comm, hv, hu,
      psPair_add_left, add_smul, smul_add]
  · intro t w
    apply F_ext
    · exact ((hx.weylGen _).weylGen _).sub ((hx.weylGen _).weylGen _)
    · exact (hx.const_smul (psPair _ _)).const_smul KC.I
    rw [map_sub, map_smul, LinearMap.map_smul_of_tower]
    simp only [fourierZLinear_apply]
    rw [fourierZ_weylGen (hx.weylGen _), fourierZ_weylGen (hx.weylGen _),
      fourierZ_weylGen hx, fourierZ_weylGen hx, ← psPair_J, J_mom, comm_pos hx.fourierZ]

/-! ### Generator prices in L² -/

section
variable {a b : ℝ} (hx : PhaseBand p r x) (ha : Price a (knorm2 x))
include hx ha

theorem price_pos {t} (ht : Price (b+p) t) :
    Price (a+b) (knorm2 (weylGen (0, -t) x)) := by
  refine Price.close fun u hu => ?_
  let c := mon (u-a)
  have hz : Price u (knorm2 (c • x)) := by
    rw [knorm2_smulK]
    simpa only [sub_add_cancel] using (Price.mon (u-a)).abs.mul ha
  refine hz.of_le (knorm2_nonneg _) ((hx.weylGen _).integrableZ.knorm2_mono
    (hx.const_smul c).integrableZ fun q => ?_)
  rw [weylGen_position, Pi.smul_apply, knorm_smulK, knorm_smulK]
  by_cases h : x q = 0
  · rw [h, knorm_zero, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (knorm_nonneg _)
  exact (price_mon_all_iff.mp (ht.pairZ (hx.support _ h)) _ (by linarith only [hu])).le.trans
    (le_abs_self c)

theorem price_gen {v} (hv : Price (b+r) v.1) (hv' : Price (b+p) v.2) :
    Price (a+b) (knorm2 (weylGen v x)) := by
  have h := price_pos hx ha hv'.neg
  have h' : Price (a+b) (knorm2 (weylGen (v.1, 0) x)) := by
    rw [← (hx.softZ.weylGen _).knorm2_fourierZ, fourierZ_weylGen hx.softZ, J_mom]
    exact price_pos hx.fourierZ (by rwa [hx.softZ.knorm2_fourierZ]) hv
  rw [show v = (0, - -v.2) + (v.1, 0) by simp, hx.softZ.weylGen_add_left]
  exact (h.add h').of_le (knorm2_nonneg _)
    ((hx.weylGen _).integrableZ.knorm2_add_le (hx.weylGen _).integrableZ)

end

/-! ## Bopp formulas and moment -/

theorem bopp_pos (hx : SoftZ x) (hy : SoftZ y) (t : A) (w : A × A) :
    kwig (weylGen (0, -t) x) y w =
      psPair (0, -t) w • kwig x y w - (KC.I / 2) * difZ (kwig x y) w (0, -t) := by
  have ht : HasDifZ (fun p => (w.1, p)) w.2 (-t) (0, -t) := (HasDifZ.const _).pair .id
  have he : difZ (fun p => kwig x y (w.1, p)) w.2 (-t) = difZ (kwig x y) w (0, -t) :=
    (ht.comp ((soft_kwig hx hy).holAt _)).difZ
  rw [← he, psPair_pos, weylGen_position]
  have h := (soft_corr hx hy).fix_fst w.1
  simp only [kwig_corr]
  rw [((hasDifZ_fourierZ h.lifts h.boundSupportZ w.2 (-t)).const_smul (fourierScale A)).difZ,
    mul_smul_comm, smul_comm (pairZ t w.1), ← smul_sub, ← smul_eq_mul (KC.I/2),
    ← fourierZ_smul, ← fourierZ_smul_k (pairZ t w.1), ← fourierZ_sub]
  refine congrArg _ (congrArg (fun u => fourierZ u w.2) (funext fun q => ?_))
  simp only [corr, kip_real_right, pairZ_add_right, pairZ_smul_right,
    pairZ_neg_right, pairZ_comm q t, KC.smul_def, smul_eq_mul]
  rw [KC.ofK_add, KC.ofK_mul, KC.ofK_div, KC.ofK_one, KC.ofK_ofNat,
    KC.ofK_neg, mul_neg, neg_neg, ← mul_assoc (KC.I/2), ← mul_assoc (KC.I/2),
    div_mul_eq_mul_div KC.I, KC.I_mul_I]
  ring

section
variable (hx : SoftZ x) (hy : SoftZ y)
include hx hy

theorem via_J (w : A × A) :
    kwig x y w = kwig (fourierZ x) (fourierZ y) (-psJ w) := by
  rw [kwig_fourierZ hx hy, map_neg, psJ_psJ, neg_neg]

theorem bopp :
    ∀ v w, kwig (weylGen v x) y w =
      psPair v w • kwig x y w - (KC.I / 2) * difZ (kwig x y) w v := by
  refine phase_split _ ?_ (bopp_pos hx hy) ?_
  · intro v u hv hu w
    rw [hx.weylGen_add_left, kwig_add_left, Pi.add_apply, hv, hu,
      psPair_add_left, ((soft_kwig hx hy).holAt w).difZ_dir_add,
      add_smul, mul_add, add_sub_add_comm]
  · intro t w
    have hd : HasDifZ (fun z ↦ -psJ z) w (t, 0) (-psJ (t, 0)) :=
      ((HasDifZ.id (x := w) (v := (t, 0))).linear psJ.toLinearMap).neg
    have hs := soft_kwig hx.fourierZ hy.fourierZ
    rw [via_J (hx.weylGen _) hy, fourierZ_weylGen hx,
      funext (via_J hx hy), (hd.comp (hs.holAt _)).difZ, ← psPair_J, J_mom]
    exact bopp_pos hx.fourierZ hy.fourierZ ..

theorem bopp_right (v w : A × A) :
    kwig x (weylGen v y) w =
      psPair v w • kwig x y w + (KC.I / 2) * difZ (kwig x y) w v := by
  let L : KC →ₗ[K] KC :=
    { toFun := conj
      map_add' := map_add _
      map_smul' := by intro a b; simp [KC.smul_def] }
  have h : conj (difZ (kwig y x) w v) = difZ (kwig x y) w v := by
    rw [← funext (conj_kwig hy hx)]
    exact (((soft_kwig hy hx).hasDifZ w v).linear L).difZ.symm
  rw [← conj_kwig (hy.weylGen v) hx, bopp hy hx, map_sub, map_mul, map_div₀, KC.conj_I,
    map_ofNat, h, KC.smul_def, map_mul, KC.conj_ofK, conj_kwig hy hx, neg_div, neg_mul,
    sub_neg_eq_add, KC.smul_def]

theorem marginal (q : A) : (∫ᶻ p, kwig x y (q, p)) = kip (y q) (x q) := by
  simpa [corr] using kernel_kwig hx hy q 0

theorem moment (q t : A) :
    (∫ᶻ p, pairZ p t • kwig x y (q, p)) =
      (kip (y q) (difZ x q t) - kip (difZ y q t) (x q)) / (2 * KC.I) := by
  let v := (t, (0 : A))
  have e p : 2 * (pairZ p t • kwig x y (q, p)) =
      kwig (weylGen v x) y (q, p) + kwig x (weylGen v y) (q, p) := by
    rw [bopp hx hy, bopp_right hx hy, add_comm (psPair _ _ • _) ((KC.I/2)*_),
      ← add_assoc, sub_add_cancel, two_mul]
    simp [psPair, v, pairZ_comm p t]
  rw [eq_div_iff (mul_ne_zero two_ne_zero KC.I_ne_zero), mul_comm,
    mul_comm 2, mul_assoc, ← integralZ_const_mul_c]
  simp only [e, integralZ_add, marginal (hx.weylGen v) hy, marginal hx (hy.weylGen v)]
  simp only [v, weylGen_momentum, kip_smul_right, kip_smul_left, map_neg, KC.conj_I]
  rw [mul_add, neg_neg, ← mul_assoc, ← mul_assoc, mul_neg, KC.I_mul_I, neg_neg,
    one_mul, neg_one_mul, sub_eq_add_neg]

end

/-! ## Derivative of Weyl shifts -/

theorem hol_shift (hx : SoftZ x) (z : (A × A) × A) :
    HolAt (fun y => weylShift y.1 x y.2) z := by
  have hp (a) : HolAt KC.phase a := ⟨_, hol_phase a⟩
  have h := HolAt.id (x := z)
  exact ((hp _).comp (h.fst.snd.bilinear
      (h.snd.sub ((HolAt.const (1/2 : K)).smul h.fst.fst)) pairZLinear)).smul'
    ((hx.holAt _).comp (h.snd.sub h.fst.fst))

theorem dif_shift (hx : SoftZ x) (q : A) (w v : A × A) :
    HasDifZ (fun z => weylShift z x q) w v
      ((-KC.I) • (weylShift w (weylGen v x) q + (psPair v w / 2) • weylShift w x q)) := by
  let d := pairZ v.2 (q - w.1) - psPair v w / 2
  have h := HasDifZ.id (x := w) (v := v)
  have he : HasDifZ (fun z => pairZ z.2 (q - (1/2 : K) • z.1)) w v d := by
    refine (congrArg _ ?_).mp (h.snd.bilinear
      ((HasDifZ.const q).sub (h.fst.const_smul (1/2 : K))) pairZLinear)
    simp only [pairZLinear_apply, zero_sub, d, psPair, pairZ_sub_right,
      pairZ_neg_right, pairZ_smul_right, pairZ_comm w.2 v.1]
    ring
  have ht := ((HasDifZ.const q).sub h.fst).comp (hx.holAt _)
  refine (congrArg _ ?_).mp (he.phase.bilinear ht (smulBilinearZ KC B))
  simp only [show ∀ a b, smulBilinearZ KC B a b = a • b from fun _ _ => rfl]
  rw [mul_smul, mul_smul, ofK_smul, zero_sub, (hx.holAt _).difZ_dir_neg,
    weylShift, weylShift, weylGen, smul_comm (psPair v w / 2),
    ← smul_add, ← smul_add, smul_comm (-KC.I)]
  rw [sub_add, ← sub_smul, smul_sub, ← mul_smul (-KC.I), neg_mul_neg,
    KC.I_mul_I, neg_one_smul, neg_smul, sub_neg_eq_add, add_comm (KC.I • _)]

end Phase
end

section
open ZoomCalc

public theorem makePhaseTheory [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
  [FourierTheory] [LinChangeTheory] [KIPTheory] :
    PhaseTheory where
  fourierZ_weylShift := Phase.fourierZ_weylShift
  conj_kwig := Phase.conj_kwig
  kernel_kwig := Phase.kernel_kwig
  kwin_eq_integralZ_kwig hy hx := Phase.kwin_eq_integralZ_kwig hx hy
  kwig_eq_integralZ_kwin hx hy w := by
    rw [Phase.kwig_eq_integralZ_kwin hx hy, fourierScale_prod, ← sq, ← pow_mul]
  kwig_eq_kwin := Phase.kwig_eq_kwin
  kwig_weylShift_left := Phase.kwig_weylShift_left
  kwig_sympl' := Phase.kwig_sympl'
  kwig_fourierZ := Phase.kwig_fourierZ
  kwig_comp_linearEquiv := Phase.kwig_comp_linearEquiv
  kwig_fourierZSND := Phase.kwig_fourierZSND
  marginal_kwig_fst := Phase.marginal_kwig_fst
  marginal_kwig_snd := Phase.marginal_kwig_snd
  kwig_tensor := Phase.kwig_tensor
  kip2_comp_affine := Phase.kip2_comp_affine
  kip2_kwin hh hx hg hy := Phase.kip2_kwin hx hh hy hg
  kip2_kwig := Phase.kip2_kwig
  kip2_kwinSynth hx hh hc := (Phase.synth_soft hh hc).2 _ hx
  kwinSynth_kwin := Phase.kwinSynth_kwin
  liftsOn_kwig := Phase.lifts_kwig
  liftsOn_kwin hh hx := Phase.lifts_kwin hx hh
  arc_kwig ax ay hx hy := fun v => (Phase.along_kwig ax ay hx hy v).1
  arc_kwin ax ay hx hy := fun v => (Phase.along_kwin ax ay hx hy v).1
  arc_weylShift := Phase.along_shift
  hasDifZ_kwig_arc ax ay hx hy v _ ht := (Phase.along_kwig ax ay hx hy v).2 _ ht
  hasDifZ_kwin_arc ax ay hx hy v _ ht := (Phase.along_kwin ax ay hx hy v).2 _ ht
  holAt_weylShift := Phase.hol_shift
  hasDifZ_weylShift := Phase.dif_shift
  kip2_weylGen := Phase.kip2_weylGen
  weylGen_weylShift := Phase.weylGen_weylShift
  kwig_weylGen_left := Phase.bopp
  kwig_weylGen_right := Phase.bopp_right
  weylGen_comm := Phase.weylGen_comm
  fourierZ_weylGen := Phase.fourierZ_weylGen
  price_knorm2_weylGen := Phase.price_gen
  moment_kwig := Phase.moment
  kwig := Phase.band_kwig
  kwin := Phase.band_kwin
  kwinSynth hx hc hs := (Phase.synth_band hx hc hs).1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makePhaseTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
