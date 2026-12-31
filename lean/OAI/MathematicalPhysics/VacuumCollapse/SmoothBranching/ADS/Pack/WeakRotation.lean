module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMixer

/-!
# Two commuting rotations

Rotors for the two-angle kernel of ADS qpack. We include an exact
Cayley formula. This uses the elementary geometry of these two great
circles. Their infinitesimal generators in position will be denoted by
`J`, `J'` (using twice the angle); the corresponding rotations are `X`,
`Y`.

* Position geometry through `cayley_inv`.
* `cayley_soft`, `dif_cayley`: Cayley formula at finite and infinitesimal angles.
* `laws`: `RotationLaws`, including the compressed fiber.
* `avgRot`: average over azimuth. We treat it as an operator,
  self-adjoint on soft states and preserving bands.

An observation that facilitates the determinant calculation for the
Cayley formula: there is also a complex structure commuting with
`X` and inverting `Y`. Thus

    det(I+XY)^2 = det((I+XY)(I+X/Y)),

and the argument of the latter simplifies to a scalar multiple of
`X`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false
noncomputable section
@[expose] public section

section
namespace Mixer.Sweep
open KSpin ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Geometry -/

section
variable (d : Bool) (φ : K)

def back : Sp → Sp := arm d (if d then φ else -φ)

theorem kOrth_arm : KOrth (arm d φ) := by
  cases d
  · exact kOrth_phase _
  · exact (kOrth_phase _).comp kOrth_flip

theorem kOrth_back : KOrth (back d φ) := kOrth_arm _ _

theorem arm_back (z : Sp) : arm d φ (back d φ z) = z := by
  cases d <;> simp [back, arm, flip_phase, ← KSpin.phase_add]

theorem back_arm (z : Sp) : back d φ (arm d φ z) = z := by
  apply (kOrth_arm d φ).bijective.1
  rw [arm_back]

theorem rotJ_eq (z : Duo) :
    rotJ d φ z = (-back d φ z.2, arm d φ z.1) := rfl

theorem kOrth_rotJ : KOrth (rotJ d φ) := by
  intro z w
  simp only [rotJ_eq, pairZ_prod, pairZ_neg_left, pairZ_neg_right, neg_neg,
    kOrth_arm _ _ _ _, kOrth_back _ _ _ _]
  exact add_comm ..

theorem square_rotJ (z : Duo) : rotJ d φ (rotJ d φ z) = -z := by
  simp only [rotJ_eq, back_arm, (kOrth_arm d φ).linear.map_neg, arm_back]
  rfl

theorem pair_back (z w : Sp) :
    pairZ (back d φ w) z = pairZ (arm d φ z) w := by
  rw [← kOrth_arm d φ, arm_back, pairZ_comm]

theorem pair_arm (z w : Sp) :
    pairZ (arm d φ z) w = (conj (KC.phase φ) *
      ((if d then asSpin z else star (asSpin z)) ⬝ᵥ asSpin w)).re := by
  rw [pairZ_eq_re, arm, asSpin_phase, star_smul, smul_dotProduct]
  have ff : asSpin (KSpin.flip z) = star (asSpin z) := by
    funext i; exact asSpin_flip ..
  cases d
  · rfl
  · simp only [↓reduceIte, ff, star_star]; rfl

theorem pair_rotJ (v : Duo × Duo) :
    pairZ (rotJ d φ v.1) v.2 = 2 * rotMoment d φ (leg1 v) (leg2 v) := by
  simp only [pairZ_prod, rotJ_eq, pairZ_neg_left, pair_back, pair_arm]
  have h (a b c : KC) : -(a*b).re + (a*c).re = 2 * (a * ((c-b)/2)).re := by
    rw [two_mul, ← KC.add_re, ← KC.neg_re, ← KC.add_re]; congr 1; ring
  cases d <;> exact h _ _ _

theorem comm_rotJ (ψ : K) (z : Duo) :
    rotJ false φ (rotJ true ψ z) = rotJ true ψ (rotJ false φ z) := by
  simp only [rotJ, (kOrth_arm _ _).linear.map_neg]
  simp only [arm, Bool.false_eq_true, ↓reduceIte, flip_phase, ← KSpin.phase_add,
    neg_neg, add_comm]

theorem conj_smul (a : K) (b : KC) : conj (a • b) = a • conj b := by
  ext <;> simp

theorem pt_x (θ : K) (z : Duo) :
    rotPt false θ φ z = K.cos (θ/2) • z + K.sin (θ/2) • rotJ false φ z := by
  apply Prod.ext <;> apply asSpin_injective <;>
    simp only [rotPt, mixPt, Bool.false_eq_true, ↓reduceIte, asSpin_asReal,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, asSpin_add, asSpin_smul,
      rotJ, asSpin_neg, arm, asSpin_phase, mixB, smul_assoc]
  · rw [sub_eq_add_neg, smul_neg, conj_smul, KC.conj_phase, smul_assoc]
  · exact add_comm ..

theorem flipRight_rotJ (z : Duo) :
    flipRight (rotJ false (-φ) (flipRight z)) = rotJ true φ z := by
  simp [flipRight, rotJ, arm, flip_phase]

end

variable (d : Bool)

theorem pt (θ φ : K) (z : Duo) :
    rotPt d θ φ z = K.cos (θ/2) • z + K.sin (θ/2) • rotJ d φ z := by
  cases d
  · exact pt_x ..
  · change flipRight (rotPt false θ (-φ) (flipRight z)) = _
    have h := kOrth_flipRight.linear
    rw [pt_x, h.map_add, h.map_smul, h.map_smul, flipRight_flipRight, flipRight_rotJ]

theorem pt_add (θ τ φ : K) (z : Duo) :
    rotPt d (θ+τ) φ z = rotPt d θ φ (rotPt d τ φ z) := by
  have h := (kOrth_rotJ d φ).linear
  simp only [pt, add_div, K.cos_add, K.sin_add, h.map_add, h.map_smul, square_rotJ]
  module

theorem pt_zero (φ : K) (z : Duo) : rotPt d 0 φ z = z := by
  simp [pt]

theorem pt_adj (θ φ : K) (z w : Duo) :
    pairZ (rotPt d θ φ z) w = pairZ z (rotPt d (-θ) φ w) := by
  rw [pt, pt, pairZ_add_left, pairZ_add_right,
    pairZ_smul_left, pairZ_smul_right, pairZ_smul_left, pairZ_smul_right, neg_div,
    K.cos_neg, K.sin_neg, ← kOrth_rotJ d φ (rotJ ..) w, square_rotJ, pairZ_neg_left,
    mul_neg, neg_mul]

theorem pt_orth (θ φ : K) : KOrth (rotPt d θ φ) := by
  intro z w
  rw [pt_adj, ← pt_add, neg_add_cancel, pt_zero]

theorem pt_comm (θ φ τ ψ : K) (z : Duo) :
    rotPt false θ φ (rotPt true τ ψ z) = rotPt true τ ψ (rotPt false θ φ z) := by
  simp only [pt, (kOrth_rotJ _ _).linear.map_add, (kOrth_rotJ _ _).linear.map_smul, comm_rotJ]
  module

theorem kOrth_both (θ φ τ ψ : K) : KOrth (bothPt θ φ τ ψ) :=
  (pt_orth _ _ _).comp (pt_orth _ _ _)

/-! ## Inverting the midpoint map -/

section

variable (θ φ τ ψ : K)

def mid : Duo →ₗ[K] Duo :=
  (1/2 : K) • (LinearMap.id + (kOrth_both θ φ τ ψ).linear.mk')

theorem mid_apply (z : Duo) :
    mid θ φ τ ψ z = (1/2 : K) • (z + bothPt θ φ τ ψ z) := rfl

def mate : Duo →ₗ[K] Duo :=
  (1/2 : K) • ((pt_orth false (-θ) φ).linear.mk' + (pt_orth true (-τ) ψ).linear.mk')

theorem mate_apply (z : Duo) :
    mate θ φ τ ψ z = (1/2 : K) • (rotPt false (-θ) φ z + rotPt true (-τ) ψ z) := rfl

theorem both_mate (z : Duo) :
    bothPt θ φ τ ψ (mate θ φ τ ψ z) =
      (1/2 : K) • (rotPt true τ ψ z + rotPt false θ φ z) := by
  have h := (kOrth_both θ φ τ ψ).linear
  rw [mate_apply, h.map_smul, h.map_add]
  simp only [bothPt, Function.comp_apply]
  rw [← pt_add true, add_neg_cancel, pt_zero, ← pt_comm, ← pt_add, add_neg_cancel, pt_zero]

theorem mid_mate :
    (mid θ φ τ ψ).comp (mate θ φ τ ψ) = (cayDen θ τ / 2) • LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.comp_apply, mid_apply, both_mate, mate_apply]
  simp only [pt, neg_div, K.cos_neg, K.sin_neg, cayDen, LinearMap.smul_apply, LinearMap.id_apply]
  module

/-- Quarter turn on both legs. -/
def quarter (z : Duo) : Duo := (phase (K.pi/2) z.1, phase (K.pi/2) z.2)

theorem kOrth_quarter : KOrth quarter := by
  intro z w
  simp only [quarter, pairZ_prod, kOrth_phase _ _ _]

theorem quarter_x (z : Duo) :
    quarter (rotPt false θ φ z) = rotPt false θ φ (quarter z) := by
  simp only [pt, kOrth_quarter.linear.map_add, kOrth_quarter.linear.map_smul]
  congr 2
  simp only [quarter, rotJ, arm, Bool.false_eq_true, ↓reduceIte,
    (kOrth_phase _).linear.map_neg, ← KSpin.phase_add, add_comm]

theorem quarter_y (z : Duo) :
    quarter (rotPt true τ ψ z) = rotPt true (-τ) ψ (quarter z) := by
  have e : quarter (rotJ true ψ z) = -rotJ true ψ (quarter z) := by
    simp only [quarter, rotJ, arm, ↓reduceIte, flip_phase,
      (kOrth_phase _).linear.map_neg, ← KSpin.phase_add]
    rw [show K.pi/2 + ψ = K.pi + (ψ + -(K.pi/2)) by ring]
    simp only [KSpin.phase_add K.pi, phase_pi]
    rfl
  simp only [pt, kOrth_quarter.linear.map_add, kOrth_quarter.linear.map_smul,
    neg_div, K.cos_neg, K.sin_neg, e, neg_smul, smul_neg]

theorem quarter_mid (z : Duo) :
    quarter (mid θ φ τ ψ z) = rotPt false θ φ (mate θ φ τ ψ (quarter z)) := by
  have h := (pt_orth false θ φ).linear
  rw [mid_apply, kOrth_quarter.linear.map_smul, kOrth_quarter.linear.map_add,
    bothPt, Function.comp_apply, quarter_x, quarter_y, mate_apply, h.map_smul, h.map_add,
    ← pt_add, add_neg_cancel, pt_zero]

theorem abs_det_mid_eq :
    |LinearMap.det (mid θ φ τ ψ)| = |LinearMap.det (mate θ φ τ ψ)| := by
  let Q := kOrth_quarter.linear.mk'
  let X := (pt_orth false θ φ).linear.mk'
  have hQ : |LinearMap.det Q| = 1 := KOrth.abs_det kOrth_quarter
  have hX : |LinearMap.det X| = 1 := KOrth.abs_det (pt_orth false θ φ)
  have e : Q.comp (mid θ φ τ ψ) = X.comp ((mate θ φ τ ψ).comp Q) :=
    LinearMap.ext (quarter_mid θ φ τ ψ)
  have := congrArg (fun A => |LinearMap.det A|) e
  simpa only [LinearMap.det_comp, abs_mul, hQ, hX, one_mul, mul_one] using this

theorem abs_det_mate :
    |LinearMap.det (mate θ φ τ ψ)| = (cayDen θ τ / 2)^4 := by
  have hr : Module.finrank K Duo = 8 := by simp [Duo, Sp, Module.finrank_prod]
  have he : 0 ≤ (cayDen θ τ / 2)^4 := by positivity
  have := congrArg (fun A => |LinearMap.det A|) (mid_mate θ φ τ ψ)
  rw [← sq_eq_sq₀ (abs_nonneg _) he]
  simpa only [LinearMap.det_comp, abs_mul, abs_det_mid_eq, ← sq, LinearMap.det_smul,
    LinearMap.det_id, mul_one, hr, show (8 : ℕ) = 4 * 2 by rfl, pow_mul,
    abs_of_nonneg (sq_nonneg (_ : K))] using this

theorem cayley_inv (hne : cayDen θ τ ≠ 0) :
    ∃ e : Duo ≃ₗ[K] Duo, (∀ z, e (mid θ φ τ ψ z) = z) ∧
      |LinearMap.det e.toLinearMap| = cayJac θ τ ∧
      ∀ z, bothPt θ φ τ ψ (e z) - e z =
        (2 / cayDen θ τ) • (K.sin (θ/2) • rotJ false φ z + K.sin (τ/2) • rotJ true ψ z) := by
  have det := (abs_det_mid_eq θ φ τ ψ).trans (abs_det_mate ..)
  let E := (mid θ φ τ ψ).equivOfDetNeZero (by
    rw [← abs_ne_zero, det]
    exact pow_ne_zero _ (div_ne_zero hne two_ne_zero))
  refine ⟨E.symm, E.symm_apply_apply, ?_, ?_⟩
  · have det' : |LinearMap.det E.toLinearMap| = _ := det
    rw [LinearEquiv.det_coe_symm, abs_inv, det', ← inv_pow, inv_div, cayJac]
  intro z
  have a : E.symm z = (2 / cayDen θ τ) • mate θ φ τ ψ z := by
    apply E.injective
    rw [E.apply_symm_apply, map_smul]
    change z = _ • ((mid θ φ τ ψ).comp (mate θ φ τ ψ)) z
    rw [mid_mate, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
      div_mul_div_cancel₀ hne, div_self two_ne_zero, one_smul]
  rw [a, (kOrth_both θ φ τ ψ).linear.map_smul, ← smul_sub]
  congr 1
  rw [both_mate, mate_apply]
  simp only [pt, neg_div, K.cos_neg, K.sin_neg]
  module

end

/-- Phase in the Cayley symbol. -/
def cayArg (θ φ τ ψ : K) (v : Duo × Duo) : K :=
  4 / cayDen θ τ *
    (K.sin (θ/2) * rotMoment false φ (leg1 v) (leg2 v) +
     K.sin (τ/2) * rotMoment true ψ (leg1 v) (leg2 v))

theorem feather_cayFreq (θ φ τ ψ : K) (v : Duo × Duo) :
    feather (cayFreq θ φ τ ψ) (leg1 v) (leg2 v) = KC.phase (cayArg θ φ τ ψ v) := by
  simp only [feather, cayFreq, conj_smul, smul_mul_assoc, KC.add_re, KC.smul_re]
  simp only [cayArg, rotMoment, Bool.false_eq_true, ↓reduceIte]
  congr 1
  ring

theorem cayley_soft [PhaseTheory] {B S : Type} [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [Module KC B] [IsScalarTower K KC B] [UnitaryCart B] {a b : Duo → B}
    (ha : SoftZ a) (hb : SoftZ b) {θ τ : K} (hne : cayDen θ τ ≠ 0) (φ ψ : K) :
    kip2 b (fun z => a (bothPt θ φ τ ψ z)) =
      cayJac θ τ • ∫ᶻ v, feather (cayFreq θ φ τ ψ) (leg1 v) (leg2 v) * kwig a b v := by
  obtain ⟨e, inv, det, dif⟩ := cayley_inv θ φ τ ψ hne
  have h := SoftZ.kip2_comp_affine ha hb (.const 1) (bothPt θ φ τ ψ) e 0
    (fun q => by rw [sub_zero]; exact inv q)
  have dp (v : Duo × Duo) :
      pairZ v.2 (bothPt θ φ τ ψ (e v.1) - e v.1) = cayArg θ φ τ ψ v := by
    rw [dif, pairZ_comm, pairZ_smul_left, pairZ_add_left, pairZ_smul_left,
      pairZ_smul_left, pair_rotJ _ _ v, pair_rotJ _ _ v, cayArg]
    ring
  simp_rw [feather_cayFreq]
  simpa only [one_smul, one_mul, det, sub_zero, dp] using h

/-! ## Differentiating the symbol -/

section

variable [IntegrationTheory] [ArcTheory]

/-- Differentiation through an integral on a uniform disc. -/
theorem dif_integral_disc {α R : Type} [Reps α R] {μ : MeasureZ α}
    [μ.Local] [μ.Exhaust] {f : K → α → KC} {g : α → KC} {p : ℝ} {v : K}
    (hf : ∀ x ∈ μ.set, Hol (fun t => f t x) (disc p 0))
    (hi : ∀ t ∈ disc p 0, IntegrableZ (f t) μ)
    (hg : ∀ x ∈ μ.set, HasDifZ (fun t => f t x) 0 v (g x)) :
    HasDifZ (fun t => integralZ μ (f t)) 0 v (integralZ μ g) := by
  have h : HolAt (fun t => integralZ μ (f t)) 0 := ⟨p, hol_integralZ hf hi⟩
  have e := iter_integral_disc hf hi 1 (fun _ => v)
  simp only [iterZ_succ, iterZ_zero] at e
  rw [← integralZ_congr (fun x hx => (hg x hx).difZ), ← e]
  exact h.hasDifZ _

variable [GenericTheory] [ElemTheory]

/-- Characteristic function, differentiated along a curve through the origin. -/
theorem dif_characteristic {α R : Type} [Reps α R] {μ : MeasureZ α}
    [μ.Local] [μ.Exhaust] {w : α → KC}
    {A S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A S]
    [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {m : α → A} {c : K → A} {v : A}
    (hw : IntegrableZ w μ) (hm : LiftsOn m μ.set)
    (hc : HolAt c 0) (hc0 : c 0 = 0) (hd : HasDifZ c 0 1 v) :
    HasDifZ (fun t => ∫ᶻ z, KC.phase (pairZ (m z) (c t)) * w z ∂μ) 0 1
      (KC.I * ∫ᶻ z, pairZ (m z) v • w z ∂μ) := by
  obtain ⟨s, hs, sub, supp⟩ := hw.support
  obtain ⟨p,hp⟩ := (hs.image (hm.mono sub)).exists_price
  obtain ⟨q,hq⟩ := hc.contAtZ (-p)
  obtain ⟨r,hr⟩ := hc
  let a := max q r
  rw [← integralZ_const_mul_c]
  refine dif_integral_disc (p := a) ?_ ?_ ?_
  · intro z hz
    by_cases e : w z = 0
    · simp only [e, mul_zero]; exact .const 0
    have pm := hp _ ⟨z, supp z hz e, rfl⟩
    intro b hb mb
    have h : Arc (fun t => c (b t)) :=
      hr.arc hb fun _ ht => (mem_disc.mp (mb ht)).mono (le_max_right ..)
    refine Arc.mul (Arc.phase ?_ ?_) (.const _)
    · simpa only [kDual_apply] using h.linear (kDual (m z))
    · have k (t) (ht : t ∈ delta) : Price 0 (pairZ (m z) (c (b t))) := by
        have h₁ := mem_disc.mp (hq ((mem_disc.mp (mb ht)).mono (le_max_left ..)))
        rw [hc0, sub_zero] at h₁
        simpa using pm.pairZ h₁.price
      exact fun _ ht => (k _ ht).sub (k _ zero_mem_delta)
  · intro t _
    refine hw.mul_left (LiftsOn.phase ?_)
    simpa only [kDual_apply, pairZ_comm (c t)] using hm.linear (kDual (c t))
  · intro z hz
    have h := (hd.linear (kDual (m z))).phase.mul (.const (w z))
    simpa [kDual_apply, hc0, mul_assoc, Algebra.smul_def] using h

end

/-- Moment in position-pair phase-space coordinates. -/
def moment (φ : K) (v : Duo × Duo) : K :=
  rotMoment d φ (leg1 v) (leg2 v)

theorem moment_eq (φ : K) (v : Duo × Duo) :
    moment d φ v = (1/2) * pairZ (rotJ d φ v.1) v.2 := by
  rw [moment, pair_rotJ _ _ v]; ring

theorem lifts_moment (φ : K) : Lifts (moment d φ) := by
  have h : Lifts (fun v : Duo × Duo => rotJ d φ v.1) :=
    LiftsOn.id.fst.linear (kOrth_rotJ d φ).linear.mk'
  have k := (LiftsOn.const (1/2 : K)).mul (h.bilinear LiftsOn.id.snd kDual.toLinearMap)
  simp only [LinearEquiv.coe_coe, kDual_apply, ← moment_eq] at k
  exact k

section

variable [ElemTheory]

theorem hol_sin (x : K) : Hol K.sin (disc 0 x) :=
  fun _ h k => h.sin fun _ ht =>
    ((mem_disc.mp (k ht)).sub_trans (mem_disc.mp (k zero_mem_delta)).sub_symm).price

theorem hol_cos (x : K) : Hol K.cos (disc 0 x) :=
  fun _ h k => h.cos fun _ ht =>
    ((mem_disc.mp (k ht)).sub_trans (mem_disc.mp (k zero_mem_delta)).sub_symm).price

variable [ArcTheory]

theorem dif_cayley [GenericTheory] [IntegrationTheory] [PhaseTheory]
    {a b : Twin} (ha : SoftZ a) (hb : SoftZ b) (θ φ τ ψ : K) :
    HasDifZ (fun s => kip2 b (rotBos true (s*τ) ψ (rotBos false (s*θ) φ a))) 0 1
      (KC.I * ∫ᶻ v, (θ * rotMoment false φ (leg1 v) (leg2 v) +
                       τ * rotMoment true ψ (leg1 v) (leg2 v)) • kwig a b v) := by
  let D (s : K) := cayDen (s*θ) (s*τ)
  let F (x s : K) := (4 / D s) * K.sin (s*x/2)
  have D0 : D 0 = 2 := by norm_num [D, cayDen]
  have ne : D 0 ≠ 0 := D0.symm ▸ two_ne_zero
  have h (x : K) : HolAt (fun s => s*x/2) 0 :=
    (HolAt.id.mul (.const _)).div (.const _) two_ne_zero
  have g (x : K) : HasDifZ (fun s => s*x/2) 0 1 (x/2) := by
    simp only [div_eq_mul_inv]
    simpa using ((HasDifZ.id (x := (0 : K)) (v := 1)).mul (.const x)).mul (.const (2⁻¹))
  have hD : HolAt D 0 :=
    (HolAt.comp ⟨_, hol_cos _⟩ (h θ)).add (HolAt.comp ⟨_, hol_cos _⟩ (h τ))
  have dD : HasDifZ D 0 1 0 := by simpa [D, cayDen] using (g θ).cos.add (g τ).cos
  have hF (x) : HolAt (F x) 0 :=
    ((HolAt.const 4).div hD ne).mul (HolAt.comp ⟨_, hol_sin _⟩ (h x))
  have dQ (a : K) : HasDifZ (fun s => a / D s) 0 1 0 := by
    have c : HasDifZ (fun _ : K => a) 0 1 0 := .const a
    simpa using c.div dD ne
  have dF (x) : HasDifZ (F x) 0 1 x := by
    have d := (dQ 4).mul (g x).sin
    simpa [D0, show (4 / 2 : K) * (x/2) = x by ring] using d
  have dj : HasDifZ (fun s => (2 / D s)^4) 0 1 0 := by
    simpa using (dQ 2).pow 4
  let M v := (moment false φ v, moment true ψ v)
  have l : Lifts M := (lifts_moment ..).pair (lifts_moment ..)
  have c := dif_characteristic (ha.kwig hb).integrableZ l ((hF θ).pair (hF τ))
    (by simp [F]) ((dF θ).pair (dF τ))
  have arg (x y : K) (v) : pairZ (M v) (x,y) = x * moment false φ v + y * moment true ψ v := by
    rw [pairZ_comm, pairZ_prod]; simp [M]
  have arg' (s) (v) :
      pairZ (M v) (F θ s, F τ s) = cayArg (s*θ) φ (s*τ) ψ v := by
    rw [arg, cayArg, mul_add, ← mul_assoc, ← mul_assoc _ (K.sin _)]
    rfl
  simp_rw [arg', arg] at c
  have cc := dj.smul c
  rw [zero_smul, zero_add, D0, div_self two_ne_zero, one_pow, one_smul] at cc
  refine cc.congr ?_
  obtain ⟨p,hp⟩ := hD.contAtZ 0
  refine Filter.eventually_of_mem
    (show disc p 0 ∈ nhdsZ (0 : K) by rw [mem_nhdsZ]; exact .disc ..) fun s hs => ?_
  have nz : D s ≠ 0 := by
    intro e
    have high := (mem_disc.mp (hp hs)).sub_symm
    rw [e, sub_zero, D0] at high
    have low : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
    exact low high
  have c := cayley_soft ha hb (show cayDen _ _ ≠ 0 from nz) φ ψ
  simp_rw [feather_cayFreq] at c
  exact c.symm

end

/-! ## Regularity and action on packets -/

section

variable {X R : Type} [Reps X R] {s : Set X}

theorem arm_lifts {φ : X → K} {z : X → Sp}
    (hφ : LiftsOn φ s) (hz : LiftsOn z s) :
    LiftsOn (fun t => arm d (φ t) (z t)) s := by
  have k : LiftsOn (fun t => if d then KSpin.flip (z t) else z t) s := by
    cases d
    · exact hz
    · exact hz.linear kOrth_flip.linear.mk'
  exact (hφ.phase.smul (k.linear spinEquiv.toLinearMap)).linear spinEquiv.symm.toLinearMap

theorem pt_lifts {θ φ : X → K} {z : X → Duo}
    (hθ : LiftsOn θ s) (hφ : LiftsOn φ s) (hz : LiftsOn z s) :
    LiftsOn (fun t => rotPt d (θ t) (φ t) (z t)) s := by
  simp only [pt, rotJ, div_eq_mul_inv]
  have f := hθ.mul (.const 2⁻¹)
  refine (f.cos.smul hz).add (f.sin.smul ((arm_lifts d ?_ hz.snd).neg.pair
    (arm_lifts d hφ hz.fst)))
  cases d
  · exact hφ.neg
  · exact hφ

end

section

variable [ElemTheory]

theorem arm_arc {φ : K → K} {z : K → Sp} (hφ : Arc φ) (hz : Arc z)
    (dφ : ∀ t ∈ delta, Price 0 (φ t - φ 0)) :
    Arc (fun t => arm d (φ t) (z t)) := by
  have k : Arc (fun t => if d then KSpin.flip (z t) else z t) := by
    cases d
    · exact hz
    · exact hz.linear kOrth_flip.linear.mk'
  have i : Arc (fun t => KC.phase (φ t) • asSpin (if d then KSpin.flip (z t) else z t)) :=
    fun j => (hφ.phase dφ).mul ((k.linear spinEquiv.toLinearMap) j)
  exact i.linear spinEquiv.symm.toLinearMap

theorem pt_arc {θ φ : K → K} {z : K → Duo} (hθ : Arc θ) (hφ : Arc φ) (hz : Arc z)
    (dθ : ∀ t ∈ delta, Price 0 (θ t - θ 0))
    (dφ : ∀ t ∈ delta, Price 0 (φ t - φ 0)) :
    Arc (fun t => rotPt d (θ t) (φ t) (z t)) := by
  simp only [pt, rotJ, div_eq_mul_inv]
  have f := hθ.mul (.const 2⁻¹)
  have k (t) (ht : t ∈ delta) : Price 0 (θ t * 2⁻¹ - θ 0 * 2⁻¹) := by
    have p : Price 0 (2⁻¹ : K) := Price.one.of_abs_le (by norm_num)
    rw [← sub_mul]
    simpa using (dθ t ht).mul p
  refine ((f.cos k).smul hz).add ((f.sin k).smul (Arc.pair ?_ (arm_arc d hφ hz.fst dφ)))
  cases d
  · refine (arm_arc false hφ.neg hz.snd (fun t ht => ?_)).neg
    simpa only [neg_sub_neg, neg_sub] using (dφ t ht).neg
  · exact (arm_arc true hφ hz.snd dφ).neg

theorem pt_hol (θ φ : K) :
    Hol (fun z : (K × K) × Duo => rotPt d z.1.1 z.1.2 z.2)
      (disc 0 (θ,φ) ×ˢ Set.univ) := by
  intro a ha ma
  have p (t) (ht : t ∈ delta) :=
    ((mem_disc.mp (ma ht).1).sub_trans (mem_disc.mp (ma zero_mem_delta).1).sub_symm).price
  exact pt_arc d ha.fst.fst ha.fst.snd ha.snd
    (fun t ht => (p t ht).fst) (fun t ht => (p t ht).snd)

variable [ArcTheory]

theorem pt_high {θ φ θ' φ' : K} {z : Duo} {p : ℝ} (hp : 0 ≤ p) (pz : Price (-p) z)
    (dθ : High (2*p) (θ - θ')) (dφ : High (2*p) (φ - φ')) :
    High p (rotPt d θ φ z - rotPt d θ' φ' z) := by
  have h : Hol (fun w : K × K => rotPt d w.1 w.2 z) (disc 0 (θ', φ')) := by
    intro w a m
    have e := (pt_hol d θ' φ').arc (a.pair (.const z)) (fun _ ht => ⟨m ht,trivial⟩)
    exact e
  have m : (θ,φ) ∈ disc 0 (θ',φ') := (dθ.pair dφ).mono (by positivity)
  simpa [show -p + 2*p = p by ring] using h.high_sub_disc
    (fun _ _ => (pt_orth _ _ _).price_iff.mpr pz) m mem_disc_self (dθ.pair dφ)

theorem bos [IntegrationTheory] [LinChangeTheory] :
    RotorSmooth (rotBos d) where
  linear _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  zero φ a := by funext z; simp [rotBos, pt_zero]
  soft ha θ φ := (pt_orth d θ φ).soft_comp ha
  band ha θ φ := (pt_orth d θ φ).band_comp ha
  price_norm ha hn θ φ := by
    have e := (pt_orth d θ φ).knorm2_comp ha
    exact show Price _ (knorm2 (_ ∘ _)) from e.symm ▸ hn
  kip {a b} ha hb θ φ := by
    have e := (pt_orth d θ φ).kip2_comp ((pt_orth d (-θ) φ).soft_comp hb) ha
    have t : (b ∘ rotPt d (-θ) φ) ∘ rotPt d θ φ = b := by
      funext z
      simp only [Function.comp_apply, ← pt_add, neg_add_cancel, pt_zero]
    rw [t] at e
    exact e
  lifts ha hθ hφ := by
    exact ha.comp (LiftsOn.id.fst.pair (pt_lifts d
      (hθ.comp LiftsOn.id.fst (fun _ => id))
      (hφ.comp LiftsOn.id.fst (fun _ => id))
      LiftsOn.id.snd)) (fun _ => id)
  arc {p} hp {a θ φ} ba dθ dφ ha hθ hφ := by
    intro z
    let w t := rotPt d (θ t) (φ t) z
    change Arc (fun t => a t (w t))
    by_cases pz : Price (-p) z
    · have e : 0 ≤ 2*p := by positivity
      have hw : Arc w := pt_arc d hθ hφ (.const z)
        (fun t ht => ((dθ t ht).mono e).price) (fun t ht => ((dφ t ht).mono e).price)
      have m : Set.MapsTo w delta (disc p (w 0)) :=
        fun t ht => pt_high d hp pz (dθ t ht) (dφ t ht)
      exact arc_diag (fun t u => a t (w u))
        (fun t ht => ((ba t ht).hol _).arc hw m) (fun _ _ => ha _)
    refine (Arc.const 0).congr (fun t ht => ?_)
    symm
    by_contra ne
    exact pz ((pt_orth d (θ t) (φ t)).price_iff.mp ((ba t ht).support _ ne))

end

/-- Pointwise relative prices pass to the L² norm. -/
theorem price_knorm2_of_pointwise [KIPTheory]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {C T : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]
    {f : A → B} {g : A → C} {m n : ℝ}
    (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ)
    (p : ∀ x r, Price r (f x) → Price (r+n) (g x))
    (pf : Price m (knorm2 f)) :
    Price (m+n) (knorm2 g) := by
  refine Price.close fun q hq => ?_
  let c := mon (q-m)
  have pc : Price q (knorm2 (c • f)) := by
    rw [knorm2_smulK, abs_of_pos (mon_pos _)]
    simpa using (Price.mon (q-m)).mul pf
  refine pc.of_le (knorm2_nonneg _) (hg.knorm2_mono (hf.const_smul c) (fun x => ?_))
  rw [Pi.smul_apply, knorm_smulK, abs_of_pos (mon_pos _)]
  by_cases e : knorm (f x) = 0
  · rw [e, mul_zero]
    refine le_of_eq (zero_of_price fun r => ?_)
    have h := p x (r-n) (price_knorm_iff.mp (e.symm ▸ Price.zero))
    simpa using h.knorm
  obtain ⟨r,hr⟩ := exists_exact e
  have h : High (q-m+r) (knorm (g x)) :=
    (p x _ (price_knorm_iff.mp hr.price)).knorm.high (by linarith)
  have k := h.abs_lt ((ExactPrice.mon _).mul hr).low
  rw [abs_of_nonneg (knorm_nonneg _), abs_of_nonneg (mul_nonneg (mon_pos _).le
    (knorm_nonneg _))] at k
  exact k.le

/-! ## Fiber motion

The two compression blocks have disjoint support. A useful convention:
the phase of the off-diagonal entry, for either rotation, depends
only on the second helicity index.
-/

/-- Which block? -/
def block (i j : Fin 2) : Bool := decide (i = j)

/-- Off-diagonal fiber entry (row convention). -/
def off (θ φ : K) (j : Fin 2) : KC :=
  mixB θ (if j = 0 then -φ else φ) ^ 8

def weight (θ : K) : K := K.cos (θ/2)^8

theorem conj_mixB (θ φ : K) : conj (mixB θ φ) = mixB θ (-φ) := by
  rw [mixB, conj_smul, KC.conj_phase]; rfl

theorem conj_off (θ φ : K) (j : Fin 2) : conj (off θ φ j) = off θ φ j.rev := by
  rw [off, map_pow, conj_mixB]
  fin_cases j
  · change mixB θ (- -φ) ^ 8 = mixB θ φ ^ 8
    rw [neg_neg]
  · rfl

theorem hel (θ φ : K) (v : HH) (i j : Fin 2) :
    rotHel d θ φ v i j =
      if block i j = d then weight θ • v i j + off θ φ j * v i.rev j.rev
      else v i j := by
  cases d <;>
    simp only [rotHel, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
      mixHel, map_pow, conj_mixB, neg_neg] <;>
    fin_cases i <;> fin_cases j <;> rfl

omit [Zoom] in
theorem block_rev (i j : Fin 2) : block i.rev j.rev = block i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem hel_comm (θ φ τ ψ : K) (v : HH) :
    rotHel false θ φ (rotHel true τ ψ v) = rotHel true τ ψ (rotHel false θ φ v) := by
  funext i j
  simp only [hel, block_rev]
  cases block i j <;> rfl

theorem hel_zero (φ : K) (v : HH) : rotHel d 0 φ v = v := by
  funext i j
  simp [hel, weight, off, mixB]

theorem hel_neg (θ φ : K) (v : HH) : rotHel d (-θ) φ v = rotHel d θ φ v := by
  funext i j
  simp only [hel, weight, off, mixB, neg_div, K.cos_neg, K.sin_neg, neg_smul]
  rw [Even.neg_pow (by decide : Even 8)]

theorem hel_linear (θ φ : K) : IsLinearMap KC (rotHel d θ φ) where
  map_add x y := by
    funext i j
    simp only [Pi.add_apply, hel]
    split
    · rw [smul_add, mul_add]; exact add_add_add_comm ..
    · rfl
  map_smul c x := by
    funext i j
    simp only [Pi.smul_apply, hel]
    split
    · rw [smul_add, smul_comm, mul_smul_comm]
    · rfl

theorem hel_kip (θ φ : K) (x y : HH) : kip x (rotHel d θ φ y) = kip (rotHel d θ φ x) y := by
  let f i j := kip (x i j) (rotHel d θ φ y i j) - kip (rotHel d θ φ x i j) (y i j)
  have h (i j : Fin 2) : f i.rev j.rev = -f i j := by
    simp only [f, hel, block_rev, Fin.rev_rev]
    split
    · simp only [kip_kc, map_add, conj_smul, map_mul, conj_off, Fin.rev_rev]
      simp only [Algebra.smul_def]; ring
    · simp
  rw [← sub_eq_zero]
  simp only [kip_pi, ← Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_two]
  change f 0 0 + f 0 1 + (f (Fin.rev 0) (Fin.rev 1) + f (Fin.rev 0) (Fin.rev 0)) = 0
  rw [h, h]
  abel

theorem price_weight_sub {p : ℝ} {θ : K} (h : Price p (K.sin (θ/2))) :
    Price (2*p) (weight θ - 1) := by
  have step {x : K} (p0 : Price 0 x) (p1 : Price (2*p) (x-1)) :
      Price (2*p) (x^2-1) := by
    rw [show x^2-1 = (x-1)*(x+1) by ring]
    simpa using p1.mul (p0.add .one)
  let c := K.cos (θ/2)
  have k (n) : Price 0 (c^n) := by simpa using (Price.cos (θ/2)).pow n
  have w : Price (2*p) (c^2-1) := by
    rw [← K.sin_sq_add_cos_sq (θ/2), add_comm, ← sub_sub, sub_self]
    simpa using (h.pow 2).neg
  have w4 := step (k _) w
  rw [← pow_mul] at w4
  have w8 := step (k _) w4
  rw [← pow_mul] at w8
  exact w8

theorem price_off {p : ℝ} {θ : K} (h : Price p (K.sin (θ/2))) (φ : K) (j : Fin 2) :
    Price (8*p) (off θ φ j) := by
  unfold off mixB
  simpa using (h.smul (.phase (if j = 0 then -φ else φ))).pow 8

theorem hel_price_sub {p m : ℝ} {θ : K} {v : HH}
    (h : Price p (K.sin (θ/2))) (hv : Price m v) (φ : K) :
    Price (m+2*p) (rotHel d θ φ v - v) := by
  intro i j
  have e : Price (2*p) (off θ φ j) := by
    rcases le_total p 0 with k|k
    · exact (price_off (.sin _) φ j).mono (by linarith)
    · exact (price_off h φ j).mono (by linarith)
  rw [Pi.sub_apply, Pi.sub_apply, hel, add_comm m]
  split
  · rw [add_sub_right_comm]
    simpa only [sub_smul, one_smul] using
      ((price_weight_sub h).smul (hv i j)).add (e.mul (hv i.rev j.rev))
  · rw [sub_self]
    exact Price.zero

theorem hel_price {m : ℝ} {v : HH} (hv : Price m v) (θ φ : K) :
    Price m (rotHel d θ φ v) := by
  have h := hel_price_sub d (.sin (θ/2)) hv φ
  rw [mul_zero, add_zero] at h
  simpa using h.add hv

theorem hel_lifts {X R : Type} [Reps X R] {s : Set X} {θ φ : X → K} {v : X → HH}
    (hθ : LiftsOn θ s) (hφ : LiftsOn φ s) (hv : LiftsOn v s) :
    LiftsOn (fun t => rotHel d (θ t) (φ t) (v t)) s := by
  refine LiftsOn.pi fun i => LiftsOn.pi fun j => ?_
  simp only [hel, weight, off, mixB, div_eq_mul_inv]
  have c := hθ.mul (.const 2⁻¹)
  by_cases h : block i j = d
  · simp only [ite_eq_left h]
    have p : LiftsOn (fun t => if j = 0 then -φ t else φ t) s := by
      by_cases e : j = 0
      · simpa only [ite_eq_left e] using hφ.neg
      · simpa only [ite_eq_right e] using hφ
    exact ((c.cos.pow _).smul ((hv.apply i).apply j)).add
      (((c.sin.smul p.phase).pow _).mul ((hv.apply _).apply _))
  · simpa only [ite_eq_right h] using (hv.apply i).apply j

section

variable [ElemTheory]

theorem hel_arc {θ φ : K → K} {v : K → HH} (hθ : Arc θ) (hφ : Arc φ) (hv : Arc v)
    (dθ : ∀ t ∈ delta, Price 0 (θ t - θ 0))
    (dφ : ∀ t ∈ delta, Price 0 (φ t - φ 0)) :
    Arc (fun t => rotHel d (θ t) (φ t) (v t)) := by
  intro i j
  simp only [hel, weight, off, mixB, div_eq_mul_inv]
  by_cases h : block i j = d
  · simp only [ite_eq_left h]
    have p : Arc (fun t => KC.phase (if j = 0 then -φ t else φ t)) := by
      by_cases e : j = 0
      · simp only [ite_eq_left e]
        exact hφ.neg.phase (fun t ht => by simpa only [neg_sub_neg, neg_sub] using (dφ t ht).neg)
      · simpa only [ite_eq_right e] using hφ.phase dφ
    have c := hθ.mul (.const 2⁻¹)
    have k (t) (ht : t ∈ delta) : Price 0 (θ t * 2⁻¹ - θ 0 * 2⁻¹) := by
      rw [← sub_mul]
      simpa using (dθ t ht).mul (Price.one.of_abs_le (by norm_num) : Price 0 (2⁻¹ : K))
    exact (((c.cos k).pow _).smul (hv i j)).add ((((c.sin k).smul p).pow _).mul (hv _ _))
  · simpa only [ite_eq_right h] using hv i j

theorem hel_hol (θ φ : K) :
    Hol (fun z : (K × K) × HH => rotHel d z.1.1 z.1.2 z.2)
      (disc 0 (θ,φ) ×ˢ Set.univ) := by
  intro a ha ma
  have p (t) (ht : t ∈ delta) :=
    ((mem_disc.mp (ma ht).1).sub_trans (mem_disc.mp (ma zero_mem_delta).1).sub_symm).price
  exact hel_arc d ha.fst.fst ha.fst.snd ha.snd
    (fun t ht => (p t ht).fst) (fun t ht => (p t ht).snd)

end

/-! ## Compressed rotor -/

def helMap (θ φ : K) : HH →ₗ[K] HH :=
  (hel_linear d θ φ).mk'.restrictScalars K

theorem rot_band {a : Twin} {p : ℝ} (ha : Band p a) (θ φ : K) :
    Band p (rot d θ φ a) :=
  ((pt_orth d θ φ).band_comp ha).linear (helMap d θ φ)

theorem rot_soft {a : Twin} (ha : SoftZ a) (θ φ : K) : SoftZ (rot d θ φ a) :=
  let ⟨_,h⟩ := ha
  (rot_band d h θ φ).softZ

section

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]

theorem compressed : RotorSmooth (rot d) where
  linear θ φ := ⟨fun _ _ => funext (fun _ => (hel_linear d θ φ).map_add _ _),
    fun _ _ => funext (fun _ => (hel_linear d θ φ).map_smul _ _)⟩
  zero φ a := by
    funext z
    rw [rot, hel_zero, (bos d).zero]
  soft ha := rot_soft d ha
  band ha := rot_band d ha
  kip {a b} ha hb θ φ := by
    let b' z := rotHel d (-θ) φ (b z)
    have k : SoftZ b' := hb.linear (helMap d (-θ) φ)
    refine Eq.trans ?_ ((bos d).kip ha k θ φ)
    simp only [kip2, rot, b', hel_neg, hel_kip]
  price_norm {a m} ha hn θ φ := by
    rw [← add_zero m]
    refine price_knorm2_of_pointwise ((bos d).soft ha θ φ).integrableZ
      (rot_soft d ha θ φ).integrableZ ?_ ((bos d).price_norm ha hn θ φ)
    intro z r p
    rw [add_zero]
    exact hel_price d p θ φ
  lifts ha hθ hφ :=
    hel_lifts d (hθ.comp LiftsOn.id.fst (fun _ => id))
      (hφ.comp LiftsOn.id.fst (fun _ => id)) ((bos d).lifts ha hθ hφ)
  arc {p} hp {_ _ _} ba dθ dφ ha hθ hφ := fun z =>
    have h : 0 ≤ 2*p := by positivity
    hel_arc d hθ hφ ((bos d).arc hp ba dθ dφ ha hθ hφ z)
      (fun t ht => ((dθ t ht).mono h).price) (fun t ht => ((dφ t ht).mono h).price)

theorem laws [PhaseTheory] [GenericTheory] : RotationLaws where
  kOrth_arm := kOrth_arm
  kOrth_rotJ := kOrth_rotJ
  square_rotJ := square_rotJ
  pair_rotJ := pair_rotJ
  pt := pt
  pt_add := pt_add
  pt_orth := pt_orth
  pt_comm := pt_comm
  pt_lifts d := pt_lifts d LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd
  pt_hol d := pt_hol d
  hel_lifts d := hel_lifts d LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd
  hel_hol d := hel_hol d
  hel_linear := hel_linear
  bos d := bos d
  compressed d := compressed d
  bos_add d θ τ φ a := by
    funext z
    rw [add_comm]
    simp only [rotBos, pt_add]
  bos_comm _ _ _ _ _ := by
    funext z
    simp only [rotBos, pt_comm]
  comm _ _ _ _ _ := by
    funext z
    simp only [rot, rotBos, pt_comm, hel_comm]
  both _ _ _ _ _ := rfl
  price_sub {_} ha {p _} hn d {θ} hθ φ := by
    have s := (bos d).soft ha θ φ
    refine price_knorm2_of_pointwise s.integrableZ ((rot_soft d ha θ φ).sub s).integrableZ ?_
      ((bos d).price_norm ha hn θ φ)
    have k : Price p (θ/2 - 0) := by
      have inv : Price 0 (2⁻¹ : K) := Price.one.of_abs_le (by norm_num)
      simpa [div_eq_mul_inv] using hθ.mul inv
    have e := k.sin_sub
    rw [K.sin_zero, sub_zero] at e
    exact fun _ _ h => hel_price_sub d e h φ
  cayley {_ _} ha hb {_ _} hne φ ψ := cayley_soft ha hb hne φ ψ
  dif_cayley ha hb := dif_cayley ha hb

end

/-! ## Symmetries -/

theorem mixB_neg (θ φ : K) : mixB θ (-φ) = conj (mixB θ φ) := (conj_mixB θ φ).symm

theorem rot_congr {θ θ' φ φ' : K} (hc : K.cos (θ/2) = K.cos (θ'/2))
    (hb : mixB θ φ = mixB θ' φ') :
    rot d θ φ = rot d θ' φ' := by
  funext a z
  simp only [rot, rotBos, rotHel, rotPt]
  have h₁ : mixPt θ φ = mixPt θ' φ' := by funext y; simp only [mixPt, hc, hb]
  have h₂ : mixHel θ φ = mixHel θ' φ' := by funext v; simp only [mixHel, hc, hb]
  have h₃ : mixPt θ (-φ) = mixPt θ' (-φ') := by funext y; simp only [mixPt, mixB_neg, hc, hb]
  have h₄ : mixHel θ (-φ) = mixHel θ' (-φ') := by funext v; simp only [mixHel, mixB_neg, hc, hb]
  rw [h₁, h₂, h₃, h₄]

theorem rot_angle (θ : K) : PeriodicAngle (rot d θ) := by
  intro φ k hk
  exact rot_congr d rfl (by rw [mixB, PeriodicAngle.phase _ hk, mixB])

theorem rot_pi (θ φ : K) : rot d θ (φ + K.pi) = rot d (-θ) φ :=
  rot_congr d (by rw [neg_div, K.cos_neg])
    (by simp [mixB, KC.phase_add, neg_div])

/-- Azimuth after swapping. -/
def other (φ : K) := if d then φ else -φ

theorem pt_swap (θ φ : K) (z : Duo) :
    (rotPt d θ φ z).swap = rotPt d (-θ) (other d φ) z.swap := by
  apply Prod.ext <;>
    simp [pt, rotJ, neg_div, other]
  cases d <;> simp

theorem hel_swap (θ φ : K) (v : HH) :
    rotHel d θ φ (Function.swap v) = Function.swap (rotHel d (-θ) (other d φ) v) := by
  rw [hel_neg]
  funext i j
  simp only [Function.swap, hel]
  rw [show block j i = block i j by simp [block, eq_comm]]
  split
  · rename_i h
    rw [← h]
    have k : off θ (other (block i j) φ) i = off θ φ j := by
      fin_cases i <;> fin_cases j <;> simp [other, block, off]
    rw [k]
  · rfl

theorem rot_twSwap (θ φ : K) (a : Twin) :
    rot d θ φ (twSwap a) = twSwap (rot d (-θ) (other d φ) a) := by
  funext z
  change rotHel d θ φ (Function.swap (a (rotPt d θ φ z).swap)) = _
  rw [pt_swap, hel_swap]
  rfl

theorem flipHel_flipHel (v : HH) : flipHel (flipHel v) = v := by
  funext i j; simp [flipHel]

theorem rot_reflect (θ φ : K) (a : Twin) :
    rot d θ φ (mirRight a) = mirRight (rot (!d) θ (-φ) a) := by
  funext z
  cases d <;>
    simp only [rot, rotBos, rotHel, rotPt, mirRight, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
      flipRight_flipRight, flipHel_flipHel, neg_neg]

theorem kOrth_swap : KOrth (@Prod.swap Sp Sp) := by
  intro z w
  rw [pairZ_prod, pairZ_prod]
  exact add_comm ..

section

variable {a b : Twin}

theorem band_twSwap {p : ℝ} (ha : Band p a) : Band p (twSwap a) :=
  PhaseBand.pi fun i => PhaseBand.pi fun j => ((kOrth_swap.band_comp ha).apply j).apply i

theorem soft_twSwap (ha : SoftZ a) : SoftZ (twSwap a) :=
  let ⟨_,h⟩ := ha
  (band_twSwap h).softZ

variable [IntegrationTheory] [LinChangeTheory]

theorem kip2_twSwap (ha : SoftZ a) (hb : SoftZ b) :
    kip2 (twSwap a) (twSwap b) = kip2 a b := by
  rw [← kOrth_swap.kip2_comp ha hb]
  simp only [kip2_pi]
  rw [Finset.sum_comm]
  rfl

theorem kip2_mirRight (ha : SoftZ a) (hb : SoftZ b) :
    kip2 (mirRight a) (mirRight b) = kip2 a b := by
  rw [← kOrth_flipRight.kip2_comp ha hb, kip2_pi, kip2_pi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kip2_pi, kip2_pi, Fin.sum_univ_two, Fin.sum_univ_two]
  exact add_comm ..

end

/-! ## Azimuthal averaging -/

/-- Average rotor along one circle. -/
def avgRot (θ : K) (a : Twin) : Twin :=
  fun z => ∫ᶻ φ, rot d θ φ a z ∂circleZ

theorem mixAvg_eq (a : Twin) (θ : K) : mixAvg a θ = avgRot false θ a := by
  funext z
  rw [avgRot, circleZ_eq_boxZ]; rfl

section

variable {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite] {s : Set X}
variable {p : ℝ} {f : X → Twin} {a : Twin}

theorem lift_const (ha : SoftZ a) : LiftPacket (fun _ => a) s := LiftsOn.id.snd.post ha.lifts

theorem lift_at (hf : LiftPacket f s) (z : Duo) : LiftsOn (fun t => f t z) s :=
  hf.comp (LiftsOn.id.pair (.const z)) (fun _ => id)

theorem lift_pull {Y S : Type} [Reps Y S] {s' : Set Y} {φ : Y → X}
    (hf : LiftPacket f s) (hφ : LiftsOn φ s') (m : Set.MapsTo φ s' s) :
    LiftPacket (fun t => f (φ t)) s' :=
  hf.comp ((hφ.comp LiftsOn.id.fst (fun _ => id)).pair LiftsOn.id.snd) (fun _ h => m h)

theorem lift_pairing [KIPTheory] (ha : SoftZ a) (hf : LiftPacket f s) :
    LiftsOn (fun t => kip2 a (f t)) s := by
  obtain ⟨_,h⟩ := ha
  exact liftsOn_kip2 (LiftsOn.id.snd.post h.lifts) (hf.mono (fun _ h => h.1))
    (fun _ _ z nz _ => h.support z nz)

theorem band_integral [GenericTheory] [IntegrationTheory] (bf : ∀ t ∈ μ.set, Band p (f t))
    (hf : LiftPacket f μ.set) :
    Band p (fun z => ∫ᶻ t, f t z ∂μ) := by
  refine phaseBand_integralZ bf (hf.mono (fun _ h => h.1)) ?_
  exact ⟨_, μ.compact_set, Set.Subset.rfl, fun _ _ _ h _ => h⟩

theorem kip_integral [IntegrationTheory] [GenericTheory] [KIPTheory]
    (ha : SoftZ a) (bf : ∀ t ∈ μ.set, Band p (f t)) (hf : LiftPacket f μ.set) :
    kip2 a (fun z => ∫ᶻ t, f t z ∂μ) = ∫ᶻ t, kip2 a (f t) ∂μ :=
  kip2_integralZ ha.lifts (hf.mono (fun _ h => h.1))
    ((supportFamilyZ_of_phaseBand bf).uncurry
      ⟨_, μ.compact_set, Set.Subset.rfl, fun _ _ _ h _ => h⟩)

end

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory]
variable {p : ℝ} {a b : Twin}

theorem rot_liftsφ (ha : SoftZ a) (θ : K) {s : Set K} :
    LiftPacket (fun φ => rot d θ φ a) s :=
  (compressed d).lifts (lift_const ha) (.const θ) .id

theorem avg_neg (ha : SoftZ a) (θ : K) : avgRot d (-θ) a = avgRot d θ a := by
  funext z
  rw [avgRot, avgRot]
  simp_rw [← rot_pi]
  exact circleZ_translate K.pi (f := fun φ => rot d θ φ a z) ((rot_angle d θ).post (fun R => R a z))
    (lift_at (rot_liftsφ d ha θ) z)

theorem avg_zero (a : Twin) : avgRot d 0 a = a := by
  funext z
  simp only [avgRot, (compressed d).zero, circleZ_const]

theorem avg_linear (θ : K) : IsLinearMap KC (avgRot d θ) where
  map_add x y := by
    funext z; simp only [avgRot, ((compressed d).linear ..).map_add, Pi.add_apply, integralZ_add]
  map_smul c x := by
    funext z
    simp only [avgRot, ((compressed d).linear ..).map_smul, Pi.smul_apply, circleZ_smul]

theorem avg_rev (ha : SoftZ a) (θ : K) (z : Duo) :
    avgRot d θ a z = ∫ᶻ φ, rot d θ (-φ) a z ∂circleZ :=
  (circleZ_neg (f := fun φ => rot d θ φ a z) ((rot_angle d θ).post (fun R => R a z))
    (lift_at (rot_liftsφ d ha θ) z)).symm

theorem avg_twSwap (ha : SoftZ a) (θ : K) :
    avgRot d θ (twSwap a) = twSwap (avgRot d θ a) := by
  rw [← avg_neg d ha]
  have h (z : Duo) : avgRot d (-θ) a z = ∫ᶻ φ, rot d (-θ) (other d φ) a z ∂circleZ := by
    cases d
    · exact avg_rev false ha ..
    · rfl
  funext z i j
  rw [avgRot]
  simp_rw [rot_twSwap]
  simp only [twSwap, h, integralZ_apply]

theorem avg_reflect (ha : SoftZ a) (θ : K) :
    avgRot d θ (mirRight a) = mirRight (avgRot (!d) θ a) := by
  funext z i j
  rw [avgRot]
  simp_rw [rot_reflect]
  simp only [mirRight, flipHel, avg_rev _ ha, integralZ_apply]

variable [GenericTheory]

theorem avg_band (ha : Band p a) (θ : K) : Band p (avgRot d θ a) :=
  band_integral (fun _ _ => rot_band d ha θ _) (rot_liftsφ d ha.softZ θ)

theorem avg_soft (ha : SoftZ a) (θ : K) : SoftZ (avgRot d θ a) :=
  let ⟨_,h⟩ := ha
  (avg_band d h θ).softZ

theorem avg_pairing (ha : SoftZ a) (hb : SoftZ b) (θ : K) :
    kip2 b (avgRot d θ a) = ∫ᶻ φ, kip2 b (rot d θ φ a) ∂circleZ :=
  let ⟨_,h⟩ := ha
  kip_integral hb (fun _ _ => rot_band d h θ _) (rot_liftsφ d h.softZ θ)

theorem avg_kip (ha : SoftZ a) (hb : SoftZ b) (θ : K) :
    kip2 b (avgRot d θ a) = kip2 (avgRot d θ b) a := by
  rw [avg_pairing d ha hb, ← avg_neg d hb, ← kip2_conj_symm _ a, avg_pairing d hb ha]
  simp_rw [conj_integralZ, kip2_conj_symm, (compressed d).kip ha hb]

theorem avg_price_norm (ha : SoftZ a) (pa : Price p (knorm2 a)) (θ : K) :
    Price p (knorm2 (avgRot d θ a)) := by
  obtain ⟨_,h⟩ := avg_soft d ha θ
  refine h.price_knorm2_iff.mpr (fun b hb pb => ?_)
  rw [avg_pairing d ha hb.softZ]
  refine price_circleZ (lift_pairing hb.softZ (rot_liftsφ d ha θ)) (fun φ _ => ?_)
  rw [← zero_add p]
  exact hb.softZ.integrableZ.price_kip2 (rot_soft d ha θ φ).integrableZ pb
    ((compressed d).price_norm ha pa θ φ)

theorem avg_price (ha : SoftZ a) (pa : Price p a) (θ : K) : Price p (avgRot d θ a) :=
  fun z => price_circleZ (lift_at (rot_liftsφ d ha θ) z) (fun φ _ => hel_price d (pa _) θ φ)

omit [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory] in
theorem lift_integral {X R Y S : Type} [Reps X R] [Reps Y S] {s : Set X}
    {μ : MeasureZ Y} [μ.Finite] {f : X × Y → Twin}
    (h : LiftPacket f (s ×ˢ μ.set)) :
    LiftPacket (fun t z => ∫ᶻ y, f (t,y) z ∂μ) s := by
  refine LiftsOn.integralZ_finite ?_
  exact h.comp ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd)
    (fun _ k => ⟨k.1,k.2⟩)

theorem avg_lifts {X R : Type} [Reps X R] {s : Set X} {θ : X → K} {f : X → Twin}
    (hθ : LiftsOn θ s) (hf : LiftPacket f s) :
    LiftPacket (fun t => avgRot d (θ t) (f t)) s := by
  let S := s ×ˢ circleZ.set
  have h : LiftPacket (fun t : X × K => rot d (θ t.1) t.2 (f t.1)) S :=
    (compressed d).lifts (lift_pull hf LiftsOn.id.fst (fun _ k => k.1))
      (hθ.comp LiftsOn.id.fst (fun _ k => k.1)) LiftsOn.id.snd
  unfold avgRot
  have k := lift_integral (μ := circleZ) h
  exact k

theorem avg_arc (hp : 0 ≤ p) {f : K → Twin} {θ : K → K}
    (bf : ∀ t ∈ delta, Band p (f t)) (af : Arc f) (hθ : Arc θ)
    (dθ : ∀ t ∈ delta, High (2*p) (θ t - θ 0)) :
    Arc (fun t => avgRot d (θ t) (f t)) := fun z =>
  arc_integralZ_finite
    (fun φ _ => (compressed d).arc hp bf dθ (by simp) af hθ (.const φ) z)
    (fun t ht => lift_at (rot_liftsφ d (bf t ht).softZ (θ t)) z)

omit [ElemTheory] [ArcTheory] [IntegrationTheory] [LinChangeTheory] [KIPTheory] [GenericTheory] in
theorem rot_avg (a : Twin) (θ φ τ : K) :
    rot false θ φ (avgRot true τ a) = avgRot true τ (rot false θ φ a) := by
  have e (ψ) : rot true τ ψ (rot false θ φ a) = rot false θ φ (rot true τ ψ a) := by
    funext z
    simp only [rot, rotBos, pt_comm, hel_comm]
  funext z
  rw [avgRot]
  simp_rw [e]
  exact map_integralZ circleZ (fun ψ => rot true τ ψ a (rotPt false θ φ z)) (helMap false θ φ)

theorem avg_comm (ha : SoftZ a) (θ τ : K) :
    avgRot false θ (avgRot true τ a) = avgRot true τ (avgRot false θ a) := by
  have x := avg_soft false ha θ
  have y := avg_soft true ha τ
  refine (avg_soft false y θ).kip2_ext (avg_soft true x τ) (fun b hb => ?_)
  rw [avg_kip true x hb, avg_pairing false y hb, avg_pairing false ha (avg_soft true hb τ)]
  exact integralZ_congr (fun φ _ => by
    rw [rot_avg, avg_kip true (rot_soft false ha θ φ) hb])

theorem shell (ha : SoftZ a) (hb : SoftZ b) (θ τ : K) :
    mixShell a b θ τ = kip2 b (avgRot false θ (avgRot true τ a)) := by
  rw [avg_pairing false (avg_soft true ha τ) hb]
  exact integralZ_congr (fun φ _ => by
    rw [rot_avg, avg_pairing true (rot_soft false ha θ φ) hb]
    rfl)

end Mixer.Sweep
end

open ZoomCalc

theorem mixHel_linear [Zoom] (θ φ : K) : IsLinearMap KC (mixHel θ φ) :=
  Mixer.Sweep.hel_linear false θ φ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
