module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Moments
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Ramps
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Savings
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace

/-!
# Averaging over rotations

The fixed-wave pair overlap after twirling. It depends on a phase
only via its real part, determined at crossings by elliptic traces.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

/-- Twirl by conjugation gives the real part. -/
lemma twirl (hG : G.Full) (g : ℍ) :
    ∫ x, (x : ℍ) * g * star (x : ℍ) ∂G.haar = g.re := by
  -- Expand x*g*x*=2Re(x) x g - 2Re(xg) x + g*.
  have hx (u : G) :
      let x := (u : ℍ)
      x * g * star x = (2 : ℝ) • (⟪x, 1⟫ • x * g) -
        (2 : ℝ) • (⟪x, star g⟫ • x) + star g := by
    dsimp
    rw [smul_mul_assoc, smul_smul, smul_smul, Quaternion.inner_def, star_one, mul_one,
      Quaternion.inner_def, star_star, ← Quaternion.mul_coe_eq_smul,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.self_add_star', ← Quaternion.self_add_star',
      mul_add, add_mul, star_mul, mul_assoc (star g), ← QGroup.inv_coe_eq_star,
      inv_mul_cancel₀ (QGroup.coe_ne_zero _), mul_one]
    abel
  simp only [hx]
  rw [integral_add (haar_integrable (by fun_prop)) (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_sub (haar_integrable (by fun_prop))
      (haar_integrable (by fun_prop)), integral_smul, integral_smul,
    integral_mul_const_of_integrable (haar_integrable (by fun_prop)), hG.cov, hG.cov,
    smul_mul_assoc, one_mul]
  ext <;> simp <;> ring

lemma twirl_inner (hG : G.Full) (g : G) (q r : ℍ) :
    ∫ x, ⟪q * ((x * g * x⁻¹ : G) : ℍ), r⟫ ∂G.haar = (g : ℍ).re * ⟪q,r⟫ := by
  rw [integral_haar_inner (by fun_prop (disch := exact QGroup.coe_ne_zero)),
    integral_const_mul_of_integrable (haar_integrable
      (by fun_prop (disch := exact QGroup.coe_ne_zero)))]
  simp only [MulMemClass.coe_mul, QGroup.coe_inv, QGroup.inv_coe_eq_star, twirl hG,
    Quaternion.mul_coe_eq_smul, real_inner_smul_left]

lemma re_crossing {tr : Nat.Primes → ℤ} {R : Rotation B G} (hR : R.Trace tr)
    (p : B.good) (ω : B.Ω p) {j : ℕ} (hj : j ∈ Finset.Icc 1 2) :
    ((R.h p ω ^ j : G) : ℍ).re = pairTrace tr p j / 2 := by
  rw [Finset.mem_Icc] at hj
  have hp : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
  simp only [pairTrace, ← hR p ω, mul_right_comm (2 : ℝ) (Real.sqrt _),
    mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hp).ne']
  obtain h|h : j = 1 ∨ j = 2 := by omega
  · simp [h]
  · simp [h, sq]
    have hh := QGroup.normSq_coe (R.h p ω)
    rw [Quaternion.normSq_def'] at hh
    linarith

variable (w v : Wave)

/-- Directed interval of overlap on translation. -/
def inter (y : ℝ) : Set ℝ :=
  w.I ∩ Ioo (v.left - y) (v.right - y)

lemma mem_inter {y t : ℝ} :
    t ∈ inter w v y ↔ t ∈ w.I ∧ t+y ∈ v.I := by
  simp [inter, Wave.I, sub_lt_iff_lt_add, lt_sub_iff_add_lt]

lemma measurableSet_inter (y : ℝ) :
    MeasurableSet (inter w v y) :=
  w.measurableSet_I.inter measurableSet_Ioo

/-- Overlap length. -/
def len (y : ℝ) : ℝ := volume.real (inter w v y)

lemma len_eq (y : ℝ) :
    len w v y =
      max (min w.right (v.right - y) - max w.left (v.left - y)) 0 := by
  rw [len, inter, Wave.I, Ioo_inter_Ioo, Real.volume_real_Ioo]

lemma harmonic_overlap (hG : G.Full) (g : G) :
    ∫ x, w.harmonic x * v.harmonic (x*g) ∂G.haar =
      w.b * v.b + 4 * ⟪w.q * (g : ℍ), v.q⟫ := by
  let y : Z G := ⟨0,g⁻¹⟩
  have h (x : G) : v.harmonic (x*g) = (v.rt y).harmonic x := by
    simp [Wave.harmonic_rt, y]
  simp_rw [h]
  rw [w.integral_harmonic_mul hG, inner_right_mul w.q v.q (g : ℍ)]
  simp [y, Z.s, QGroup.inv_coe_eq_star]


lemma overlap_wave (hG : G.Full) (x : Z G) :
    overlap (w.profile G) (v.profile G) x =
      len w v x.t * (Real.exp (-x.t/2) / (w.L * v.L)) *
      (w.b * v.b + 4 * ⟪w.q * (x.g : ℍ), v.q⟫) := by
  have h (z : Z G) :
      z.R * w.profile G z * v.profile G (z*x) =
        (inter w v x.t).indicator (fun _ => Real.exp (-x.t/2) / (w.L * v.L)) z.t *
        (w.harmonic z.g * v.harmonic (z.g*x.g)) := by
    by_cases hz : z.t ∈ inter w v x.t
    · obtain ⟨h1,h2⟩ := (mem_inter w v).mp hz
      rw [← Z.t_mul] at h2
      rw [indicator_of_mem hz, w.profile_of_mem h1, v.profile_of_mem h2, Wave.density,
        Wave.density, Z.R, Z.t_mul, Z.g_mul,
        show -x.t / 2 = z.t + -z.t / 2 + -(z.t + x.t) / 2 by ring,
        Real.exp_add, Real.exp_add]
      ring
    · rw [indicator_of_notMem hz, zero_mul]
      by_cases h1 : z.t ∈ w.I
      · rw [mem_inter, and_iff_right h1, ← Z.t_mul] at hz
        rw [v.profile_of_notMem hz, mul_zero]
      · rw [w.profile_of_notMem h1, mul_zero, zero_mul]
  simp_rw [overlap, h]
  rw [integral_kappa_mul _ (fun g => w.harmonic g * v.harmonic (g*x.g)),
    integral_indicator (measurableSet_inter ..), setIntegral_const, smul_eq_mul, len,
    harmonic_overlap w v hG]


lemma integral_overlap_twist (hG : G.Full) (z : Z G) :
    ∫ x, overlap (w.profile G) (v.profile G) (twist x z) ∂G.haar =
      len w v z.t * (Real.exp (-z.t/2) / (w.L * v.L)) *
      (w.b * v.b + 4 * ((z.g : ℍ).re * ⟪w.q, v.q⟫)) := by
  simp only [overlap_wave _ _ hG, t_twist, g_twist]
  rw [integral_const_mul,
    integral_add (integrable_const _) (haar_integrable (by fun_prop (disch := exact QGroup.coe_ne_zero))),
    integral_const, probReal_univ, one_smul, integral_const_mul, twirl_inner hG]

lemma avgSave_wave {tr : Nat.Primes → ℤ} {R : Rotation B G} (hG : G.Full) (hR : R.Trace tr)
    (p : B.good) :
    avgSave R (w.profile G) (v.profile G) p = logPrime p *
      ∑ j ∈ Finset.Icc 1 2,
        len w v ((j : ℕ)*logPrime p) * (Real.exp (-(j*logPrime p)/2) / (w.L * v.L)) *
        (w.b * v.b + 4 * (pairTrace tr p j / 2 * ⟪w.q, v.q⟫)) := by
  unfold avgSave
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_prod_symm _ (integrable_twist ..)]
  simp only [integral_overlap_twist _ _ hG, t_pow, g_pow, Rotation.α,
    re_crossing hR _ _ hj, integral_const, probReal_univ, one_smul]

/-- Four-corner difference on intervals of waves w and v, evaluated at time differences. -/
def rect (f : ℝ → ℝ) : ℝ :=
  f (w.right-v.left) - f (w.right-v.right) - f (w.left-v.left) + f (w.left-v.right)

lemma rect_add (f g : ℝ → ℝ) :
    rect w v (fun x => f x + g x) = rect w v f + rect w v g := by
  unfold rect; ring

lemma rect_sub (f g : ℝ → ℝ) :
    rect w v (fun x => f x - g x) = rect w v f - rect w v g := by
  unfold rect; ring

lemma len_rect (y : ℝ) :
    len w v y = rect w v (fun x => max (-x - y) 0) := by
  rw [len_eq, rect]
  grind [w.left_lt_right, v.left_lt_right]

lemma rect_neg (f : ℝ → ℝ) :
    rect v w (fun x => f (-x)) = rect w v f := by
  simp only [rect, neg_sub]; ring

lemma lens_rect {y : ℝ} (hy : 0 ≤ y) :
    len w v y + len v w y = rect w v (fun x => max (|x| - y) 0) := by
  rw [len_rect, len_rect, rect_neg w v (fun x => max (x - y) 0), ← rect_add]
  congr 1
  funext x
  grind

def rampTerm (b : Nat.Primes → ℕ → ℝ) (p : Nat.Primes) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 2,
    let y := (j : ℕ) * logPrime p
    logPrime p * Real.exp (-y/2) * b p j * max (|x| - y) 0

lemma ramps_eq (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) :
    ∀ᶠ T : Finset S in atTop,
      ramps S b x = ∑ p ∈ T, rampTerm b p x := by
  have hf : {p : S | logPrime p ≤ |x|}.Finite :=
    (finite_logPrime_le _).preimage Subtype.val_injective.injOn
  filter_upwards [eventually_ge_atTop hf.toFinset] with T hT
  change ∑' p : S, rampTerm b p x = _
  refine tsum_eq_sum fun p hp => Finset.sum_eq_zero fun j hj => ?_
  have hl : |x| < logPrime p :=
    lt_of_not_ge fun h => hp (hT (hf.mem_toFinset.mpr h))
  apply mul_eq_zero_of_right
  exact max_eq_right (sub_nonpos.mpr (hl.le.trans
    (le_mul_of_one_le_left (logPrime_pos _).le
      (by exact_mod_cast (Finset.mem_Icc.mp hj).1))))

lemma ramps_rect (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) :
    ∀ᶠ T : Finset S in atTop,
      rect w v (ramps S b) = ∑ p ∈ T, rect w v (rampTerm b p) := by
  unfold rect
  filter_upwards [ramps_eq S b (w.right-v.left), ramps_eq S b (w.right-v.right),
    ramps_eq S b (w.left-v.left), ramps_eq S b (w.left-v.right)] with T ha hb hc hd
  rw [ha, hb, hc, hd, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

lemma rect_rampTerm (b : Nat.Primes → ℕ → ℝ) (p : Nat.Primes) :
    rect w v (rampTerm b p) = ∑ j ∈ Finset.Icc 1 2,
      logPrime p * Real.exp (-((j : ℕ) * logPrime p)/2) * b p j *
        (len w v (j * logPrime p) + len v w (j * logPrime p)) := by
  unfold rect rampTerm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [lens_rect w v (mul_nonneg (Nat.cast_nonneg _) (logPrime_pos _).le), rect]
  ring

lemma saved_wave {tr : Nat.Primes → ℤ} {R : Rotation B G} (hG : G.Full) (hR : R.Trace tr) :
    ∀ᶠ T : Finset B.good in atTop,
      (saved R T (w.profile G) (v.profile G) + saved R T (v.profile G) (w.profile G)) *
          (w.L * v.L) =
        w.b * v.b * rect w v (ramps B.good (fun _ _ => 1)) +
          2 * ⟪w.q, v.q⟫ * rect w v (ramps B.good (pairTrace tr)) := by
  filter_upwards [ramps_rect w v B.good (fun _ _ => 1), ramps_rect w v B.good (pairTrace tr)]
    with T hs he
  rw [hs,he]
  unfold saved
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [avgSave_wave _ _ hG hR, rect_rampTerm, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm w.q v.q]
  field_simp [w.L_pos.ne', v.L_pos.ne']
  ring

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
