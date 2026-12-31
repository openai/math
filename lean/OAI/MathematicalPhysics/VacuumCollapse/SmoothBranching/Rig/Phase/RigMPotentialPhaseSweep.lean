module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase.RigMPotentialPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraDominated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sweeping for the pulse phases (Mp1)

Here we construct the phase pairs and establish estimates, isolating
one remaining ingredient for the jump formula.

The main results are `weak_phase` and `strong_phase`. They start
from a family split through quadratic order, with radiative bounds
(`Data`, `Ready`). `Link` is the remaining condition on the first two
coefficients of the phase; it will follow from quadratic vacuum via
a Riccati calculation and the potential theory.

Organization in three parts:

1. Inversion of flat transport on suitable sources
   (`Force.echo`, `Force.transport`). An integral formula
   for families, with global regularity and symbol bounds on the
   appropriate sides.
2. Picard (`Ready.advanced`): strong phase remainder solving up
   to negligible errors, before saturation. Also the simpler
   `Ready.quiet_start`, enough in weak mode.
3. Estimates and assembly, including the angular relation and
   the value bounds on the entire seam.

Below, `p` typically denotes a pair of parameters (a,n), amplitude
and direction respectively. All three parts accommodate an entire
family on a compact parameter domain; amplitudes can even cross
zero. The main estimates are on either half-space, where the seam
itself can be quite tilted. The accounting for tilt losses d is
local to this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Profile EAlg Ultra _root_.Filter _root_.Set MeasureTheory Zoom
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff Topology

sb_fix_matrix

/-!
# Transport estimate for constructing pulse phases (Mp1)

We propagate along the flat line with direction L, going either
to the past or the future. To get an operator taking sources
to phases, we renormalize the integral by a constant.
For sources decaying like 1/M whose derivatives obey the flux bound,
the operator is regular, with derivatives decaying again like 1/M.

Two details:

* We allow subpower losses in the radius and b; in particular
  logarithmic losses are fine. In estimating integrals it helps to
  majorize by a log-corrected integrable weight `veil`.
* Estimates are on an extended "good side" of the phase (not a global
  bound). To iterate and overspill we work with an internal family of
  such sides, and keep track of the polynomial loss there.
-/
section

/-! ## Half-line geometry -/

def ray (h : Half) (n : V 3) (z : V 4) (s : ℝ) := z + s • (h.sign • L n)

lemma abs_sign (h : Half) : |h.sign| = 1 := by cases h <;> simp

lemma one_M (z : V 4) : 1 ≤ M z := le_add_of_nonneg_right (rad_nonneg _)

lemma M_pos (z : V 4) : 0 < M z := one_pos.trans_le (one_M z)

lemma norm_M (z : V 4) : ‖z‖ ≤ M z :=
  (norm_le_rad z).trans (le_add_of_nonneg_left zero_le_one)

lemma split_dot (u v : V 4) :
    u ⬝ᵥ v = u 0 * v 0 + sp u ⬝ᵥ sp v :=
  Fin.sum_univ_succ _

lemma time_rad (z : V 4) : |z 0| ≤ rad z :=
  (norm_le_pi_norm z 0).trans (norm_le_rad z)

lemma rad_space_sq (z : V 4) : rad z ^ 2 = (z 0)^2 + rad (sp z) ^ 2 := by
  rw [rad_sq, split_dot, sq, rad_sq]

lemma abs_Q (z : V 4) : |Q z| ≤ M z ^ 2 := by
  unfold Q M
  rw [← rad_sq]
  apply abs_le.mpr
  constructor <;> nlinarith [rad_space_sq z, rad_nonneg z]

section
variable (h : Half) {n : V 3}

lemma rad_L (hn : rad n = 1) : rad (L n) ≤ 2 := by
  have e := rad_space_sq (tx 1 n)
  rw [tx_zero, sp_tx, hn] at e
  unfold L
  nlinarith

lemma abs_U (hn : rad n = 1) (z : V 4) : |U n z| ≤ 2 * rad z :=
  (abs_dotProduct_le ..).trans (mul_le_mul_of_nonneg_right (rad_L (by rwa [rad_neg])) (rad_nonneg z))

lemma U_ray (hn : rad n = 1) (z : V 4) (s : ℝ) :
    U n (ray h n z s) = U n z := by
  unfold U ray L
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, split_dot _ (tx 1 n)]
  rw [tx_zero, tx_zero, sp_tx, sp_tx, neg_dotProduct, ← rad_sq, hn]
  simp

lemma Q_ray (hn : rad n = 1) (z : V 4) (s : ℝ) :
    Q (ray h n z s) = Q z + (2 * h.sign * U n z) * s := by
  have hs : sp (ray h n z s) = sp z + (s * h.sign) • n := by
    change sp z + s • h.sign • sp (tx 1 n) = _
    rw [sp_tx, smul_smul]
  have ht : ray h n z s 0 = z 0 + s * h.sign := by simp [ray, L]
  unfold Q U
  rw [hs, ht, split_dot _ z, sp_tx, tx_zero, neg_dotProduct, add_dotProduct,
    dotProduct_add, dotProduct_smul, smul_dotProduct,
    dotProduct_add, dotProduct_smul, dotProduct_comm n (sp z), ← rad_sq n, hn]
  simp only [smul_eq_mul]
  ring

lemma ray_sub (hn : rad n = 1) (z : V 4) {s : ℝ} (hs : 0 ≤ s) :
    rad (z - ray h n z s) ≤ 2 * s := by
  rw [rad_sub_comm, ray, add_sub_cancel_left, rad_smul, rad_smul, abs_sign, abs_of_nonneg hs]
  nlinarith [rad_L hn]

end

/-- An internal version of `Side`, measuring how much loss d may be needed. -/
def Lit (b : ℝ) (h : Half) (z : V 4) (d : ℝ) : Prop :=
  1 ≤ d ∧ d ≤ b ^ (-0.001 : ℝ) ∧ ∃ t : V 4, rad t ≤ d ∧
    (∀ n : V 3, rad n = 1 → 1 ≤ t ⬝ᵥ L n) ∧ -(h.sign * (t ⬝ᵥ z)) ≤ d

namespace Lit
variable {b : ℝ} {h : Half} {z : V 4} {d s : ℝ} {n : V 3}

lemma of_time (hb : b ∈ Ioc 0 1) (hz : 0 ≤ h.sign * z 0) : Lit b h z 1 := by
  refine ⟨le_rfl, Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (by norm_num), tx 1 0, ?_, ?_, ?_⟩
  · have e := rad_space_sq (tx (n := 3) 1 0)
    rw [tx_zero, sp_tx, rad_zero] at e
    nlinarith
  · intros
    rw [split_dot]
    simp [L]
  · rw [split_dot]
    simpa using (neg_nonpos.mpr hz).trans zero_le_one

lemma scale (hz : Lit b h z d) (hs : s ∈ Icc 0 1) : Lit b h (s • z) d := by
  obtain ⟨a, p, t, r, f, g⟩ := hz
  refine ⟨a, p, t, r, f, ?_⟩
  rw [dotProduct_smul, smul_eq_mul, mul_left_comm, ← mul_neg]
  exact (mul_le_mul_of_nonneg_left g hs.1).trans (mul_le_of_le_one_left (by linarith) hs.2)

lemma shift (hz : Lit b h z d) (hn : rad n = 1) (hs : 0 ≤ s) :
    Lit b h (ray h n z s) d ∧ M z + s ≤ 4 * d * M (ray h n z s) := by
  obtain ⟨a, p, t, r, f, g⟩ := hz
  have l : s - d ≤ h.sign * (t ⬝ᵥ ray h n z s) := by
    rw [ray, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (f n hn) hs
    cases h <;> simp at * <;> linarith
  refine ⟨⟨a, p, t, r, f, by linarith⟩, ?_⟩
  set w := ray h n z s
  have ls : s ≤ d * M w := by
    have : h.sign * (t ⬝ᵥ w) ≤ d * rad w := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sign, one_mul]
      exact (abs_dotProduct_le ..).trans (mul_le_mul_of_nonneg_right r (rad_nonneg _))
    unfold M
    linarith
  have lm : M z - M w ≤ 2 * s := by
    rw [M, M, add_sub_add_left_eq_sub]
    exact (rad_sub_rad_le ..).trans (ray_sub h hn z hs)
  nlinarith [one_M w]

end Lit

section
variable [Zoom] [Early]

lemma b_open : Ev (b ∈ Ioc 0 1) := b_pos.and (b_lt.mono le_of_lt)

lemma Side.lit {h : Hy Half} {z : Hy (V 4)} (hz : Side h z) :
    ∃ d : Hy ℝ, Ev (Lit b h z d) ∧ d ≲[subp] 1 := by
  obtain ⟨t, ht, g⟩ := hz
  let m : Hy ℝ := t 0 - rad (sp t)
  let d : Hy ℝ := 1 + m⁻¹ * (rad t + max 0 (-Half.sign h * (t ⬝ᵥ z)))
  have pos : Ev (0 < m) := ht.pos.mono sub_pos.mpr
  have bd : d ≲[subp] 1 := by
    have hr : Ev (0 ≤ rad t ∧ rad t ≤ √↑(4 : ℕ) * ‖t‖) := .of_forall ⟨rad_nonneg _, rad_le _⟩
    unfold d m
    ugrow [g, ht.margin, ht.size, hr]
  refine ⟨d, ?_, bd⟩
  have le : Ev (d ≤ b ^ (-0.001 : ℝ)) := by ugrow [bd, b_tick]
  filter_upwards [le, pos] with i le pos
  refine ⟨?_, le, m⁻¹ • t, ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (add_nonneg (rad_nonneg _) (le_max_left ..)))
  · rw [rad_smul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_left ..))
      (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
  · intro n hn
    rw [smul_dotProduct, smul_eq_mul, le_inv_mul_iff₀ pos, mul_one, split_dot, L, tx_zero, sp_tx]
    have e := abs_dotProduct_le (sp t) n
    rw [hn, mul_one, abs_le] at e
    unfold m
    linarith
  · rw [smul_dotProduct, smul_eq_mul, mul_left_comm, ← mul_neg, ← neg_mul]
    exact (mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_add_of_nonneg_left (rad_nonneg _)))
      (by positivity)).trans (le_add_of_nonneg_left zero_le_one)

end

/-! ## Slack budgets -/

lemma M_tick (z : Hy (V 4)) :
    Ev (1 ≤ M z) ∧ M z ≐ 1 + ‖z‖ := by
  have e : Ev (M z = 1 + rad z ∧ ‖z‖ ≤ rad z ∧ rad z ≤ √↑(4 : ℕ) * ‖z‖) :=
    .of_forall ⟨rfl, norm_le_rad _, rad_le _⟩
  exact ⟨.of_forall (one_M z), by ugrow [e]⟩

section
variable [Zoom] [Early]

lemma M_huge (z : Hy (V 4)) : Huge 0 (b⁻¹ * M z) :=
  b_huge.mono (by
    filter_upwards [b_huge.pos] with i hi using le_mul_of_one_le_right hi.le (one_M z))

lemma subp_slack (z : Hy (V 4)) : subp ≤ slack z := by
  rw [b_huge.subpow_le_iff_poly_le (M_huge z), b_huge.poly_le_iff (Budget.poly_powers ..)]
  ugrow [(M_huge z).same_poly, M_tick z]

variable {z w : Hy (V 4)} {x y : Hy ℝ}

lemma slack_poly (hz : M z ≲[poly] 1) : slack z ≤ subp := by
  rw [(M_huge z).subpow_le_iff_poly_le b_huge, (M_huge z).poly_le_iff (Budget.poly_powers ..)]
  ugrow [hz, b_tick]

lemma slack_mono (h : M w ≲ (b⁻¹ * M z)^2) : slack w ≤ slack z := by
  rw [(M_huge w).subpow_le_iff_poly_le (M_huge z), (M_huge w).poly_le_iff (Budget.poly_powers ..)]
  ugrow [h, (M_huge z).same_poly, M_tick z]

lemma slack_coarse (h : x ≲[slack z] y) :
    x ≲ (b⁻¹ ^ (0.001 : ℝ) * M z ^ (0.001 : ℝ)) * y := by
  have g : Ev (|x| ≤ (b⁻¹ * M z) ^ (0.001 : ℝ) * |y|) :=
    (M_huge z).bound_subpow_iff.mp h _ (by ustd []) (.of_forall (by norm_num))
  have e : Ev ((b⁻¹ * M z) ^ (0.001 : ℝ) = b⁻¹ ^ (0.001 : ℝ) * M z ^ (0.001 : ℝ)) :=
    b_huge.pos.mono (fun p => Real.mul_rpow p.le (M_pos z).le)
  ugrow [g, e]

lemma slack_round (h : x ≲[slack z] y) : x ≲[subp] M z ^ (0.01 : ℝ) * y := by
  by_cases m : M z ≲ b⁻¹
  · have l := slack_poly (z := z) (by ugrow [m, b_tick])
    ugrow [l, h, M_tick z]
  · ugrow [m, slack_coarse h, b_tick, M_tick z]

lemma slack_decay {d : Hy ℝ} (hd : Ev (1 ≤ d)) (hm : M z ≲ d * M w)
    (h : x ≲[slack w] y / M w) : x ≲[slack z] d * y / M z := by
  by_cases m : M w ≲ (b⁻¹ * M z)^2
  · ugrow [slack_mono m, hm, h, M_tick z]
  · ugrow [m, hd, slack_coarse h, b_tick, M_tick z, M_tick w]

end

/-! ## An integrable majorant with only logarithmic overhead -/

def veil (s : ℝ) : ℝ := 1 / ((2 + |s|) * Real.log (2 + |s|)^2)

lemma veil_pos (s : ℝ) : 0 < veil s := by
  unfold veil
  have : 0 < Real.log (2 + |s|) := Real.log_pos (by linarith [abs_nonneg s])
  positivity

lemma veil_int : Integrable veil := by
  have h : IntegrableOn veil (Ioi 0) := by
    have ht := Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop 2 (tendsto_id (α := ℝ)))
    refine integrableOn_Ioi_deriv_of_nonneg' ?_ (fun s _ => (veil_pos s).le)
      (tendsto_inv_atTop_zero.comp ht).neg
    intro s hs
    change 0 ≤ s at hs
    have p : 0 < Real.log (2 + s) := Real.log_pos (by linarith)
    unfold veil
    rw [abs_of_nonneg hs]
    convert! ((((hasDerivAt_id' s).const_add 2).log (by positivity)).inv p.ne').neg using 1
    rw [← div_div, neg_div, neg_neg]
  have g : IntegrableOn veil (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have e : ∀ x, veil (-x) = veil x := by simp [veil]
    simpa [e] using h.comp_neg
  simpa using g.union h

def veils (c l s : ℝ) : ℝ := veil s + |l| * veil (c + l * s)

lemma veils_integral (c l : ℝ) :
    Integrable (veils c l) ∧ (∫ s, veils c l s) ≤ 2 * ∫ s, veil s := by
  by_cases hl : l = 0
  · have e : veils c l = veil := by funext; simp [veils, hl]
    rw [e]
    exact ⟨veil_int, le_mul_of_one_le_left (integral_nonneg fun s => (veil_pos s).le) (by norm_num)⟩
  have hi : Integrable (fun s => |l| * veil (c + l * s)) :=
    ((veil_int.comp_add_left c).comp_mul_left' hl).const_mul _
  refine ⟨veil_int.add hi, ?_⟩
  unfold veils
  rw [integral_add veil_int hi, integral_const_mul, Measure.integral_comp_mul_left
    (fun x => veil (c + x)) l, integral_add_left_eq_self, smul_eq_mul, abs_inv,
    mul_inv_cancel_left₀ (abs_ne_zero.mpr hl), two_mul]

lemma veil_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ℝ → E)} {I : Hy (Set ℝ)} {A : Hy ℝ} {B : Budget}
    (hI : Ev (MeasurableSet I)) (c l : Hy ℝ)
    (h : ∀ s : Hy ℝ, Ev (s ∈ I) → ‖f s‖ ≲[B] A * veils c l s) :
    ‖∫ s in I, f s‖ ≲[B] A := by
  obtain ⟨C, ok, pos, le⟩ := B.uniform (fun s => s ∈ I) (fun s => ‖f s‖)
    (fun s => A * veils c l s) h
  have e : Ev (‖∫ s in I, f s‖ ≤ (C * |A|) * (2 * ∫ s, veil s)) := by
    filter_upwards [pos, le, hI] with i pos le hI
    obtain ⟨hi, he⟩ := veils_integral c l
    have hv (s) : 0 ≤ veils c l s :=
      add_nonneg (veil_pos _).le (mul_nonneg (abs_nonneg _) (veil_pos _).le)
    apply (norm_integral_le_of_norm_le (hi.integrableOn.const_mul (C * |A|)) _).trans
    · rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (setIntegral_le_integral hi (.of_forall hv)).trans he
    · filter_upwards [ae_restrict_mem hI] with s hs
      convert! (le_abs_self (‖f s‖)).trans (le s hs) using 1
      rw [mul_assoc, abs_mul, abs_of_nonneg (hv s)]
  ugrow [e, ok]

section
variable [Zoom] [Early] {h : Hy Half} {z : Hy (V 4)} {s : Hy ℝ}

lemma veil_log (hs : s ≲ (b⁻¹ * M z)^2) :
    Ev (0 < veil s) ∧ 1 ≲[slack z] veil s * (1 + |s|) := by
  refine ⟨.of_forall (veil_pos s), ?_⟩
  have e : Ev (2 + |s| ≤ (b⁻¹ * M z)^3) := by
    ugrow [hs, b_tick, M_tick z]
  have g : Ev (0 < Real.log (2 + |s|) ∧ Real.log (2 + |s|) ≤ 3 * Real.log (b⁻¹ * M z)) := by
    filter_upwards [e] with i e
    refine ⟨Real.log_pos (by linarith [abs_nonneg s]), ?_⟩
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) e
  unfold veil
  ugrow [g, (M_huge z).log_subpow]

/-- Integrating a flux bound costs two powers of the tilt. In the second
term of the flux, Q itself is an affine parameter with speed helping
the change of variables; the corresponding veil also vanishes at zero speed. -/
lemma flux_bound {n : Hy (V 3)} {d A : Hy ℝ} {f : Hy (ℝ → ℝ)}
    (hn : Ev (rad n = 1)) (hz : Ev (Lit b h z d))
    (hf : ∀ s : Hy ℝ, Ev (0 < s) →
      f s ≲[slack (ray h n z s)] A * flux n (ray h n z s)) :
    (∫ s in Ioi 0, f s) ≲[slack z] A * d^2 / M z := by
  let l : Hy ℝ := 2 * Half.sign h * U n z
  have g : ‖∫ s in Ioi 0, f s‖ ≲[slack z] A * d^2 / M z := by
    refine veil_bound (.of_forall measurableSet_Ioi) (Q z) l ?_
    intro s hs
    change Ev (0 < s) at hs
    let w : Hy (V 4) := ray h n z s
    have hd := hz.left
    have hb := hz.right.left
    have sh : Ev (M z + s ≤ 4 * d * M w) := by
      filter_upwards [hn, hz, hs] with i hn hz hs using (hz.shift hn hs.le).2
    have mh : M z ≲ d * M w := by ugrow [sh, hs, M_tick z]
    have sm : 1 + |s| ≲ d * M w := by ugrow [sh, hs, M_tick z]
    have vs := veil_log (z := w) (s := s) (by ugrow [sm, hd, hb, b_tick, M_tick w])
    have vq := veil_log (z := w) (s := Q w) (by
      have a : Ev (|Q w| ≤ M w ^ 2) := .of_forall (abs_Q w)
      ugrow [a, b_tick])
    have eqn : Ev (veils (Q z) l s = veil s + (2 * |U n w|) * veil (Q w)) := by
      filter_upwards [hn] with i hn
      unfold veils l w
      rw [Q_ray _ hn, U_ray _ hn, abs_mul, abs_mul (2 : ℝ), abs_sign, mul_one,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have v : flux n w ≲[slack w] d * veils (Q z) l s / M w := by
      unfold flux
      ugrow [vs, vq, eqn, sm, hd, M_tick w]
    have app : f s ≲[slack w] A * d * veils (Q z) l s / M w := by
      ugrow [hf s hs, v]
    simp only [Real.norm_eq_abs]
    ugrow [slack_decay hd mh app]
  simp only [Real.norm_eq_abs] at g
  ugrow [g]

lemma radial_bound {f : Hy (V 4 → ℝ)} {A : Hy ℝ}
    (reg : Ev (ContDiff ℝ 1 f ∧ f 0 = 0))
    (bd : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 1) →
      ‖fderiv ℝ f (s • z)‖ ≲[slack (s • z)] A / M (s • z)) :
    f z ≲[slack z] A := by
  let g : Hy (ℝ → ℝ) := fun s => fderiv ℝ f (s • z) z
  have e : Ev (f z = ∫ s in Ioc 0 1, g s) := by
    filter_upwards [reg] with i h
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (s • z))]
    · simp [h.2]
    · intro s _
      have hd : HasDerivAt (fun t => t • z) z s := by
        simpa using (hasDerivAt_id' s).smul_const z
      exact (h.1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hd
    · exact Continuous.intervalIntegrable
        (((h.1.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply
          continuous_const) _ _
  suffices ‖∫ s in Ioc 0 1, g s‖ ≲[slack z] A by
    simp only [Real.norm_eq_abs] at this
    ugrow [this, e]
  refine veil_bound (.of_forall measurableSet_Ioc) 0 (rad z) ?_
  intro s hs
  have eqn : Ev (0 < s ∧ s ≤ 1 ∧ M (s • z) = 1 + rad z * s) := by
    filter_upwards [hs] with i hs
    exact ⟨hs.1, hs.2, by rw [M, rad_smul, abs_of_pos hs.1, mul_comm]⟩
  have n : Ev (‖z‖ ≤ rad z ∧ rad z ≤ M z) :=
    .of_forall ⟨norm_le_rad _, le_add_of_nonneg_left zero_le_one⟩
  have sl := slack_mono (z := z) (w := s • z) (by ugrow [eqn, n, b_tick, M_tick z])
  have v := veil_log (z := z) (s := rad z * s) (by ugrow [eqn, n, b_tick, M_tick z])
  have pos : Ev (0 < veil s) := .of_forall (veil_pos s)
  have le : Ev (‖g s‖ ≤ ‖fderiv ℝ f (s • z)‖ * ‖z‖) :=
    .of_forall (ContinuousLinearMap.le_opNorm ..)
  simp only [veils, zero_add]
  ugrow [eqn, n, v, pos, sl, le, bd s (hs.mono (fun h => Ioc_subset_Icc_self h))]

end

/-! ## The renormalized integral: ordinary regularity -/

def gap (h : Half) (n : V 3) (f : V 4 → ℝ) (s : ℝ) (z : V 4) : ℝ :=
  -h.sign * (f (ray h n z s) - f (ray h n 0 s))

/-- Integrate a source, normalized to vanish at the origin. -/
def sweep (h : Half) (n : V 3) (f : V 4 → ℝ) (z : V 4) :=
  ∫ s in Ioi 0, gap h n f s z

lemma gap_zero (h n f s) : gap h n f s 0 = 0 := by simp [gap]

lemma sweep_zero (h n f) : sweep h n f 0 = 0 := by simp [sweep, gap_zero]

lemma gap_d (h n f s) :
    fderiv ℝ (gap h n f s) = (-h.sign) • (fun z => fderiv ℝ f (ray h n z s)) := by
  funext z
  unfold gap ray
  cases h <;> simp only [Half.sign_past, Half.sign_future, neg_neg, one_mul, neg_mul,
    one_smul, neg_smul, fderiv_fun_neg, fderiv_sub_const, fderiv_comp_add_right]
  erw [neg_one_smul ℝ (fun z => fderiv ℝ f (z + s • L n)), Pi.neg_apply]

lemma gap_jet (h n f s k z) :
    jnorm k (fderiv ℝ (gap h n f s)) z = jnorm k (fderiv ℝ f) (ray h n z s) := by
  rw [gap_d]
  cases h <;> simp [neg_smul, ray, jnorm_comp_add_right]
  erw [neg_one_smul ℝ (fun z => fderiv ℝ f (z + s • L n)), jnorm_neg, jnorm_comp_add_right]

/-- Parameters for a family. -/
abbrev Par := ℝ × V 3

def domain (b : ℝ) : Set Par := box b ×ˢ {n | rad n = 1}

lemma compact_domain (b : ℝ) : IsCompact (domain b) := by
  have c : box b = Icc (-(b ^ (0.49 : ℝ))) (b ^ (0.49 : ℝ)) := by
    ext a
    simp [box, abs_le]
  rw [domain, c]
  exact isCompact_Icc.prod (isCompact_rad_eq _)

abbrev Field (E : Type) := Par → V 4 → E

def ContinuousJets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (b : ℝ) (f : Field E) : Prop :=
  ∀ p ∈ domain b, ∀ z, TendsCAt j (𝓝[domain b] p) f (f p) z

/-- Sufficient falloff for the renormalized integral. -/
structure Swept (j : ℕ) (b : ℝ) (h : Half) (f : Field ℝ) : Prop where
  reg : ContinuousJets (j+1) b f
  tail : ∀ p ∈ domain b, ∀ z, Tendsto (fun s => f p (ray h p.2 z s)) atTop (𝓝 0)
  decay : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, ∀ p ∈ domain b, ∀ z, ‖z‖ ≤ R → ∀ s : ℝ, 0 < s →
    jnorm j (fderiv ℝ (f p)) (ray h p.2 z s) ≤ C * veil s

def response (h : Half) (f : Field ℝ) : Field ℝ := fun p => sweep h p.2 (f p)

lemma continuous_L : Continuous L :=
  (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)

namespace Swept
variable {j : ℕ} {b : ℝ} {h : Half} {f : Field ℝ}
  (hf : Swept j b h f)
include hf

lemma gap_reg (s : ℝ) : ContinuousJets (j+1) b (fun p => gap h p.2 (f p) s) := by
  intro p hp z
  have hl : Continuous (fun p : Par => s • (h.sign • L p.2)) :=
    ((continuous_L.comp continuous_snd).const_smul h.sign).const_smul s
  have ht := hl.continuousWithinAt (s := domain b) (x := p) |>.tendsto
  exact (tendsCAt_const tendsto_const_nhds).mul (((tendsCAt_id.add
    (tendsCAt_const ht)).andThen (hf.reg p hp _)).sub
    (tendsCAt_const ((hf.reg p hp _).tendsto_apply (ht.const_add 0))))

lemma gap_dom (z : V 4) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ᶠ y in 𝓝 z, ∀ p ∈ domain b, ∀ s ∈ Ioi (0:ℝ),
      jnorm (j+1) (gap h p.2 (f p) s) y ≤ g s := by
  let R := ‖z‖ + 1
  have r : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨C, hC⟩ := hf.decay R r
  refine ⟨fun s => C * veil s * R, (veil_int.const_mul C).mul_const R, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds_of_mem (x := z) (c := 0) (ε := R)
    (by simp [R])] with y hy p hp s hs
  have hd (x) := (hf.gap_reg s p hp x).contDiffAt.differentiableAt (by simp)
  have hb (x) (hx : x ∈ Metric.closedBall (0 : V 4) R) :
      jnorm j (fderiv ℝ (gap h p.2 (f p) s)) x ≤ C * veil s := by
    rw [gap_jet]
    exact hC p hp x (by simpa using hx) s hs
  have he := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) (fun x hx => (norm_le_jnorm ..).trans (hb x hx))
    (Metric.mem_closedBall_self (by linarith)) hy
  simp only [gap_zero, sub_zero] at he
  have pos := (jnorm_nonneg ..).trans (hb y hy)
  rw [jnorm_succ']
  exact max_le (he.trans (mul_le_mul_of_nonneg_left (by simpa using hy) pos))
    ((hb y hy).trans (le_mul_of_one_le_right pos r))

lemma dom (p : Par) (hp : p ∈ domain b) (z : V 4) :
    JetDominated (volume.restrict (Ioi 0)) (j+1) (gap h p.2 (f p)) z := by
  obtain ⟨g, hi, hg⟩ := hf.gap_dom z
  refine ⟨.of_forall fun y => ?_, _, hg, g, hi.restrict, ?_⟩
  · have c : Continuous (f p) :=
      continuous_iff_continuousAt.mpr fun x => (hf.reg p hp x).contDiffAt.continuousAt
    unfold gap ray
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs y hy
    exact ⟨(hf.gap_reg s p hp y).contDiffAt, hy p hp s hs⟩

lemma response_reg : ContinuousJets (j+1) b (response h f) := by
  intro p hp z
  have he : ∀ᶠ x in 𝓝[domain b] p ×ˢ 𝓝 z, x.1 ∈ domain b :=
    tendsto_fst.eventually self_mem_nhdsWithin
  refine ⟨(hf.dom p hp z).contDiffAt, fun hk _ =>
    he.mono fun x hx => (hf.dom _ hx _).contDiffAt.of_le hk, fun k hk => ?_⟩
  have lk : k ≤ j+1 := by exact_mod_cast hk
  have eq : ∀ q ∈ domain b, ∀ y, iteratedFDeriv ℝ k (response h f q) y =
      ∫ s in Ioi 0, iteratedFDeriv ℝ k (gap h q.2 (f q) s) y :=
    fun q hq y => ((hf.dom q hq y).of_le lk).iter_eq
  obtain ⟨g, hi, hg⟩ := hf.gap_dom z
  rw [eq p hp]
  refine (tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hi.restrict ?_).congr'
    (he.mono fun x hx => (eq _ hx _).symm)
  · exact he.mono fun x hx =>
      ((hf.dom _ hx _).of_le lk).integrable_iter.aestronglyMeasurable
  · filter_upwards [he, tendsto_snd.eventually hg] with x hx h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (iteratedFDeriv_le_jnorm lk).trans (h _ hx s hs)
  · exact .of_forall fun s => (hf.gap_reg s p hp z).tendsto_jet k hk

lemma response_d (p : Par) (hp : p ∈ domain b) :
    fderiv ℝ (response h f p) =
      fun z => ∫ s in Ioi 0, fderiv ℝ (gap h p.2 (f p) s) z :=
  funext fun z => (hf.dom p hp z).hasFDerivAt.fderiv

lemma transport (p : Par) (hp : p ∈ domain b) (z : V 4) :
    fderiv ℝ (response h f p) z (L p.2) = f p z := by
  have hi := (hf.dom p hp z).fderiv.integrable
  rw [hf.response_d p hp, ContinuousLinearMap.integral_apply hi,
    integral_Ioi_of_hasDerivAt_of_tendsto' _ _ (hf.tail p hp z).neg]
  · simp [ray]
  · intro s _
    have hd : HasDerivAt (ray h p.2 z) (h.sign • L p.2) s := by
      simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (h.sign • L p.2)).const_add z
    rw [gap_d, Pi.smul_apply, smul_apply, neg_smul, ← map_smul]
    exact (((hf.reg p hp _).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hd).neg
  · exact hi.apply_continuousLinearMap _

lemma jet_le (p : Par) (hp : p ∈ domain b) (z : V 4) :
    jnorm j (fderiv ℝ (response h f p)) z ≤
      ∫ s in Ioi 0, jnorm j (fderiv ℝ (f p)) (ray h p.2 z s) := by
  rw [hf.response_d p hp]
  simpa only [gap_jet] using (hf.dom p hp z).fderiv.jnorm_le

end Swept

/-- For the falloff hypotheses it suffices to control large s. -/
lemma Swept.of_far {j : ℕ} {b : ℝ} {h : Half} {f : Field ℝ}
    (reg : ContinuousJets (j+1) b f)
    (far : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, ∀ p ∈ domain b, ∀ z, ‖z‖ ≤ R → ∀ s : ℝ, 2*R < s →
      |f p (ray h p.2 z s)| ≤ C / √s ∧
      jnorm j (fderiv ℝ (f p)) (ray h p.2 z s) ≤ C * veil s) :
    Swept j b h f := by
  refine ⟨reg, ?_, ?_⟩
  · intro p hp z
    obtain ⟨C, hC⟩ := far (1 + ‖z‖) (le_add_of_nonneg_right (norm_nonneg _))
    refine squeeze_zero_norm' (a := fun s => C / √s) ?_ (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
    filter_upwards [eventually_gt_atTop (2*(1+‖z‖))] with s hs
    exact (hC p hp z (le_add_of_nonneg_left zero_le_one) s hs).1
  · intro R hR
    obtain ⟨C, hC⟩ := far R hR
    let K := domain b ×ˢ Metric.closedBall (0 : V 4) R ×ˢ Icc 0 (2*R)
    have compact : IsCompact K :=
      (compact_domain b).prod ((isCompact_closedBall ..).prod isCompact_Icc)
    let path (x : Par × V 4 × ℝ) := ray h x.1.2 x.2.1 x.2.2
    have cp : Continuous path := by
      unfold path ray
      have := continuous_L
      fun_prop
    have cv : Continuous veil := by
      have nl (s : ℝ) : 0 < Real.log (2 + |s|) :=
        Real.log_pos (by linarith [abs_nonneg s])
      unfold veil
      have ca : Continuous (fun x : ℝ => 2 + |x|) := continuous_const.add continuous_id.abs
      exact continuous_const.div (ca.mul ((ca.log (by intro; positivity)).pow 2))
        (by intro s; have := nl s; positivity)
    have cb : ContinuousOn (fun x => jnorm j (fderiv ℝ (f x.1)) (path x) / veil x.2.2) K := by
      intro x hx
      apply ContinuousWithinAt.div _ ((cv.comp (continuous_snd.comp continuous_snd)).continuousWithinAt)
        (veil_pos _).ne'
      have ht : Tendsto Prod.fst (𝓝[K] x) (𝓝[domain b] x.1) :=
        continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hy => hy.1)
      have t₁ := (reg x.1 hx.1 (path x)).fderiv_right (Nat.cast_add_one j).ge
      have t₂ := t₁.tendsto_jnorm (k := j) le_rfl
      have t₃ := t₂.comp (ht.prodMk cp.continuousWithinAt)
      exact t₃
    obtain ⟨D, hD⟩ := compact.bddAbove_image cb
    refine ⟨max C D, fun p hp z hz s hs => ?_⟩
    rw [← div_le_iff₀ (veil_pos s)]
    rcases lt_or_ge (2*R) s with g|g
    · exact le_max_of_le_left ((div_le_iff₀ (veil_pos s)).mpr (hC p hp z hz s g).2)
    · exact le_max_of_le_right (hD ⟨(p,z,s), ⟨hp, by simpa using hz, hs.le, g⟩, rfl⟩)

/-! ## Main transport estimate -/

variable [Zoom]

/-- Regularity of a parameter family. -/
def Reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (Field E)) : Prop :=
  ∀ j, Ev (ContinuousJets j b f)

lemma Reg.cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Field E)} (hf : Reg f) (j : ℕ) {p : Hy Par} (hp : Ev (p ∈ domain b)) :
    Ev (ContDiff ℝ j (f p)) := by
  filter_upwards [hf j, hp] with i hi hp
  exact contDiff_iff_contDiffAt.mpr fun z => (hi p hp z).contDiffAt

/-- Bounds required for a source in the iteration. -/
structure Force (h : Hy Half) (q : ℕ) (f : Hy (Field ℝ)) : Prop where
  reg : Reg f
  size {p : Hy Par} {z : Hy (V 4)} {d : Hy ℝ} (hp : Ev (p ∈ domain b)) (hz : Ev (Lit b h z d)) :
    AllJetAt (slack z) (d^q / M z) (f p) z
  diff {p : Hy Par} {z : Hy (V 4)} {d : Hy ℝ} (hp : Ev (p ∈ domain b)) (hz : Ev (Lit b h z d)) :
    AllJetAt (slack z) (d^q * flux p.2 z) (fderiv ℝ (f p)) z

/-- Bounds obtained for a phase or phase correction. -/
structure Echo (h : Hy Half) (q : ℕ) (u : Hy (Field ℝ)) : Prop where
  reg : Reg u
  zero : Ev (∀ p ∈ domain b, u p 0 = 0)
  diff {p : Hy Par} {z : Hy (V 4)} {d : Hy ℝ} (hp : Ev (p ∈ domain b)) (hz : Ev (Lit b h z d)) :
    AllJetAt (slack z) (d^q / M z) (fderiv ℝ (u p)) z

variable [Early] {h : Hy Half} {q : ℕ} {f : Hy (Field ℝ)}

lemma Force.swept (hf : Force h q f) (j : ℕ) :
    Ev (Swept j b h f) := by
  refine Ev.mp ?_ ((hf.reg (j+1)).mono fun g => Swept.of_far g)
  refine ev_forall.mpr fun R => ev_imp.mpr fun hR =>
    ev_exists.mpr ⟨R * b⁻¹, ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_⟩
  let w : Hy (V 4) := ray h p.2 z s
  have far : Ev (Lit b h w 1 ∧ s ≤ 2 * M w) := by
    filter_upwards [b_open, hR, hz, hs] with i hb hR hz hs
    have t : s/2 ≤ h.sign * w 0 := by
      have g : |z 0| ≤ R := (norm_le_pi_norm z 0).trans hz
      rw [abs_le] at g
      unfold w
      cases h <;> simp [ray, L] <;> linarith
    refine ⟨Lit.of_time hb (by linarith), ?_⟩
    have : h.sign * w 0 ≤ rad w := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sign, one_mul]
      exact time_rad w
    unfold M
    linarith
  have uu : Ev (|U p.2 w| ≤ 2 * (√↑(4 : ℕ) * R)) := by
    filter_upwards [hp, hz] with i hp hz
    rw [show U p.2 w = _ from U_ray _ hp.2 z s]
    exact (abs_U hp.2 z).trans (by gcongr; exact (rad_le z).trans (by gcongr))
  have v := (hf.size hp far.left).val
  have d := (hf.diff hp far.left j).bound
  simp only [Real.norm_eq_abs, one_pow] at v d
  refine Ev.and ?_ ?_
  · ugrow [slack_coarse v, hR, hs, far.right, b_tick]
  · have fl : flux p.2 w ≲ R / M w ^ 2 := by
      unfold flux
      ugrow [uu, hR, M_tick w]
    have vl := veil_log (z := w) (s := s) (by ugrow [hs, hR, far.right, M_tick w, b_tick])
    have d' : jnorm j (fderiv ℝ (f p)) w ≲[slack w] R * veil s / M w := by
      ugrow [d, vl, fl, hs, hR, far.right, M_tick w]
    ugrow [slack_coarse d', M_tick w, hR, vl.1, b_tick]

lemma Force.echo (hf : Force h q f) : Echo h (q+2) (response h f) := by
  refine ⟨?_, .of_forall (fun _ _ => sweep_zero ..), ?_⟩
  · intro j
    filter_upwards [hf.swept j] with i g p hp z
    exact (g.response_reg p hp z).of_le (by exact_mod_cast Nat.le_succ j)
  · intro p z d hp hz j
    have hn : Ev (rad p.2 = 1) := hp.mono fun g => g.2
    have hi := flux_bound (f := fun s => jnorm j (fderiv ℝ (f p)) (ray h p.2 z s))
      (A := d^q) hn hz fun s hs => (hf.diff hp (by
        filter_upwards [hz, hn, hs] with i hz hn hs using (hz.shift hn hs.le).1) j).bound
    simp only [pow_add]
    apply JetAt.of_bound hi
    filter_upwards [hf.swept j, hp] with i g hp
    exact ⟨(g.response_reg p hp z).contDiffAt.fderiv_right (Nat.cast_add_one j).ge,
      g.jet_le p hp z⟩

lemma Force.transport (hf : Force h q f) :
    Ev (∀ p ∈ domain b, ∀ z, fderiv ℝ (response h f p) z (L p.2) = f p z) :=
  (hf.swept 0).mono fun g => g.transport

lemma Echo.value (hf : Echo h q f)
    {p : Hy Par} (hp : Ev (p ∈ domain b))
    {z : Hy (V 4)} {d : Hy ℝ} (hz : Ev (Lit b h z d)) :
    f p z ≲[slack z] d^q := by
  refine radial_bound ?_ (fun s hs => (hf.diff hp ?_).val)
  · simpa using (hf.reg.cd 1 hp).and (hp.mp (hf.zero.mono fun g => g p))
  · filter_upwards [hz, hs] with i g using g.scale

end

/-!
# Picard iteration for the phase

We use the first two transports from the formal series. Then in the
strong construction we iterate with the same flat transport to get
very high accuracy. This plays the role of the manuscript's characteristic
correction of a formal phase: here we don't need exact solutions.

The metric perturbation and phase correction are written
`a*(k₁ + a*k₂ + a²*k₃)`, `a*(u₁ + a*u₂ + a²*w)`.
We improve w by sweeping the normalized residual, overspilling the
number of improvements to get eikonal error negligible to every order.
Uniform bounds on an internal family of tilted sides (with fixed powers
of the tilt cost) simplify this last step.
-/
section

/-! ## Elementary eikonal algebra -/

local notation "η" => eta 4

section
open _root_.Matrix

lemma metric_eq (k : Tensor) (z) : metric k z = η + mat (k z) := by
  rw [metric, map_add, Pulse.mat_mink]

lemma metric_sym (k : Tensor) (z) : (metric k z).IsSymm := isSymm_mat _

def row : (V 4 →L[ℝ] ℝ) →L[ℝ] V 4 :=
  .pi fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)

lemma grad_row (u : V 4 → ℝ) (z) :
    grad u z = row (fderiv ℝ u z) := rfl

lemma grad_sub {u v : V 4 → ℝ} {z} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    grad (u - v) z = grad u z - grad v z := by
  rw [grad_row, grad_row, grad_row, fderiv_sub hu hv, map_sub]

lemma grad_smul (a : ℝ) (u : V 4 → ℝ) (z) :
    grad (a • u) z = a • grad u z := grad_const_smul ..

lemma cd_U (n : V 3) {j} : ContDiff ℝ j (U n) :=
  (dotProductB (tx 1 (-n))).contDiff

lemma diff_U (n : V 3) (z) : DifferentiableAt ℝ (U n) z :=
  (dotProductB (tx 1 (-n))).differentiableAt

lemma grad_U (n : V 3) (z) : grad (U n) z = tx 1 (-n) := by
  rw [grad_row, show U n = (dotProductB (tx 1 (-n))) from rfl, ContinuousLinearMap.fderiv]
  funext i
  change _ ⬝ᵥ Pi.single i 1 = _
  simp

lemma eta_L (n : V 3) : η *ᵥ L n = -tx 1 (-n) := by
  funext i
  rw [eta_mulVec_apply, L]
  refine Fin.cases ?_ ?_ i
  · simp
  · simp

lemma L_null {n : V 3} (hn : rad n = 1) : L n ⬝ᵥ η *ᵥ L n = 0 := by
  rw [eta_L, dotProduct_neg, split_dot, L, sp_tx, sp_tx, dotProduct_neg, ← rad_sq, hn]
  simp

lemma adjoint {g : Mat 4 4} (hg : g.IsSymm) (v w : V 4) :
    (g *ᵥ v) ⬝ᵥ w = v ⬝ᵥ g *ᵥ w :=
  (dotProduct_comm ..).trans (bil_comm hg ..)

variable {u : V 4 → ℝ} {k : Tensor} {a : ℝ} {z : V 4}

lemma gradient_eq (n : V 3) (hu : DifferentiableAt ℝ u z) (a : ℝ) (k : Tensor) :
    grad (U n - a • u) z =
      -(metric (a • k) z *ᵥ L n + a • (grad u z - mat (k z) *ᵥ L n)) := by
  rw [grad_sub (diff_U n z) (hu.const_smul a), grad_smul, grad_U,
    metric_eq, Pi.smul_apply, map_smul, add_mulVec, eta_L, smul_mulVec, smul_sub]
  abel

lemma velocity (n : V 3) (hu : DifferentiableAt ℝ u z)
    (hg : IsUnit (metric (a • k) z).det) :
    let g := metric (a • k) z
    g⁻¹ *ᵥ grad (U n - a • u) z =
      -(L n + a • (g⁻¹ *ᵥ (grad u z - mat (k z) *ᵥ L n))) := by
  intro g
  rw [gradient_eq _ hu _ k, mulVec_neg, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hg, one_mulVec, mulVec_smul]

/-- Exact splitting into transport and a quadratic term. -/
lemma eik_eq {n : V 3} (hn : rad n = 1) (hu : DifferentiableAt ℝ u z)
    (hg : IsUnit (metric (a • k) z).det) :
    let P := grad u z - mat (k z) *ᵥ L n
    let g := metric (a • k) z
    eik (a • k) (U n - a • u) z =
      a * (2 * (grad u z ⬝ᵥ L n) - LL n k z) + a^2 * (P ⬝ᵥ g⁻¹ *ᵥ P) := by
  intro P g
  rw [eik, bil, velocity _ hu hg]
  change _ ⬝ᵥ -(L n + a • (g⁻¹ *ᵥ P)) = _
  rw [gradient_eq _ hu _ k, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_add, dotProduct_smul,
    add_dotProduct, smul_dotProduct,
    add_dotProduct, smul_dotProduct, dotProduct_comm (g *ᵥ _) (L n),
    adjoint (metric_sym ..), mulVec_mulVec, mul_nonsing_inv _ hg, one_mulVec, dotProduct_comm _ P]
  have gl : L n ⬝ᵥ g *ᵥ L n = a * LL n k z := by
    unfold g
    rw [metric_eq, add_mulVec, dotProduct_add, L_null hn, zero_add, Pi.smul_apply, map_smul,
      smul_mulVec, dotProduct_smul]
    rfl
  have pl : P ⬝ᵥ L n = grad u z ⬝ᵥ L n - LL n k z := by
    rw [LL, bil, dotProduct_comm (L n), ← sub_dotProduct]
  rw [gl, pl]
  simp only [smul_eq_mul]
  ring

end

/-! ## Bookkeeping for families -/

section
variable [Zoom] {h : Hy Half}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f g : Hy (Field E)}

lemma Reg.zero : Reg (fun _ _ => (0:E)) :=
  fun _ => .of_forall fun _ _ _ => tendsCAt_const tendsto_const_nhds

lemma Reg.smooth (hf : Reg f) :
    Ev (∀ p ∈ domain b, Differentiable ℝ (f p)) := by
  filter_upwards [hf 1] with i hi p hp z
  exact (hi p hp z).contDiffAt.differentiableAt (by simp)

lemma Reg.add (hf : Reg f) (hg : Reg g) : Reg (fun p x => f p x + g p x) := by
  intro j
  filter_upwards [hf j, hg j] with i h k p hp z using (h p hp z).add (k p hp z)

lemma Reg.sub (hf : Reg f) (hg : Reg g) : Reg (fun p x => f p x - g p x) := by
  intro j
  filter_upwards [hf j, hg j] with i h k p hp z using (h p hp z).sub (k p hp z)

lemma Reg.scale (hf : Reg f) {c : Hy (Par → ℝ)} (hc : Ev (Continuous c)) :
    Reg (fun p x => c p • f p x) := by
  intro j
  filter_upwards [hf j, hc] with i hi hc p hp z
  exact (tendsCAt_const hc.continuousWithinAt).smul (hi p hp z)

structure BoundField (h : Hy Half) (A : Hy (ℝ → ℝ → ℝ)) (f : Hy (Field E)) : Prop where
  reg : Reg f
  size {p : Hy Par} {z : Hy (V 4)} {d : Hy ℝ} (hp : Ev (p ∈ domain b)) (hz : Ev (Lit b h z d)) :
    AllJetAt (slack z) (A d (M z)) (f p) z

namespace BoundField
variable {A B : Hy (ℝ → ℝ → ℝ)}

lemma mono (hf : BoundField h A f)
    (hle : ∀ d m : Hy ℝ, Ev (1 ≤ d ∧ d ≤ b ^ (-0.001 : ℝ) ∧ 1 ≤ m) → A d m ≲ B d m) :
    BoundField h B f := by
  refine ⟨hf.reg, fun {p z d} hp hz => (hf.size hp hz).mono ?_⟩
  ugrow [hle d (M z) (hz.mono fun g => ⟨g.1, g.2.1, one_M _⟩)]

lemma add (hf : BoundField h A f) (hg : BoundField h A g) :
    BoundField h A (fun p x => f p x + g p x) :=
  ⟨hf.reg.add hg.reg, fun hp hz => (hf.size hp hz).add (hg.size hp hz)⟩

lemma sub (hf : BoundField h A f) (hg : BoundField h A g) :
    BoundField h A (fun p x => f p x - g p x) :=
  ⟨hf.reg.sub hg.reg, fun hp hz => (hf.size hp hz).sub (hg.size hp hz)⟩

lemma map (hf : BoundField h A f) (L : E →L[ℝ] F) :
    BoundField h A (fun p x => L (f p x)) :=
  ⟨fun j => (hf.reg j).mono fun g _ hp x => (g _ hp x).clm L,
    fun hp hz => (hf.size hp hz).map L⟩

lemma bi {v : Hy (Field F)} (hf : BoundField h A f) (hg : BoundField h B v)
    (L : E →L[ℝ] F →L[ℝ] G) :
    BoundField h (fun d m => A d m * B d m) (fun p x => L (f p x) (v p x)) := by
  refine ⟨?_, fun hp hz => (hf.size hp hz).bilinear L (hg.size hp hz)⟩
  intro j
  filter_upwards [hf.reg j, hg.reg j] with i a b p hp x
  exact ((a p hp x).clm L).clm_apply (b p hp x)

lemma scale {c : Hy (Par → ℝ)} {S : Hy ℝ} (hf : BoundField h A f) (hc : Ev (Continuous c))
    (hb : ∀ p : Hy Par, Ev (p ∈ domain b) → c p ≲ S) :
    BoundField h (fun d m => S * A d m) (fun p x => c p • f p x) :=
  ⟨hf.reg.scale hc, fun {p _ _} hp hz => (hf.size hp hz).const_smul (by ugrow [hb p hp])⟩

lemma amp (hf : BoundField h A f) :
    BoundField h (fun d m => b ^ (0.49 : ℝ) * A d m) (fun p x => p.1 • f p x) := by
  refine hf.scale (.of_forall continuous_fst) fun p hp => ?_
  have a : Ev (|p.1| ≤ b ^ (0.49 : ℝ)) := hp.mono (fun g => g.1)
  ugrow [a]

lemma line (h : Hy Half) : BoundField h (fun _ _ => 1) (fun p _ => L p.2) := by
  refine ⟨fun _ => .of_forall (fun _ _ _ => tendsCAt_const
    ((continuous_L.comp continuous_snd).continuousWithinAt)), ?_⟩
  intro p z d hp _
  have e : Ev (‖L p.2‖ ≤ 2) := hp.mono (fun g => (norm_le_rad _).trans (rad_L g.2))
  exact .const (by ugrow [e])

lemma along {k : Hy (Field (Ten ℝ))} (hk : BoundField h A k) :
    BoundField h A (fun p x => mat (k p x) *ᵥ L p.2) :=
  ((hk.map mat).bi (line h) mulVecB).mono (by intros; ugrow [])

end BoundField

variable {q : ℕ} {u v : Hy (Field ℝ)}

lemma Force.fast (hu : BoundField h (fun d m => d^q / m^2) u) : Force h q u := by
  refine ⟨hu.reg, ?_, ?_⟩
  · intro p z d hp hz
    exact (hu.size hp hz).mono (by ugrow [M_tick z])
  · intro p z d hp hz
    exact (hu.size hp hz).fderiv.mono (by unfold flux; ugrow [M_tick z])

lemma Force.sub (hu : Force h q u) (hv : Force h q v) :
    Force h q (fun p x => u p x - v p x) := by
  refine ⟨hu.reg.sub hv.reg, fun hp hz => (hu.size hp hz).sub (hv.size hp hz), ?_⟩
  intro p z d hp hz
  refine ((hu.diff hp hz).sub (hv.diff hp hz)).congr ?_
  filter_upwards [hu.reg.smooth, hv.reg.smooth, hp] with i gu gv hp
  exact .of_forall fun y => fderiv_sub (gu p hp y) (gv p hp y)

lemma Force.halve (hu : Force h q u) :
    Force h q (fun p x => (1/2:ℝ) • u p x) := by
  refine ⟨hu.reg.scale (.of_forall continuous_const), ?_, ?_⟩
  · exact fun hp hz => (hu.size hp hz).map ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ)
  · intro p z d hp hz
    refine ((hu.diff hp hz).map ((1/2:ℝ) • ContinuousLinearMap.id ℝ _)).congr ?_
    filter_upwards [hu.reg.smooth, hp] with i g hp
    exact .of_forall fun y => fderiv_const_smul (g p hp y) (1/2:ℝ)

lemma Echo.trivial (h : Hy Half) (q : ℕ) : Echo h q (fun _ _ => 0) := by
  refine ⟨Reg.zero, .of_forall (fun _ _ => rfl), fun _ _ => ?_⟩
  simp only [fderiv_fun_const]
  exact .zero

lemma Echo.grad_bound (hu : Echo h q u) :
    BoundField h (fun d m => d^q / m) (fun p => grad (u p)) := by
  refine ⟨?_, fun hp hz => (hu.diff hp hz).map row⟩
  intro j
  filter_upwards [hu.reg (j+1)] with i g p hp z
  exact ((g p hp z).fderiv_right (Nat.cast_add_one j).ge).clm row

lemma Echo.step {c : Hy ℝ} (hu : Echo h q u) (hv : Echo h q v) (hc : c ≲ 1) :
    Echo h q (fun p x => u p x + c • v p x) := by
  refine ⟨hu.reg.add (hv.reg.scale (.of_forall continuous_const)), ?_, ?_⟩
  · filter_upwards [hu.zero, hv.zero] with i a b p hp
    rw [a p hp, b p hp, smul_zero, add_zero]
  · intro p z d hp hz
    refine ((hu.diff hp hz).add (((hv.diff hp hz).const_smul (B := 1) (c := c)
      (by ugrow [hc])).mono (by ugrow []))).congr ?_
    filter_upwards [hu.reg.smooth, hv.reg.smooth, hp] with i a b hp
    exact .of_forall fun y => ((a p hp y).hasFDerivAt.add
      ((b p hp y).hasFDerivAt.const_smul c)).fderiv

structure RadField (k : Hy (Field (Ten ℝ))) : Prop where
  reg : Reg k
  rad {p : Hy Par} (hp : Ev (p ∈ domain b)) : Radiating (k p)

variable {k : Hy (Field (Ten ℝ))}

lemma RadField.const {k : Hy Tensor} (hk : Radiating k) : RadField (fun _ => k) := by
  refine ⟨?_, fun _ => hk⟩
  intro j
  refine ev_forall.mpr fun p => ev_imp.mpr fun _ => ev_forall.mpr fun z =>
    (hk.size z j).cd.mono fun g => g.tendsCAt

lemma RadField.bound (hk : RadField k) (h : Hy Half) :
    BoundField h (fun _ m => m⁻¹) k :=
  ⟨hk.reg, fun hp _ => (hk.rad hp).size _⟩

lemma RadField.force (hk : RadField k) (h : Hy Half) (q : ℕ) :
    Force h q (fun p => LL p.2 (k p)) := by
  have m {d : Hy ℝ} (hd : Ev (1 ≤ d)) : Ev (1 ≤ d^q) := hd.mono fun g => one_le_pow₀ g
  have bf := (BoundField.line h).bi (hk.bound h).along dotProductB
  refine ⟨bf.reg, fun hp hz => (bf.size hp hz).mono (by ugrow [m hz.left]), ?_⟩
  intro p z d hp hz
  exact ((hk.rad hp).null hp.right z).mono (by ugrow [m hz.left])

end

/-! ## The first two coefficients -/

structure Data where
  k₁ : Tensor
  k₂ : Tensor
  k₃ : ℝ → Tensor

namespace Data
variable (D : Data)

def k₂' (a : ℝ) := D.k₂ + a • D.k₃ a

def k' (a : ℝ) := D.k₁ + a • D.k₂' a

def k (a : ℝ) := a • D.k' a

def g (a : ℝ) := metric (D.k a)

def f₁ : Field ℝ := fun p z => (1/2:ℝ) • LL p.2 D.k₁ z

variable (h : Half)

def u₁ : Field ℝ := response h D.f₁

def P₁ (p : Par) (z : V 4) : V 4 :=
  grad (D.u₁ h p) z - mat (D.k₁ z) *ᵥ L p.2

def V₁ (p : Par) (z : V 4) : V 4 := η *ᵥ D.P₁ h p z

def f₂ : Field ℝ := fun p z =>
  (1/2:ℝ) • (LL p.2 D.k₂ z - D.P₁ h p z ⬝ᵥ D.V₁ h p z)

def u₂ : Field ℝ := response h (D.f₂ h)

variable (w : Field ℝ)

def u₂' (p : Par) : V 4 → ℝ := D.u₂ h p + p.1 • w p

def u (p : Par) : V 4 → ℝ := D.u₁ h p + p.1 • D.u₂' h w p

def phase (p : Par) : V 4 → ℝ := U p.2 - p.1 • D.u h w p

def err (p : Par) : V 4 → ℝ := eik (D.k p.1) (D.phase h w p)

def R (p : Par) (z : V 4) : V 4 :=
  grad (D.u₂ h p) z + p.1 • grad (w p) z - mat (D.k₂' p.1 z) *ᵥ L p.2

def P (p : Par) (z : V 4) : V 4 :=
  D.P₁ h p z + p.1 • D.R h w p z

def vel (p : Par) (z : V 4) : V 4 :=
  (D.g p.1 z)⁻¹ *ᵥ D.P h w p z

def f₃ (p : Par) (z : V 4) : ℝ :=
  (1/2:ℝ) • (LL p.2 (D.k₃ p.1) z -
    (D.R h 0 p z ⬝ᵥ D.V₁ h p z +
      (D.R h 0 p z - mat (D.k' p.1 z) *ᵥ D.V₁ h p z) ⬝ᵥ D.vel h 0 p z))

end Data

structure Ready [Zoom] (D : Hy Data) : Prop where
  one : Radiating D.k₁
  two : Radiating D.k₂
  three : RadField (fun p => D.k₃ p.1)

namespace Ready
variable [Zoom] [Early] {D : Hy Data} (hd : Ready D) (h : Hy Half)
include hd

omit [Early] in
lemma first : Force h 0 D.f₁ :=
  ((RadField.const hd.one).force h 0).halve

lemma echo₁ : Echo h 2 (D.u₁ h) := (hd.first h).echo

lemma p₁ : BoundField h (fun d m => d^2 / m) (D.P₁ h) :=
  (hd.echo₁ h).grad_bound.sub
    (((RadField.const hd.one).bound h).along.mono (by intro d m g; ugrow [g]))

lemma v₁ : BoundField h (fun d m => d^2 / m) (D.V₁ h) :=
  (hd.p₁ h).map (mulVecB η)

lemma second : Force h 4 (D.f₂ h) :=
  (((RadField.const hd.two).force h 4).sub (.fast
    (((hd.p₁ h).bi (hd.v₁ h) dotProductB).mono (by intros; ugrow [])))).halve

lemma echo₂ : Echo h 6 (D.u₂ h) := (hd.second h).echo

variable {p : Hy Par}

omit hd in
lemma amp_small (hp : Ev (p ∈ domain b)) : p.1 ≺[subp] 1 := by
  have h : Ev (|p.1| ≤ b ^ (0.49 : ℝ)) := hp.mono fun g => g.1
  ugrow [h, b_tick]

lemma size₂' (hp : Ev (p ∈ domain b)) (z : Hy (V 4)) :
    AllJetAt (slack z) (M z)⁻¹ (D.k₂' p.1) z :=
  (hd.two.size z).add ((((hd.three.rad hp).size z).const_smul
    ((amp_small hp).bound.mono (subp_slack z))).mono (by ugrow []))

lemma size' (hp : Ev (p ∈ domain b)) (z : Hy (V 4)) :
    AllJetAt (slack z) (M z)⁻¹ (D.k' p.1) z :=
  (hd.one.size z).add (((hd.size₂' hp z).const_smul
    ((amp_small hp).bound.mono (subp_slack z))).mono (by ugrow []))

lemma size (hp : Ev (p ∈ domain b)) (z : Hy (V 4)) :
    AllJetAt (slack z) (p.1 / M z) (D.k p.1) z :=
  ((hd.size' hp z).const_smul (c := p.1) (.refl _)).mono (by ugrow [])

lemma near_metric (hp : Ev (p ∈ domain b)) (z : Hy (V 4)) :
    Near (𝓝 η) (D.g p.1 z) := by
  have n : Near (𝓝 0) (D.k p.1 z) := by
    rw [← nearAt_zero_iff, nearAt_nhds_iff (by ustd []), Budget.level_zero]
    simp only [dist_zero_right]
    ugrow [slack_round (hd.size hp z).val, amp_small hp, M_tick z]
  have t : Tendsto (fun x => mat (Pulse.mink + x)) (𝓝 0) (𝓝 η) := by
    have c : Continuous (fun x => mat (Pulse.mink + x)) := by fun_prop
    simpa only [add_zero, Pulse.mat_mink] using c.tendsto 0
  exact n.map t

lemma unit : Ev (∀ p ∈ domain b, ∀ z, IsUnit (D.g p.1 z).det) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun z => ?_
  have v : ∀ᶠ g in 𝓝 η, IsUnit g.det := by
    simp only [isUnit_iff_ne_zero]
    exact contDiff_det (k := 0) |>.continuous.continuousAt.eventually_ne (by simp [det_eta])
  have t := Tendsto.eventually (hd.near_metric hp z) v
  exact t

lemma bound₂' :
    BoundField h (fun _ m => m⁻¹) (fun p => D.k₂' p.1) :=
  ⟨(RadField.const hd.two).reg.add (hd.three.reg.scale (.of_forall continuous_fst)),
    fun hp _ => hd.size₂' hp _⟩

lemma bound' :
    BoundField h (fun _ m => m⁻¹) (fun p => D.k' p.1) :=
  ⟨(RadField.const hd.one).reg.add ((hd.bound₂' h).reg.scale (.of_forall continuous_fst)),
    fun hp _ => hd.size' hp _⟩

lemma inv :
    BoundField h (fun _ _ => 1) (fun p z => (D.g p.1 z)⁻¹) := by
  have a : BoundField h (fun _ _ => 1) (fun p => D.k p.1) :=
    (hd.bound' h).amp.mono (by intro d m g; ugrow [g, b_tick])
  constructor
  · intro j
    filter_upwards [a.reg j, hd.unit] with i g u p hp z
    exact (((tendsCAt_const tendsto_const_nhds).add (g p hp z)).clm mat).post
      (contDiffAt_matrix_inv (u p hp z).ne_zero)
  · intro p z d hp hz
    have e : AllJetAt (slack z) 1 (D.g p.1) z :=
      ((AllJetAt.const (by ugrow [])).add (a.size hp hz)).map mat
    exact e.comp_left (.of_near (contDiffAt_matrix_inv (by simp [det_eta]))
      (hd.near_metric hp z))

variable {h} {w : Hy (Field ℝ)}

lemma remainder (hw : Echo h 10 w) :
    BoundField h (fun d m => d^6 / m) (D.R h w) :=
  ((hd.echo₂ h).grad_bound.add (hw.grad_bound.amp.mono
      (by intro d m g; ugrow [g, b_tick]))).sub
    ((hd.bound₂' h).along.mono (by intro d m g; ugrow [g]))

lemma vel (hw : Echo h 10 w) :
    BoundField h (fun d m => d^2 / m) (D.vel h w) :=
  ((hd.inv h).bi ((hd.p₁ h).add ((hd.remainder hw).amp.mono
    (by intro d m g; ugrow [g, b_tick]))) mulVecB).mono (by intros; ugrow [])

lemma third (h : Hy Half) : Force h 8 (D.f₃ h) := by
  have r := hd.remainder (Echo.trivial h _)
  have v := hd.vel (Echo.trivial h _)
  have s := r.sub ((((hd.bound' h).map mat).bi (hd.v₁ h) mulVecB).mono
    (by intro d m g; ugrow [g]))
  exact ((hd.three.force h 8).sub (.fast (((r.bi (hd.v₁ h) dotProductB).add
    (s.bi v dotProductB)).mono (by intros; ugrow [])))).halve

end Ready

/-! ## Residual recursion

Here are the formulas. With k′ the metric perturbation divided by a, u
the full correction divided by a, put
`P = grad u − k′ L = P₁ + a R`, `vel = g⁻¹ P`. Then
`err = a(2 ∂_L u − k′(L,L)) + a² P·vel` by `eik_eq`.
Apply the first and second transport equations. This cancels
against the constant and linear parts of the parenthesis, yielding
`residual`.

* To expose cubic smallness at the start, write
  `P·vel − P₁·V₁ = a(R·V₁ + (R − k′ V₁)·vel)`.
  Thus the initial error (w=0) equals `−2a³ f₃`. We already have the
  requisite radiative bounds on `f₃`.
* If the current error has form `−2a³ c f`, sweep f and add
  c times the response to w. In the new error, by transport,
  this leaves only a difference of the quadratic terms; in
  particular we gain the additional factor a (`step`).
* We bank a b^0.25 improvement per step, using the room between
  b^0.25 and b^0.49 to absorb tilt losses.
-/

namespace Data

open _root_.Matrix

structure Solving (D : Data) (h : Half) (p : Par) (z : V 4) : Prop where
  unit : IsUnit (D.g p.1 z).det
  direction : rad p.2 = 1
  diff₁ : DifferentiableAt ℝ (D.u₁ h p) z
  diff₂ : DifferentiableAt ℝ (D.u₂ h p) z
  tr₁ : fderiv ℝ (D.u₁ h p) z (L p.2) = D.f₁ p z
  tr₂ : fderiv ℝ (D.u₂ h p) z (L p.2) = D.f₂ h p z

namespace Solving
variable {D : Data} {h : Half} {p : Par} {z : V 4} (s : Solving D h p z) {w : Field ℝ}
include s

lemma grad_u (hw : DifferentiableAt ℝ (w p) z) :
    grad (D.u h w p) z =
      grad (D.u₁ h p) z + p.1 • (grad (D.u₂ h p) z + p.1 • grad (w p) z) := by
  have add {f g : V 4 → ℝ} (a : DifferentiableAt ℝ f z) (b : DifferentiableAt ℝ g z) :
      grad (f + g) z = grad f z + grad g z := grad_add a b
  rw [u, u₂', add s.diff₁ ((s.diff₂.add (hw.const_smul _)).const_smul _),
    grad_smul, add s.diff₂ (hw.const_smul _), grad_smul]

lemma residual (hw : DifferentiableAt ℝ (w p) z) :
    D.err h w p z =
      p.1^3 * (2 * fderiv ℝ (w p) z (L p.2) - LL p.2 (D.k₃ p.1) z) +
      p.1^2 * ((D.P h w p z ⬝ᵥ D.vel h w p z) - D.P₁ h p z ⬝ᵥ D.V₁ h p z) := by
  have du : DifferentiableAt ℝ (D.u h w p) z :=
    s.diff₁.add ((s.diff₂.add (hw.const_smul p.1)).const_smul p.1)
  have pp : grad (D.u h w p) z - mat (D.k' p.1 z) *ᵥ L p.2 = D.P h w p z := by
    rw [s.grad_u hw, k', Pi.add_apply, Pi.smul_apply, map_add, map_smul, add_mulVec,
      smul_mulVec, P, P₁, R, smul_sub]
    abel
  have kk : LL p.2 (D.k' p.1) z =
      LL p.2 D.k₁ z + p.1 * (LL p.2 D.k₂ z + p.1 * LL p.2 (D.k₃ p.1) z) := by
    simp only [LL, bil, k', k₂', Pi.add_apply, Pi.smul_apply, map_add, map_smul,
      add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [err, phase, k, eik_eq s.direction du s.unit, pp, kk, s.grad_u hw]
  rw [show (metric (p.1 • D.k' p.1) z)⁻¹ *ᵥ D.P h w p z = D.vel h w p z from rfl]
  simp only [add_dotProduct, smul_dotProduct, grad_dot, s.tr₁, s.tr₂, f₁, f₂, smul_eq_mul]
  ring

lemma initial :
    D.err h 0 p z = -(2 * p.1^3 * D.f₃ h p z) := by
  let v := D.V₁ h p z
  let R := D.R h 0 p z
  let p₁ := D.P₁ h p z
  let g := D.g p.1 z
  let K := R - mat (D.k' p.1 z) *ᵥ v
  let V := D.vel h 0 p z
  have gv : g *ᵥ v + p.1 • K = p₁ + p.1 • R := by
    have flat : η *ᵥ v = p₁ := by
      rw [show v = η *ᵥ p₁ from rfl, mulVec_mulVec, eta_mul_eta, one_mulVec]
    rw [show g = η + p.1 • mat (D.k' p.1 z) by
      unfold g Data.g; rw [metric_eq, k, Pi.smul_apply, map_smul]]
    rw [add_mulVec, flat, smul_mulVec]
    unfold K
    rw [smul_sub]
    abel
  have gV : g *ᵥ V = p₁ + p.1 • R := by
    change g *ᵥ (g⁻¹ *ᵥ _) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ s.unit, one_mulVec]
    rfl
  have zero : fderiv ℝ ((0 : Field ℝ) p) z (L p.2) = 0 := by simp
  rw [s.residual (w := 0) (differentiableAt_const 0), zero]
  let l := LL p.2 (D.k₃ p.1) z
  change p.1^3 * (2*0 - l) + p.1^2 * ((p₁ + p.1 • R) ⬝ᵥ V - p₁ ⬝ᵥ v) =
    -(2 * p.1^3 * (1/2 * (l - (R ⬝ᵥ v + K ⬝ᵥ V))))
  have sym : g.IsSymm := metric_sym ..
  rw [← gv, add_dotProduct, adjoint sym, gV, dotProduct_comm v, add_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]
  ring

lemma step {t : Field ℝ} {c : ℝ} (hw : DifferentiableAt ℝ (w p) z)
    (ht : DifferentiableAt ℝ (t p) z)
    (he : D.err h w p z = -(2 * p.1^3 * (c * fderiv ℝ (t p) z (L p.2)))) :
    let w' := w + c • t
    D.err h w' p z =
      p.1^4 * c * (grad (t p) z ⬝ᵥ (D.vel h w p z + D.vel h w' p z)) := by
  intro w'
  have hw' : DifferentiableAt ℝ (w' p) z := hw.add (ht.const_smul c)
  have diff : fderiv ℝ (w' p) z = fderiv ℝ (w p) z + c • fderiv ℝ (t p) z :=
    (hw.hasFDerivAt.add (ht.hasFDerivAt.const_smul c)).fderiv
  have dg : grad (w' p) z = grad (w p) z + c • grad (t p) z := by
    rw [grad_row, diff, map_add, map_smul]; rfl
  let V := D.vel h w p z
  let V' := D.vel h w' p z
  have dp : D.P h w' p z - D.P h w p z = (p.1^2 * c) • grad (t p) z := by
    simp only [P, R, dg, sq, mul_smul, smul_sub, smul_add]
    abel
  have sym : (D.g p.1 z)⁻¹.IsSymm := (metric_sym ..).inv
  have cross : D.P h w' p z ⬝ᵥ V = D.P h w p z ⬝ᵥ V' := bil_comm sym ..
  have de := congrArg (fun x => x ⬝ᵥ (V + V')) dp
  rw [sub_dotProduct, dotProduct_add, dotProduct_add (D.P h w p z), cross, smul_dotProduct,
    smul_eq_mul] at de
  rw [s.residual hw] at he
  rw [s.residual hw', diff, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  unfold V V' at de
  linear_combination he + p.1^2 * de

end Solving
end Data

def ExactStep (b : ℝ) (D : Data) (h : Half) (w f : Field ℝ) (c : ℝ) : Prop :=
  ∀ p ∈ domain b, ∀ z, D.err h w p z = -(2 * p.1^3 * (c * f p z))

variable [Zoom]

structure Quiet (D : Hy Data) (h : Hy Half) (w : Hy (Field ℝ)) (c : Hy ℝ) : Prop where
  echo : Echo h 10 w
  err {p : Hy Par} {z : Hy (V 4)} {d : Hy ℝ} (hp : Ev (p ∈ domain b)) (hz : Ev (Lit b h z d)) :
    AllJetAt (slack z) (p.1^3 * c * (d^8 / M z)) (D.err h w p) z

variable {D : Hy Data} {h : Hy Half} {w f : Hy (Field ℝ)} {c : Hy ℝ}

lemma quiet_of_exact (hw : Echo h 10 w) (hf : Force h 8 f) (hs : Ev (ExactStep b D h w f c)) :
    Quiet D h w c := by
  refine ⟨hw, fun {p z d} hp hz => ?_⟩
  refine ((hf.size hp hz).const_smul (c := -(2 * p.1^3 * c)) (by ugrow [])).congr ?_
  filter_upwards [hs, hp] with i g hp
  exact .of_forall fun y => by simp only [g p hp, smul_eq_mul]; ring

variable [Early]

namespace Ready
variable (hd : Ready D)
include hd

lemma solves (h : Hy Half) : Ev (∀ p ∈ domain b, ∀ z, D.Solving h p z) := by
  filter_upwards [hd.unit, (hd.echo₁ h).reg.smooth, (hd.echo₂ h).reg.smooth,
    (hd.first h).transport, (hd.second h).transport] with i g₁ g₂ g₃ g₄ g₅ p hp z
  exact ⟨g₁ p hp z, hp.2, g₂ p hp z, g₃ p hp z, g₄ p hp z, g₅ p hp z⟩

lemma start (h : Hy Half) : Ev (ExactStep b D h 0 (D.f₃ h) 1) := by
  filter_upwards [hd.solves h] with i g p hp z using (by rw [one_mul]; exact (g p hp z).initial)

lemma quiet_start (h : Hy Half) : Quiet D h 0 1 :=
  quiet_of_exact (Echo.trivial h _) (hd.third h) (hd.start h)

def Can (D : Hy Data) (h : Hy Half) (c : Hy ℝ) : Prop :=
  ∃ w f : Hy (Field ℝ), Echo h 10 w ∧ Force h 8 f ∧ Ev (ExactStep b D h w f c)

lemma improve (ha : Can D h c) (hc : c ≲ 1) :
    Can D h (c * b ^ (0.25 : ℝ)) := by
  obtain ⟨w, f, hw, hf, hs⟩ := ha
  let t : Hy (Field ℝ) := response h f
  have ht : Echo h 10 t := hf.echo
  let w' : Hy (Field ℝ) := w + c • t
  have hw' : Echo h 10 w' := hw.step ht hc
  let k : Hy (Par → ℝ) := fun p => -p.1 / (2 * b ^ (0.25 : ℝ))
  refine ⟨w', fun p z => k p • (grad (t p) z ⬝ᵥ (D.vel h w p z + D.vel h w' p z)),
    hw', .fast ?_, ?_⟩
  · have kc : Ev (Continuous k) := .of_forall (continuous_fst.neg.div_const _)
    have kb (p : Hy Par) (hp : Ev (p ∈ domain b)) : k p ≲ b ^ (0.24 : ℝ) := by
      have g : Ev (|p.1| ≤ b ^ (0.49 : ℝ)) := hp.mono fun a => a.1
      unfold k
      ugrow [g, b_tick]
    exact ((ht.grad_bound.bi ((hd.vel hw).add (hd.vel hw')) dotProductB).scale kc kb).mono
      (by intro d m g; ugrow [g, b_tick])
  · filter_upwards [hs, hd.solves h, hw.reg.smooth, ht.reg.smooth, hf.transport, b_pos]
      with i g solve a a' e hb p hp z
    have r := g p hp z
    rw [← e p hp z] at r
    refine ((solve p hp z).step (a p hp z) (a' p hp z) r).trans ?_
    change p.1^4 * c * (grad (t p) z ⬝ᵥ (D.vel h w p z + D.vel h w' p z)) = _
    simp only [k, smul_eq_mul]
    field_simp

lemma repeat_step (h : Hy Half) (j : ℕ) :
    Can D h ((b ^ (0.25 : ℝ)) ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact ⟨0, D.f₃ h, Echo.trivial h _, hd.third h, hd.start h⟩
  | succ j ih =>
    simp only [pow_succ]
    refine hd.improve ih ?_
    have e : Ev (0 ≤ (b ^ (0.25 : ℝ)) ^ j ∧ (b ^ (0.25 : ℝ)) ^ j ≤ 1) := by
      filter_upwards [b_pos, b_lt] with i hb hl
      exact ⟨by positivity, pow_le_one₀ (by positivity)
        (Real.rpow_le_one hb.le hl.le (by norm_num))⟩
    ugrow [e]

lemma quiet_j (h : Hy Half) (j : ℕ) : ∃ w : Hy (Field ℝ), Quiet D h w (b^j) := by
  obtain ⟨w, f, hw, hf, hs⟩ := hd.repeat_step h (4*j)
  refine ⟨w, quiet_of_exact hw hf ?_⟩
  filter_upwards [hs, b_pos] with i hs hb
  have e : (b ^ (0.25 : ℝ)) ^ (4:ℕ) = b := by
    rw [← Real.rpow_mul_natCast hb.le]
    norm_num
  rwa [pow_mul, e] at hs

end Ready

/-! ## Overspilling -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Through (b : ℝ) (j : ℕ) (A : ℝ) (u : V 4 → E) (z : V 4) : Prop :=
  ContDiffAt ℝ j u z ∧ |jnorm j u z| ≤ (b⁻¹ * M z) ^ (1 / (j+1:ℝ)) * |A|

variable {A : Hy ℝ} {u : Hy (V 4 → E)} {z : Hy (V 4)}

lemma through (g : AllJetAt (slack z) A u z) (j : ℕ) : Ev (Through b j A u z) := by
  refine (g j).cd.and ?_
  refine (M_huge z).bound_subpow_iff.mp (g j).bound _ (by ustd []) ?_
  exact .of_forall (by intro; positivity)

lemma of_through {N : Hy ℕ} (hn : Near atTop N) (g : Ev (Through b N A u z)) :
    AllJetAt (slack z) A u z := by
  have q : JetAt (slack z) N A u z := by
    refine ⟨g.left, (M_huge z).bound_subpow_iff.mpr fun ε hε hp => ?_⟩
    obtain ⟨e, he⟩ := std_zero_iff.mp hε
    have pos : 0 < e := ev_const.mp (by ugrow [hp, he])
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt pos
    have ev : Ev (j ≤ N) := Tendsto.eventually hn (eventually_ge_atTop j)
    filter_upwards [g, he, ev, (M_huge z).one_lt] with i g he h hi
    rw [he]
    refine g.2.trans ?_
    gcongr
    · exact hi.le
    · exact le_trans (by gcongr) hj.le
  exact fun j => q.of_le (Tendsto.eventually hn (eventually_ge_atTop j))
end

/-- Strong remainder in each half. -/
lemma Ready.advanced (hd : Ready D) :
    ∃ w : Hy (Half → Field ℝ), ∀ (h : Hy Half) (j : ℕ), Quiet D h (w h) (b^j) := by
  let check : Hy (ℕ → Half → Field ℝ → Prop) := fun j h w =>
    ContinuousJets j b w ∧ (∀ p ∈ domain b, w p 0 = 0) ∧
    ∀ p ∈ domain b, ∀ z d, Lit b h z d →
      Through b j (d^10 / M z) (fderiv ℝ (w p)) z ∧
      Through b j (p.1^3 * b^j * (d^8 / M z)) (D.err h w p) z
  have good (j : ℕ) : Ev (∀ h, ∃ w, check j h w) := by
    refine ev_forall.mpr fun h => ?_
    obtain ⟨w, hw⟩ := hd.quiet_j h j
    refine ev_exists.mpr ⟨w, (hw.echo.reg j).and (hw.echo.zero.and ?_)⟩
    exact ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun z =>
      ev_forall.mpr fun d => ev_imp.mpr fun hz =>
      (through (hw.echo.diff hp hz) j).and (through (hw.err hp hz) j)
  obtain ⟨N, hn, ex⟩ := overspill (fun j => ∀ h, ∃ w, check j h w) good
  have choice : Ev (∃ w : Half → Field ℝ, ∀ h, check N h (w h)) :=
    ex.mono fun e => ⟨fun h => (e h).choose, fun h => (e h).choose_spec⟩
  obtain ⟨w, all⟩ := ev_exists.mp choice
  refine ⟨w, fun h j => ?_⟩
  have hw := ev_forall.mp all h
  have hn' (j : ℕ) : Ev (j ≤ N) := Tendsto.eventually hn (eventually_ge_atTop j)
  refine ⟨⟨?_, hw.right.left, ?_⟩, ?_⟩
  · intro k
    filter_upwards [hw, hn' k] with i g le p hp z
    exact (g.1 p hp z).of_le (by exact_mod_cast le)
  · intro p z d hp hz
    apply of_through hn
    filter_upwards [hw, hp, hz] with i g hp hz using (g.2.2 p hp _ _ hz).1
  · intro p z d hp hz
    refine (of_through (A := p.1^3 * b^N * (d^8 / M z)) hn ?_).mono ?_
    · filter_upwards [hw, hp, hz] with i g hp hz using (g.2.2 p hp _ _ hz).2
    · have e : Ev (0 ≤ b^N ∧ b^N ≤ b^j) := by
        filter_upwards [b_open, hn' j] with i g le using
          ⟨pow_nonneg g.1.le _, pow_le_pow_of_le_one g.1.le g.2 le⟩
      ugrow [e]

end

/-!
# Phase estimates

* Angular variation of the first two transports. Rather than taking
  differentiated data at infinity we compare over long *finite* rays.
* Estimates including remainders.
* Saturating the strong phase correction, to use it in domains extending
  to very large widths.
-/
section

/-! ## Angular variation -/

/-- Estimate a derivative jet by integration back from a finite endpoint. -/
lemma jet_along {j : ℕ} {u f : V 4 → ℝ} {v : V 4} {T : ℝ}
    (hu : ContDiff ℝ (j+1:ℕ) u) (hf : ContDiff ℝ (j+1:ℕ) f)
    (he : ∀ x, fderiv ℝ u x v = f x)
    (ht : 0 ≤ T) (z : V 4) :
    jnorm j (fderiv ℝ u) z ≤ jnorm j (fderiv ℝ u) (z + T • v) +
      ∫ s in Ioc 0 T, jnorm (j+1) f (z + s • v) := by
  let back (x) := u (x + T • v)
  have hb : ContDiff ℝ (j+1:ℕ) back :=
    hu.comp (contDiff_id.add contDiff_const)
  have hi : back - u = fun x => ∫ s in Ioc 0 T, f (x + s • v) := by
    funext x
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => u (x + s • v))]
    · simp [back]
    · intro s _
      have hd : HasDerivAt (fun s => x + s • v) v s := by
        simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const v).const_add x
      rw [← he]
      exact (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd
    · exact (show Continuous (fun s => f (x + s • v)) from
        hf.continuous.comp (by fun_prop)).intervalIntegrable ..
  have hsub : fderiv ℝ u = fderiv ℝ back - fderiv ℝ (back - u) := by
    funext x
    rw [Pi.sub_apply, fderiv_sub (hb.differentiable (by simp) x)
      (hu.differentiable (by simp) x), sub_sub_cancel]
  nth_rewrite 1 [hsub]
  have cd {g : V 4 → ℝ} (hg : ContDiff ℝ (j+1:ℕ) g) :
      ContDiffAt ℝ j (fderiv ℝ g) z := hg.contDiffAt.fderiv_right (Nat.cast_add_one j).ge
  apply (jnorm_sub (cd hb) (cd (hb.sub hu))).trans
  apply add_le_add
  · rw [show fderiv ℝ back = fun x => fderiv ℝ u (x + T • v) from
      funext fun x => fderiv_comp_add_right _, jnorm_comp_add_right]
  · apply jnorm_fderiv_le.trans
    change jnorm _ (back - u) z ≤ _
    rw [hi]
    have ct : Continuous (fun p : ℝ × V 4 => jnorm (j+1) f (p.2 + p.1 • v)) :=
      hf.continuous_jnorm.comp (by fun_prop)
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
      (isCompact_closedBall z 1)).bddAbove_image ct.continuousOn
    have dom : JetDominated (volume.restrict (Ioc 0 T)) (j+1) (fun s x => f (x + s • v)) z := by
      refine ⟨.of_forall fun x =>
        (hf.continuous.comp (by fun_prop)).aestronglyMeasurable,
        _, Metric.closedBall_mem_nhds _ zero_lt_one, _, integrable_const C, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx
      refine ⟨(hf.comp (contDiff_id.add contDiff_const)).contDiffAt, ?_⟩
      rw [jnorm_comp_add_right]
      exact hC ⟨(s,x), ⟨Ioc_subset_Icc_self hs, hx⟩, rfl⟩
    simpa only [jnorm_comp_add_right] using dom.jnorm_le

variable [Zoom]

def Clear (h : Hy Half) (z : Hy (V 4)) : Prop :=
  ∃ d : Hy ℝ, Ev (Lit b h z d) ∧ d ≲[subp] 1

variable [Early] {h : Hy Half} {z : Hy (V 4)} {D : Hy Data} {p : Hy Par}

lemma Side.clear (hz : Side h z) : Clear h z := hz.lit

section
variable {q : ℕ} {u : Hy (Field ℝ)}

lemma Echo.decay (hu : Echo h q u) (hp : Ev (p ∈ domain b)) (hz : Clear h z) :
    AllJetAt (slack z) (M z)⁻¹ (fderiv ℝ (u p)) z := by
  obtain ⟨d, g, bd⟩ := hz
  have e : d^q ≲[subp] 1 := by simpa using bd.pow q
  exact (hu.diff hp g).mono (by ugrow [subp_slack z, e])

lemma Echo.val (hu : Echo h q u) (hp : Ev (p ∈ domain b)) (hz : Clear h z) :
    u p z ≲[slack z] 1 := by
  obtain ⟨d, g, bd⟩ := hz
  have e : d^q ≲[subp] 1 := by simpa using bd.pow q
  exact (hu.value hp g).trans (e.mono (subp_slack z))
end

section
variable {s x A : Hy ℝ}

lemma short_drop (hs : s ≲ b⁻¹) (hs' : Ev (0 < s)) (hsz : s ≲[subp] M z)
    (hx : x ≲[slack z] A / M z) : x ≲[subp] A / s := by
  by_cases hm : M z ≲ b⁻¹^2
  · ugrow [hx, slack_poly (z := z) (by ugrow [hm, b_tick]), hsz, hs']
  · ugrow [hm, slack_round hx, hs, hs', b_tick, M_tick z]

lemma short_veil (hs : Ev (s ∈ Ioc 0 b⁻¹)) (hsz : s ≲[subp] M z)
    (hx : x ≲[slack z] A / M z) : x ≲[subp] A * veils 0 0 s := by
  have g : Ev (0 < s ∧ s ≤ b⁻¹) := hs
  have e := short_drop (s := 1 + |s|) (by ugrow [g, b_tick]) (by ugrow [])
    (by ugrow [hsz, M_tick z]) hx
  have zero : Ev (M 0 = 1) := .of_forall (by simp [M, rad_zero])
  have v := veil_log (s := s) (z := 0) (by ugrow [g, zero, b_tick])
  have l := slack_poly (z := 0) (by ugrow [zero])
  simp only [veils, abs_zero, zero_mul, add_zero]
  ugrow [e, v, l]
end

def gapSize (p p' : Hy Par) : Hy ℝ := ‖p.2 - p'.2‖ + b

variable {p' : Hy Par}

lemma gap_b : b ≲ gapSize p p' := by
  unfold gapSize
  ugrow [b_tick]

lemma gap_L (p p' : Hy Par) : ‖L p.2 - L p'.2‖ ≲ gapSize p p' := by
  have e : Ev (‖L p.2 - L p'.2‖ ≤ ‖p.2 - p'.2‖) := by
    refine .of_forall ?_
    intro
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [L]
    · intro j
      simpa [L] using norm_le_pi_norm (p.2 - p'.2) j
  unfold gapSize
  ugrow [e, b_tick]

omit [Early] in
lemma Clear.shift {s : Hy ℝ} (hz : Clear h z) (hn : Ev (rad p.2 = 1)) (hs : Ev (0 ≤ s)) :
    Clear h (ray h p.2 z s) ∧ s ≲[subp] M (ray h p.2 z s) := by
  obtain ⟨d, l, e⟩ := hz
  have g : Ev (Lit b h (ray h p.2 z s) d ∧ M z + s ≤ 4 * d * M (ray h p.2 z s)) := by
    filter_upwards [l, hn, hs] with i l hn hs using l.shift hn hs
  exact ⟨⟨d, g.left, e⟩, by ugrow [g.right, e, M_tick z, hs]⟩

/-- Comparing two transports. -/
lemma Echo.compare {u f : Hy (Field ℝ)} {q : ℕ} (hu : Echo h q u)
    (hp : Ev (p ∈ domain b)) (hp' : Ev (p' ∈ domain b)) (hz : Clear h z)
    (eqn : Ev (∀ p ∈ domain b, ∀ z, fderiv ℝ (u p) z (L p.2) = f p z))
    (hd : ∀ w : Hy (V 4), Clear h w →
      AllJetAt (slack w) (gapSize p p' / M w) (f p - f p') w) :
    AllJetAt subp (gapSize p p') (fderiv ℝ (u p) - fderiv ℝ (u p')) z := by
  let v : Hy (V 4 → ℝ) := u p - u p'
  let g : Hy (V 4 → ℝ) := fun x => fderiv ℝ v x (Half.sign h • L p.2)
  have cd (j : ℕ) : Ev (ContDiff ℝ j v) :=
    ((hu.reg.cd j hp).and (hu.reg.cd j hp')).mono fun a => a.1.sub a.2
  have sub : Ev (fderiv ℝ v = fderiv ℝ (u p) - fderiv ℝ (u p')) := by
    filter_upwards [hu.reg.smooth, hp, hp'] with i a hp hp'
    exact funext fun x => fderiv_sub (a _ hp x) (a _ hp' x)
  have dg (w : Hy (V 4)) (hw : Clear h w) : AllJetAt (slack w) (gapSize p p' / M w) g w := by
    have l : ‖L p.2 - L p'.2‖ ≲[slack w] gapSize p p' := by ugrow [gap_L p p']
    have a := (hd w hw).sub (((hu.decay hp' hw).clm_apply_const l).mono (by ugrow []))
    have one : Ev (|Half.sign h| = 1) := .of_forall (abs_sign _)
    refine ((a.const_smul (B := 1) (c := Half.sign h) (by ugrow [one])).mono
      (by ugrow [])).congr ?_
    filter_upwards [eqn, sub, hp, hp'] with i e s hp hp'
    refine .of_forall fun y => ?_
    simp only [g, map_smul, map_sub, Pi.sub_apply, s, sub_apply, e p hp, e p' hp']
    congr 1
    abel
  intro j
  have hi : (∫ s in Ioc 0 b⁻¹, jnorm (j+1) g (ray h p.2 z s)) ≲[subp] gapSize p p' := by
    have i : ‖∫ s in Ioc 0 b⁻¹, jnorm (j+1) g (ray h p.2 z s)‖ ≲[subp] gapSize p p' := by
      refine veil_bound (.of_forall measurableSet_Ioc) 0 0 fun s hs => ?_
      obtain ⟨w, m⟩ := hz.shift (p := p) hp.right (hs.mono fun g => g.1.le)
      simp only [Real.norm_eq_abs]
      ugrow [short_veil hs m ((dg _ w) (j+1)).bound]
    simp only [Real.norm_eq_abs] at i
    ugrow [i]
  have endpt : jnorm j (fderiv ℝ v) (ray h p.2 z b⁻¹) ≲[subp] gapSize p p' := by
    obtain ⟨w, m⟩ := hz.shift (p := p) hp.right (b_huge.pos.mono le_of_lt)
    have a := (((hu.decay hp w).sub (hu.decay hp' w)).congr
      (sub.mono fun e => .of_forall (congrFun e)) j).bound
    have d := short_drop (.refl _) b_huge.pos m (A := 1)
      (x := jnorm j (fderiv ℝ v) (ray h p.2 z b⁻¹)) (by simpa only [one_div] using a)
    ugrow [d, gap_b (p := p) (p' := p')]
  refine JetAt.of_bound (endpt.add hi) ?_
  filter_upwards [sub, cd (j+1), cd (j+1+1), b_huge.pos] with i sub c c' hb
  rw [← sub]
  exact ⟨c.contDiffAt.fderiv_right (Nat.cast_add_one j).ge,
    jet_along c ((c'.fderiv_right (Nat.cast_add_one _).ge).clm_apply contDiff_const)
      (fun _ => rfl) hb.le z⟩

section
variable (hp : Ev (p ∈ domain b)) (hp' : Ev (p' ∈ domain b))

omit [Early] in
lemma L_bd (hp : Ev (p ∈ domain b)) : ‖L p.2‖ ≲ 1 := by
  have g : Ev (‖L p.2‖ ≤ 2) := hp.mono fun e => (norm_le_rad _).trans (rad_L e.2)
  ugrow [g]

lemma Radiating.gap {k : Hy Tensor} (hk : Radiating k) (p p' : Hy Par) (z : Hy (V 4)) :
    AllJetAt (slack z) (gapSize p p' / M z)
      (fun x => mat (k x) *ᵥ L p.2 - mat (k x) *ᵥ L p'.2) z := by
  have e : ‖L p.2 - L p'.2‖ ≲[slack z] gapSize p p' := by ugrow [gap_L p p']
  refine ((((hk.size z).map mat).bilinear mulVecB (.const e)).mono (by ugrow [])).congr
    (.of_forall (.of_forall (fun x => ?_)))
  exact (Matrix.mulVec_sub ..).symm

include hp hp'

lemma Radiating.compare {k : Hy Tensor} (hk : Radiating k) (z : Hy (V 4)) :
    AllJetAt (slack z) (gapSize p p' / M z) (LL p.2 k - LL p'.2 k) z := by
  have Lsum : Ev (‖L p.2 + L p'.2‖ ≤ ‖L p.2‖ + ‖L p'.2‖) := .of_forall (norm_add_le ..)
  have bd : ‖L p.2 + L p'.2‖ ≲[slack z] 1 := by ugrow [Lsum, L_bd hp, L_bd hp']
  refine (((AllJetAt.const bd).bilinear dotProductB (hk.gap p p' z)).mono
    (by ugrow [])).congr (.of_forall (.of_forall (fun x => ?_)))
  have e := bil_comm (isSymm_mat (k x)) (L p.2) (L p'.2)
  unfold bil at e
  simp only [Pi.sub_apply, LL, bil, dotProductB_apply, add_dotProduct, dotProduct_sub, e]
  abel

namespace Ready
variable (hd : Ready D) (hz : Clear h z)
include hd hz

lemma compare₁ :
    AllJetAt subp (gapSize p p') (fderiv ℝ (D.u₁ h p) - fderiv ℝ (D.u₁ h p')) z := by
  refine (hd.echo₁ h).compare hp hp' hz (hd.first h).transport fun w _ => ?_
  refine ((hd.one.compare hp hp' w).map ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ)).congr
    (.of_forall (.of_forall (fun x => ?_)))
  exact (smul_sub (1/2:ℝ) (LL p.2 D.k₁ x) (LL p'.2 D.k₁ x)).symm

lemma compare₂ :
    AllJetAt subp (gapSize p p') (fderiv ℝ (D.u₂ h p) - fderiv ℝ (D.u₂ h p')) z := by
  refine (hd.echo₂ h).compare hp hp' hz (hd.second h).transport fun w hw => ?_
  have a : AllJetAt (slack w) (gapSize p p') (D.P₁ h p - D.P₁ h p') w := by
    refine ((((hd.compare₁ hp hp' hw).map row).mono_budget (subp_slack w)).sub
      ((hd.one.gap p p' w).mono (by ugrow [M_tick w]))).congr
      (.of_forall (.of_forall (fun x => ?_)))
    simp only [Pi.sub_apply, Data.P₁, grad_row, map_sub]
    abel
  have v : AllJetAt (slack w) (M w)⁻¹ (D.V₁ h p + D.V₁ h p') w := by
    obtain ⟨d, l, e⟩ := hw
    exact (((hd.v₁ h).size hp l).add ((hd.v₁ h).size hp' l)).mono
      (by ugrow [subp_slack w, e])
  refine (((hd.two.compare hp hp' w).sub ((a.bilinear dotProductB v).mono
    (by ugrow []))).map ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ)).congr
    (.of_forall (.of_forall (fun x => ?_)))
  have e := bil_comm (isSymm_eta 4) (D.P₁ h p x) (D.P₁ h p' x)
  unfold bil at e
  simp only [Pi.sub_apply, Pi.add_apply, Data.f₂, Data.V₁, dotProductB_apply, sub_dotProduct,
    dotProduct_add, e, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

end Ready
end

/-! ## The correction before saturation -/

variable {w : Hy (Field ℝ)} {c : Hy ℝ}

/-- Raw positive correction (subtracted from U). -/
def Data.debt (D : Data) (h : Half) (w : Field ℝ) : Field ℝ :=
  fun p => p.1 • D.u h w p

lemma Quiet.err_clear (hw : Quiet D h w c) (hp : Ev (p ∈ domain b)) (hz : Clear h z) :
    AllJetAt (slack z) (p.1^3 * c / M z) (D.err h w p) z := by
  obtain ⟨d, g, e⟩ := hz
  exact (hw.err hp g).mono (by ugrow [subp_slack z, e])

namespace Ready
variable (hd : Ready D)
include hd

lemma reg_debt (hw : Echo h 10 w) : Reg (D.debt h w) :=
  ((hd.echo₁ h).reg.add (((hd.echo₂ h).reg.add
    (hw.reg.scale (.of_forall continuous_fst))).scale (.of_forall continuous_fst))).scale
    (.of_forall continuous_fst)

lemma debt_zero (hw : Echo h 10 w) :
    Ev (∀ p ∈ domain b, D.debt h w p 0 = 0) := by
  filter_upwards [(hd.echo₁ h).zero, (hd.echo₂ h).zero, hw.zero] with i e₁ e₂ e₃ p hp
  simp [Data.debt, Data.u, Data.u₂', e₁ p hp, e₂ p hp, e₃ p hp]

lemma debt_val (hw : Echo h 10 w) (hp : Ev (p ∈ domain b)) (hz : Clear h z) :
    D.debt h w p z ≲[slack z] p.1 := by
  simp only [Data.debt, Data.u, Data.u₂', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ugrow [(hd.echo₁ h).val hp hz, (hd.echo₂ h).val hp hz, hw.val hp hz,
    amp_small hp, subp_slack z]

lemma debt_d (hw : Echo h 10 w) (hp : Ev (p ∈ domain b)) :
    Ev (fderiv ℝ (D.debt h w p) =
      p.1 • (fderiv ℝ (D.u₁ h p) +
        p.1 • (fderiv ℝ (D.u₂ h p) + p.1 • fderiv ℝ (w p)))) := by
  filter_upwards [(hd.echo₁ h).reg.smooth, (hd.echo₂ h).reg.smooth, hw.reg.smooth, hp]
    with i e₁ e₂ e₃ hp
  funext x
  exact (((e₁ _ hp x).hasFDerivAt.add (((e₂ _ hp x).hasFDerivAt.add
    ((e₃ _ hp x).hasFDerivAt.const_smul p.1)).const_smul p.1)).const_smul p.1).fderiv

lemma debt_jet (hw : Echo h 10 w) (hp : Ev (p ∈ domain b)) (hz : Clear h z) :
    AllJetAt (slack z) (p.1 / M z) (fderiv ℝ (D.debt h w p)) z := by
  have a := (amp_small hp).bound.mono (subp_slack z)
  have inner := ((hd.echo₁ h).decay hp hz).add ((((hd.echo₂ h).decay hp hz).add
    (((hw.decay hp hz).const_smul a).mono (by ugrow [])) |>.const_smul a).mono
    (by ugrow []))
  exact ((inner.const_smul (.refl p.1)).mono (by ugrow [])).congr
    ((hd.debt_d hw hp).mono fun e => .of_forall (congrFun e))

lemma base_d (hp : Ev (p ∈ domain b)) :
    Ev (fderiv ℝ (D.debt h 0 p) =
      p.1 • (fderiv ℝ (D.u₁ h p) + p.1 • fderiv ℝ (D.u₂ h p))) := by
  filter_upwards [hd.debt_d (Echo.trivial h _) hp] with i e
  change fderiv ℝ (D.debt h 0 p) = _ at e
  simp_all

lemma base_compare (hp : Ev (p ∈ domain b)) (hp' : Ev (p' ∈ domain b))
    (he : Ev (p.1 = p'.1)) (hz : Clear h z) :
    AllJetAt subp (p.1 * gapSize p p')
      (fderiv ℝ (D.debt h 0 p) - fderiv ℝ (D.debt h 0 p')) z := by
  refine (((hd.compare₁ hp hp' hz).add (((hd.compare₂ hp hp' hz).const_smul
    (amp_small hp).bound).mono (by ugrow []))).const_smul (.refl p.1)).congr ?_
  filter_upwards [hd.base_d (h := h) hp, hd.base_d (h := h) hp', he] with i g g' he
  refine .of_forall fun y => ?_
  simp only [g, g', he, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_add, smul_sub]
  abel

lemma base_error (hw : Echo h 10 w) (hp : Ev (p ∈ domain b)) (hz : Clear h z) :
    AllJetAt (slack z) (p.1^3 / M z)
      (fderiv ℝ (D.debt h w p) - fderiv ℝ (D.debt h 0 p)) z := by
  refine (((hw.decay hp hz).const_smul (.refl (p.1^3))).mono (by ugrow [])).congr ?_
  filter_upwards [hd.debt_d hw hp, hd.base_d (h := h) hp] with i g g'
  refine .of_forall fun y => ?_
  simp only [g, g', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_add, pow_succ, pow_zero,
    one_mul, mul_smul]
  abel
end Ready

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Hy (V 4 → E)} {A : Hy ℝ}

lemma jet_round (h : AllJetAt (slack z) (A / M z) u z) :
    AllJetAt subp (A / M z ^ (0.99 : ℝ)) u z :=
  fun j => ⟨(h j).cd, by ugrow [slack_round (h j).bound, M_tick z]⟩

lemma jet_poly (h : AllJetAt (slack z) A u z) (hw : ‖z‖ ≲[poly] 1) :
    AllJetAt subp A u z :=
  h.mono_budget (slack_poly (by ugrow [hw, M_tick z]))
end

/-! ## Saturation -/

/-- Saturate at scale b^.45, to also control values of the strong phase on
the entire seam. Only affects polynomially far regions if the raw phase
estimates there fail; in the intended region, it can affect at most points
beyond all polynomial bounds. -/
def clip (s : ℝ) := Real.smoothTransition (2 - s^2) * s

omit [Zoom] [Early] in
lemma clip_smooth : ContDiff ℝ ∞ clip :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).mul contDiff_id

omit [Zoom] [Early] in
lemma clip_small (s : ℝ) (h : |s| < 1) : clip s = s := by
  rw [clip, Real.smoothTransition.one_of_one_le, one_mul]
  nlinarith [sq_abs s, abs_nonneg s]

omit [Zoom] [Early] in
lemma clip_jet (B : Budget) (x : Hy ℝ) : AllJetAt B 1 clip x := by
  by_cases h : Ev (|x| ≤ 2)
  · exact .of_compact isCompact_Icc (fun _ _ => clip_smooth.contDiffAt) (h.mono abs_le.mp)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr h] with i g
    filter_upwards [continuous_abs.continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge g))] with y hy
    rw [clip, Real.smoothTransition.zero_of_nonpos, zero_mul]
    change 2 < |y| at hy
    nlinarith [sq_abs y]

def cover (b s : ℝ) : ℝ := b ^ (0.45 : ℝ) • clip ((b ^ (0.45 : ℝ))⁻¹ • s)

omit [Zoom] [Early] in
lemma cover_smooth (b : ℝ) : ContDiff ℝ ∞ (cover b) :=
  contDiff_const.mul (clip_smooth.comp (contDiff_const.mul contDiff_id))

omit [Zoom] [Early] in
lemma cover_zero (b : ℝ) : cover b 0 = 0 := by simp [cover, clip]

omit [Early] in
lemma cover_jet {u : Hy (V 4 → ℝ)} {A : Hy ℝ}
    (hd : Ev (Differentiable ℝ u))
    (hj : AllJetAt subp A (fderiv ℝ u) z)
    (ha : A ≲[subp] b ^ (0.45 : ℝ)) :
    AllJetAt subp (b ^ (0.45 : ℝ)) (fun x => cover b (u x)) z ∧
    AllJetAt subp A (fderiv ℝ (fun x => cover b (u x))) z := by
  let c : Hy ℝ := b ^ (0.45 : ℝ)
  let v : Hy (V 4 → ℝ) := fun x => c⁻¹ • u x
  have dv := hj.const_smul (.refl c⁻¹)
  have g : AllJetAt subp 1 (fun x => v x - v z) z := by
    intro j
    have a := dv.mono (B := 1) (by unfold c; ugrow [ha])
    refine ((a j).of_hasFDerivAt ?_ ?_).of_le (.of_forall (Nat.le_succ _))
    · simp only [sub_self, norm_zero]
      ugrow []
    · filter_upwards [hd] with i h
      exact .of_forall fun y => ((h y).hasFDerivAt.const_smul c⁻¹).sub_const (v z)
  have a := clip_jet subp (v z)
  refine ⟨((a.comp_centered g).const_smul (.refl c)).mono (by unfold c; ugrow []), ?_⟩
  refine ((((a.fderiv.comp_centered g).bilinear (ContinuousLinearMap.compL ..) dv).const_smul
    (.refl c)).mono (by unfold c; ugrow [])).congr ?_
  filter_upwards [hd] with i h
  exact .of_forall fun y => (((clip_smooth.differentiable (by simp) (v y)).hasFDerivAt.comp y
    ((h y).hasFDerivAt.const_smul c⁻¹)).const_smul c).fderiv

def Data.capped (D : Data) (b : ℝ) (h : Half) (w : Field ℝ) : Field ℝ :=
  fun p x => cover b (D.debt h w p x)

namespace Ready
variable (hd : Ready D) (hw : Echo h 10 w)
  (hp : Ev (p ∈ domain b)) (ha : p.1 ≲[subp] √b) (hz : Clear h z)
include hd hw

lemma reg_capped : Reg (D.capped b h w) := by
  intro j
  filter_upwards [(hd.reg_debt hw) j] with i g p hp z
  exact (g _ hp z).post ((cover_smooth b).contDiffAt.of_le (by exact_mod_cast WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))

lemma capped_zero : Ev (∀ p ∈ domain b, D.capped b h w p 0 = 0) := by
  filter_upwards [hd.debt_zero hw] with i g p hp
  rw [Data.capped, g p hp, cover_zero]

include hp ha hz

lemma capped_jet : AllJetAt subp (b ^ (0.45 : ℝ)) (D.capped b h w p) z ∧
    AllJetAt subp (p.1 / M z ^ (0.99 : ℝ)) (fderiv ℝ (D.capped b h w p)) z := by
  refine cover_jet ?_ (jet_round (hd.debt_jet hw hp hz)) (by ugrow [ha, b_tick, M_tick z])
  filter_upwards [(hd.reg_debt hw).smooth, hp] with i g hp using g p hp

lemma capped_poly (hm : ‖z‖ ≲[poly] 1) : Ev (D.capped b h w p =ᶠ[𝓝 z] D.debt h w p) := by
  have g : Ev (|(b ^ (0.45 : ℝ))⁻¹ * (D.debt h w p z)| < 1) := by
    ugrow [hd.debt_val hw hp hz, slack_poly (z := z) (by ugrow [hm, M_tick z]), ha, b_tick]
  filter_upwards [g, b_pos, (hd.reg_debt hw).smooth, hp] with i g hb reg hp
  set c : ℝ := b ^ (0.45 : ℝ)
  filter_upwards [((reg p hp z).continuousAt.const_mul c⁻¹).abs.eventually
    (gt_mem_nhds g)] with y hy
  change c * clip (c⁻¹ * D.debt h w p y) = _
  rw [clip_small _ hy, mul_inv_cancel_left₀ (by unfold c; positivity)]

lemma capped_error :
    AllJetAt subp (b ^ (1.5 : ℝ))
      (fderiv ℝ (D.capped b h w p) - fderiv ℝ (D.debt h 0 p)) z := by
  by_cases hm : ‖z‖ ≲[poly] 1
  · refine ((jet_poly (hd.base_error hw hp hz) hm).mono
      (by ugrow [ha, b_tick, M_tick z])).congr ?_
    filter_upwards [hd.capped_poly hw hp ha hz hm] with i g
    exact g.fderiv.sub (.refl _ _)
  · have a := (hd.capped_jet hw hp ha hz).2
    exact (a.sub (jet_round (hd.debt_jet (Echo.trivial h _) hp hz))).mono
      (by ugrow [hm, M_tick z, b_tick, ha, subp_poly])

end Ready

/-! ## Assembling the phases

We isolate the outstanding condition about the jump of the
first two coefficients, to be proved by ordinary differential
geometry and potential uniqueness.
-/

def Link (D : Hy Data) (P : Hy Profile) : Prop :=
  Ev (∀ p ∈ domain b, D.u₁ .past p = D.u₁ .future p ∧
    D.u₂ .past p - D.u₂ .future p = phi P p.2)

variable {P : Hy Profile} {a : Hy ℝ} {n : Hy (V 3)}

lemma domain_mem (ha : a ≲[subp] √b) (hn : Ev (rad n = 1)) : Ev ((a,n) ∈ domain b) := by
  change Ev (|a| ≤ b ^ (0.49 : ℝ) ∧ rad n = 1)
  ugrow [ha, b_tick, hn]

namespace Link

omit [Early] in
lemma diff (hl : Link D P) (hp : Ev (p ∈ domain b)) :
    Ev (D.debt .past 0 p - D.debt .future 0 p = (p.1)^2 • phi P p.2) := by
  filter_upwards [hl, hp] with i g hp
  obtain ⟨f, e⟩ := g p hp
  simp only [Data.debt, Data.u, Data.u₂', Pi.zero_apply, smul_zero, add_zero, f,
    ← smul_sub, add_sub_add_left_eq_sub, e, sq, mul_smul]

lemma decay (hl : Link D P) (hd : Ready D) (hp : Ev (p ∈ domain b))
    (hf : Clear Half.future z) (hg : Clear Half.past z) :
    AllJetAt (slack z) (M z)⁻¹ (grad (phi P p.2)) z := by
  let ep := hd.echo₂ Half.past
  let ef := hd.echo₂ Half.future
  refine (((ep.decay hp hg).sub (ef.decay hp hf)).map row).congr ?_
  filter_upwards [hl, hp, ep.reg.smooth, ef.reg.smooth] with i g hp sp sf
  rw [← (g _ hp).2]
  exact .of_forall fun x => by
    rw [grad_row, fderiv_sub (sp _ hp x) (sf _ hp x)]

end Link

abbrev Both := Half → Field ℝ

/-- Realize a family of phases from their corrections. -/
def out (F : Both) (a : ℝ) : HalfPhase :=
  fun h n => U n - F h (a,n)

structure Finished (F : Hy Both) : Prop where
  reg (h : Hy Half) : Reg (F h)
  zero (h : Hy Half) : Ev (∀ p ∈ domain b, F h p 0 = 0)
  flat : Ev (∀ h n, out F 0 h n = U n)

variable {F : Hy Both}

omit [Early] in
lemma Finished.normal (g : Finished F) (a : Hy ℝ) :
    Ev (a = 0 → ∀ h n, rad n = 1 → out F a h n = U n) := by
  filter_upwards [g.flat] with i e ha h n _
  rw [ha]
  exact e ..

lemma Finished.regular (g : Finished F) (ha : a ≲[subp] √b) :
    Regular (out F a) := by
  constructor
  · intro j
    refine ev_forall.mpr fun h => ev_forall.mpr fun n => ev_imp.mpr fun hn => ?_
    filter_upwards [(g.reg h).cd j (domain_mem ha hn)] with i d using (cd_U n).sub d
  · refine ev_forall.mpr fun h => ev_forall.mpr fun n => ev_imp.mpr fun hn => ?_
    filter_upwards [g.zero h, domain_mem ha hn] with i e hp
    simp [out, U, e _ hp]

lemma Finished.bend_eq (g : Finished F) (ha : a ≲[subp] √b) (hn : Ev (rad n = 1)) (h : Hy Half) :
    Ev (bend (out F a) h n = -grad (F h (a,n))) := by
  filter_upwards [(g.reg h).smooth, domain_mem ha hn] with i e hp
  funext x
  rw [bend, out, grad_sub (diff_U n x) (e _ hp x), grad_U, Pi.neg_apply]
  abel

lemma Finished.bend_jet (g : Finished F) (ha : a ≲[subp] √b) (hn : Ev (rad n = 1))
    {A : Hy ℝ} (hj : AllJetAt subp A (fderiv ℝ (F h (a,n))) z) :
    AllJetAt subp A (bend (out F a) h n) z :=
  (hj.map row).neg.congr ((g.bend_eq ha hn h).mono fun e => .of_forall (congrFun e))

def Data.basePair (D : Data) : Both := fun h => D.debt h 0

lemma Ready.finished (hd : Ready D) : Finished D.basePair :=
  ⟨fun h => hd.reg_debt (Echo.trivial h _), fun h => hd.debt_zero (Echo.trivial h _),
    .of_forall (by simp [out, Data.basePair, Data.debt])⟩

omit [Zoom] [Early] in
lemma axis_one : Ev (rad axis = 1) := .of_forall (by simp [axis, rad])

theorem weak_phase [Depth] [Slow] (hd : Ready D) (hl : Link D P) (ha : a ≲[subp] √r)
    {k : Hy Tensor} (hk : Ev (k = D.k a)) :
    Weak P a k (out D.basePair a) := by
  have hb : a ≲[subp] √b := by ugrow [ha, r_tick]
  refine ⟨hd.finished.regular hb, hd.finished.normal a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ((jet_round (hd.size (domain_mem hb axis_one) z)).mono (by ugrow [ha])).congr ?_
    exact hk.mono fun e => .of_forall (congrFun e)
  · intro n hn h z hz
    exact hd.finished.bend_jet hb hn ((jet_round
      (hd.debt_jet (Echo.trivial h _) (domain_mem hb hn) hz.clear)).mono (by ugrow [ha]))
  · intro n hn h z hz
    refine ((jet_round ((hd.quiet_start h).err_clear (domain_mem hb hn) hz.clear)).mono
      (by ugrow [ha, r_pos])).congr ?_
    filter_upwards [hk] with i e
    rw [e]
    exact .of_forall (fun _ => rfl)
  · refine ev_forall.mpr fun n => ev_imp.mpr fun hn => ?_
    filter_upwards [hl.diff (domain_mem hb hn)] with i g
    change D.basePair _ _ - D.basePair _ _ = a^2 • phi P n at g
    rw [out, out, ← g]
    abel
  · intro n hn z hf hg
    refine jet_round ?_
    exact (hl.decay hd (domain_mem hb hn) hf.clear hg.clear).mono (by ugrow [])
  · intro n hn h z hz
    have e : Ev (out D.basePair a h n z - U n z = -D.debt h 0 (a,n) z) :=
      .of_forall (by simp [out, Data.basePair])
    ugrow [e, slack_round (hd.debt_val (Echo.trivial h _) (domain_mem hb hn) hz.clear), ha]

structure Matches (D : Hy Data) (P : Hy Profile) (a : Hy ℝ) (F : Hy Both)
    : Prop extends Finished F where
  ready : Ready D
  link : Link D P
  small : a ≲[subp] √b
  approx {h : Hy Half} {n : Hy (V 3)} (hn : Ev (rad n = 1)) {z : Hy (V 4)} (hz : Clear h z) :
    AllJetAt subp (b ^ (1.5 : ℝ))
      (fderiv ℝ (F h (a,n)) - fderiv ℝ (D.basePair h (a,n))) z
  seam {h : Hy Half} {n : Hy (V 3)} (hn : Ev (rad n = 1)) {z : Hy (V 4)} (hz : Clear h z) :
    AllJetAt subp (b ^ (0.45 : ℝ)) (F h (a,n)) z

namespace Matches
variable (g : Matches D P a F) {m : Hy (V 3)}
include g

lemma domain (hn : Ev (rad n = 1)) : Ev ((a,n) ∈ domain b) := domain_mem g.small hn

lemma edge (hn : Ev (rad n = 1)) (hm : Ev (rad m = 1)) (hz : Clear h z) :
    AllJetAt subp (√b * (‖n - m‖ + b))
      (fderiv ℝ (F h (a,n)) - fderiv ℝ (D.basePair h (a,m))) z := by
  have e := g.ready.base_compare (g.domain hn) (g.domain hm) (.of_forall rfl) hz
  unfold gapSize at e
  change AllJetAt subp (a * (‖n - m‖ + b))
    (fderiv ℝ (D.basePair h (a,n)) - fderiv ℝ (D.basePair h (a,m))) z at e
  refine (((g.approx hn hz).mono (by ugrow [b_tick])).add (e.mono (by ugrow [g.small]))).congr
    (.of_forall (.of_forall fun _ => ?_))
  simp

lemma angle (hn : Ev (rad n = 1)) (hm : Ev (rad m = 1)) (hz : Clear h z) :
    ‖bend (out F a) h n z - bend (out F a) h m z‖ ≲[subp] √b * (‖n - m‖ + b) := by
  suffices AllJetAt subp (√b * (‖n - m‖ + b)) (bend (out F a) h n - bend (out F a) h m) z
    from this.val
  refine ((((g.approx hm hz).mono (by ugrow [b_tick])).sub (g.edge hn hm hz)).map row).congr ?_
  filter_upwards [g.toFinished.bend_eq g.small hn h, g.toFinished.bend_eq g.small hm h]
    with i e f
  exact .of_forall fun y => by simp only [e, f, Pi.sub_apply, Pi.neg_apply, grad_row, map_sub]; abel

lemma jump (hn : Ev (rad n = 1)) (hf : Clear Half.future z) (hp : Clear Half.past z) :
    ‖grad (phi P n) z‖ ≲[subp] 1 ∧
    ‖bend (out F a) .future n z - bend (out F a) .past n z - a^2 • grad (phi P n) z‖
      ≲[subp] b ^ (1.5 : ℝ) := by
  have l := g.domain hn
  constructor
  · ugrow [slack_round (g.link.decay g.ready l hf hp).val, M_tick z]
  · suffices AllJetAt subp (b ^ (1.5 : ℝ)) (fun x =>
        bend (out F a) .future n x - bend (out F a) .past n x - a^2 • grad (phi P n) x) z
      from this.val
    refine (((g.approx hn hp).sub (g.approx hn hf)).map row).congr ?_
    have base := g.ready.finished
    filter_upwards [l, g.link.diff l, g.toFinished.bend_eq g.small hn Half.future,
      g.toFinished.bend_eq g.small hn Half.past, (base.reg Half.future).smooth,
      (base.reg Half.past).smooth] with i hl e bf bp sf sp
    change D.basePair _ _ - D.basePair _ _ = a^2 • phi P n at e
    refine .of_forall fun y => ?_
    dsimp only
    rw [bf, bp, ← grad_smul, ← e, grad_sub (sp _ hl y) (sf _ hl y)]
    simp only [Pi.neg_apply, Pi.sub_apply, grad_row, map_sub]
    abel

lemma corner (hn : Ev (rad n = 1)) (hm : Ev (rad m = 1))
    (cn : Ev (‖n - axis‖ ≤ b ^ (0.9 : ℝ))) (cm : Ev (‖m - axis‖ ≤ b ^ (0.9 : ℝ)))
    (hf : Clear Half.future z) (hp : Clear Half.past z) :
    AllJetAt subp (b ^ (1.4 : ℝ))
      (fderiv ℝ ((out F a .future n - U n) - (out F a .past m - U m)
        - a^2 • phi P axis)) z := by
  refine (((g.edge hm axis_one hp).mono (by ugrow [cm, b_tick])).sub
    ((g.edge hn axis_one hf).mono (by ugrow [cn, b_tick]))).congr ?_
  have ax := g.domain axis_one
  have base := g.ready.finished
  filter_upwards [ax, g.domain hn, g.domain hm, g.link.diff ax,
    (base.reg Half.future).smooth, (base.reg Half.past).smooth,
    (g.reg Half.future).smooth, (g.reg Half.past).smooth] with i hax hn hm e sf sp df dp
  have id : ((out F a .future n - U n) - (out F a .past m - U m) - a^2 • phi P axis) =
      (F .past (a,m) - D.basePair .past (a,axis)) -
      (F .future (a,n) - D.basePair .future (a,axis)) := by
    change D.basePair _ _ - D.basePair _ _ = a^2 • phi P axis at e
    rw [← e, out, out]
    abel
  rw [id]
  exact .of_forall fun x =>
    (((dp _ hm x).hasFDerivAt.sub (sp _ hax x).hasFDerivAt).sub
      ((df _ hn x).hasFDerivAt.sub (sf _ hax x).hasFDerivAt)).fderiv

lemma end_phase (j : ℕ) {t : Hy (V 4)} (ht : Temporal t) :
    Ev (EndPhase j b a P t (out F a)) := by
  have reg := g.toFinished.regular g.small
  have clear (h : Hy Half) {z : Hy (V 4)} (hz : Ev (t ⬝ᵥ z = 0)) : Clear h z := by
    refine Side.clear ⟨t, ht, ?_⟩
    have e : Ev (max 0 (-Half.sign h * (t ⬝ᵥ z)) = 0) := by
      filter_upwards [hz] with i e
      simp [e]
    ugrow [e]
  have build := ((reg.cd (j+1)).and reg.zero).mono
    fun h => EndPhase.mk (b := b) (A := a) (p := P) (t := t) h.1 h.2
  refine ev_imp.mp (ev_imp.mp build ?_) ?_
  · refine ev_forall.mpr fun h => ev_forall.mpr fun n => ev_imp.mpr fun hn =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have s : AllJetAt subp (b ^ (0.45 : ℝ)) (out F a h n - U n) z :=
      (g.seam hn (clear h hz)).neg.congr (.of_forall (.of_forall fun x => by simp [out]))
    ugrow [(s j).bound, b_tick]
  · refine ev_forall.mpr fun n => ev_forall.mpr fun m =>
      ev_imp.mpr fun hn => ev_imp.mpr fun hm => ev_imp.mpr fun cn => ev_imp.mpr fun cm =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    ugrow [(g.corner hn hm cn cm (clear _ hz) (clear _ hz) j).bound, b_tick]

end Matches

theorem strong_phase (hd : Ready D) (hl : Link D P) {k : Hy (ℝ → Tensor)}
    (hk : Ev (∀ a ∈ box b, k a = D.k a)) :
    ∃ H : Hy (ℝ → HalfPhase), Family P k H := by
  obtain ⟨w, quiet⟩ := hd.advanced
  have echo (h : Hy Half) := (quiet h 0).echo
  let F : Hy Both := fun h => D.capped b h (w h)
  have fin : Finished F := by
    refine ⟨fun h => hd.reg_capped (echo h), fun h => hd.capped_zero (echo h), ?_⟩
    refine .of_forall fun h n => ?_
    funext z
    simp [F, out, Data.capped, Data.debt, cover_zero]
  refine ⟨out F, ⟨fun a ha => ?_, ?_⟩⟩
  · have gm : Matches D P a F :=
      ⟨fin, hd, hl, ha, fun hn _ hz => hd.capped_error (echo _) (domain_mem ha hn) ha hz,
        fun hn _ hz => (hd.capped_jet (echo _) (domain_mem ha hn) ha hz).1⟩
    have ka : Ev (k a = D.k a) := by
      filter_upwards [hk, gm.domain axis_one] with i e l using e _ l.1
    refine ⟨fin.regular ha, fin.normal a, fun j _ ht => gm.end_phase j ht, ?_, ?_, ?_, ?_,
      fun hn hm _ _ hz _ => gm.angle hn hm hz.clear,
      fun hn _ hf hp _ => gm.jump hn hf.clear hp.clear⟩
    · intro z hm
      exact ((jet_poly (hd.size (gm.domain axis_one) z) hm).mono
        (by ugrow [ha])).congr (ka.mono fun e => .of_forall (congrFun e))
    · intro n hn h z hz hm
      have hp := gm.domain hn
      exact fin.bend_jet ha hn
        (((jet_poly (hd.debt_jet (echo h) hp hz.clear) hm).mono (by ugrow [ha])).congr
          ((hd.capped_poly (echo h) hp ha hz.clear hm).mono fun e => e.fderiv))
    · intro n hn h z hz hm
      have hp := gm.domain hn
      have v : Ev (out F a h n z - U n z = -D.debt h (w h) (a,n) z) := by
        filter_upwards [hd.capped_poly (echo h) hp ha hz.clear hm] with i e
        simp [out, F, e.eq_of_nhds]
      ugrow [hd.debt_val (echo h) hp hz.clear, slack_poly (z := z) (by ugrow [hm, M_tick z]),
        v, ha]
    · intro n hn h z hz hm j
      have hp := gm.domain hn
      refine ((jet_poly ((quiet h j).err_clear hp hz.clear) hm).mono
        (by ugrow [ha, b_tick, M_tick z])).congr ?_
      filter_upwards [ka, hd.capped_poly (echo h) hp ha hz.clear hm] with i ka e
      have eq : out F a h n =ᶠ[𝓝 z] D.phase h (w h) (a,n) :=
        (.sub (.refl _ _) e)
      filter_upwards [eq.eventuallyEq_nhds] with x ex
      rw [Data.err, eik, eik, ka, grad_congr ex]
  · intro j
    refine ev_forall.mpr fun h => ?_
    filter_upwards [(fin.reg h) j] with i g a ha n hn z
    rw [← nhdsWithin_prod_eq]
    have c : Continuous (fun p : Par => tx 1 (-p.2)) :=
      (txCLE 3).continuous.comp (continuous_const.prodMk continuous_snd.neg)
    exact (((tendsCAt_const c.continuousWithinAt).clm dotProductB).clm_apply
      tendsCAt_id).sub (g (a,n) ⟨ha,hn⟩ z)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Phase
