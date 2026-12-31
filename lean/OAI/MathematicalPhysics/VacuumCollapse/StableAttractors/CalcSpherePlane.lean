module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpherePlaneCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcProbe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Harm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereCasimir -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import Mathlib.MeasureTheory.Function.Holder -- internal
import Mathlib.MeasureTheory.Function.L2Space

-- internal

/-!
# Plane wave estimates

Angular stationary phase with logarithmic loss; angular strong and
weak estimates for the plane synthesis error, and spacetime L²
estimate for synthesis itself. For K/L in the visible-collapse reference.

The API is at the end.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions HasIntegral.Extensions

open _root_.MeasureTheory _root_.Filter Topology
open scoped Real

-- begin internal

/-! ## Pointwise comparison -/

namespace PlanePoint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X 4 → E} {x : X 3} {k A : ℝ}

/-- Conditions for pointwise comparison. -/
structure Input (f : X 4 → E) (k A : ℝ) : Prop where
  reg : COn 2 f (shellT 3)
  k_pos : 0 < k
  nonneg : 0 ≤ A
  bound : ∀ y ∈ shellT 3, ‖angLapT f y‖ ≤ A
  prim : ∀ w ∈ shell 3, ∃ g : ℝ → E,
    (∀ t, HasDerivAt g (k • angLapT f (X.cons t w)) t) ∧ (∀ t, ‖g t‖ ≤ A)

/-! ### The moments -/

def a (z : ℝ) := (1 + z)/2
lemma a_deriv (z) : HasDerivAt a (1/2) z := ((hasDerivAt_id' z).const_add 1).div_const _
lemma a_cont : Continuous a := by unfold a; fun_prop

lemma dot_mem (hx : x ∈ shell 3) {w} (hw : w ∈ shell 3) : x ⬝ᵥ w ∈ Set.Icc (-1) 1 :=
  abs_le.mp ((abs_dot_le x w).trans (by rw [len_of_mem_shell hx, len_of_mem_shell hw, one_mul]))

lemma a_nonneg {z} (hz : -1 ≤ z) : 0 ≤ a z := by unfold a; linarith

lemma pow_int (z) (n : ℕ) :
    (∫ s in (-1 : ℝ)..z, a s ^ n) = 2 * a z ^ (n+1) / (n+1) := by
  have d s : HasDerivAt (fun y => 2 * a y ^ (n+1) / (n+1)) (a s ^ n) s := by
    refine ((((a_deriv s).pow (n+1)).const_mul 2).div_const _).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((a_cont.pow n).intervalIntegrable _ _)]
  simp [a]

lemma height (hx : x ∈ shell 3) {g : ℝ → E} (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    ∫ w, g (x ⬝ᵥ w) ∂(area 3) = (2*π) • ∫ z in (-1 : ℝ)..1, g z := by
  rw [integral_height hx (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

lemma pow_mass (hx : x ∈ shell 3) (n : ℕ) :
    ∫ w, a (x ⬝ᵥ w) ^ n ∂(area 3) = 4*π / (n+1) := by
  rw [height hx (g := fun z => a z ^ n) (a_cont.pow n).continuousOn, pow_int, smul_eq_mul]
  norm_num [a]
  ring

lemma pow_kernel (hx : x ∈ shell 3) (n : ℕ) (w) :
    a (x ⬝ᵥ w) ^ n = 4*π / (n+1) * Harm.kernel n x w := by
  let b := Harm.factor 3 n * 2^n
  have e y : Harm.kernel n x y = b * a (x ⬝ᵥ y) ^ n := by
    rw [Harm.kernel, a, div_pow]
    dsimp [b]
    field_simp
  have h := (Harm.kernel_int hx n).eq
  simp_rw [e] at h
  rw [integral_const_mul, pow_mass hx, mul_comm] at h
  rw [e, ← mul_assoc, h, one_mul]

lemma pow_has (hx : x ∈ shell 3) (n : ℕ) {g : X 3 → E} (hg : ContinuousOn g (shell 3)) :
    HasIntegral (area 3) (fun w => a (x ⬝ᵥ w) ^ n • g w)
      ((4*π / (n+1) : ℝ) • Harm.mean n g x) := by
  simp only [pow_kernel hx n, mul_smul]
  exact (Harm.mean_int _ _ hg).smul _

variable (f : X 4 → E) (x : X 3) (t r : ℝ)

/-- Height derivative of `a^(n+1)` times shifted profile. -/
def m (n : ℕ) (z : ℝ) (w : X 3) : E :=
  a z ^ (n+1) • (r • pd 0 f (X.cons (t+r*z) w)) +
  (((n : ℝ)+1)/2) • (a z ^ n • f (X.cons (t+r*z) w))

/-- Moment: approximates `2π` times the endpoint profile; at index zero gives plane lift
by taking a difference (`M_pair`). -/
def M (n : ℕ) : E :=
  ∫ w, m f t r n (x ⬝ᵥ w) w ∂(area 3)

def slice (n : ℕ) (w : X 3) (z : ℝ) : E :=
  a z ^ n • f (X.cons (t+r*z) w)

def B (n : ℕ) (z : ℝ) (w : X 3) : E :=
  ∫ s in (-1 : ℝ)..z, slice f t r n w s

variable {f x}

omit [NormedSpace ℝ E] in
lemma diag_cont (x : X 3) (hf : ContinuousOn f (shellT 3)) :
    ContinuousOn (fun w => f (X.cons (t+r*(x ⬝ᵥ w)) w)) (shell 3) :=
  hf.comp (f := fun w => X.cons (t+r*(x ⬝ᵥ w)) w) (by fun_prop)
    (fun _ h => cons_mem_shellT.mpr h)

lemma diag_pd (x : X 3) (hf : COn 2 f (shellT 3)) :
    ContinuousOn (fun w => r • pd 0 f (X.cons (t+r*(x ⬝ᵥ w)) w)) (shell 3) :=
  continuousOn_const.smul (diag_cont t r x (hf.pd (l := 1) 0 le_rfl).continuousOn)

lemma m_has (hf : COn 2 f (shellT 3)) (hx : x ∈ shell 3) (n : ℕ) :
    HasIntegral (area 3) (fun w => m f t r n (x ⬝ᵥ w) w)
      ((4*π / (↑(n+1 : ℕ)+1) : ℝ) •
        Harm.mean (n+1) (fun w => r • pd 0 f (X.cons (t+r*(x ⬝ᵥ w)) w)) x +
      (2*π) • Harm.mean n (fun w => f (X.cons (t+r*(x ⬝ᵥ w)) w)) x) := by
  have e : 2*π = (((n : ℝ)+1)/2) * (4*π / (n+1)) := by field_simp; ring
  rw [e, mul_smul]
  exact (pow_has hx _ (diag_pd t r x hf)).add
    ((pow_has hx _ (diag_cont t r x hf.continuousOn)).smul _)

lemma m_int (hf : COn 2 f (shellT 3)) (hx : x ∈ shell 3) (n : ℕ) :
    HasIntegral (area 3) (fun w => m f t r n (x ⬝ᵥ w) w) (M f x t r n) :=
  (m_has t r hf hx n).int.hasIntegral

lemma slice_reg (hf : COn 2 f (shellT 3)) (n) {w} (hw : w ∈ shell 3) (s) :
    CAt 2 (Function.uncurry (slice f t r n)) (w, s) :=
  (show CAt 2 (fun p => a p.2 ^ n) (w, s) by unfold CAt a; fun_prop).smul
    ((hf _ (cons_mem_shellT.mpr hw)).chain (x := (w, s))
      (f := fun p => X.cons (t+r*p.2) p.1) (by unfold CAt; fun_prop))

variable [CompleteSpace E]

lemma M_limit (hf : COn 2 f (shellT 3)) (hx : x ∈ shell 3) :
    Tendsto (M f x t r) atTop (𝓝 ((2*π) • f (X.cons (t+r) x))) := by
  have l₁ := Harm.mean_limit hx (diag_cont t r x hf.continuousOn)
  rw [dot_of_mem_shell hx, mul_one] at l₁
  have l₂ := Harm.mean_limit hx (diag_pd t r x hf)
  have l₀ : Tendsto (fun n : ℕ => 4*π / (n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have l := ((l₀.smul l₂).comp (tendsto_add_atTop_nat 1)).add (l₁.const_smul (2*π))
  rw [zero_smul, zero_add] at l
  exact l.congr (fun n => (m_has t r hf hx n).eq.symm)

/-! ### Laplacian identity

The bridge is `B` evaluated at a height `z = x · y`. Apply
the Laplacian in either `y` or `w` and integrate on the diagonal;
the results agree by rotational invariance. One side becomes
`4 • (M n − M (n+1))`; the other side we can estimate using the
cost of `angLapT f`. -/

lemma B_reg (hf : COn 2 f (shellT 3)) (n : ℕ) (z) {w} (hw : w ∈ shell 3) :
    CAt 2 (fun p => B f t r n p.1 p.2) (z, w) := by
  let L (z s : ℝ) := (z+1)*s + -1
  let v (p : ℝ × X 3) (s : ℝ) :=
    slice f t r n p.2 (L p.1 s)
  have e (p) : (p.1+1) • (∫ s in (0 : ℝ)..1, v p s) = B f t r n p.1 p.2 := by
    simp [B, v, L]
  rw [← funext e]
  refine (show CAt 2 (fun p => p.1+1) (z, w) by unfold CAt; fun_prop).smul
    (cAt_intervalIntegral (f := v) fun s _ => ?_)
  exact (slice_reg t r hf n hw (L z s)).chain (x := ((z, w), s))
    (f := fun p => (p.1.2, L p.1.1 p.2)) (by unfold CAt L; fun_prop)

omit [CompleteSpace E] in
lemma m_deriv (hf : COn 2 f (shellT 3)) {w} (hw : w ∈ shell 3) (n : ℕ) (z) :
    HasDerivAt (slice f t r (n+1) w)
      (m f t r n z w) z := by
  have d := ((hf _ (cons_mem_shellT.mpr hw)).diff (by decide)).along_time.scomp z
    (((hasDerivAt_id' z).const_mul r).const_add t)
  refine (((a_deriv z).pow (n+1)).smul d).congr_deriv ?_
  simp [m, smul_smul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

omit [CompleteSpace E] in
lemma zonal (hx : x ∈ shell 3) {w} (hw : w ∈ shell 3) {b : ℝ → E}
    (hb : CAt 2 b (x ⬝ᵥ w)) :
    angLap (fun y => b (x ⬝ᵥ y)) w = deriv (fun y => (1-y^2) • deriv b y) (x ⬝ᵥ w) := by
  have dd : CAt 1 (deriv b) (x ⬝ᵥ w) := ContDiffAt.derivWithin hb (by norm_num)
  rw [angLap_zonal x hb, len_of_mem_shell hx, len_of_mem_shell hw]
  symm
  refine ((((hasDerivAt_id' (x ⬝ᵥ w)).pow 2).const_sub 1).smul
    dd.diff1.hasDerivAt).deriv.trans ?_
  norm_num [sub_eq_add_neg]

lemma first_lap (hf : COn 2 f (shellT 3)) (hx : x ∈ shell 3) {w} (hw : w ∈ shell 3) (n : ℕ) :
    angLap (fun y => B f t r n (x ⬝ᵥ y) w) w =
      (4 : ℝ) • (m f t r n (x ⬝ᵥ w) w - m f t r (n+1) (x ⬝ᵥ w) w) := by
  let z := x ⬝ᵥ w
  let b y := B f t r n y w
  have db : CAt 2 b z := (B_reg t r hf n z hw).left
  have c : Continuous (slice f t r n w) := continuous_iff_continuousAt.mpr
    (fun s => (slice_reg t r hf n hw s).right.continuousAt)
  rw [zonal hx hw db]
  refine HasDerivAt.deriv ((((m_deriv t r hf hw n z).sub
    (m_deriv t r hf hw (n+1) z)).const_smul (4 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards with y
  rw [show deriv b y = slice f t r n w y from c.deriv_integral ..]
  simp only [Pi.smul_apply, Pi.sub_apply, slice]
  rw [smul_smul, ← sub_smul, smul_smul]
  congr 1
  rw [pow_succ _ (n+1), pow_succ]
  unfold a
  ring

open Spin

lemma lap_transfer {U : X 3 → X 3 → E}
    (h : ∀ w ∈ shell 3, CAt 2 (fun p => U p.1 p.2) (w, w)) :
    ∫ w, angLap (fun y => U y w) w ∂(area 3) =
    ∫ w, angLap (U w) w ∂(area 3) := by
  let D (V : X 3 → X 3 → E) p := ∫ w, V (act p w) w ∂(area 3)
  have step (V : X 3 → X 3 → E)
      (hv : ∀ w ∈ shell 3, CAt 2 (fun p => V p.1 p.2) (w, w)) :
      CAt 2 (D V) one ∧ angLap (D V) one =
        (4 : ℝ) • ∫ w, angLap (fun y => V y w) w ∂(area 3) := by
    have c w (hw : w ∈ shell 3) :
        CAt 2 (fun p => V (act p.1 p.2) p.2) (one, w) := by
      refine CAt.chain (f := fun p => (act p.1 p.2, p.2)) (x := (one, w)) (g := fun p => V p.1 p.2)
        ?_ (by unfold CAt; fun_prop)
      simpa using hv w hw
    refine ⟨cAt_integral_area (f := fun p w => V (act p w) w) c, ?_⟩
    unfold D
    rw [angLap_integral_area (f := fun p w => V (act p w) w) c, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [ae_area 3] with w hw
    rw [angLap_act (f := fun y => V y w) Spin.one_mem, act_one]
    rw [act_one]; exact (hv w hw).left
  let V y w := U w y
  obtain ⟨c, e⟩ := step U h
  obtain ⟨c', e'⟩ := step V (fun w hw =>
    (h w hw).chain (x := (w, w)) (f := fun p => (p.2, p.1)) (by unfold CAt; fun_prop))
  have eD : D U =ᶠ[𝓝[shell 4] one] fun p => D V (conjL p) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    unfold D V
    rw [← integral_area_comp (actL _) (len_act_of_mem (conj_mem hp))]
    simp only [actL_apply, ← act_mul, mul_conj_of_mem hp, act_one, conjL_apply]
  apply smul_right_injective E (show (4 : ℝ) ≠ 0 by norm_num)
  have cc : CAt 2 (D V) (conjL one) := by rw [conjL_apply, conj_one']; exact c'
  dsimp only
  rw [← e, angLap_congr Spin.one_mem c (cc.chain (x := one) conjL.contDiff.contDiffAt) eD,
    angLap_map conjL len_conj cc, conjL_apply, conj_one', e']

lemma second_lap (hf : COn 2 f (shellT 3)) {z} (hz : -1 ≤ z) {w} (hw : w ∈ shell 3) (n : ℕ) :
    angLap (B f t r n z) w =
      ∫ s in (-1 : ℝ)..z, a s ^ n • angLapT f (X.cons (t+r*s) w) := by
  have cf s := hf (X.cons (t+r*s) w) (cons_mem_shellT.mpr hw)
  have c := slice_reg t r hf n hw
  have j : IntJet 2 (volume.restrict (Set.Ioc (-1) z)) (slice f t r n) w :=
    intJet_compact_measure isCompact_Icc
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Set.Ioc_subset_Icc_self h)
      (fun s _ => c s)
  unfold B
  simp only [intervalIntegral.integral_of_le hz]
  refine (j.angLap le_rfl (.of_forall fun s => (c s).left)).trans (integral_congr_ae ?_)
  filter_upwards with s
  rw [← angLap_slice (cf s)]
  exact angLap_const_smul _ (cf s).slice

/-! ### Bounds -/

omit [CompleteSpace E] in
lemma basic_bound {z} (hz : -1 ≤ z) {b : ℝ → ℝ} (c : Continuous b)
    (p : ∀ s, -1 ≤ s → 0 ≤ b s) {v : ℝ → E} (h : ∀ s, ‖v s‖ ≤ A) :
    ‖∫ s in (-1 : ℝ)..z, b s • v s‖ ≤ (∫ s in (-1 : ℝ)..z, b s) * A := by
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le hz (.of_forall fun s hs => ?_)
    ((c.mul continuous_const).intervalIntegrable _ _)
  rw [norm_smul, Real.norm_of_nonneg (p s hs.1.le)]
  exact mul_le_mul_of_nonneg_left (h _) (p s hs.1.le)

lemma primitive_bound {z} (hz : -1 ≤ z) (n : ℕ) {u v : ℝ → E}
    (c : Continuous v) (d : ∀ s, HasDerivAt u (v s) s) (h : ∀ s, ‖u s‖ ≤ A) :
    ‖∫ s in (-1 : ℝ)..z, a s ^ n • v s‖ ≤ 2 * a z ^ n * A := by
  let b (s) := (n : ℝ) * a s ^ (n-1) * (1/2)
  have db s : HasDerivAt (fun y => a y ^ n) (b s) s := (a_deriv s).pow n
  have cb : Continuous b := by unfold b a; fun_prop
  have pb s (hs : -1 ≤ s) : 0 ≤ b s := by have := a_nonneg hs; unfold b; positivity
  have bound := basic_bound hz cb pb h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => db s)
    (cb.intervalIntegrable _ _)] at bound
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := fun y => a y ^ n) (a_cont.pow n).continuousOn
    (fun s _ => (d s).continuousAt.continuousWithinAt)
    (fun s _ => db s) (fun s _ => d s) (cb.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have e s (hs : -1 ≤ s) : ‖a s ^ n • u s‖ ≤ a s ^ n * A := by
    have p := pow_nonneg (a_nonneg hs) n
    rw [norm_smul, Real.norm_of_nonneg p]; exact mul_le_mul_of_nonneg_left (h _) p
  exact (norm_sub_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add (e z hz) (e _ le_rfl))) bound).trans (le_of_eq (by ring)))

/-- Combine the plain and integration-by-parts bounds. -/
lemma damped {z} (hz : z ∈ Set.Icc (-1) 1) (n : ℕ) {u v : ℝ → E}
    (c : Continuous v) (d : ∀ s, HasDerivAt u (k • v s) s)
    (hu : ∀ s, ‖u s‖ ≤ A) (hv : ∀ s, ‖v s‖ ≤ A) :
    ‖∫ s in (-1 : ℝ)..z, a s ^ n • v s‖ ≤ (4*A / (n+1+|k|)) * a z ^ n := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), add_mul]
  have p : 0 ≤ A := (norm_nonneg _).trans (hu z)
  refine (add_le_add (b := 2*a z^n*A) (d := 2*a z^n*A) ?_ ?_).trans_eq (by ring)
  · have h := basic_bound hz.1 (b := fun s => a s ^ n) (a_cont.pow n)
      (fun _ h => pow_nonneg (a_nonneg h) _) hv
    rw [pow_int, div_mul_eq_mul_div, le_div_iff₀' (by positivity)] at h
    refine h.trans ?_
    have le : a z ≤ 1 := by unfold a; linarith only [hz.2]
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg (a_nonneg hz.1) _) le) (by norm_num)) p
  · rw [← Real.norm_eq_abs, ← norm_smul, ← intervalIntegral.integral_smul]
    simp only [smul_comm k]
    exact primitive_bound hz.1 n (continuous_const.smul c) d hu

lemma second_bound (hf : Input f k A) {z} (hz : z ∈ Set.Icc (-1) 1)
    {w} (hw : w ∈ shell 3) (n : ℕ) :
    ‖angLap (B f t r n z) w‖ ≤ (4*A / (n+1+k*|r|)) * a z ^ n := by
  rw [second_lap t r hf.reg hz.1 hw]
  let v s := angLapT f (X.cons (t+r*s) w)
  have hv (s) : ‖v s‖ ≤ A := hf.bound _ (cons_mem_shellT.mpr hw)
  have reg : COn 0 (angLapT f) (shellT 3) := fun y h => (hf.reg y h).angLapT le_rfl
  have c : Continuous v :=
    reg.continuousOn.comp_continuous
      (show Continuous (fun s => X.cons (t+r*s) w) by fun_prop) (fun _ => cons_mem_shellT.mpr hw)
  obtain ⟨g, d, h⟩ := hf.prim w hw
  have du s : HasDerivAt (fun z => g (t+r*z)) ((k*r) • v s) s := by
    simpa only [mul_one, smul_smul, mul_comm r k] using!
      (d _).scomp s (((hasDerivAt_id' s).const_mul r).const_add t)
  simpa only [abs_mul, abs_of_pos hf.k_pos] using damped hz n c du (fun s => h _) hv

lemma M_step (hf : Input f k A) (hx : x ∈ shell 3) (n : ℕ) :
    ‖M f x t r n - M f x t r (n+1)‖ ≤
      4*π*A / ((n+1+k*|r|)*(n+1)) := by
  have e := lap_transfer (U := fun y w => B f t r n (x ⬝ᵥ y) w)
    (fun w hw => (B_reg t r hf.reg n (x ⬝ᵥ w) hw).chain (x := (w, w))
      (f := fun p => (x ⬝ᵥ p.1, p.2)) (by unfold CAt; fun_prop))
  have lhs := ((m_int t r hf.reg hx n).sub (m_int t r hf.reg hx (n+1))).smul (4 : ℝ)
  have d : (4 : ℝ) • (M f x t r n - M f x t r (n+1)) =
      ∫ w, angLap (B f t r n (x ⬝ᵥ w)) w ∂(area 3) := by
    refine Eq.trans ?_ e
    refine (lhs.congr ?_).eq.symm
    exact (ae_area 3).mono fun w hw => (first_lap t r hf.reg hx hw n).symm
  apply (mul_le_mul_iff_right₀ (show 0 < ‖(4 : ℝ)‖ by norm_num)).mp
  rw [← norm_smul, d]
  refine (norm_integral_le_of_norm_le
    (g := fun w => (4*A / (n+1+k*|r|)) * a (x ⬝ᵥ w) ^ n)
    (integrable_area (continuousOn_const.mul (by unfold a; fun_prop)))
    ((ae_area _).mono fun w hw => second_bound t r hf (dot_mem hx hw) hw n)).trans ?_
  rw [integral_const_mul, pow_mass hx, Real.norm_of_nonneg (by norm_num), div_mul_div_comm]
  apply le_of_eq; ring

/-- Tail budget for summing `M_step` from an index `z−1`. -/
def cost (q z : ℝ) := 2 * Real.log (1 + q/z) / q

lemma cost_nonneg {q z} (hq : 0 < q) (hz : 0 < z) : 0 ≤ cost q z :=
  div_nonneg (mul_nonneg (by norm_num)
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))) hq.le

lemma cost_step {q z} (hq : 0 < q) (hz : 1 ≤ z) :
    1 / ((z+q)*z) ≤ cost q z - cost q (z+1) := by
  have h : 0 < z := zero_lt_one.trans_le hz
  have e := Real.log_le_sub_one_of_pos (x := (1+q/(z+1)) / (1+q/z)) (by positivity)
  have ee : (1+q/(z+1)) / (1+q/z) - 1 = -(q / ((z+q)*(z+1))) := by field_simp; ring
  rw [ee, Real.log_div (by positivity) (by positivity)] at e
  unfold cost
  rw [← sub_div, le_div_iff₀ hq]
  suffices 1 / ((z+q)*z) * q ≤ 2 * (q / ((z+q)*(z+1))) by linear_combination this + 2 * e
  field_simp
  linarith only [hz]

lemma M_bound (hf : Input f k A) (hx : x ∈ shell 3) (hr : r ≠ 0) :
    ‖M f x t r 0 - (2*π) • f (X.cons (t+r) x)‖ ≤ 4*π*A * cost (k*|r|) 1 := by
  have hq : 0 < k*|r| := mul_pos hf.k_pos (abs_pos.mpr hr)
  have hA : 0 ≤ 4*π*A := mul_nonneg (by positivity) hf.nonneg
  rw [← show (0 : ℕ) + (1 : ℝ) = 1 by simp]
  refine Harm.tail_bound (M_limit t r hf.reg hx) (fun n => 4*π*A * cost (k*|r|) (n+1))
    (fun n => mul_nonneg hA (cost_nonneg hq (by positivity))) fun n => ?_
  refine (M_step t r hf hx n).trans ?_
  push_cast
  rw [← mul_sub, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (cost_step hq (by simp)) hA

omit [CompleteSpace E] in
lemma M_pair (hf : COn 2 f (shellT 3)) (hx : x ∈ shell 3) :
    M f x t r 0 - M f (-x) t (-r) 0 =
      (2*π) • (r • planeLift f (X.cons t (r • x))) := by
  rw [smul_comm (2*π) r, planeLift, smul_smul (2*π),
    mul_inv_cancel₀ (by positivity), one_smul, ← integral_smul]
  refine (((m_int t r hf hx 0).sub (m_int t (-r) hf (neg_mem_shell.mpr hx) 0)).congr ?_).eq.symm
  filter_upwards with w
  simp [m, a, neg_dotProduct, smul_dotProduct]
  module

/-- Pointwise plane-wave approximation. -/
theorem error (hf : Input f k A) (hx : x ∈ shell 3) (hr : 0 < r) :
    ‖planeErr r f (X.cons t x)‖ ≤ 8 * Real.log (1+k*r) / (k*r) * A := by
  apply (mul_le_mul_iff_right₀ (show 0 < ‖2*π‖ from norm_pos_iff.mpr (by positivity))).mp
  rw [← norm_smul, planeErr, X.cons_zero, X.tail_cons, smul_add, smul_sub, ← M_pair t r hf.reg hx]
  rw [sub_right_comm, sub_add, sub_eq_add_neg t]
  refine (norm_sub_le ..).trans ((add_le_add (M_bound t r hf hx hr.ne')
    (M_bound t (-r) hf (neg_mem_shell.mpr hx) (neg_ne_zero.mpr hr.ne'))).trans ?_)
  rw [Real.norm_of_nonneg (by positivity), abs_neg, abs_of_pos hr, cost, div_one]
  apply le_of_eq; ring

/-! ### Single frequency -/

open Complex

def osc (z t : ℝ) := Complex.exp (I*z*t)

lemma osc_norm (z t) : ‖osc z t‖ = 1 := by simp [osc, Complex.norm_exp]

lemma osc_deriv (z t) : HasDerivAt (osc z) (osc z t * (I*z)) t := by
  simpa using! ((ofRealCLM.hasDerivAt (x := t)).const_mul (I*z)).cexp

lemma oscillatory {z : ℝ} (hz : z ≠ 0) {u : X 3 → ℂ} (hu : COn 2 u (shell 3))
    (hb : ∀ w ∈ shell 3, ‖angLap u w‖ ≤ A) (hx : x ∈ shell 3) :
    ‖sphereT z u x - Complex.exp (I*z) * u x + Complex.exp (-(I*z)) * u (-x)‖ ≤
      8 * Real.log (1+|z|) / |z| * A := by
  let g (y : X 4) := osc z (y 0) * u (X.tail y)
  have reg : COn 2 g (shellT 3) := by
    intro y h
    exact (show CAt 2 (fun y => osc z (y 0)) y by
      change ContDiffAt ℝ _ (fun y => Complex.exp (_ * ofRealCLM (y 0))) y
      fun_prop).mul
      ((hu _ h).chain (f := X.tail) (x := y) (by unfold CAt; fun_prop))
  have lap w (h : w ∈ shell 3) s : angLapT g (X.cons s w) = osc z s * angLap u w := by
    rw [← angLap_slice (reg _ (cons_mem_shellT.mpr h))]
    simp only [g, X.cons_zero, X.tail_cons]
    exact angLap_clm (ContinuousLinearMap.mul ℝ ℂ _) (hu _ h)
  have inp : Input g |z| A := by
    refine ⟨reg, abs_pos.mpr hz, (norm_nonneg _).trans (hb _ hx), ?_, ?_⟩
    · intro y h
      rw [← X.cons_tail y, lap _ h, norm_mul, osc_norm, one_mul]
      exact hb _ h
    intro w hw
    refine ⟨fun s => ↑|z| / (I*z) * osc z s * angLap u w, fun s => ?_, fun s => ?_⟩
    · rw [lap w hw]
      have ne : (I*z) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hz)
      refine (((osc_deriv z s).const_mul _).mul_const _).congr_deriv ?_
      rw [real_smul, mul_comm _ (I*z), ← mul_assoc _ (I*z), div_mul_cancel₀ _ ne, mul_assoc]
    · rw [norm_mul, norm_mul, osc_norm, norm_div, norm_mul, norm_I, one_mul, mul_one,
        norm_real, Real.norm_eq_abs, abs_abs, norm_real, Real.norm_eq_abs,
        div_self (abs_ne_zero.mpr hz), one_mul]
      exact hb _ hw
  have dt w (hw : w ∈ shell 3) s :
      pd 0 g (X.cons s w) = I*z * (osc z s * u w) := by
    rw [← deriv_time ((reg _ (cons_mem_shellT.mpr hw)).diff (by decide))]
    simp only [g, X.cons_zero, X.tail_cons]
    rw [((osc_deriv z s).mul_const (u w)).deriv]
    ring
  have lift : planeLift g (X.cons 0 x) = sphereT z u x := by
    have e := integral_congr_ae ((ae_area 3).mono (fun w hw => dt w hw (x ⬝ᵥ w)))
    simp only [planeLift, X.cons_zero, X.tail_cons, zero_add, sphereT]
    rw [e, integral_const_mul, real_smul]
    push_cast
    unfold osc
    ring
  have est := error 0 1 inp hx one_pos
  simp only [planeErr, X.cons_zero, X.tail_cons, one_smul, lift] at est
  simpa [g, osc] using est

lemma osc_one (z : ℝ) (hx : x ∈ shell 3) :
    sphereT z (fun _ => 1) x = Complex.exp (I*z) - Complex.exp (-(I*z)) := by
  by_cases hz : z = 0
  · simp [hz, sphereT]
  have e := oscillatory hz (u := fun _ => 1) (A := 0) (fun _ _ => .const _)
    (by intros; rw [angLap_const, norm_zero]) hx
  rw [mul_zero, mul_one, mul_one, norm_le_zero_iff] at e
  exact sub_eq_zero.mp (by rw [← sub_add]; exact e)

lemma log_bound {z : ℝ} (hz : 1 ≤ z) : Real.log (1+z) ≤ 1 + Real.log z := by
  have p : 0 < z := zero_lt_one.trans_le hz
  rw [← sub_le_iff_le_add, ← Real.log_div (by positivity) p.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by field_simp; linarith)

end PlanePoint

local notation "mass" => (norm2 (areaT 3))

namespace WaveEstimate

open Spin PlaneWave

/-! ## Time-spin correlation

Pair profiles under simultaneous time translation and rotation. We
normalize the averaging so that the map at a fixed observation angle
pushes forward to the standard measure on time × sphere. Applying
pointwise estimates to the correlation captures L². -/

def σ : Measure (X 4) := area 3 Set.univ • areaProb 4

local instance : IsFiniteMeasure σ := ⟨by
  rw [σ, Measure.smul_apply, show areaProb 4 Set.univ = 1 from measure_univ, smul_eq_mul, mul_one]
  exact measure_lt_top _ _⟩

def μ : Measure (ℝ × X 4) := volume.prod σ

local instance : IsLocallyFiniteMeasure μ := by unfold μ; infer_instance

lemma ae_spin : ∀ᵐ p ∂μ, p.2 ∈ shell 4 := by
  have h : ∀ᵐ q ∂σ, q ∈ shell 4 := by
    rw [ae_iff, σ, Measure.smul_apply, ae_iff.mp (ae_areaProb _), smul_zero]
  exact Measure.quasiMeasurePreserving_snd.ae h

lemma push_spin {x} (hx : x ∈ shell 3) :
    MeasurePreserving (fun q => act q x) σ (area 3) := by
  refine ⟨(act_uniform hx).measurable, ?_⟩
  rw [σ, Measure.map_smul _ (act_uniform hx).measurable.aemeasurable, (act_uniform hx).map_eq, areaProb, smul_smul,
    ENNReal.mul_inv_cancel (area_univ_pos (by decide)).ne' (measure_ne_top _ _), one_smul]

def addr (s : ℝ) (w : X 3) (p : ℝ × X 4) : X 4 :=
  X.cons (p.1 + s) (act p.2 w)

def shift (s : ℝ) (q : X 4) (p : ℝ × X 4) :=
  (p.1 + s, mul q p.2)

lemma push (s : ℝ) {w} (hw : w ∈ shell 3) :
    MeasurePreserving (addr s w) μ (areaT 3) :=
  (areaT_cons _).comp ((measurePreserving_add_right _ _).prod (push_spin hw))

lemma push_shift (s : ℝ) {q} (hq : q ∈ shell 4) :
    MeasurePreserving (shift s q) μ μ := by
  suffices MeasurePreserving (leftL q) σ σ from (measurePreserving_add_right _ _).prod this
  exact ⟨(leftL q).continuous.measurable, by
    rw [σ, Measure.map_smul _ (leftL q).continuous.aemeasurable, (areaProb_preserving _ (len_leftL hq)).map_eq]⟩

lemma addr_mem (s) {w} (hw : w ∈ shell 3) {p : ℝ × X 4} (hp : p.2 ∈ shell 4) :
    addr s w p ∈ shellT 3 := cons_mem_shellT.mpr (act_mem hp hw)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (B : E →L[ℝ] F →L[ℝ] ℝ)

def test (u : X 4 → F) (x : X 3) (p : ℝ × X 4) : E →L[ℝ] ℝ :=
  B.flip (u (addr 0 x p))

/-- Correlation also allowing relative rotation. For `rot_transfer`. -/
def H (f : X 4 → E) (u : X 4 → F) (x : X 3) (s : ℝ) (q : X 4) (w : X 3) : ℝ :=
  ∫ p, test B u x p (f (addr 0 w (shift s q p))) ∂μ

/-- Correlation (`f` at `w` and time shifted by `s`, versus `u` at `x`). -/
def C (f : X 4 → E) (u : X 4 → F) (x : X 3) (s : ℝ) (w : X 3) : ℝ :=
  ∫ p, test B u x p (f (addr s w p)) ∂μ

/-- Can restrict integrals against this test to a fixed compact set. -/
structure Cut (u : X 4 → F) (K : Set (ℝ × X 4)) : Prop where
  cp : IsCompact K
  mem : ∀ p ∈ K, p.2 ∈ shell 4
  zero : ∀ x ∈ shell 3, ∀ᵐ p ∂μ, p ∉ K → test B u x p = 0

variable {f : X 4 → E} {u : X 4 → F} {x w : X 3}

lemma exists_cut (hu : PlaneData u) : ∃ K, Cut B u K := by
  obtain ⟨T, h⟩ := hu.supp
  refine ⟨Set.Icc (-T) T ×ˢ shell 4, isCompact_Icc.prod (isCompact_shell _),
    fun _ h => h.2, fun x hx => ?_⟩
  filter_upwards [ae_spin] with p hp hn
  rw [test, h _ (addr_mem _ hx hp), map_zero]
  simp only [addr, X.cons_zero, add_zero]
  exact lt_of_not_ge fun e => hn ⟨abs_le.mp e, hp⟩

variable {B} {K : Set (ℝ × X 4)}

lemma Cut.eq (hk : Cut B u K) (hx : x ∈ shell 3) (g : ℝ × X 4 → E) :
    ∫ p, test B u x p (g p) ∂μ = ∫ p in K, test B u x p (g p) ∂μ :=
  (setIntegral_eq_integral_of_ae_compl_eq_zero ((hk.zero x hx).mono
    (fun p e hp => by rw [e hp]; rfl))).symm

variable (B)

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (s : A → ℝ) (y : A → X 3) (a : A)
  {p : ℝ × X 4}

lemma addr_reg (hf : PlaneData f) (cs : CAt ⊤ s a) (cy : CAt ⊤ y a)
    (hy : y a ∈ shell 3) (hp : p.2 ∈ shell 4) :
    CAt ⊤ (fun z => f (addr (s z.1) (y z.1) z.2)) (a, p) :=
  (hf.smooth _ (addr_mem (s a) hy hp)).chain (x := (a, p))
    (f := fun z => addr (s z.1) (y z.1) z.2) (by unfold CAt at *; unfold addr; fun_prop)

lemma test_reg (hu : PlaneData u) (cy : CAt ⊤ y a) (hy : y a ∈ shell 3) (hp : p.2 ∈ shell 4) :
    CAt ⊤ (fun z => test B u (y z.1) z.2) (a, p) :=
  (addr_reg (fun _ => 0) y a hu (CAt.const 0) cy hy hp).clm _

end

lemma ltwo (hf : PlaneData f) : MemLp f 2 (areaT 3) :=
  (memLp_two_iff_integrable_sq_norm hf.int.aestronglyMeasurable).mpr hf.int_sq

lemma bilinear_int {α : Type} [MeasurableSpace α] {ν : Measure α} {g : α → E} {v : α → F}
    (hg : MemLp g 2 ν) (hv : MemLp v 2 ν) :
    Integrable (fun p => B (g p) (v p)) ν :=
  memLp_one_iff_integrable.mp (B.memLp_of_bilin _ hg hv)

lemma test_jet {A ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Axes A ι] [Finite ι]
    (hu : PlaneData u) (hk : Cut B u K) (hx : x ∈ shell 3) {g : A → ℝ × X 4 → E} {a : A}
    (hg : ∀ p, p.2 ∈ shell 4 → CAt ⊤ (fun z => g z.1 z.2) (a, p)) :
    IntJet ⊤ (μ.restrict K) (fun b p => test B u x p (g b p)) a :=
  intJet_compact hk.cp fun p hp =>
    (test_reg B (fun _ => x) a hu (CAt.const x) hx (hk.mem p hp)).clm_apply (hg p (hk.mem p hp))

lemma test_deriv (hu : PlaneData u) (hx : x ∈ shell 3)
    {g : ℝ → ℝ × X 4 → E} {a : ℝ} {g' : ℝ × X 4 → E}
    (hg : ∀ p, p.2 ∈ shell 4 → CAt ⊤ (fun z => g z.1 z.2) (a, p))
    (hd : ∀ p, p.2 ∈ shell 4 → HasDerivAt (fun b => g b p) (g' p) a) :
    HasDerivAt (fun b => ∫ p, test B u x p (g b p) ∂μ)
      (∫ p, test B u x p (g' p) ∂μ) a := by
  obtain ⟨K, hk⟩ := exists_cut B hu
  have j := test_jet B hu hk hx hg
  simp_rw [hk.eq hx]
  refine (j.reg.diff le_top).hasFDerivAt.hasDerivAt.congr_deriv ?_
  rw [j.fderiv_apply le_top]
  refine integral_congr_ae ((ae_restrict_mem hk.cp.measurableSet).mono fun p hp => ?_)
  simp only [fderiv_apply_one_eq_deriv]
  exact ((test B u x p).hasFDerivAt.comp_hasDerivAt a (hd p (hk.mem p hp))).deriv

/-! ### Symmetry and integration by parts -/

lemma has_C (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s) (hw : w ∈ shell 3) :
    HasIntegral μ (fun p => test B u x p (f (addr s w p))) (C B f u x s w) :=
  (bilinear_int B ((ltwo hf).comp_measurePreserving (push s hw))
    ((ltwo hu).comp_measurePreserving (push 0 hx))).hasIntegral

lemma swap_H (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s) {q} (hq : q ∈ shell 4) (hw : w ∈ shell 3) :
    H B f u x s q w = H B.flip u f w (-s) (conj q) x := by
  have i : Integrable (fun p => test B u x p (f (addr 0 w (shift s q p)))) μ :=
    bilinear_int B ((ltwo hf).comp_measurePreserving ((push 0 hw).comp (push_shift s hq)))
      ((ltwo hu).comp_measurePreserving (push 0 hx))
  unfold H
  rw [← (i.hasIntegral.comp (push_shift (-s) (conj_mem hq))).eq]
  simp [test, shift, ← mul_assoc', mul_conj_of_mem hq]

lemma H_one (s) : H B f u x s one w = C B f u x s w := by
  simp [H, C, shift, addr]

lemma swap (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s) (hw : w ∈ shell 3) :
    C B f u x s w = C B.flip u f w (-s) x := by
  rw [← H_one, swap_H B hf hu hx s Spin.one_mem hw, conj_one', H_one]

lemma diagonal (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3) :
    C B f u x 0 x = ∫ y, B (f y) (u y) ∂(areaT 3) :=
  ((bilinear_int B (ltwo hf) (ltwo hu)).hasIntegral.comp (push 0 hx)).eq

lemma d_time (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s) (hw : w ∈ shell 3) :
    HasDerivAt (fun b => C B f u x b w) (C B (pd 0 f) u x s w) s := by
  refine test_deriv B hu hx (g := fun b p => f (addr b w p))
    (g' := fun p => pd 0 f (addr s w p)) ?_ ?_
  · exact fun _ hp => addr_reg id (fun _ => w) s hf contDiffAt_id (CAt.const w) hw hp
  · intro p hp
    have d := (hf.diff (addr_mem s hw hp)).along_time
    simpa only [one_smul] using! d.scomp s ((hasDerivAt_id' s).const_add p.1)

lemma time_transfer (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s) (hw : w ∈ shell 3) :
    C B (pd 0 f) u x s w = -C B f (pd 0 u) x s w := by
  have d := d_time B hf hu hx s hw
  simp_rw [swap B hf hu hx _ hw] at d
  rw [d.unique ((d_time B.flip hu hf hw (-s) hx).scomp s (hasDerivAt_id' s).neg),
    swap B hf hu.time hx s hw, neg_one_smul]

def R (i : Fin 3) (f : X 4 → E) := rotT (nextAxis i) (prevAxis i) f

lemma data_R (hf : PlaneData f) (i : Fin 3) : PlaneData (R i f) := hf.rotT _ _

lemma d_rot (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s i) (hw : w ∈ shell 3) :
    HasDerivAt (fun b => H B f u x s (step i b) w) (C B (R i f) u x s w) 0 := by
  let v b p := f (addr 0 w (shift s (step i b) p))
  have c p (hp : p.2 ∈ shell 4) : CAt ⊤ (fun z => v z.1 z.2) (0, p) :=
    (hf.smooth _ (addr_mem _ hw (p := shift s (step i 0) p)
      (Spin.mul_mem (step_mem _ _) hp))).chain (x := (0, p))
      (f := fun z => addr 0 w (shift s (step i z.1) z.2)) (by unfold addr shift CAt; fun_prop)
  refine test_deriv B hu hx (g' := fun p => R i f (addr s w p)) c ?_
  intro p hp
  have e : deriv (fun b => v b p) 0 = R i f (addr s w p) := by
    let g y := f (X.cons (p.1+s) y)
    have k := hf.smooth _ (addr_mem s hw hp)
    have dg : DifferentiableAt ℝ g (act p.2 w) := k.slice.diff le_top
    simp only [v, addr, shift, add_zero]
    rw [deriv_step_mul i (f := fun q => g (act q w)), rightDeriv_act i dg]
    · exact rot_slice _ _ (k.diff le_top)
    · exact dg.comp _ (f := fun q => act q w) (by fun_prop)
  rw [← e]; exact ((c p hp).left.diff le_top).hasDerivAt

lemma rot_transfer (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s i) (hw : w ∈ shell 3) :
    C B (R i f) u x s w = -C B f (R i u) x s w := by
  have eq b : conj (step i b) = step i (-b) := by
    simp [step, conj_add', conj_smul', conj_gen, neg_div]
  have d := d_rot B hf hu hx s i hw
  simp_rw [swap_H B hf hu hx s (step_mem i _) hw, eq] at d
  have d' := d_rot B.flip hu hf hw (-s) i hx
  rw [← neg_zero (G := ℝ)] at d'
  rw [d.unique (d'.scomp 0 (hasDerivAt_id' 0).neg), swap B hf (data_R hu _) hx s hw, neg_one_smul]

lemma lap_transfer (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s) (hw : w ∈ shell 3) :
    C B (angLapT f) u x s w = -∑ i, C B (R i f) (R i u) x s w := by
  rw [← Finset.sum_neg_distrib]
  simp_rw [← rot_transfer B (data_R hf _) hu hx s _ hw]
  refine ((HasIntegral.sum fun i _ =>
    has_C B (data_R (data_R hf i) i) hu hx s hw).congr ?_).eq
  filter_upwards [ae_spin] with p hp
  rw [← map_sum]
  have h := hf.smooth _ (addr_mem s hw hp)
  congr 1
  unfold addr
  rw [← angLap_slice (h.lower le_top), ← sum_rot_cycle]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := (nextAxis i, prevAxis i)
  exact (rots_slice [a, a] (h.lower le_top)).symm

/-! ### Commuting operations through correlation -/

/-- Treat `C` as another time-sphere profile. -/
def corr (f : X 4 → E) (u : X 4 → F) (x : X 3) (y : X 4) :=
  C B f u x (y 0) (X.tail y)

lemma corr_cons (s) : corr B f u x (X.cons s w) = C B f u x s w := by simp [corr]

/-- Smoothly even with `x` as argument, after extending (restricting the integral
to a compact set; see `Cut`). -/
lemma corr_extend (hf : PlaneData f) (hu : PlaneData u) :
    ∃ v : X 3 × X 4 → ℝ, COn ⊤ v (shell 3 ×ˢ shellT 3) ∧
      ∀ x ∈ shell 3, corr B f u x = fun y => v (x, y) := by
  obtain ⟨K, hk⟩ := exists_cut B hu
  let g y p := f (addr (y 0) (X.tail y) p)
  refine ⟨fun z => ∫ p in K, test B u z.1 p (g z.2 p) ∂μ, ?_,
    fun x hx => funext fun y => hk.eq hx (g y)⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact cAt_integral_compact hk.cp (fun p hp =>
    (test_reg B Prod.fst (x, y) hu contDiffAt_fst hx (hk.mem p hp)).clm_apply
      (addr_reg (fun z : X 3 × X 4 => z.2 0) (fun z => X.tail z.2) (x, y) hf
        (by unfold CAt; fun_prop) (by unfold CAt; fun_prop) hy (hk.mem p hp)))

lemma corr_reg (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3) :
    COn 2 (corr B f u x) (shellT 3) := by
  obtain ⟨v, c, e⟩ := corr_extend B hf hu
  rw [e x hx]; exact fun y hy => (c (x, y) ⟨hx, hy⟩).right.lower le_top

lemma cont_C {α : Type} [TopologicalSpace α] {S : Set α} {x w : α → X 3} {s : α → ℝ}
    (hf : PlaneData f) (hu : PlaneData u)
    (cx : ContinuousOn x S) (cs : ContinuousOn s S) (cw : ContinuousOn w S)
    (hx : Set.MapsTo x S (shell 3)) (hw : Set.MapsTo w S (shell 3)) :
    ContinuousOn (fun a => C B f u (x a) (s a) (w a)) S := by
  obtain ⟨v, c, e⟩ := corr_extend B hf hu
  refine (c.continuousOn.comp (f := fun a => (x a, X.cons (s a) (w a))) (by fun_prop)
    (fun a h => ⟨hx h, cons_mem_shellT.mpr (hw h)⟩)).congr ?_
  intro a h; dsimp only; rw [← corr_cons, e _ (hx h)]; rfl

lemma corr_time (hf : PlaneData f) (hu : PlaneData u)
    (hx : x ∈ shell 3) (s) (hw : w ∈ shell 3) :
    pd 0 (corr B f u x) (X.cons s w) = C B (pd 0 f) u x s w := by
  rw [← deriv_time ((corr_reg B hf hu hx _ (cons_mem_shellT.mpr hw)).diff (by decide))]
  simp_rw [corr_cons]
  exact (d_time B hf hu hx s hw).deriv

lemma corr_lap (hf : PlaneData f) (hu : PlaneData u)
    (hx : x ∈ shell 3) (s) (hw : w ∈ shell 3) :
    angLapT (corr B f u x) (X.cons s w) = C B (angLapT f) u x s w := by
  obtain ⟨K, hk⟩ := exists_cut B hu
  let g y p := f (addr s y p)
  have c p (hp : p.2 ∈ shell 4) : CAt ⊤ (fun z => g z.1 z.2) (w, p) :=
    addr_reg (fun _ => s) id w hf (CAt.const s) contDiffAt_id hw hp
  have j := test_jet B hu hk hx c
  have e y : corr B f u x (X.cons s y) = ∫ p in K, test B u x p (g y p) ∂μ := by
    rw [corr_cons]; exact hk.eq hx (g y)
  rw [← angLap_slice (corr_reg B hf hu hx _ (cons_mem_shellT.mpr hw)),
    funext e, j.angLap le_top, C, hk.eq hx (fun p => angLapT f (addr s w p))]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hk.cp.measurableSet] with p hp
    rw [angLap_clm _ ((c p (hk.mem p hp)).left.lower le_top)]
    have k := (hf.smooth _ (addr_mem s hw (hk.mem p hp))).lower (show 2 ≤ _ from le_top)
    congr 1
    exact (angLap_map (actL p.2) (len_act_of_mem (hk.mem p hp)) k.slice).trans (angLap_slice k)
  · filter_upwards [ae_restrict_mem hk.cp.measurableSet] with p hp
    exact ((c p (hk.mem p hp)).left.lower le_top).clm _

/-- Compactly supported measure. -/
structure Box {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    (ν : Measure α) (S : Set α) : Prop where
  cp : IsCompact S
  ae : ∀ᵐ a ∂ν, a ∈ S

section
variable {α β : Type} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
  {ν : Measure α} {ρ : Measure β}
  {S : Set α} {T : Set β}

omit [BorelSpace α] [BorelSpace β] in
lemma Box.prod [SFinite ν] [SFinite ρ] (hs : Box ν S) (ht : Box ρ T) :
    Box (ν.prod ρ) (S ×ˢ T) :=
  ⟨hs.cp.prod ht.cp, (Measure.quasiMeasurePreserving_fst.ae hs.ae).and
    (Measure.quasiMeasurePreserving_snd.ae ht.ae)⟩

lemma Box.int [IsLocallyFiniteMeasure ν] (hs : Box ν S)
    {g : α → ℝ} (c : ContinuousOn g S) : Integrable g ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem hs.ae]
  exact c.integrableOn_compact hs.cp
end

lemma area_box : Box (area 3) (shell 3) := ⟨isCompact_shell _, ae_area _⟩

section
variable [CompleteSpace E]

/-- Angular superposition commutes with correlation. -/
lemma C_slice (hf : PlaneData f) (hu : PlaneData u)
    (hx : x ∈ shell 3) (r s : ℝ) (w : X 3) :
    C B (slice r f) u x s w =
      (2*π)⁻¹ * ∫ y, C B (pd 0 f) u x (s+r*(w ⬝ᵥ y)) y ∂(area 3) := by
  obtain ⟨K, hk⟩ := exists_cut B hu
  have box : Box (μ.restrict K) K := ⟨hk.cp, ae_restrict_mem hk.cp.measurableSet⟩
  let g y p := pd 0 f (addr (s+r*(w ⬝ᵥ y)) y p)
  have e y : C B (pd 0 f) u x (s+r*(w ⬝ᵥ y)) y = ∫ p in K, test B u x p (g y p) ∂μ :=
    hk.eq hx (g y)
  have i : Integrable (Function.uncurry fun y p => test B u x p (g y p))
      ((area 3).prod (μ.restrict K)) := by
    refine (area_box.prod box).int (fun ⟨y, p⟩ ⟨hy, hp⟩ => ?_)
    exact ((test_reg B (fun _ => x) y hu (CAt.const x) hx (hk.mem p hp)).clm_apply
      (addr_reg (fun v => s+r*(w ⬝ᵥ v)) id y hf.time (by unfold CAt; fun_prop)
        contDiffAt_id hy (hk.mem p hp))).continuousAt.continuousWithinAt
  simp_rw [e]
  rw [C, hk.eq hx (fun p => slice r f (addr s w p)), integral_integral_swap i,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [box.ae] with p hp
  have h := hk.mem p hp
  refine ((has_planeLift (hf.smooth.lower le_top) (scaleTail r (addr s w p))).clm
    (test B u x p)).eq.symm.trans ?_
  rw [← integral_area_comp (actL _) (len_act_of_mem h), ← integral_const_mul]
  simp only [g, atDir, addr, scaleTail_tail, scaleTail_head, X.tail_cons, X.cons_zero,
    smul_dotProduct, actL_apply, dot_act_of_mem h, smul_eq_mul, add_assoc, map_smul]

lemma error_pair (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3) (r : ℝ) :
    planeErr r (corr B f u x) (X.cons 0 x) =
      ∫ y, B (planeErr r f y) (u y) ∂(areaT 3) := by
  have lift : planeLift (corr B f u x) (X.cons 0 (r • x)) = C B (slice r f) u x 0 x := by
    rw [planeLift, C_slice B hf hu hx, smul_eq_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_area 3] with y hy
    rw [X.cons_zero, X.tail_cons, smul_dotProduct, smul_eq_mul, corr_time B hf hu hx _ hy]
  rw [planeErr, X.cons_zero, X.tail_cons, lift, corr_cons, corr_cons,
    ← diagonal B (hf.err r) hu hx]
  symm
  refine (HasIntegral.congr
    ((((has_C B (hf.slice r) hu hx 0 hx).smul r).sub
      (has_C B hf hu hx _ hx)).add (has_C B hf hu hx _ (neg_mem_shell.mpr hx))) ?_).eq
  filter_upwards with p
  simp only [planeErr, slice, addr, X.cons_zero, X.tail_cons, scaleTail,
    add_zero, zero_add, sub_eq_add_neg, map_add, map_neg, map_smul]
  rw [show act p.2 (-x) = -act p.2 x from map_neg (actL p.2) x]

def loss (k r : ℝ) := 8 * Real.log (1+k*r) / (k*r)

/-- Weak estimate under two correlation bounds and primitive identity. -/
lemma test_error {h : X 4 → E} {A k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hf : PlaneData f) (hh : PlaneData h) (hu : PlaneData u)
    (he : ∀ y ∈ shellT 3, pd 0 h y = k • f y)
    (bound : ∀ x ∈ shell 3, ∀ s w, w ∈ shell 3 →
      ‖C B (angLapT f) u x s w‖ + ‖C B (angLapT h) u x s w‖ ≤ A) :
    |∫ y, B (planeErr r f y) (u y) ∂(areaT 3)| ≤ loss k r * A := by
  obtain ⟨x, hx⟩ := nonempty_shell (d := 3) (by decide)
  rw [← error_pair B hf hu hx]
  have pos : 0 ≤ A := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (bound x hx 0 x hx)
  refine PlanePoint.error 0 r
    ⟨corr_reg B hf hu hx, hk, pos, ?_, ?_⟩ hx hr
  · intro y hy
    rw [← X.cons_tail y, corr_lap B hf hu hx _ hy]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (bound _ hx _ _ hy)
  · intro w hw
    refine ⟨fun s => C B (angLapT h) u x s w, fun s => ?_, fun s =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (bound _ hx s w hw)⟩
    refine (d_time B hh.angLapT hu hx s hw).congr_deriv ?_
    rw [corr_lap B hf hu hx s hw]
    unfold C
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [ae_spin] with p hp
    rw [hf.primitive_lap hh he (addr_mem s hw hp), map_smul]

end

/-! ## Testing the error -/

lemma bound_C (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s) (hw : w ∈ shell 3) :
    ‖C B f u x s w‖ ≤ ‖B‖ * mass f * mass u := by
  have h := ((ltwo hf).comp_measurePreserving (push s hw)).const_smul ‖B‖
  rw [← norm2_comp (push s hw) (ltwo hf).aestronglyMeasurable, ← norm2_comp (push 0 hx) (ltwo hu).aestronglyMeasurable,
    ← norm_norm B, ← norm2_const_smul]
  refine norm_integral_le_norm2_mul h ((ltwo hu).comp_measurePreserving (push 0 hx))
    (.of_forall fun p => ?_)
  rw [norm_smul, norm_norm]
  exact B.le_opNorm₂ _ _

variable {k r : ℝ} {h : X 4 → E}

def pen (f : X 4 → E) (u : X 4 → F) :=
  ∑ i : Fin 3, ‖B‖ * mass (R i f) * mass (R i u)

lemma bound_lap (hf : PlaneData f) (hu : PlaneData u) (hx : x ∈ shell 3)
    (s) (hw : w ∈ shell 3) :
    ‖C B (angLapT f) u x s w‖ ≤ pen B f u := by
  rw [lap_transfer B hf hu hx s hw, norm_neg]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ =>
    bound_C B (data_R hf i) (data_R hu i) hx s hw)

theorem weak [CompleteSpace E] (hk : 0 < k) (hr : 0 < r) (hf : PlaneData f) (hh : PlaneData h)
    (hu : PlaneData u) (he : ∀ y ∈ shellT 3, pd 0 h y = k • f y) :
    |∫ y, B (planeErr r f y) (u y) ∂(areaT 3)| ≤ loss k r * (pen B f u + pen B h u) :=
  test_error B hk hr hf hh hu he
    (fun _ hx s _ hw => add_le_add (bound_lap B hf hu hx s hw) (bound_lap B hh hu hx s hw))

/-- A coercive pairing for the given (not necessarily Hilbert) norm. -/
def Coercive (B : E →L[ℝ] E →L[ℝ] ℝ) := ∀ e, ‖e‖^2 ≤ B e e

lemma of_hilbert {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (L : E ≃L[ℝ] U) : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, Coercive B := by
  let c := ‖L.symm.toContinuousLinearMap‖
  let I : U →L[ℝ] U →L[ℝ] ℝ := innerSL ℝ
  refine ⟨c^2 • (I.bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap), fun e => ?_⟩
  change ‖e‖^2 ≤ c^2 * inner ℝ (L e) (L e)
  rw [real_inner_self_eq_norm_sq, ← mul_pow]
  have h : ‖L.symm (L e)‖ ≤ c * ‖L e‖ := L.symm.toContinuousLinearMap.le_opNorm _
  rw [L.symm_apply_apply] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma exists_coercive (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, Coercive B := by
  let U := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : E ≃L[ℝ] U := .ofFinrankEq (by simp [U])
  exact of_hilbert L

section Coercive
variable (B : E →L[ℝ] E →L[ℝ] ℝ)

lemma Coercive.le (hb : Coercive B) (hf : PlaneData f) :
    (mass f)^2 ≤ ∫ y, B (f y) (f y) ∂(areaT 3) := by
  rw [norm2_sq]
  exact integral_mono hf.int_sq (bilinear_int B (ltwo hf) (ltwo hf)) (fun y => hb _)

theorem strong [CompleteSpace E] (hb : Coercive B) (hk : 0 < k) (hr : 0 < r)
    (hf : PlaneData f) (hh : PlaneData h)
    (he : ∀ y ∈ shellT 3, pd 0 h y = k • f y) :
    mass (planeErr r f) ≤ loss k r * (‖B‖ * (mass (angLapT f) + mass (angLapT h))) := by
  let A := mass (angLapT f) + mass (angLapT h)
  let m := mass (planeErr r f)
  have d := hf.err r
  have b : m^2 ≤ loss k r * (‖B‖ * A * m) := by
    refine (hb.le B d).trans ((le_abs_self _).trans (test_error B hk hr hf hh d he ?_))
    intro x hx s w hw
    unfold A
    rw [mul_add, add_mul]
    exact add_le_add (bound_C B hf.angLapT d hx s hw) (bound_C B hh.angLapT d hx s hw)
  rcases le_or_gt m 0 with h|h'
  · have hl := Real.log_nonneg (show 1 ≤ 1+k*r from le_add_of_nonneg_right (by positivity))
    have ha : 0 ≤ loss k r := by unfold loss; positivity
    exact h.trans (mul_nonneg ha
      (mul_nonneg (norm_nonneg B) (add_nonneg (norm2_nonneg _ _) (norm2_nonneg _ _))))
  · rw [sq, ← mul_assoc] at b
    exact le_of_mul_le_mul_right b h'

end Coercive

/-! ## Spacetime estimate

For a slice at radius `r`, expand its energy `D` using correlation,
specifically expanding the plane formula in both slots (`D_expand`).
This gives an angular superposition (in `y`, `z`) of correlations
with time offset `r x·(z−y)`, for any unit `x`.

Integrate in `x` and `r` (with weight `r dr`); crucially, projecting
this measure down to the line gives a triangle density (`triangle`,
`triangle_id`) with only point masses in its second derivative,
at cost `1/len(z−y)²`. Thus transferring the temporal derivatives
recovers undifferentiated correlations, giving just an L² cost on
the profile. For nearby pairs use the trivial bound instead
(to cut off the angular singularity, losing just a logarithm).
-/

def win := volume.restrict (Set.Ioc (0 : ℝ) 1)
local instance : IsFiniteMeasure win := by unfold win; infer_instance
lemma box_win : Box win (Set.Icc 0 1) :=
  ⟨isCompact_Icc, (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Set.Ioc_subset_Icc_self h⟩

def triangle (v : X 3) (g : ℝ → ℝ) :=
  ∫ r, ∫ x, r * g (r*(x ⬝ᵥ v)) ∂(area 3) ∂win

lemma triangle_le (v : X 3) {g : ℝ → ℝ} {D} (h : ∀ s, ‖g s‖ ≤ D) :
    triangle v g ≤ 4*π*D := by
  have e : win.real Set.univ = 1 := by simp [win]
  rw [mul_comm, ← area_three_real, ← mul_one (D * _), ← e]
  rw [triangle]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [box_win.ae] with r hr
  refine norm_integral_le_of_norm_le_const (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (h _)

lemma triangle_id (v : X 3) {g G J : ℝ → ℝ} (c : Continuous g)
    (dG : ∀ s, HasDerivAt G (g s) s) (dJ : ∀ s, HasDerivAt J (G s) s) :
    len v ^ 2 * triangle v g = 2*π * (J (len v) + J (-len v) - (J 0 + J 0)) := by
  by_cases h : v = 0
  · simp [h]
  let l := len v
  have step (r : ℝ) :
      l * (∫ x, r * g (r*(x ⬝ᵥ v)) ∂(area 3)) = 2*π * (G (r*l) - G (-(r*l))) := by
    have e (x) : r * (x ⬝ᵥ v) = r*l*(ang v ⬝ᵥ x) := by
      rw [mul_assoc, dotProduct_comm (ang v), ← smul_eq_mul l, ← dotProduct_smul, len_smul_ang]
    simp_rw [e]
    rw [integral_const_mul, PlanePoint.height (g := fun z => g (r*l*z)) (ang_mem h)
      (by fun_prop), smul_eq_mul]
    rw [← mul_assoc, mul_comm l r, mul_left_comm,
      intervalIntegral.mul_integral_comp_mul_left, mul_neg_one, mul_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => dG z) (c.intervalIntegrable _ _)]
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun s => (dG s).continuousAt
  have d r : HasDerivAt (fun s => J (s*l) + J (-(s*l))) (l * (G (r*l) - G (-(r*l)))) r := by
    have dr := (hasDerivAt_id' r).mul_const l
    refine (((dJ _).comp r dr).add ((dJ _).comp r dr.neg)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun r _ => d r)
    ((by fun_prop : Continuous (fun r => l * (G (r*l) - G (-(r*l))))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_const_mul,
    one_mul, zero_mul, neg_zero] at e
  change l^2 * _ = 2*π * (J l + J (-l) - _)
  rw [← e, sq, mul_assoc, triangle, win, ← integral_const_mul l]
  simp_rw [step, integral_const_mul]
  ring

lemma area_resolvent {δ : ℝ} (hp : 0 < δ) (hx : x ∈ shell 3) :
    ∫ w, (δ + (len (w-x))^2)⁻¹ ∂(area 3) = π * Real.log (1+4/δ) := by
  let g z := (-2*z + (δ+2))⁻¹
  have cg : ContinuousOn g (Set.Icc (-1) 1) :=
    (by fun_prop : ContinuousOn (fun z => -2*z + (δ+2)) (Set.Icc (-1) 1)).inv₀
      (fun z hz => by dsimp; linarith only [hz.2, hp])
  have eq : ∀ᵐ w ∂(area 3), (δ + (len (w-x))^2)⁻¹ = g (x ⬝ᵥ w) := by
    filter_upwards [ae_area 3] with w hw
    rw [len_sq_dot]
    simp only [dotProduct_sub, sub_dotProduct, dot_of_mem_shell hw, dot_of_mem_shell hx,
      dotProduct_comm w x, g]
    ring
  rw [integral_congr_ae eq, PlanePoint.height hx cg, smul_eq_mul]
  unfold g
  rw [intervalIntegral.integral_comp_mul_add (·⁻¹) (by norm_num),
    show -2 * -1 + (δ+2) = δ+4 by ring,
    show -2 * 1 + (δ+2) = δ by ring,
    intervalIntegral.integral_symm, integral_inv, smul_eq_mul,
    show 1 + 4/δ = (δ+4)/δ by field_simp]
  · ring
  · rw [Set.uIcc_of_le (by linarith : δ ≤ δ+4)]
    exact fun h => hp.not_ge h.1

variable (B : E →L[ℝ] E →L[ℝ] ℝ)

def two (f : X 4 → E) (y z : X 3) (s : ℝ) :=
  C B (pd 0 f) (pd 0 f) y s z

def bill (δ : ℝ) (f : X 4 → E) :=
  ‖B‖ * (2*(mass f)^2 + δ*(mass (pd 0 f))^2)

lemma triangle_two {δ : ℝ} (hp : 0 < δ) (hf : PlaneData f)
    {y z} (hy : y ∈ shell 3) (hz : z ∈ shell 3) :
    triangle (z-y) (two B f y z) ≤ 4*π*bill B δ f * (δ + (len (z-y))^2)⁻¹ := by
  have c : Continuous (two B f y z) :=
    continuous_iff_continuousAt.mpr fun s => (d_time B hf.time hf.time hy s hz).continuousAt
  let G s := C B f (pd 0 f) y s z
  let J s := -C B f f y s z
  have e := triangle_id (z-y) c (G := G) (J := J)
    (fun s => d_time B hf hf.time hy s hz) (fun s => by
      have d := d_time B hf hf hy s hz
      rw [time_transfer B hf hf hy s hz] at d
      simpa only [neg_neg] using! d.neg)
  let M := ‖B‖ * mass f * mass f
  let D := ‖B‖ * mass (pd 0 f) * mass (pd 0 f)
  have j s : -M ≤ J s ∧ J s ≤ M := abs_le.mp (by
    unfold J; rw [abs_neg]
    exact bound_C B hf hf hy s hz)
  have d : triangle (z-y) (two B f y z) ≤ 4*π*D :=
    triangle_le _ (fun s => bound_C B hf.time hf.time hy s hz)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_comm _ (len _ ^ 2), e]
  refine (add_le_add (mul_le_mul_of_nonneg_right d hp.le)
    (mul_le_mul_of_nonneg_left (sub_le_sub
      (add_le_add (j _).2 (j _).2) (add_le_add (j _).1 (j _).1)) (by positivity))).trans ?_
  unfold M D bill
  exact le_of_eq (by ring)

lemma triangle_mean {δ t : ℝ} (hp : 0 < δ) (hf : PlaneData f)
    (h : HasIntegral ((area 3).prod (area 3))
      (fun p => triangle (p.2-p.1) (two B f p.1 p.2)) t) :
    t ≤ 4*π*(2*π)^2 * (bill B δ f * Real.log (1+4/δ)) := by
  rw [← h.left.eq, mul_assoc, ← smul_eq_mul (4*π), ← area_three_real, ← integral_const]
  refine integral_mono_ae h.left.int (integrable_const _) ?_
  filter_upwards [ae_area 3, h.int.prod_right_ae] with y hy i
  have ig : Integrable (fun z => 4*π*bill B δ f * (δ + len (z-y)^2)⁻¹) (area 3) :=
    integrable_area (continuousOn_const.mul ((continuousOn_const.add (by fun_prop)).inv₀
      (fun z _ => (add_pos_of_pos_of_nonneg hp (sq_nonneg _)).ne')))
  refine (integral_mono_ae i ig ((ae_area 3).mono fun z hz => triangle_two B hp hf hy hz)).trans ?_
  rw [integral_const_mul, area_resolvent hp hy]
  exact le_of_eq (by ring)

def D (f : X 4 → E) (r : ℝ) :=
  ∫ y, B (slice r f y) (slice r f y) ∂(areaT 3)

variable [CompleteSpace E]

lemma D_expand (hf : PlaneData f) (r : ℝ) (hx : x ∈ shell 3) :
    (2*π)^2 * D B f r =
      ∫ y, ∫ z, two B f y z (r*(x ⬝ᵥ (z-y))) ∂(area 3) ∂(area 3) := by
  have e : D B f r = C B.flip (slice r f) (slice r f) x 0 x :=
    (diagonal B.flip (hf.slice _) (hf.slice _) hx).symm
  have p : 2*π ≠ 0 := by positivity
  rw [e, C_slice B.flip hf (hf.slice r) hx, sq, mul_assoc, mul_inv_cancel_left₀ p,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_area 3] with y hy
  rw [swap B.flip hf.time (hf.slice r) hx _ hy,
    C_slice _ hf hf.time hy, mul_inv_cancel_left₀ p]
  simp only [two, dotProduct_sub, mul_sub, zero_add]
  simp_rw [add_comm (-(r * (x ⬝ᵥ y)))]
  rfl

lemma radial_bound {δ : ℝ} (hp : 0 < δ) (hf : PlaneData f) :
    ∃ a, HasIntegral win (fun r => r * D B f r) a ∧ a ≤ bill B δ f * Real.log (1+4/δ) := by
  let ν := win.prod (area 3)
  let ρ := (area 3).prod (area 3)
  let K (q : (ℝ × X 3) × X 3 × X 3) :=
    q.1.1 * two B f q.2.1 q.2.2 (q.1.1 * (q.1.2 ⬝ᵥ (q.2.2 - q.2.1)))
  have i : Integrable K (ν.prod ρ) := by
    refine ((box_win.prod area_box).prod (area_box.prod area_box)).int
      (continuousOn_fst.fst.mul ?_)
    exact cont_C (α := (ℝ × X 3) × X 3 × X 3) (x := fun q => q.2.1)
      (w := fun q => q.2.2) B hf.time hf.time (by fun_prop)
      (s := fun q => q.1.1 * (q.1.2 ⬝ᵥ (q.2.2 - q.2.1))) (by fun_prop) (by fun_prop)
      (fun _ h => h.2.1) (fun _ h => h.2.2)
  let t := ∫ q, K q ∂(ν.prod ρ)
  have left : HasIntegral ν (fun p => (2*π)^2 * (p.1 * D B f p.1)) t := by
    refine i.hasIntegral.left.congr ?_
    filter_upwards [i.prod_right_ae, (box_win.prod area_box).ae] with p hi hp
    rw [mul_left_comm, D_expand B hf _ hp.2]
    refine (integral_prod _ hi).trans ?_
    simp only [K, integral_const_mul]
  have right : HasIntegral ρ (fun p => triangle (p.2-p.1) (two B f p.1 p.2)) t := by
    refine i.hasIntegral.right.congr ?_
    filter_upwards [i.prod_left_ae] with p hi
    exact integral_prod _ hi
  let c := 4*π*(2*π)^2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c⁻¹ • t, (left.left.smul _).congr ?_, ?_⟩
  · filter_upwards with r
    rw [integral_const, area_three_real, smul_eq_mul, smul_eq_mul, ← mul_assoc (4*π),
      inv_mul_cancel_left₀ hc.ne']
  · rw [smul_eq_mul, inv_mul_le_iff₀ hc]
    exact triangle_mean B hp hf right

/-! ### Back from polar to Cartesian

We can even handle the unsoftened inverse-radius weight `rate`. -/

def rate : ℝ → ℝ := (Set.Ioc 0 1).indicator (·⁻¹)

lemma rate_nonneg (r) : 0 ≤ rate r := Set.indicator_nonneg (fun _ h => inv_nonneg.mpr h.1.le) _

lemma rate_has {g : ℝ → ℝ} {a} (h : HasIntegral win (fun r => r * g r) a) :
    HasIntegral (radVol 3) (fun r => rate r * g r) a := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  have h' : HasIntegral ν ((Set.Ioc 0 1).indicator (fun r => r * g r)) a := by
    constructor
    · rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn]
      unfold ν
      rw [Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]
      exact h.int
    · unfold ν
      rw [integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]
      exact h.eq
  have i : HasIntegral ν (fun r => r^2 • (rate r * g r)) a := by
    refine h'.congr (.of_forall fun r => ?_)
    by_cases hr : r ∈ Set.Ioc 0 1
    · simp only [rate, Set.indicator_of_mem hr, smul_eq_mul]
      field_simp [hr.1.ne']
    · simp [rate, hr]
  refine ⟨?_, (integral_radVol _).trans i.eq⟩
  rw [radVol, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [show 3-1 = 2 from rfl, ENNReal.toReal_ofReal (sq_nonneg _)] using i.int

lemma prod_nonneg {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ρ : Measure β} [SFinite ν] [SFinite ρ]
    {F : α × β → ℝ} (hm : AEStronglyMeasurable F (ν.prod ρ)) (hp : ∀ p, 0 ≤ F p)
    (hi : ∀ x, Integrable (fun y => F (x, y)) ρ)
    {a} (h : HasIntegral ν (fun x => ∫ y, F (x, y) ∂ρ) a) :
    HasIntegral (ν.prod ρ) F a := by
  refine .of_left ((integrable_prod_iff hm).mpr ⟨.of_forall hi, ?_⟩) h
  simpa only [Real.norm_of_nonneg (hp _)] using h.int

omit [CompleteSpace E] in
lemma Coercive.pos (hb : Coercive B) (e) : 0 ≤ B e e := (sq_nonneg _).trans (hb e)

def fieldCost (f : X 4 → E) (y : X 4) :=
  rate (len y.tail) * B (planeLift f y) (planeLift f y)

omit [CompleteSpace E] in
lemma fieldCost_nonneg (hb : Coercive B) (f : X 4 → E) (y) : 0 ≤ fieldCost B f y :=
  mul_nonneg (rate_nonneg _) (hb.pos B _)

theorem spacetime (hb : Coercive B) (hk : 0 < k) (hf : PlaneData f) :
    Integrable (fieldCost B f) ∧
      ∫ y, fieldCost B f y ≤ bill B (k⁻¹ ^ 2) f * Real.log (1+4*k^2) := by
  obtain ⟨a, h, le⟩ := radial_bound B (show 0 < k⁻¹ ^ 2 by positivity) hf
  rw [inv_pow, div_inv_eq_mul, ← inv_pow] at le
  let F (p : ℝ × X 4) := B (slice p.1 f p.2) (slice p.1 f p.2)
  have i : HasIntegral ((radVol 3).prod (areaT 3)) (fun p => rate p.1 * F p) a := by
    have c := hf.slice_smooth.continuous
    have m : Measurable rate :=
      (by fun_prop : Measurable (fun x : ℝ => x⁻¹)).indicator measurableSet_Ioc
    refine prod_nonneg ?_
      (fun _ => mul_nonneg (rate_nonneg _) (hb.pos B _)) ?_ ?_
    · exact ((m.comp measurable_fst).mul
        ((B.continuous.comp c).clm_apply c).measurable).aestronglyMeasurable
    · exact fun r =>
        (bilinear_int B (ltwo (hf.slice r)) (ltwo (hf.slice r))).const_mul (rate r)
    simp only [integral_const_mul]
    exact rate_has h
  have j : HasIntegral volume (fieldCost B f) a :=
    (i.comp (measurePreserving_polarT (by decide))).congr (.of_forall fun y => by
      dsimp only [F, slice]; rw [scaleTail_polarT]; rfl)
  exact ⟨j.int, j.eq.trans_le le⟩

end WaveEstimate

-- end internal

/-! ## API -/

public section

lemma sphereT_one (z : ℝ) {x : X 3} (hx : x ∈ shell 3) :
    sphereT z (fun _ => 1) x = Complex.exp (Complex.I*z) - Complex.exp (-(Complex.I*z)) := /-impl-/
  PlanePoint.osc_one z hx

/-- Stationary phase remainder controlled solely by angular Laplacian. -/
theorem sphereT_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ |z| →
      ∀ {f : X 3 → ℂ} {A : ℝ}, COn 2 f (shell 3) →
      (∀ y ∈ shell 3, ‖angLap f y‖ ≤ A) →
      ∀ x ∈ shell 3,
        ‖sphereT z f x - Complex.exp (Complex.I*z) * f x +
            Complex.exp (-(Complex.I*z)) * f (-x)‖ ≤
          C * (1 + Real.log |z|) / |z| * A := /-impl-/ by
  refine ⟨8, by norm_num, fun z hz f A hf hb x hx => ?_⟩
  have p : 0 < |z| := zero_lt_one.trans_le hz
  exact (PlanePoint.oscillatory (abs_pos.mp p) hf hb hx).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (PlanePoint.log_bound hz) (by norm_num)) p.le)
      ((norm_nonneg _).trans (hb x hx)))

namespace Scale

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f h : ℋ (X 4 → E)} {u : ℋ (X 4 → F)}
  (K : Scale) {r a b : ℋ ℝ}

-- begin internal

open WaveEstimate Gauge

private lemma log_est {j : ℋ ℝ} (h : Ev (0 ≤ j ∧ j ≤ 4*K.val^2)) :
    K.g.Dom (Real.log (1+j)) 1 := by
  refine ((K.log_mag.1.dom.congr_right (Ev.all (Real.rpow_zero _))).const_mul 3).mono_left ?_
  evt [h, K.large 5] with h hk
  have p : 1 ≤ 1+j := le_add_of_nonneg_right h.1
  have q : 1+j ≤ K.val^3 := by
    have h1 : 1 ≤ K.val^2 := one_le_pow₀ (by linarith only [hk])
    linear_combination h.2 + h1 + K.val^2 * hk
  rw [Real.norm_of_nonneg (Real.log_nonneg p)]
  have le := Real.log_le_log (zero_lt_one.trans_le p) q
  rw [Real.log_pow, Nat.cast_ofNat] at le
  exact le.trans (le_abs_self _)

private lemma loss_est (hr : Ev (K.val⁻¹ ≤ r ∧ r ≤ 1)) (h : K.g.Dom b a) :
    K.g.Dom (loss K.val r * b) (a / (K.val*r)) := by
  have l : K.g.Dom (Real.log (1+K.val*r)) 1 := by
    apply log_est
    evt [hr, K.large 1] with hr hk
    have rp := (inv_pos.mpr K.pos).trans_le hr.1
    refine ⟨mul_nonneg K.pos.le rp.le, ?_⟩
    linear_combination K.val * hr.2 + K.val * hk + 3 * (sq_nonneg K.val)
  unfold loss
  simp only [div_eq_mul_inv]
  exact (((l.const_mul 8).mul_right _).mul_real h).congr_right (Ev.all (by intro; ring))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma pen_est (B : E →L[ℝ] F →L[ℝ] ℝ)
    (bf : ∀ i j, K.g.LTwo (areaT 3) (rotT i j f) a)
    (bu : ∀ i j, K.g.LTwo (areaT 3) (rotT i j u) b) :
    K.g.Dom (pen B f u) (a*b) := by
  unfold pen R
  exact Dom.sum _ (fun _ _ => ((bf _ _).norm2.const_mul _).mul_real (bu _ _).norm2)

omit [FiniteDimensional ℝ E] in
private lemma bill_est (B : E →L[ℝ] E →L[ℝ] ℝ)
    (bf : K.g.LTwo (areaT 3) f a)
    (bd : K.g.LTwo (areaT 3) (pd 0 f) (K.val * a)) :
    K.g.Dom (bill B (K.val⁻¹ ^ 2) f * Real.log (1+4*K.val^2)) (a^2) := by
  have l : K.g.Dom (Real.log (1+4*K.val^2)) 1 :=
    log_est K (Ev.all ⟨by positivity, le_rfl⟩)
  have c : K.g.Dom (bill B (K.val⁻¹ ^ 2) f) (a^2) := by
    refine (((bf.norm2.pow 2).const_mul 2).add ?_).const_mul _
    exact ((bd.norm2.pow 2).mul_left _).congr_right
      (Ev.all (by intro; rw [← mul_pow, inv_mul_cancel_left₀ K.pos.ne']))
  exact (c.mul_real l).congr_right (Ev.all (mul_one _))

-- end internal

/-- Comparison estimate on a sphere of fixed radius, losing two angular
derivatives. Assumes an exact time primitive. -/
theorem planeErr_strong (hr : Ev (K.val⁻¹ ≤ r ∧ r ≤ 1))
    (hf : Ev (PlaneData f)) (hh : Ev (PlaneData h))
    (he : Ev (∀ x ∈ shellT 3, pd 0 h x = K.val • f x))
    (bf : K.g.LTwo (areaT 3) (angLapT f) a)
    (bh : K.g.LTwo (areaT 3) (angLapT h) a) :
    K.g.LTwo (areaT 3) (planeErr r f) (a / (K.val * r)) := /-impl-/ by
  obtain ⟨B, hB⟩ := exists_coercive E
  refine LTwo.of_norm2 (hf.mono (fun h => (h.err _).int_sq)) ?_
  have c : K.g.Dom (‖B‖ * (mass (angLapT f) + mass (angLapT h))) a :=
    (bf.norm2.add bh.norm2).const_mul _
  refine (loss_est K hr c).mono_left ?_
  evt [hr, hf, hh, he]
  rw [Real.norm_of_nonneg (norm2_nonneg _ _)]
  exact (strong B hB K.pos ((inv_pos.mpr K.pos).trans_le hr.1) hf hh he).trans (le_abs_self _)

-- Keep finite dimensionality for uniformity of API.

set_option linter.unusedSectionVars false in
/-- Comparison estimate tested in angular H¹. -/
theorem planeErr_weak (B : E →L[ℝ] F →L[ℝ] ℝ)
    (hr : Ev (K.val⁻¹ ≤ r ∧ r ≤ 1))
    (hf : Ev (PlaneData f)) (hh : Ev (PlaneData h)) (hu : Ev (PlaneData u))
    (he : Ev (∀ x ∈ shellT 3, pd 0 h x = K.val • f x))
    (bf : ∀ i j, K.g.LTwo (areaT 3) (rotT i j f) a)
    (bh : ∀ i j, K.g.LTwo (areaT 3) (rotT i j h) a)
    (bu : ∀ i j, K.g.LTwo (areaT 3) (rotT i j u) b) :
    K.g.Dom (∫ x, B (planeErr r f x) (u x) ∂areaT 3) (a * b / (K.val * r)) := /-impl-/ by
  refine (loss_est K hr ((pen_est K B bf bu).add (pen_est K B bh bu))).mono_left ?_
  evt [hr, hf, hh, hu, he]
  exact (weak B K.pos ((inv_pos.mpr K.pos).trans_le hr.1) hf hh hu he).trans (le_abs_self _)

/-- Spacetime L² estimate up to radius one, with inverse-radius
weight (softened at the axis). No angular derivatives needed. -/
theorem planeLift_probe
    (hf : Ev (PlaneData f))
    (bf : K.g.LTwo (areaT 3) f a)
    (bd : K.g.LTwo (areaT 3) (pd 0 f) (K.val * a)) :
    ∀ᶠ z : LProbe (X 4) in lProbe volume, Ev (len z.x.tail ≤ 1) →
      K.g.Dom (planeLift f z.x) (a * √(len z.x.tail + K.val⁻¹) * z.b) := /-impl-/ by
  obtain ⟨B, hB⟩ := exists_coercive E
  have c : K.g.OneProbe volume (fieldCost B f) (a^2) := by
    refine OneProbe.of_nonneg (Ev.all (fieldCost_nonneg B hB _))
      (hf.mono (fun hf => (spacetime B hB K.pos hf).1)) ((bill_est K B bf bd).mono_left ?_)
    evt [hf]
    rw [Real.norm_of_nonneg (integral_nonneg (fieldCost_nonneg B hB _))]
    exact (spacetime B hB K.pos hf).2.trans (le_abs_self _)
  have hp : ∀ᵐ y : X 4, 0 < len y.tail :=
    (measurePreserving_polarT (d := 3) (by decide)).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_radVol 3))
  filter_upwards [c, LProbe.ae (Ev.all hp)] with z hz hp h
  apply Dom.of_norm
  apply probe_dom_of_sq
  refine ((hz.mul_right (len z.x.tail + K.val⁻¹)).mono_left ?_).congr_right ?_
  · evt [hp, h]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (hB _).trans (le_trans ?_ (le_abs_self _))
    rw [fieldCost, mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (inv_nonneg.mpr K.pos.le)) (fieldCost_nonneg B hB _ _))
    rw [rate, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hp, h⟩), mul_inv_cancel_left₀ hp.ne']
  · exact Ev.all (by
      intro
      rw [mul_pow _ z.b, mul_pow,
        Real.sq_sqrt (add_nonneg (len_nonneg _) (inv_nonneg.mpr K.pos.le))]
      ring)

end Scale
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
