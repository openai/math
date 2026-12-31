module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Pulse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination

/-!
# Radial fields: basic properties

See CLK S1. Congruence, moment formulas, conversion of normalization,
Minkowski core and self-similar solutions.

* `Pulse.Agree`: germ version of `Pulse.Same`.
* `Pulse.BaseRegular.cd_μ`, `Pulse.BaseRegular.μ_eq`: even under base regularity
  we have smooth moments and can compute them in z coordinates.
* `Pulse.Solves.physical`: ν=1 → ν=0.
* `Shot.High.pulse_I`, `Shot.High.pulse_E`: from high regularity
  profiles to solutions of all radial equations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff FastInstances

namespace Pulse
open SmoothBranching.Extensions

variable {p p' p'' : Pulse} {t t' t'' : ℝ × ℝ} {Z Z' ν : ℝ} {n m : ℕ}

/-! ## Monotonicity and congruence -/

lemma Support.mono (h : p.Support Z t) (hle : Z ≤ Z') : p.Support Z' t := by
  intro u hu
  exact ⟨(h u hu).1, lt_of_lt_of_le (h u hu).2 hle⟩

lemma Support.vacuum (h : p.Support Z t) {u : ℝ} (hu : u ≤ 0) : p.gas (t,u) = 0 := by
  by_contra ne
  exact not_lt_of_ge hu (h u ne).1

lemma BaseRegular.mono (h : p.BaseRegular n t) (hle : m ≤ n) : p.BaseRegular m t where
  cd_q := h.cd_q.of_le (by exact_mod_cast hle)
  cd_k := h.cd_k.of_le (by exact_mod_cast hle)
  cd_R := h.cd_R.of_le (by exact_mod_cast hle)
  cd_gas u := (h.cd_gas u).of_le (by exact_mod_cast hle)
  support := h.support

lemma Regular.mono (h : p.Regular n t) (hle : m ≤ n) : p.Regular m t :=
  ⟨h.toBaseRegular.mono hle, h.cd_l.of_le (by exact_mod_cast hle), h.cd_P.of_le (by exact_mod_cast hle)⟩

lemma BaseRegular.vacuum (h : p.BaseRegular n t) {u : ℝ} (hu : u ≤ 0) :
    p.gas (t,u) = 0 := by
  obtain ⟨_, hZ⟩ := h.support
  exact hZ.self_of_nhds.vacuum hu

namespace Same

lemma refl (p : Pulse) (t) : p.Same p t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

lemma symm (h : p.Same p' t t') : p'.Same p t' t :=
  ⟨h.q_eq.symm, h.k_eq.symm, h.R_eq.symm, h.l_eq.symm, h.P_eq.symm, fun u => (h.gas_eq u).symm⟩

lemma trans (h : p.Same p' t t') (h' : p'.Same p'' t' t'') : p.Same p'' t t'' :=
  ⟨h.q_eq.trans h'.q_eq, h.k_eq.trans h'.k_eq, h.R_eq.trans h'.R_eq, h.l_eq.trans h'.l_eq,
   h.P_eq.trans h'.P_eq, fun u => (h.gas_eq u).trans (h'.gas_eq u)⟩

lemma μ_eq (h : p.Same p' t t') (i : ℕ) : p.μ i t = p'.μ i t' :=
  congrArg (moment i) (funext h.gas_eq)

lemma f_eq (h : p.Same p' t t') (z : ℝ) : p.f t z = p'.f t' z := by
  rw [f, f, h.gas_eq]

lemma A_eq (h : p.Same p' t t') : p.A t = p'.A t' := by
  rw [A, A, h.l_eq, h.P_eq]

lemma D_eq (h : p.Same p' t t') : p.D t = p'.D t' := by
  rw [D, D, h.R_eq, h.μ_eq]

lemma C_eq (h : p.Same p' t t') : p.C t = p'.C t' := by
  rw [C, C, h.R_eq, h.μ_eq]

lemma U_eq (h : p.Same p' t t') : p.U t = p'.U t' := by
  rw [U, U, h.R_eq, h.μ_eq]

end Same

lemma Positive.congr (h : p.Positive t) (e : p'.Same p t' t) : p'.Positive t' where
  R_pos := e.R_eq.symm ▸ h.R_pos
  l_pos := e.l_eq.symm ▸ h.l_pos
  P_pos := e.P_eq.symm ▸ h.P_pos
  nonneg u := (e.gas_eq u).symm ▸ h.nonneg u

lemma Support.congr (h : p.Support Z t) (e : p'.Same p t' t) : p'.Support Z t' := by
  intro u
  rw [e.gas_eq]
  exact h u

/-- Germ agreement. -/
@[expose] def Agree (p p' : Pulse) (t : ℝ × ℝ) : Prop := ∀ᶠ x in 𝓝 t, p.Same p' x x

namespace Agree

lemma same (e : p.Agree p' t) : p.Same p' t t := by
  unfold Agree at e
  exact e.self_of_nhds

lemma symm (e : p.Agree p' t) : p'.Agree p t := by
  filter_upwards [e] with x hx using hx.symm

lemma q_eq (e : p.Agree p' t) : p.q =ᶠ[𝓝 t] p'.q := by
  filter_upwards [e] with x hx using hx.q_eq

lemma k_eq (e : p.Agree p' t) : p.k =ᶠ[𝓝 t] p'.k := by
  filter_upwards [e] with x hx using hx.k_eq

lemma R_eq (e : p.Agree p' t) : p.R =ᶠ[𝓝 t] p'.R := by
  filter_upwards [e] with x hx using hx.R_eq

lemma l_eq (e : p.Agree p' t) : p.l =ᶠ[𝓝 t] p'.l := by
  filter_upwards [e] with x hx using hx.l_eq

lemma P_eq (e : p.Agree p' t) : p.P =ᶠ[𝓝 t] p'.P := by
  filter_upwards [e] with x hx using hx.P_eq

lemma gas_eq (e : p.Agree p' t) (u : ℝ) : p.gas =ᶠ[𝓝 (t,u)] p'.gas := by
  filter_upwards [(continuous_fst.tendsto (t,u)).eventually e] with x hx using hx.gas_eq x.2

lemma K_eq (e : p.Agree p' t) {v v' : ℝ × ℝ → ℝ} (hv : v =ᶠ[𝓝 t] v') :
    p.K v t = p'.K v' t := by
  rw [K, K, e.same.q_eq, hv.fderiv_eq]

end Agree

lemma dy_congr {v v' : ℝ × ℝ → ℝ} (hv : v =ᶠ[𝓝 t] v') :
    dy v t = dy v' t := by
  rw [dy, dy, hv.fderiv_eq]

lemma BaseRegular.congr (h : p.BaseRegular n t) (e : p'.Agree p t) : p'.BaseRegular n t where
  cd_q := h.cd_q.congr_of_eventuallyEq e.q_eq
  cd_k := h.cd_k.congr_of_eventuallyEq e.k_eq
  cd_R := h.cd_R.congr_of_eventuallyEq e.R_eq
  cd_gas u := (h.cd_gas u).congr_of_eventuallyEq (e.gas_eq u)
  support := by
    obtain ⟨Z, hZ⟩ := h.support
    use Z
    filter_upwards [hZ, e] with x hx ex using hx.congr ex

lemma Regular.congr (h : p.Regular n t) (e : p'.Agree p t) : p'.Regular n t where
  toBaseRegular := h.toBaseRegular.congr e
  cd_l := h.cd_l.congr_of_eventuallyEq e.l_eq
  cd_P := h.cd_P.congr_of_eventuallyEq e.P_eq

lemma Law.congr (h : p.Law ν t) (e : p'.Agree p t) : p'.Law ν t where
  dy_q := by rw [dy_congr e.q_eq, e.same.k_eq, h.dy_q]
  transport u := by
    rw [(e.gas_eq u).fderiv_eq, e.same.gas_eq, e.same.q_eq, e.same.k_eq, h.transport]

lemma Along.congr (h : p.Along ν t) (e : p'.Agree p t) : p'.Along ν t where
  toLaw := h.toLaw.congr e
  dy_k := by rw [dy_congr e.k_eq, e.same.A_eq, e.same.C_eq, h.dy_k]
  dy_R := by rw [dy_congr e.R_eq, e.same.l_eq, e.same.R_eq, h.dy_R]
  dy_l := by rw [dy_congr e.l_eq, e.same.l_eq, e.same.D_eq, h.dy_l]
  dy_P := by rw [dy_congr e.P_eq, e.same.A_eq, e.same.C_eq, h.dy_P]

lemma Balances.congr (h : p.Balances ν t) (e : p'.Agree p t) : p'.Balances ν t where
  K_R := by rw [e.K_eq e.R_eq, e.same.P_eq, e.same.R_eq, h.K_R]
  K_l := by rw [e.K_eq e.l_eq, e.same.k_eq, e.same.l_eq, e.same.A_eq, e.same.C_eq, h.K_l]
  K_P := by rw [e.K_eq e.P_eq, e.same.k_eq, e.same.P_eq, e.same.U_eq, h.K_P]

lemma Solves.congr (h : p.Solves ν t) (e : p'.Agree p t) : p'.Solves ν t :=
  ⟨h.toAlong.congr e, h.toBalances.congr e⟩

/-! ## Moments -/

lemma moment_eq_interval (g : ℝ → ℝ) (i : ℕ) (hZ : 0 ≤ Z)
    (hg : ∀ u, g u ≠ 0 → u ∈ Ioo 0 Z) :
    moment i g = (∫ u in (0:ℝ)..Z, u^i * g u ^ 2) / 2 := by
  rw [moment, intervalIntegral.integral_of_le hZ,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  have : g u = 0 := by
    by_contra ne
    exact hu ⟨(hg u ne).1, (hg u ne).2.le⟩
  rw [this, zero_pow (by decide : 2 ≠ 0), mul_zero]

lemma Support.μ_eq_interval (h : p.Support Z t) (hZ : 0 ≤ Z) (i : ℕ) :
    p.μ i t = (∫ u in (0:ℝ)..Z, u^i * p.gas (t,u)^2) / 2 :=
  moment_eq_interval _ i hZ h

lemma cd_moment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {x : E} (hg : ∀ u, ContDiffAt ℝ n g (x,u))
    (h : ∃ Z, ∀ᶠ y in 𝓝 x, ∀ u, g (y,u) ≠ 0 → u ∈ Ioo 0 Z) (i : ℕ) :
    ContDiffAt ℝ n (fun y => moment i (fun u => g (y,u))) x := by
  obtain ⟨Z, hZ⟩ := h
  have hi : ContDiffAt ℝ n (fun y => ∫ u in (0:ℝ)..max Z 0, u^i * g (y,u)^2) x := by
    refine ContDiffAt.integral (r₀ := fun v => v.2^i * g v ^ 2)
      contDiffAt_const contDiffAt_const ?_ (by simp)
    intro u _
    exact (contDiffAt_id.snd.pow i).mul ((hg u).pow 2)
  refine (hi.div_const 2).congr_of_eventuallyEq ?_
  filter_upwards [hZ] with y hy
  exact moment_eq_interval _ i (le_max_right Z 0) fun u hu =>
    ⟨(hy u hu).1, lt_of_lt_of_le (hy u hu).2 (le_max_left Z 0)⟩

lemma BaseRegular.cd_μ (h : p.BaseRegular n t) (i : ℕ) : ContDiffAt ℝ n (p.μ i) t :=
  cd_moment h.cd_gas h.support i

lemma BaseRegular.cd_D (h : p.BaseRegular n t) : ContDiffAt ℝ n p.D t :=
  (h.cd_R.pow 2).mul (h.cd_μ 0)

lemma BaseRegular.cd_C (h : p.BaseRegular n t) : ContDiffAt ℝ n p.C t :=
  (h.cd_R.pow 2).mul (h.cd_μ 1)

lemma BaseRegular.cd_U (h : p.BaseRegular n t) : ContDiffAt ℝ n p.U t :=
  (h.cd_R.pow 2).mul (h.cd_μ 2)

lemma Regular.cd_A (h : p.Regular n t) : ContDiffAt ℝ n p.A t :=
  (contDiffAt_const.mul h.cd_l).mul h.cd_P

lemma moment_eq_radial (g f : ℝ → ℝ) (hg : ∀ u, u ≤ 0 → g u = 0)
    (hf : ∀ z, 0 < z → f z = z^2 * g (z^2)) (i : ℕ) :
    moment i g = Radial.moment (2 * (i : ℤ) - 2) f := by
  have him : (fun z : ℝ => z^2) '' Ioi 0 = Ioi 0 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact pow_pos (show 0 < z from hz) 2
    · intro u hu
      exact ⟨√u, Real.sqrt_pos.mpr hu, Real.sq_sqrt (le_of_lt hu)⟩
  have hd : ∀ z ∈ Ioi (0:ℝ), HasDerivWithinAt (fun z => z^2) (2*z) (Ioi 0) z := by
    intro z _
    apply HasDerivAt.hasDerivWithinAt
    simpa using hasDerivAt_pow 2 z
  have hm : MonotoneOn (fun z : ℝ => z^2) (Ioi 0) :=
    fun _ hz _ _ h => pow_le_pow_left₀ (le_of_lt hz) h 2
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi hd hm (fun u => u^i * g u ^ 2)
  rw [him, setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · rw [moment, h, ← integral_div, Radial.moment]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    change 0 < z at hz
    have e : z ^ (2 : ℤ) = z ^ 2 := rfl
    dsimp only
    rw [hf z hz, smul_eq_mul, zpow_sub₀ hz.ne', zpow_mul, zpow_natCast, e]
    field_simp
  · intro u hu
    rw [hg u (le_of_not_gt hu)]
    simp

lemma BaseRegular.μ_eq (h : p.BaseRegular n t) (i : ℕ) :
    p.μ i t = Radial.moment (2 * (i : ℤ) - 2) (p.f t) :=
  moment_eq_radial _ _ (fun _ => h.vacuum) (fun _ hz => ite_eq_left hz) i

lemma BaseRegular.D_eq (h : p.BaseRegular n t) :
    p.D t = p.R t ^ 2 * Radial.moment (-2) (p.f t) := by
  rw [D, h.μ_eq]
  rfl

lemma BaseRegular.C_eq (h : p.BaseRegular n t) :
    p.C t = p.R t ^ 2 * Radial.moment 0 (p.f t) := by
  rw [C, h.μ_eq]
  rfl

lemma BaseRegular.U_eq (h : p.BaseRegular n t) :
    p.U t = p.R t ^ 2 * Radial.moment 2 (p.f t) := by
  rw [U, h.μ_eq]
  rfl

/-! ## Normalization change -/

lemma Support.physical (h : p.Support Z t) : p.physical.Support Z t := by
  intro u hu
  exact h u (right_ne_zero_of_mul hu)

lemma Positive.physical (h : p.Positive t) : p.physical.Positive t where
  R_pos := mul_pos (Real.exp_pos _) h.R_pos
  l_pos := h.l_pos
  P_pos := h.P_pos
  nonneg u := mul_nonneg (Real.exp_pos _).le (h.nonneg u)

lemma BaseRegular.physical (h : p.BaseRegular n t) : p.physical.BaseRegular n t where
  cd_q := h.cd_q
  cd_k := h.cd_k
  cd_R := contDiffAt_id.fst.exp.mul h.cd_R
  cd_gas u := contDiffAt_id.fst.fst.neg.exp.mul (h.cd_gas u)
  support := h.support.imp fun _ he => he.mono fun _ hs => hs.physical

lemma Regular.physical (h : p.Regular n t) : p.physical.Regular n t :=
  ⟨h.toBaseRegular.physical, h.cd_l, h.cd_P⟩

lemma physical_f (p : Pulse) (t) (z) :
    p.physical.f t z = Real.exp (-t.1) * p.f t z := by
  unfold f physical
  dsimp only
  split
  · rw [mul_left_comm]
  · rw [mul_zero]

lemma moment_mul (g : ℝ → ℝ) (i : ℕ) (c : ℝ) :
    moment i (fun u => c * g u) = c^2 * moment i g := by
  rw [moment, moment, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun u => by dsimp only; rw [mul_pow, mul_left_comm]

lemma physical_μ (p : Pulse) (i : ℕ) (t) :
    p.physical.μ i t = Real.exp (-t.1) ^ 2 * p.μ i t :=
  moment_mul (fun u => p.gas (t,u)) i (Real.exp (-t.1))

lemma physical_source (p : Pulse) (i : ℕ) (t) :
    p.physical.R t ^ 2 * p.physical.μ i t = p.R t ^ 2 * p.μ i t := by
  rw [physical_μ, Real.exp_neg]
  change (Real.exp t.1 * p.R t)^2 * _ = _
  field_simp

lemma physical_D (p : Pulse) (t) : p.physical.D t = p.D t :=
  p.physical_source 0 t

lemma physical_C (p : Pulse) (t) : p.physical.C t = p.C t :=
  p.physical_source 1 t

lemma physical_U (p : Pulse) (t) : p.physical.U t = p.U t :=
  p.physical_source 2 t

lemma fderiv_physical_R (hd : DifferentiableAt ℝ p.R t) (v : ℝ × ℝ) :
    fderiv ℝ p.physical.R t v = Real.exp t.1 * fderiv ℝ p.R t v +
      p.R t * (Real.exp t.1 * v.1) := by
  exact DFunLike.congr_fun (hasFDerivAt_fst.exp.mul hd.hasFDerivAt).fderiv v

lemma Law.physical (h : p.Law 1 t) (hr : p.BaseRegular 1 t) : p.physical.Law 0 t where
  dy_q := h.dy_q
  transport u := by
    have hd := ((hr.cd_gas u).differentiableAt (by simp)).hasFDerivAt
    have hfg (v : (ℝ × ℝ) × ℝ) :
        fderiv ℝ p.physical.gas (t,u) v =
        Real.exp (-t.1) * fderiv ℝ p.gas (t,u) v + p.gas (t,u) * (Real.exp (-t.1) * -v.1.1) :=
      DFunLike.congr_fun ((hasFDerivAt_fst (𝕜 := ℝ) (p := (t,u))).fst.neg.exp.mul hd).fderiv v
    rw [hfg]
    unfold Pulse.physical
    dsimp only
    rw [h.transport]
    ring

lemma Along.physical (h : p.Along 1 t) (hr : p.BaseRegular 1 t) : p.physical.Along 0 t where
  toLaw := h.toLaw.physical hr
  dy_k := by rw [physical_C]; exact h.dy_k
  dy_R := by
    rw [dy, fderiv_physical_R (hr.cd_R.differentiableAt (by simp))]
    change Real.exp t.1 * dy p.R t + p.R t * (Real.exp t.1 * 0) =
      -p.l t * (Real.exp t.1 * p.R t)
    rw [h.dy_R]
    ring
  dy_l := by rw [physical_D]; exact h.dy_l
  dy_P := by rw [physical_C]; exact h.dy_P

lemma Balances.physical (h : p.Balances 1 t) (hr : p.BaseRegular 1 t) :
    p.physical.Balances 0 t where
  K_R := by
    rw [K, fderiv_physical_R (hr.cd_R.differentiableAt (by simp))]
    change Real.exp t.1 * p.K p.R t + p.R t * (Real.exp t.1 * 1) =
      (p.P t - 0) * (Real.exp t.1 * p.R t)
    rw [h.K_R]
    ring
  K_l := by rw [physical_C]; exact h.K_l
  K_P := by rw [physical_U]; exact h.K_P

lemma Solves.physical (h : p.Solves 1 t) (hr : p.BaseRegular 1 t) :
    p.physical.Solves 0 t :=
  ⟨h.toAlong.physical hr, h.toBalances.physical hr⟩

/-! ## Flat solution -/

private lemma dy_lift {v : ℝ → ℝ} {b : ℝ} (t : ℝ × ℝ)
    (hd : HasDerivAt v b t.2) : dy (fun t => v t.2) t = b := by
  have eq := DFunLike.congr_fun (hd.hasFDerivAt.comp t hasFDerivAt_snd).fderiv (0,1)
  exact eq.trans (one_mul b)

private lemma K_lift {v : ℝ → ℝ} {b : ℝ} (p : Pulse) (t : ℝ × ℝ)
    (hd : HasDerivAt v b t.2) : p.K (fun t => v t.2) t = p.q t * b :=
  DFunLike.congr_fun (hd.hasFDerivAt.comp t hasFDerivAt_snd).fderiv (1,p.q t)

lemma flat_support (Z : ℝ) (t) : flat.Support Z t :=
  fun _ ne => False.elim (ne rfl)

lemma flat_positive (hy : t.2 < 0) : flat.Positive t where
  R_pos := neg_pos.mpr hy
  l_pos := div_pos_of_neg_of_neg (by norm_num) hy
  P_pos := div_pos (neg_pos.mpr hy) (by norm_num)
  nonneg _ := le_rfl

lemma flat_regular (hy : t.2 ≠ 0) (n : ℕ) : flat.Regular n t where
  cd_q := by dsimp [flat]; fun_prop
  cd_k := by dsimp [flat]; fun_prop
  cd_R := by dsimp [flat]; fun_prop
  cd_gas _ := contDiffAt_const
  support := ⟨1, .of_forall (flat_support 1)⟩
  cd_l := contDiffAt_const.div contDiffAt_id.snd hy
  cd_P := by dsimp [flat]; fun_prop

lemma flat_μ (i : ℕ) (t) : flat.μ i t = 0 := by
  simp [μ, moment, flat]

lemma flat_A (hy : t.2 ≠ 0) : flat.A t = 1 := by
  dsimp [A, flat]
  field_simp

lemma flat_solves (hy : t.2 ≠ 0) : flat.Solves 1 t := by
  have hi := hasDerivAt_id' t.2
  have hq : HasDerivAt (fun y => -(y^2 + 2*y) / 2) (-(t.2+1)) t.2 := by
    exact (((hi.pow 2).add (hi.const_mul 2)).neg.div_const 2).congr_deriv (by ring)
  have hk : HasDerivAt (fun y => y+1) 1 t.2 := hi.add_const 1
  have hR : HasDerivAt (fun y => -y) (-1) t.2 := hi.neg
  have hl : HasDerivAt (fun y => -1/y) (1/t.2^2) t.2 := by
    exact ((hasDerivAt_const t.2 (-1:ℝ)).div hi hy).congr_deriv (by ring)
  have hP : HasDerivAt (fun y => -y/2) (-1/2) t.2 := hi.neg.div_const 2
  have hD : flat.D t = 0 := by rw [D, flat_μ, mul_zero]
  have hC : flat.C t = 0 := by rw [C, flat_μ, mul_zero]
  have hU : flat.U t = 0 := by rw [U, flat_μ, mul_zero]
  exact {
    dy_q := dy_lift t hq
    transport := by simp [flat]
    dy_k := (dy_lift t hk).trans (by rw [flat_A hy, hC]; norm_num)
    dy_R := (dy_lift t hR).trans (by dsimp [flat]; field_simp)
    dy_l := (dy_lift t hl).trans (by rw [hD, sub_zero]; dsimp [flat]; field_simp)
    dy_P := (dy_lift t hP).trans (by rw [flat_A hy, hC]; norm_num)
    K_R := (K_lift flat t hR).trans (by dsimp [flat]; ring)
    K_l := (K_lift flat t hl).trans (by rw [flat_A hy, hC]; dsimp [flat]; field_simp; ring)
    K_P := (K_lift flat t hP).trans (by rw [hU]; dsimp [flat]; ring) }

end Pulse

/-! ## Self-similar lift -/

namespace Radial

variable {r : Radial} {t : ℝ × ℝ} {n : ℕ}

lemma pulse_vacuum (r : Radial) (t) {u : ℝ} (hu : u ≤ 0) :
    r.pulse.gas (t,u) = 0 := by
  simp [pulse, Real.sqrt_eq_zero_of_nonpos hu]

lemma f_eq_pulse_gas (r : Radial) (t : ℝ × ℝ) {z : ℝ} (hz : 0 < z) :
    r.f t.2 z = z^2 * r.pulse.gas (t,z^2) := by
  dsimp [pulse]
  rw [Real.sqrt_sq hz.le]
  field_simp

lemma pulse_μ (r : Radial) (t) (i : ℕ) :
    r.pulse.μ i t = moment (2 * (i : ℤ) - 2) (r.f t.2) :=
  Pulse.moment_eq_radial _ _ (fun _ => r.pulse_vacuum t)
    (fun _ => r.f_eq_pulse_gas t) i

lemma pulse_D (r : Radial) (t) : r.pulse.D t = r.D t.2 := by
  rw [Pulse.D, pulse_μ]
  rfl

lemma pulse_C (r : Radial) (t) : r.pulse.C t = r.C t.2 := by
  rw [Pulse.C, pulse_μ]
  rfl

lemma pulse_U (r : Radial) (t) : r.pulse.U t = r.U t.2 := by
  rw [Pulse.U, pulse_μ]
  rfl

lemma FrozenAt.pulse_f (h : r.FrozenAt t.2) (z : ℝ) :
    r.pulse.f t z = r.f t.2 z := by
  unfold Pulse.f
  split
  · exact (r.f_eq_pulse_gas t ‹_›).symm
  · rename_i hz
    symm
    by_contra ne
    exact hz (h.support z ne).1

lemma CoreAt.pulse_same (h : r.CoreAt t.2) (hy : t.2 ≠ 0) :
    r.pulse.Same Pulse.flat t t where
  q_eq := h.q
  k_eq := h.k
  R_eq := h.R
  l_eq := h.l
  P_eq := by
    dsimp [pulse, P, Pulse.flat]
    rw [h.q, h.l]
    field_simp
    ring
  gas_eq u := by
    dsimp [pulse, Pulse.flat]
    rw [h.f, zero_div]

lemma FrozenAt.pulse_positive (h : r.FrozenAt t.2) : r.pulse.Positive t where
  R_pos := h.R_pos
  l_pos := h.l_pos
  P_pos := h.P_pos
  nonneg _ := div_nonneg (h.f_nonneg _) (sq_nonneg _)

lemma FrozenAt.pulse_support (h : r.FrozenAt t.2) : r.pulse.Support (10000^2) t := by
  intro u hu
  have hu0 : 0 < u := lt_of_not_ge fun le => hu (r.pulse_vacuum _ le)
  refine ⟨hu0, ?_⟩
  have hf : r.f t.2 (√u) ≠ 0 := by
    contrapose! hu
    dsimp [pulse]
    rw [hu, zero_div]
  rw [← Real.sq_sqrt hu0.le]
  exact pow_lt_pow_left₀ (h.support _ hf).2 (Real.sqrt_nonneg _) (by decide)

private lemma pulse_transport_nonpos (r : Radial) (t : ℝ × ℝ) {u : ℝ} (hu : u ≤ 0)
    (hd : DifferentiableAt ℝ r.pulse.gas (t,u)) (v : ℝ × ℝ) (w : ℝ) :
    fderiv ℝ r.pulse.gas (t,u) (v,w*u) = 0 := by
  rcases lt_or_eq_of_le hu with h|h
  · have e : r.pulse.gas =ᶠ[𝓝 (t,u)] fun _ => (0:ℝ) := by
      filter_upwards [(continuous_snd.tendsto (t,u)).eventually
        (gt_mem_nhds h)] with x hx using r.pulse_vacuum x.1 hx.le
    rw [e.fderiv_eq, fderiv_fun_const]
    rfl
  · subst u
    rw [mul_zero]
    have hf := hd.hasFDerivAt.comp (f := fun x => (x,(0:ℝ))) t
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (0:ℝ) _))
    have ec : r.pulse.gas ∘ (fun x => (x, (0:ℝ))) = fun _ => (0:ℝ) :=
      funext fun _ => r.pulse_vacuum _ le_rfl
    rw [ec] at hf
    exact DFunLike.congr_fun (hf.unique (hasFDerivAt_const (0:ℝ) _)) v

private lemma pulse_fderiv (h : r.FrozenAt t.2) {z : ℝ} (hz : 0 < z)
    (hd : DifferentiableAt ℝ r.pulse.gas (t,z^2)) (v : ℝ × ℝ) (w : ℝ) :
    fderiv ℝ (Function.uncurry r.f) (t.2,z) (v.2,w) =
      z^2 * fderiv ℝ r.pulse.gas (t,z^2) (v,2*z*w) + r.pulse.gas (t,z^2)*(2*z*w) := by
  let x := (t,z)
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
  have hu := hs.pow 2
  have hf := (h.df z hz).hasFDerivAt.comp (f := fun a : (ℝ × ℝ) × ℝ => (a.1.2,a.2)) x
    (ht.snd.prodMk hs)
  have hg := hu.mul (hd.hasFDerivAt.comp (f := fun a : (ℝ × ℝ) × ℝ => (a.1,a.2^2)) x
    (ht.prodMk hu))
  have e : (fun a => r.f a.1.2 a.2) =ᶠ[𝓝 x]
      (fun a : (ℝ × ℝ) × ℝ => a.2^2 * r.pulse.gas (a.1,a.2^2)) := by
    filter_upwards [(continuous_snd.tendsto x).eventually (lt_mem_nhds hz)] with a ha
      using r.f_eq_pulse_gas a.1 ha
  have eq := hf.unique (hg.congr_of_eventuallyEq e)
  have two : (2:ℝ)*z = (2:ℕ) • z^(2-1) := by norm_num
  rw [two]
  exact DFunLike.congr_fun eq (v,w)

lemma FrozenAt.pulse_law (h : r.FrozenAt t.2)
    (hd : ∀ u, DifferentiableAt ℝ r.pulse.gas (t,u)) : r.pulse.Law 1 t where
  dy_q := Pulse.dy_lift t h.dq
  transport u := by
    rcases le_or_gt u 0 with hu|hu
    · rw [pulse_transport_nonpos _ _ hu (hd u), pulse_vacuum _ _ hu, mul_zero]
    · obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 < z ∧ u = z^2 :=
        ⟨√u, Real.sqrt_pos.mpr hu, (Real.sq_sqrt hu.le).symm⟩
      have eq := pulse_fderiv h hz (hd _) (1,z^2/2+r.q t.2) (-r.k t.2 * z)
      dsimp only at eq
      rw [h.transport z hz, r.f_eq_pulse_gas t hz, add_comm (_/_) _,
        show 2*z*(-r.k t.2 * z) = -2*r.k t.2*z^2 by ring] at eq
      change fderiv ℝ r.pulse.gas (t,z^2) ((1,r.q t.2 + z^2/2), -2*r.k t.2*z^2) =
        (1 + 2*r.k t.2) * r.pulse.gas (t,z^2)
      apply mul_left_cancel₀ (pow_ne_zero 2 hz.ne')
      linear_combination -eq

lemma FrozenAt.pulse_solves (h : r.FrozenAt t.2)
    (hl : HasDerivAt r.l (r.l t.2 ^ 2 - r.D t.2) t.2)
    (hd : ∀ u, DifferentiableAt ℝ r.pulse.gas (t,u)) : r.pulse.Solves 1 t where
  toLaw := h.pulse_law hd
  dy_k := by rw [pulse_C]; exact Pulse.dy_lift t h.dk
  dy_R := Pulse.dy_lift t h.dR
  dy_l := by rw [pulse_D]; exact Pulse.dy_lift t hl
  dy_P := by rw [pulse_C]; exact Pulse.dy_lift t h.dP
  K_R := (Pulse.K_lift _ _ h.dR).trans (by dsimp [pulse, P]; ring)
  K_l := by
    rw [pulse_C]
    refine (Pulse.K_lift _ _ hl).trans ?_
    change r.q t.2 * _ = r.k t.2 * r.l t.2 - (1 - 2 * r.A t.2 - r.C t.2) / 2
    rw [h.dP.unique ((h.dq.mul hl).const_sub 1)]
    ring
  K_P := by
    rw [pulse_U]
    refine (Pulse.K_lift _ _ h.dP).trans ?_
    dsimp [pulse]
    linear_combination h.constraint

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {G : X → Radial} {p : X}

lemma RegularAt.cd_pulse_gas (h : RegularAt n G p t.2) (hn : 2 ≤ n) (u : ℝ) :
    ContDiffAt ℝ n (fun a : X × (ℝ × ℝ) × ℝ => (G a.1).pulse.gas a.2) (p,t,u) := by
  let π : X × (ℝ × ℝ) × ℝ → X × ℝ × ℝ := fun a => (a.1,a.2.1.2,a.2.2)
  have hp : ContDiffAt ℝ n π (p,t,u) := by unfold π; fun_prop
  exact (h.rad 2 hn u).comp (f := π) (p,t,u) hp

lemma RegularAt.pulse_regular (h : RegularAt n G p t.2) (hn : 2 ≤ n)
    (hr : ∀ᶠ y in 𝓝 t.2, (G p).FrozenAt y) : (G p).pulse.Regular n t := by
  have hp : ContDiffAt ℝ n (fun a : ℝ × ℝ => (p,a.2)) t := by fun_prop
  have hq := h.q.comp t hp
  have hl := h.l.comp t hp
  exact {
    cd_q := hq
    cd_k := by have hc := h.k.comp t hp; exact hc
    cd_R := by have hc := h.R.comp t hp; exact hc
    cd_l := hl
    cd_P := contDiffAt_const.sub (hq.mul hl)
    cd_gas := fun u => (h.cd_pulse_gas hn u).comp (f := fun a => (p,a)) (t,u) (by fun_prop)
    support := ⟨_, ((continuous_snd.tendsto _).eventually hr).mono fun _ h => h.pulse_support⟩ }

lemma RegularAt.pulse_solution (h : RegularAt n G p t.2) (hn : 2 ≤ n)
    (hr : ∀ᶠ y in 𝓝 t.2, (G p).FrozenAt y)
    (hl : HasDerivAt (G p).l ((G p).l t.2 ^ 2 - (G p).D t.2) t.2) :
    (G p).pulse.Regular n t ∧ (G p).pulse.Solves 1 t ∧ (G p).pulse.Positive t := by
  have h0 := hr.self_of_nhds
  have hg := h.pulse_regular hn hr
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact ⟨hg, h0.pulse_solves hl (fun u => (hg.cd_gas u).differentiableAt hn'), h0.pulse_positive⟩

end Radial

namespace Shot

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n : ℕ} {F : X → Shot} {p : X} {lo : ℝ}

lemma High.pulse_I (h : High n F p lo) (hn : 2 ≤ n) (hf : (F p).Frozen lo)
    (t : ℝ × ℝ) (hy : t.2 < (F p).Y - (F p).h) :
    (F p).I.pulse.Regular n t ∧ (F p).I.pulse.Solves 1 t ∧ (F p).I.pulse.Positive t := by
  refine (h.I _ hy).pulse_solution hn ?_ (h.dlI _ hy)
  filter_upwards [gt_mem_nhds hy] with y hy' using hf.frozenI y hy'

lemma High.pulse_E (h : High n F p lo) (hn : 2 ≤ n) (hf : (F p).Frozen lo)
    (t : ℝ × ℝ) (hl : lo < t.2) (hy : t.2 < (F p).Y - (F p).c) :
    (F p).E.pulse.Regular n t ∧ (F p).E.pulse.Solves 1 t ∧ (F p).E.pulse.Positive t := by
  refine (h.E _ hl hy).pulse_solution hn ?_ (h.dlE _ hl hy)
  filter_upwards [lt_mem_nhds hl, gt_mem_nhds hy] with y hl' hy' using hf.frozenE y hl' hy'

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
