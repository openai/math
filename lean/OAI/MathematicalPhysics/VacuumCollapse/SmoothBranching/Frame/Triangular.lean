module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FloquetAPI
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Triangular Floquet theory

Elementary scalar ODEs with constant growth, then periodic changes
of basis for a weight-triangular system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

lemma cd_of_hd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hd : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g) :
    ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,
    (funext (fun t => (hd t).deriv)).symm ▸ hc⟩

def Scalar (c : ℝ) (f y : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt y (c * y t + f t) t

namespace Scalar
variable {c P : ℝ} {f y g z : ℝ → ℝ}

lemma continuous (h : Scalar c f y) : Continuous y :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt

lemma cd (h : Scalar c f y) (hf : Continuous f) : ContDiff ℝ 1 y :=
  cd_of_hd h ((continuous_const.mul h.continuous).add hf)

lemma add (hy : Scalar c f y) (hz : Scalar c g z) :
    Scalar c (fun t => f t + g t) (fun t => y t + z t) := by
  intro t
  rw [mul_add, add_add_add_comm]
  exact (hy t).add (hz t)

lemma scale (hy : Scalar c f y) (r : ℝ) :
    Scalar c (fun t => r * f t) (fun t => r * y t) := by
  intro t
  rw [mul_left_comm c r, ← mul_add]
  exact (hy t).const_mul r

lemma shift (hy : Scalar c f y) (P : ℝ) :
    Scalar c (fun t => f (t+P)) (fun t => y (t+P)) := by
  intro t
  simpa using! (hy (t+P)).comp t ((hasDerivAt_id' t).add_const P)

def M (c t : ℝ) := Real.exp (t * c)

lemma hd_M (c t : ℝ) : HasDerivAt (M c) (c * M c t) t := by
  rw [mul_comm]
  simpa only [M, one_mul] using! ((hasDerivAt_id' t).mul_const c).exp

@[simp] lemma M_zero (c : ℝ) : M c 0 = 1 := by simp [M]
@[simp] lemma M_zero_rate (t : ℝ) : M 0 t = 1 := by simp [M]
lemma M_cancel (c t : ℝ) : M c t * M (-c) t = 1 := by simp [M, ← Real.exp_add]
lemma M_pos (c t : ℝ) : 0 < M c t := Real.exp_pos _

lemma homo (c x : ℝ) : Scalar c (fun _ => 0) (fun t => M c t * x) := by
  intro t
  rw [add_zero, ← mul_assoc]
  exact (hd_M c t).mul_const x

lemma weighted (h : Scalar c f y) (t : ℝ) :
    HasDerivAt (fun u => M (-c) u * y u) (M (-c) t * f t) t := by
  have e := (hd_M (-c) t).mul (h t)
  rw [mul_add, ← add_assoc, mul_comm (-c), mul_assoc, neg_mul, mul_neg, neg_add_cancel,
    zero_add] at e
  exact e

lemma unique (hy : Scalar c f y) (hz : Scalar c f z) (he : y 0 = z 0) : y = z := by
  have h (t : ℝ) : HasDerivAt (fun u => M (-c) u * y u - M (-c) u * z u) 0 t := by
    simpa using! (hy.weighted t).sub (hz.weighted t)
  funext t
  have e := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  rw [he, sub_self, sub_eq_zero] at e
  exact mul_left_cancel₀ (M_pos ..).ne' e

lemma periodic (h : Scalar c f y) (hf : Function.Periodic f P) (he : y P = y 0) :
    Function.Periodic y P := by
  have hs := h.shift P
  rw [funext hf] at hs
  exact congrFun (hs.unique h (by simpa))

lemma pos_obstruction (h : Scalar c f y) (hp : 0 < P) (hf : ∀ t, 0 < f t) :
    y P ≠ M c P * y 0 := by
  have hm : StrictMono (fun t => M (-c) t * y t) :=
    strictMono_of_deriv_pos fun t => by
      rw [(h.weighted t).deriv]
      exact mul_pos (M_pos ..) (hf t)
  intro he
  have e := hm hp
  dsimp only at e
  rw [M_zero, he, ← mul_assoc, mul_comm _ (M c P), M_cancel] at e
  exact lt_irrefl _ e

/-- Primitive. -/
def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, f s

@[simp] lemma primitive_zero : primitive f 0 = 0 := by simp [primitive]

lemma hd_primitive (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- Zero initial value response. -/
def response (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  M c t * primitive (fun u => M (-c) u * f u) t

@[simp] lemma response_zero : response c f 0 = 0 := by simp [response]

lemma responds (c : ℝ) (hf : Continuous f) : Scalar c f (response c f) := by
  intro t
  have hm : Continuous (M (-c)) :=
    continuous_iff_continuousAt.mpr fun t => (hd_M _ t).continuousAt
  have hg : Continuous (fun u => M (-c) u * f u) := hm.mul hf
  have h := (hd_M c t).mul (hd_primitive hg t)
  rw [← mul_assoc (M c t), M_cancel, one_mul, mul_assoc] at h
  exact h

def ivp (c : ℝ) (f : ℝ → ℝ) (x : ℝ) (t : ℝ) :=
  response c f t + M c t * x

@[simp] lemma ivp_zero (x : ℝ) : ivp c f x 0 = x := by simp [ivp]

lemma solves (c : ℝ) (hf : Continuous f) (x : ℝ) : Scalar c f (ivp c f x) :=
  by simpa only [add_zero] using! (responds c hf).add (homo c x)

lemma response_add (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    response c (fun u => f u + g u) t = response c f t + response c g t :=
  congrFun ((responds c (hf.add hg)).unique ((responds c hf).add (responds c hg))
    (by simp)) t

lemma response_mul (hf : Continuous f) (r t : ℝ) :
    response c (fun u => r * f u) t = r * response c f t :=
  congrFun ((responds c (continuous_const.mul hf)).unique ((responds c hf).scale r)
    (by simp)) t

lemma diff (hy : Scalar c f y) (hz : Scalar c f z) (t : ℝ) :
    y t - z t = M c t * (y 0 - z 0) := by
  have h : Scalar c f (fun u => z u + M c u * (y 0 - z 0)) :=
    by simpa only [add_zero] using hz.add (homo c (y 0 - z 0))
  exact sub_eq_iff_eq_add'.mpr (congrFun (hy.unique h (by simp)) t)

lemma twisted_unique (hy : Scalar c f y) (hz : Scalar c f z)
    {m : ℝ} (hn : m ≠ M c P) (ey : y P = m * y 0) (ez : z P = m * z 0) :
    y = z := by
  have h := hy.diff hz P
  rw [ey, ez, ← mul_sub] at h
  exact hy.unique hz (by
    by_contra e
    exact hn (mul_right_cancel₀ (sub_ne_zero.mpr e) h))

lemma twisted (hf : Continuous f) {m : ℝ} (hn : m ≠ M c P) :
    ∃ y, Scalar c f y ∧ y P = m * y 0 := by
  let x := response c f P / (m - M c P)
  refine ⟨_, solves c hf x, ?_⟩
  rw [ivp_zero, ivp, ← eq_sub_iff_add_eq, ← sub_mul]
  exact (mul_div_cancel₀ _ (sub_ne_zero.mpr hn)).symm

lemma nonresonant (hc : c ≠ 0) (hp : 0 < P) : 1 ≠ M c P :=
  Ne.symm (by simp [M, hp.ne', hc])

lemma per_unique (hy : Scalar c f y) (hz : Scalar c f z)
    (hc : c ≠ 0) (hp : 0 < P) (ey : y P = y 0) (ez : z P = z 0) :
    y = z :=
  hy.twisted_unique hz (nonresonant hc hp) (by simpa) (by simpa)

lemma periodic_exists (hf : Continuous f) (he : Function.Periodic f P)
    (hc : c ≠ 0) (hp : 0 < P) :
    ∃ y, Scalar c f y ∧ Function.Periodic y P := by
  obtain ⟨y, hy, e⟩ := twisted hf (nonresonant hc hp)
  exact ⟨y, hy, hy.periodic he (by simpa using e)⟩

lemma neutral_exists (hf : Continuous f) (he : Function.Periodic f P) (hp : 0 < P) :
    ∃ d y, Scalar 0 (fun t => -d + f t) y ∧ Function.Periodic y P := by
  let d := primitive f P / P
  let y := fun t => -d * t + primitive f t
  have h : Scalar 0 (fun t => -d + f t) y := by
    intro t
    rw [zero_mul, zero_add]
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul (-d)).add (hd_primitive hf t)
  refine ⟨d, y, h, h.periodic (fun t => by simp only [he t]) ?_⟩
  simp [y, d, hp.ne']

end Scalar

/-! ## Periodic gauge -/

structure LoopBasis (P : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : ℝ → E →L[ℝ] E
  periodic : Function.Periodic L P
  cd : ContDiff ℝ 1 L
  bij (t : ℝ) : Function.Bijective (L t)

namespace LoopBasis
variable {P : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : LoopBasis P E)

lemma hd (t : ℝ) : HasDerivAt b.L (deriv b.L t) t :=
  (b.cd.differentiable one_ne_zero t).hasDerivAt

lemma periodic_deriv : Function.Periodic (deriv b.L) P := by
  intro t
  have h : HasDerivAt (fun u => b.L (u+P)) (deriv b.L (t+P)) t := by
    simpa using! (b.hd (t+P)).scomp t ((hasDerivAt_id' t).add_const P)
  rw [funext b.periodic] at h
  exact h.unique (b.hd t)

def inv (t : ℝ) := (b.L t).inverse

lemma periodic_inv : Function.Periodic b.inv P :=
  b.periodic.comp _

/-- The operator for the new unknown L y, given the operator A for y. -/
def conj (A : ℝ → E →L[ℝ] E) (t : ℝ) :=
  (deriv b.L t + b.L t ∘L A t) ∘L b.inv t

variable {A : ℝ → E →L[ℝ] E}

lemma periodic_conj (hp : Function.Periodic A P) : Function.Periodic (b.conj A) P := by
  intro t
  rw [conj, conj, b.periodic_deriv, b.periodic, b.periodic_inv, hp]

variable [CompleteSpace E]

lemma invertible (t : ℝ) : (b.L t).IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective (b.L t)
    (LinearMap.ker_eq_bot.mpr (b.bij t).1) (LinearMap.range_eq_top.mpr (b.bij t).2), rfl⟩

lemma inv_L (t : ℝ) (v : E) : b.inv t (b.L t v) = v :=
  (b.invertible t).inverse_apply_self _

lemma L_inv (t : ℝ) (v : E) : b.L t (b.inv t v) = v :=
  (b.invertible t).self_apply_inverse _

lemma cd_inv : ContDiff ℝ 1 b.inv :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (b.invertible t).contDiffAt_map_inverse.comp t b.cd.contDiffAt

lemma continuous_conj (hc : Continuous A) : Continuous (b.conj A) :=
  ((contDiff_one_iff_deriv.mp b.cd).2.add (b.cd.continuous.clm_comp hc)).clm_comp
    b.cd_inv.continuous

lemma conj_L (t : ℝ) (v : E) :
    b.conj A t (b.L t v) = deriv b.L t v + b.L t (A t v) := by
  rw [conj, ContinuousLinearMap.comp_apply, b.inv_L]
  rfl

/-- Transformation test. -/
lemma transport (t : ℝ) (A B : E → E)
    (he : ∀ v, B (b.L t v) = deriv b.L t v + b.L t (A v))
    (y : ℝ → E) (u : E) :
    HasDerivAt y (A (y t) + u) t ↔
    HasDerivAt (fun x => b.L x (y x)) (B (b.L t (y t)) + b.L t u) t := by
  rw [he, add_assoc, ← map_add]
  refine ⟨fun h => (b.hd t).clm_apply h, fun h => ?_⟩
  have d := (b.cd_inv.differentiable one_ne_zero t).clm_apply h.differentiableAt
  simp only [b.inv_L] at d
  have e := (b.bij t).injective (add_left_cancel (h.unique ((b.hd t).clm_apply d.hasDerivAt)))
  exact e.symm ▸ d.hasDerivAt

end LoopBasis

/-! ## Periodic triangular operator to diagonal -/

variable {a : ℕ}

structure Triangular (P : ℝ) (r : Rates) (A : ℝ → Slot a →L[ℝ] Slot a) : Prop where
  pos : 0 < P
  valid : r.Valid a
  periodic : Function.Periodic A P
  continuous : Continuous A
  upper (t : ℝ) (x : Slot a) (i : Mode a) (hx : ∀ j, i.level < j.level → x j = 0) :
    A t x i = i.rate r * x i

namespace Triangular
variable {P : ℝ} {r : Rates} {A : ℝ → Slot a →L[ℝ] Slot a}

def off (r : Rates) (A : ℝ → Slot a →L[ℝ] Slot a)
    (x : ℝ → Slot a) (i : Mode a) (t : ℝ) : ℝ :=
  A t (x t) i - i.rate r * x t i

/-- Partial column: rows of at least level n are settled. -/
structure Column (P : ℝ) (r : Rates) (A : ℝ → Slot a →L[ℝ] Slot a)
    (i : Mode a) (n : ℕ) (x : ℝ → Slot a) : Prop where
  periodic : Function.Periodic x P
  continuous : Continuous x
  leading (t : ℝ) (j : Mode a) (hj : i.level ≤ j.level) :
    x t j = if i = j then 1 else 0
  ode (j : Mode a) (hj : n ≤ j.level) :
    Scalar (j.rate r - i.rate r) (off r A x j) (fun t => x t j)

variable (h : Triangular P r A)
include h

lemma off_congr {x y : ℝ → Slot a} {i : Mode a}
    (he : ∀ t j, i.level < j.level → x t j = y t j) :
    off r A x i = off r A y i := by
  funext t
  have e := h.upper t (x t - y t) i (fun j hj => sub_eq_zero.mpr (he t j hj))
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, mul_sub] at e
  rw [off, off, ← sub_eq_zero, sub_sub_sub_comm, e, sub_self]

lemma periodic_off {x : ℝ → Slot a} (hx : Function.Periodic x P) (j : Mode a) :
    Function.Periodic (off r A x j) P := by
  intro t
  rw [off, off, hx, h.periodic]

lemma continuous_off {x : ℝ → Slot a} (hx : Continuous x) (j : Mode a) :
    Continuous (off r A x j) :=
  (continuous_pi_iff.mp (h.continuous.clm_apply hx) j).sub
    (continuous_const.mul (continuous_pi_iff.mp hx j))

lemma column_start (i : Mode a) : Column P r A i i.level (fun _ => Pi.single i 1) := by
  refine ⟨fun _ => rfl, continuous_const, ?_, ?_⟩
  · intro t j _
    simp [Pi.single_apply, eq_comm]
  · intro j hj t
    have e := h.upper t (Pi.single i 1) j fun k hk => by
      have hn : k ≠ i := fun e => (hj.trans_lt hk).ne (congrArg _ e.symm)
      simp [hn]
    rw [off, e, sub_self, add_zero, Pi.single_apply]
    split_ifs with he
    · rw [he, sub_self, zero_mul]; exact hasDerivAt_const ..
    · rw [mul_zero]; exact hasDerivAt_const ..

lemma column_step {i : Mode a} {n : ℕ} {x : ℝ → Slot a}
    (hn : n < i.level) (hx : Column P r A i (n+1) x) :
    ∃ y, Column P r A i n y := by
  have step (j : Mode a) : ∃ z : ℝ → ℝ, Continuous z ∧ Function.Periodic z P ∧
      (n < j.level → ∀ t, z t = x t j) ∧
      (n ≤ j.level → Scalar (j.rate r - i.rate r) (off r A x j) z) := by
    by_cases he : j.level = n
    · have hn' := h.valid.rate_lt (he ▸ hn : j.level < i.level)
      obtain ⟨z, hz, hp⟩ := Scalar.periodic_exists (h.continuous_off hx.continuous j)
        (h.periodic_off hx.periodic j) (sub_ne_zero.mpr hn'.ne) h.pos
      exact ⟨z, hz.continuous, hp, fun _ => by omega, fun _ => hz⟩
    · exact ⟨_, continuous_pi_iff.mp hx.continuous j, fun t => congrFun (hx.periodic t) j,
        fun _ _ => rfl, fun _ => hx.ode j (by omega)⟩
  choose z hc hp he hz using step
  let y : ℝ → Slot a := fun t j => z j t
  refine ⟨y, fun t => funext fun j => hp j t, continuous_pi_iff.mpr hc,
    fun t j hj => (he j (hn.trans_le hj) t).trans (hx.leading t j hj), fun j hj => ?_⟩
  have hf : off r A y j = off r A x j :=
    h.off_congr (fun t k hk => he k (hj.trans_lt hk) t)
  rw [hf]
  exact hz j hj

lemma column (i : Mode a) : ∃ x, Column P r A i 0 x :=
  Nat.decreasingInduction (motive := fun n _ => ∃ x, Column P r A i n x)
    (fun _ hn ⟨_, hx⟩ => h.column_step hn hx)
    ⟨_, h.column_start i⟩ (Nat.zero_le _)

lemma column_cd {i : Mode a} {x : ℝ → Slot a}
    (hx : Column P r A i 0 x) : ContDiff ℝ 1 x :=
  contDiff_pi.mpr fun j => (hx.ode j (Nat.zero_le _)).cd (h.continuous_off hx.continuous j)

omit h in
lemma Column.hd {i : Mode a} {x : ℝ → Slot a}
    (hx : Column P r A i 0 x) (t : ℝ) :
    HasDerivAt x (A t (x t) - i.rate r • x t) t := by
  refine hasDerivAt_pi.mpr fun j => ?_
  have d := hx.ode j (Nat.zero_le _) t
  rw [off, sub_mul, add_comm, sub_add_sub_cancel] at d
  exact d

omit h

def assemble (x : Mode a → ℝ → Slot a) (t : ℝ) : Slot a →L[ℝ] Slot a :=
  ∑ i, (ContinuousLinearMap.proj i : Slot a →L[ℝ] ℝ).smulRight (x i t)

lemma assemble_apply (x : Mode a → ℝ → Slot a) (t : ℝ) (v : Slot a) :
    assemble x t v = ∑ i, v i • x i t := by
  rw [assemble, sum_apply]
  rfl

def UnitUpper (L : Slot a →L[ℝ] Slot a) : Prop :=
  ∀ (v : Slot a) (j : Mode a), (∀ i, j.level < i.level → v i = 0) → L v j = v j

lemma UnitUpper.bijective {L : Slot a →L[ℝ] Slot a} (hl : UnitUpper L) :
    Function.Bijective L := by
  suffices hi : Function.Injective L from
    ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩
  rw [injective_iff_map_eq_zero L]
  intro v hv
  funext i
  by_contra hi
  classical
  let s := Finset.univ.filter (fun i => v i ≠ 0)
  have mem (j : Mode a) : j ∈ s ↔ v j ≠ 0 := by simp [s]
  obtain ⟨j, hj, hm⟩ := s.exists_max_image Mode.level ⟨i, (mem i).mpr hi⟩
  apply (mem j).mp hj
  have he := hl v j (fun k hk => by
    by_contra h
    exact hk.not_ge (hm k ((mem k).mpr h)))
  rw [← he, hv]; rfl

def diag (r : Rates) (v : Slot a) : Slot a := fun i => i.rate r * v i

include h

/-- Columns packed as a change of basis. -/
theorem basis :
    ∃ b : LoopBasis P (Slot a), (∀ t, UnitUpper (b.L t)) ∧
      ∀ t v, A t (b.L t v) = deriv b.L t v + b.L t (diag r v) := by
  choose x hx using h.column
  have hu (t : ℝ) : UnitUpper (assemble x t) := by
    intro v j hv
    rw [assemble_apply, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, (hx j).leading t j le_rfl, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro i _ hij
      rcases le_or_gt i.level j.level with hij' | hij'
      · rw [Pi.smul_apply, (hx i).leading t j hij', ite_eq_right hij, smul_zero]
      · rw [hv i hij', zero_smul]; rfl
    · simp
  have hp : Function.Periodic (assemble x) P := by
    intro t
    have e (i : Mode a) := (hx i).periodic t
    simp only [assemble, e]
  have cd : ContDiff ℝ 1 (assemble x) := by
    refine contDiff_clm_apply_iff.mpr fun v => ?_
    simp only [assemble_apply]
    exact ContDiff.sum fun i _ => (contDiff_const (c := v i)).smul (h.column_cd (hx i))
  let b : LoopBasis P (Slot a) := ⟨assemble x, hp, cd, fun t => (hu t).bijective⟩
  refine ⟨b, hu, fun t v => ?_⟩
  rw [← sub_eq_iff_eq_add]
  have d := (b.hd t).clm_apply (hasDerivAt_const t v)
  rw [map_zero, add_zero] at d
  symm
  apply d.unique
  simp only [b, assemble_apply, map_sum, map_smul, ← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [diag, mul_comm, mul_smul, ← smul_sub]
  exact ((hx i).hd t).const_smul (v i)

end Triangular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
