module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.JetsAtDeparture


open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set Metric
open scoped ContDiff
namespace VorticityPreparation.LocalizedVorticity.Passive

open scoped FastVector
open Trop (Trigger)

namespace Run

open scoped FastPair FastState FastNormed

variable (p : Run)
local notation "q" => p.q
local notation "L" => p.L
local notation "I" => Icc p.a p.b
local notation "J" => Ioo p.a p.b
local notation "VF" => R3 → C3
local notation "Op" => C3 →L[ℝ] C3

/-! ## Endpoint jets

Jet induction for a solution of model form. We realize the desired endpoint
derivatives as derivatives along time-dependent vectors via cumulative
covariance, and iterate `Model.tower`.
-/

section

/-! ## Selecting directions -/

def cov (t) := covariance p.V p.F p.a t p.x

def Coercive : Prop :=
  ∀ v, q * p.h ^ 2 * ‖v‖ ^ 2 ≤ inner ℝ v (p.cov p.b v)

def step := q ^ 8 * p.h

theorem cov_le {t} (ht : t ∈ I) : ‖p.cov t‖ ≤ 300 * p.h ^ 2 := by
  have hc (a b) : IntervalIntegrable (fun t => ‖p.T t‖ ^ 2) MeasureTheory.volume a b :=
    ((continuous_noise ..).norm.pow 2).intervalIntegrable ..
  calc
    _ ≤ ∫ s in p.a..t, ‖p.T s‖ ^ 2 := by
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
        (intervalIntegral.integral_mono_on ht.1
          ((continuous_diffusion ..).norm.intervalIntegrable ..) (hc _ _) ?_)
      intro s _
      unfold T
      simpa [sq] using norm_mul_le (noise p.V p.F s p.x) (transp (noise p.V p.F s p.x))
    _ ≤ ∫ s in p.a..p.b, ‖p.T s‖ ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc p.a t) (hc t p.b)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _)
    _ ≤ _ := (integral_norm_noise_sq_le _ _ p.ab _).trans (by linarith only [p.covariance_le])

theorem heat_direction (h : p.Coercive) (i : Fin 3) :
    ∃ X X', p.Direction X X' ∧ X p.b = p.step • unitVec i ∧ X p.a = 0 := by
  have hi : Function.Injective (p.cov p.b) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hc := h v
    rw [hv, inner_zero_right] at hc
    exact norm_le_zero_iff.mp (by pay)
  obtain ⟨u, hu⟩ := (p.cov p.b).toLinearMap.surjective_of_injective hi (p.step • unitVec i)
  change p.cov p.b u = _ at hu
  have hn : ‖u‖ ≤ q ^ 7 / p.h := by
    have hc := h u
    rw [hu, step] at hc
    pay [hc.trans (real_inner_le_norm ..), norm_unitVec (𝕜 := ℝ) i]
  refine ⟨fun t => p.cov t u, fun t => (p.T t * transp (p.T t)) u, ?_, hu, ?_⟩
  · refine ⟨fun t => ?_, (continuous_diffusion ..).clm_apply continuous_const,
      fun t ht => ?_, fun t _ => ?_⟩
    · exact (ContinuousLinearMap.apply ℝ R3 u).hasFDerivAt.comp_hasDerivAt _
        (covariance_hasDerivAt ..)
    · pay [hn, p.cov_le ht]
    · refine ⟨(p.z t)⁻¹ • transp (p.T t) u, ?_, ?_⟩
      · pay [hn, norm_transp (p.T t)]
      · rw [map_smul, smul_inv_smul₀ (by pay)]
        rfl
  · simp [cov]

theorem storage_direction (i : Fin 3) :
    ∃ X X', p.Direction X X' ∧ X p.b = p.step • unitVec i := by
  refine ⟨fun _ => p.step • unitVec i, fun _ => 0, ⟨fun t => hasDerivAt_const ..,
    continuous_const, fun t _ => ?_, fun _ _ => ⟨0, ?_, by simp⟩⟩, rfl⟩
  · rw [step, norm_smul, norm_unitVec]
    pay
  · rw [norm_zero]; pay

/-! ## Combining jet bounds -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p} {k : ℕ} {f : R3 → E} {A : ℝ}

theorem stack_bound {y X}
    (hf : JetBoundAt (k + 1) 2 p.h f y A)
    (hk : p.Fits k) (hX : ‖X‖ ≤ q ^ 6 * p.h) :
    JetBoundAt k 2 p.h (duo f (der X f)) y (2 * A) := by
  have h₀ := (hf.mono (Nat.le_succ _) le_rfl le_rfl).map (inj false)
  have h₁ := (Small.jet_der hf X).map (inj true)
  exact (h₀.add h₁).weaken (by pay [hk, hX, hf.nonneg])

def pushCol (i : Fin 3) : E →L[ℝ] R3 →L[ℝ] E :=
  ContinuousLinearMap.smulRightL ℝ _ _ (dotCLM ℝ (unitVec i))

theorem pushCol_eq (i : Fin 3) (u : E) (x : R3) :
    pushCol i u x = x i • u := by
  change dot _ x • u = _
  simp

theorem norm_pushCol (i : Fin 3) : ‖pushCol (E := E) i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (by pay) fun v => ?_
  change ‖dot (unitVec i) v • u‖ ≤ _
  pay [norm_dot_le (unitVec i) v, norm_unitVec (𝕜 := ℝ) i]

theorem recover (hf : p.Reg f) (h : ∀ i : Fin 3,
    JetBoundAt k 2 p.h (duo f (der (p.step • unitVec i) f)) p.x A) :
    JetBoundAt (k + 1) 2 p.h f p.x (A / q ^ 10) := by
  have hx : ‖f p.x‖ ≤ A := by
    simpa only [duo, first] using
      ((h 0).map_of_le_one (proj (E := E) false) (norm_proj (E := E) false)).norm_le
  have hc (i : Fin 3) : JetBoundAt k 2 p.h
      (fun y => pushCol i (fderiv ℝ f y (unitVec i))) p.x (‖p.step⁻¹‖ * A) := by
    have hs : p.step ≠ 0 := by unfold step; pay
    have hj : JetBoundAt k 2 p.h (fun y => fderiv ℝ f y (unitVec i)) p.x (‖p.step⁻¹‖ * A) := by
      simpa only [duo, second, der, map_smul, inv_smul_smul₀ hs] using
        ((h i).map_of_le_one (proj (E := E) true) (norm_proj (E := E) true)).const_smul p.step⁻¹
    exact hj.map_of_le_one (pushCol (E := E) i) (norm_pushCol (E := E) i)
  have hj : JetBoundAt k 2 p.h (fderiv ℝ f) p.x (4 * ‖p.step⁻¹‖ * A) := by
    have he : fderiv ℝ f = fun y => ∑ i, pushCol i (fderiv ℝ f y (unitVec i)) := by
      funext y; apply ContinuousLinearMap.ext; intro v
      conv_lhs => rw [← sum_unitVec v]
      simp only [sum_apply, pushCol_eq, map_sum, map_smul]
    rw [he]
    simp only [Fin.sum_univ_three]
    exact (((hc 0).add (hc 1)).add (hc 2)).weaken (by pay [hx])
  exact (hj.of_fderiv ((contDiff_infty.mp hf.smooth _).contDiffAt)).weaken (by
    unfold step
    pay [hx])

end

/-! ## The endpoint induction -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Either jets are known initially, or only values, but cumulative covariance is
bounded below. Reusable on the stack. -/
def Arrival (k : ℕ) (f : R3 → E) (A : ℝ) : Prop :=
  (∀ y ∈ p.box, JetBoundAt k 2 p.h f y A) ∨
    ((∀ y ∈ p.box, ‖f y‖ ≤ A) ∧ p.Coercive)

variable {p} {k : ℕ} {f : R3 → E} {A : ℝ}

theorem Arrival.bound (hf : p.Arrival k f A) :
    ∀ y ∈ p.box, ‖f y‖ ≤ A :=
  hf.elim (fun h y hy => (h y hy).norm_le) (·.1)

theorem Arrival.next (hf : p.Arrival (k + 1) f A) (hk : p.Fits k) (i : Fin 3) :
    ∃ X X', p.Direction X X' ∧ X p.b = p.step • unitVec i ∧
      p.Arrival k (duo f (der (X p.a) f)) (2 * A) := by
  rcases hf with h | ⟨h, hc⟩
  · obtain ⟨X, X', d, e⟩ := p.storage_direction i
    exact ⟨X, X', d, e, Or.inl fun y hy =>
      stack_bound (h y hy) hk (d.size _ (left_mem_Icc.mpr p.ab))⟩
  · obtain ⟨X, X', d, e, ha⟩ := p.heat_direction hc i
    refine ⟨X, X', d, e, Or.inr ⟨fun y hy => ?_, hc⟩⟩
    rw [ha, duo, both, der, map_zero, map_zero, add_zero]
    pay [h y hy]

/-- Endpoint jet bound. -/
theorem Model.endpoint [CompleteSpace E] {w w' : ℝ → R3 → E}
    (hw : p.Model k w w') (hk : p.Fits k)
    (hA : 0 < A) (ha : p.Arrival k (w p.a) A)
    (crude : ∀ t ∈ I, ∀ y ∈ p.box, JetBoundAt (k + 1) 2 p.h (w t) y (A * p.K)) :
    JetBoundAt k 2 p.h (w p.b) p.x (A / q ^ (16 * (k + 1))) := by
  have hb := right_mem_Icc.mpr p.ab
  induction k generalizing E A with
  | zero =>
    refine ⟨(contDiff_infty.mp (hw.reg hb).smooth _).contDiffAt, ?_⟩
    have hend := hw.base hA ha.bound crude
    simp
    pay [hend, hA]
  | succ k ih =>
    let B := 2 * A / q ^ (16 * (k + 1))
    have hs (i : Fin 3) :
        JetBoundAt k 2 p.h (duo (w p.b) (der (p.step • unitVec i) (w p.b))) p.x B := by
      have h0 := p.fits_pred hk
      obtain ⟨X, X', d, e, hd⟩ := ha.next h0 i
      rw [← e]
      refine ih (hw.tower h0 d) h0 (by pay [hA]) hd ?_
      intro t ht y hy
      rw [mul_assoc]
      exact stack_bound (crude t ht y hy) hk (d.size t ht)
    refine (recover (hw.reg hb) hs).weaken ?_
    unfold B
    have hu := pow_pos p.pos (16 * (k + 1))
    rw [Nat.mul_succ 16 (k + 1), pow_add]
    pay [hu, hA]

end

/-! ## Wind brackets in model form

For the departure estimate. We use relative coefficients `a`: the actual
vector field is `wind = T a`. If `a` is close to constant, its bracket is a
simple row (`wind_row`). We also develop its action on another row, putting
the derivative on the outside for the model format.
-/

variable {p} {k : ℕ} {t : ℝ}

theorem Small.scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {c r} (hf : p.Small k f c r) (s : ℝ) :
    p.Small k (s • f) (s • c) (‖s‖ * r) :=
  (hf.map (ContinuousLinearMap.lsmul ℝ ℝ s)).weaken
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_lsmul_apply_le _) hf.nonneg)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem Small.map_bound {f : R3 → E} {c A}
    (hf : p.Small k f c A) (S : E →L[ℝ] G) {b} (hb : ‖S‖ ≤ b) :
    p.Small k (fun y => S (f y)) (S c) (b * A) :=
  (hf.map S).weaken (mul_le_mul_of_nonneg_right hb hf.nonneg)

theorem Small.bil' {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A B a b r s} (hA : p.Small k A a r) (hB : p.Small k B b s)
    (S : E →L[ℝ] G →L[ℝ] H) (hn : ∀ u v, ‖S u v‖ ≤ ‖u‖ * ‖v‖) :
    p.Small k (fun y => S (A y) (B y)) (S a b) (r * (s + ‖b‖) + ‖a‖ * s) :=
  have h : ‖S‖ ≤ 1 := S.opNorm_le_bound zero_le_one fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (by pay) fun v => (hn u v).trans (by rw [one_mul])
  (hA.bil hB S).weaken (add_le_add
    (mul_le_of_le_one_left (by pay [hA.nonneg, hB.nonneg]) h)
    (mul_le_of_le_one_left (by pay [hB.nonneg]) h))

theorem Small.compose {A : R3 → E →L[ℝ] E} {B : R3 → G →L[ℝ] E} {a b r s}
    (hA : p.Small k A a r) (hB : p.Small k B b s) :
    p.Small k (fun y => (A y).comp (B y)) (a.comp b) (r * (s + ‖b‖) + ‖a‖ * s) :=
  hA.bil' hB (ContinuousLinearMap.compL ℝ G E E) fun u v => u.opNorm_comp_le v

end

/-! ## Maps for a wind bracket -/

def extendLinear : (R3 →L[ℝ] C3) →ₗ[ℝ] Mat 3 3 ℂ where
  toFun S := jacobian S 0
  map_add' S T := mat_ext fun i j => by
    simp only [mentry, add_apply, jacobian_unitVec, partialDeriv, ContinuousLinearMap.fderiv]
  map_smul' s S := mat_ext fun i j => by
    simp only [mentry, smul_apply, jacobian_unitVec, partialDeriv, ContinuousLinearMap.fderiv]
    rfl

def extendJac : (R3 →L[ℝ] C3) →L[ℝ] Op :=
  (ContinuousLinearMap.restrictScalarsL ℂ C3 C3 ℝ ℝ).comp extendLinear.toContinuousLinearMap

theorem extendJac_eq (f : VF) (y) :
    extendJac (fderiv ℝ f y) = (jacobian f y).restrictScalars ℝ := by
  have he : jacobian (fderiv ℝ f y) 0 = jacobian f y := mat_ext fun i j => by
    simp only [mentry, jacobian_unitVec, partialDeriv, ContinuousLinearMap.fderiv]
  exact congrArg (fun T => T.restrictScalars ℝ) he

@[local trop_rule] theorem norm_extendJac : ‖extendJac‖ ≤ 2 :=
  extendJac.opNorm_le_bound (by norm_num) fun S => by
    change ‖(jacobian S 0).restrictScalars ℝ‖ ≤ _
    rw [ContinuousLinearMap.norm_restrictScalars]
    simpa only [ContinuousLinearMap.fderiv] using norm_jacobian_le S 0

/-- Multiplication by a complex scalar. -/
def timesC : ℂ →L[ℝ] Op := ContinuousLinearMap.lsmul ℝ ℂ

@[local trop_rule] theorem norm_timesC : ‖timesC‖ ≤ 1 :=
  timesC.opNorm_le_bound zero_le_one fun z =>
    (ContinuousLinearMap.opNorm_lsmul_apply_le _).trans (by rw [one_mul])

/-- Advection coefficient matrix. -/
def Mv (i : Fin 3) : C3 →L[ℝ] Op :=
  timesC.comp ((dotCLM ℂ (unitVec i)).restrictScalars ℝ)

theorem Mv_eq (i) (a : C3) : Mv i a = timesC (a i) := by
  change timesC (dot _ _) = _
  simp

@[local trop_rule] theorem norm_Mv (i) : ‖Mv i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    change ‖timesC (dot (unitVec i) a)‖ ≤ _
    pay [norm_dot_le (unitVec i) a, norm_unitVec (𝕜 := ℂ) i]

variable (p)

def windMap (t) := (ofRealMat ℂ (p.T t)).restrictScalars ℝ
def wind (t) (a : VF) := fun y => p.windMap t (a y)

@[local trop_rule] theorem norm_windMap (t) : ‖p.windMap t‖ = ‖p.T t‖ := by
  rw [windMap, ContinuousLinearMap.norm_restrictScalars, norm_ofRealMat]

/-- Stretch coefficient. -/
def stretch (t) (a : VF) :=
  (-(p.z t)⁻¹) • fun y => extendJac (fderiv ℝ (p.wind t a) y)

theorem bracket (a f : VF) (y) :
    lieBracket (p.wind t a) f y =
      p.stretch t a y (p.z t • f y) +
      ∑ i, Mv i (a y) (der (p.d t i) f y) := by
  have h : p.stretch t a y (p.z t • f y) = -(jacobian (p.wind t a) y (f y)) := by
    rw [stretch, Pi.smul_apply, extendJac_eq, smul_apply, map_smul,
      neg_smul, inv_smul_smul₀ (by pay : p.z t ≠ 0)]
    rfl
  rw [lieBracket, advect_eq_jacobian, advect_eq_jacobian, h, add_comm, ← sub_eq_add_neg]
  congr 1
  change jacobian f y (ofRealMat ℂ (p.T t) (a y)) = _
  conv_lhs => rw [← sum_unitVec (a y)]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Mv_eq]
  change _ = a y i • fderiv ℝ f y (p.T t (unitVec i))
  congr 1
  simpa using jacobian_ofReal f y (p.T t (unitVec i))

abbrev Calm (k) (a : VF) (c : C3) :=
  p.Small (k + 1) a c (q ^ (4.75 : ℝ))

variable {p} {a : VF} {c : C3}

theorem small_stretch (ha : p.Calm k a c) (hk : p.Fits k) (t) :
    p.Small k (p.stretch t a) 0 (q ^ (4.5 : ℝ)) := by
  exact (((ha.map (p.windMap t)).jac.map_bound extendJac norm_extendJac).scale _).adjust
    (by simp) (by pay [hk])

theorem small_Mv (ha : p.Calm k a c) (i) :
    p.Small (k + 1) (fun y => Mv i (a y)) (Mv i c) (q ^ (4.75 : ℝ)) :=
  (ha.map (Mv i)).weaken (by pay [])

def signal (c : C3) : Row C3 :=
  ∑ i, (Mv i c).comp (coord (some i))

theorem signal_zero : signal 0 = 0 := by simp [signal]

theorem signal_unit (j) : signal (unitVec j) = coord (some j) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [signal, sum_apply, Mv_eq]
  change (∑ i, (unitVec (𝕜 := ℂ) j i) • u (some i)) = u (some j)
  simp

private theorem Small.slot {F : R3 → Op} {b r} (hf : p.Small k F b r) (j : Index) :
    p.Small k (fun y => (F y).comp (coord j)) (b.comp (coord j)) r := by
  have hc : p.Small k (fun _ => coord (E := C3) j) (coord j) 0 :=
    .const (by simp)
  refine (hf.compose hc).weaken ?_
  simp only [zero_add, mul_zero, add_zero]
  exact mul_le_of_le_one_right hf.nonneg (norm_coord j)

/-- Encode a bracket as a row near the reference advection. -/
theorem wind_row (ha : p.Calm k a c) (hk : p.Fits k) (t) (f : VF) :
    ∃ B, p.Small k B (signal c) (q ^ (4.4 : ℝ)) ∧
      lieBracket (p.wind t a) f = p.applyRow t B f := by
  have h := ((small_stretch ha hk t).slot none).add
    (Small.sum fun i => (small_Mv ha i).pred.slot (some i))
  refine ⟨_, h.adjust (by simp [signal]) (by pay []), ?_⟩
  funext y
  rw [p.bracket]
  simp only [applyRow, Pi.add_apply, add_apply, Finset.sum_apply, sum_apply]
  rfl

/-! ## Encoding an RHS -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The RHS g is encoded by rows acting on f, near the array b. -/
def Encode (p : Run) (k : ℕ) (t : ℝ) (f g : R3 → E) (b : Index → Row E) (r : ℝ) :=
  ∃ B, (∀ j, p.Small k (B j) (b j) r) ∧ g = p.out t B f

namespace Encode

variable {f g h : R3 → E} {b c : Index → Row E} {r s : ℝ}

theorem adjust (hg : p.Encode k t f g b r) (e : b = c) (h : r ≤ s) :
    p.Encode k t f g c s := by
  subst c
  obtain ⟨B, hB, rfl⟩ := hg
  exact ⟨B, fun j => (hB j).weaken h, rfl⟩

theorem add (hg : p.Encode k t f g b r) (hh : p.Encode k t f h c s)
    (hf : p.Reg f) :
    p.Encode k t f (g + h) (b + c) (r + s) := by
  obtain ⟨B, hB, rfl⟩ := hg
  obtain ⟨C, hC, rfl⟩ := hh
  refine ⟨_, fun j => (hB j).add (hC j), ?_⟩
  have he (j) : p.applyRow t (B j + C j) f =
      p.applyRow t (B j) f + p.applyRow t (C j) f := rfl
  simp only [out, he, smul_add, der_add _ ((hB _).reg.applyRow hf t) ((hC _).reg.applyRow hf t),
    Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem sum {gs : Fin 3 → R3 → E} {bs : Fin 3 → Index → Row E}
    (hf : p.Reg f) (hg : ∀ i, p.Encode k t f (gs i) (bs i) r) :
    p.Encode k t f (∑ i, gs i) (∑ i, bs i) (r + r + r) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact ((hg _).add (hg _) hf).add (hg _) hf

theorem lower {B} (hB : p.Small k B (0 : Row E) r) :
    p.Encode k t f (-p.applyRow t B f) 0 r := by
  refine ⟨fun j => j.elim ((-(p.z t)⁻¹) • B) (fun _ _ => 0), ?_, ?_⟩
  · rintro (_ | i)
    · exact (hB.scale _).adjust (by simp) (by pay [hB.nonneg])
    · change p.Small k (fun _ => (0 : Row E)) 0 r
      exact .const (by simpa using hB.nonneg)
  · have hz : p.applyRow t (fun _ => 0) f = 0 := rfl
    simp only [out, Option.elim_none, Option.elim_some, hz]
    have he :
        p.applyRow t ((-(p.z t)⁻¹) • B) f = (-(p.z t)⁻¹) • p.applyRow t B f := rfl
    rw [he, neg_smul, smul_neg, smul_inv_smul₀ (by pay : p.z t ≠ 0)]
    funext; simp [der]

end Encode
end

/-! ## Outer bracket -/

variable (p)

/-- Coefficients for the divergence form. -/
def outer (t : ℝ) (a : VF) : Index → R3 → Op
  | some i => fun y => Mv i (a y)
  | none => p.stretch t a - (p.z t)⁻¹ •
      ∑ i, der (p.d t i) (fun y => Mv i (a y))

def outer0 (c : C3) : Index → Op
  | some i => Mv i c
  | none => 0

variable {p}

theorem norm_outer0 (c : C3) (j) : ‖outer0 c j‖ ≤ ‖c‖ := by
  cases j
  · simp [outer0]
  · rw [outer0]; pay

theorem small_outer (ha : p.Calm k a c) (hk : p.Fits k) (j) :
    p.Small k (p.outer t a j) (outer0 c j) (q ^ (4.4 : ℝ)) := by
  cases j with
  | some i => exact (small_Mv ha i).pred.weaken (by pay [])
  | none =>
    have hd (i) : p.Small k (der (p.d t i) (fun y => Mv i (a y)))
        0 (q ^ (4.5 : ℝ) * p.z t) :=
      ((small_Mv ha i).deriv _).weaken (by pay [hk])
    exact ((small_stretch ha hk t).sub ((Small.sum hd).scale _)).adjust
      (by simp [outer0]) (by pay [])

theorem bracket_div {g : VF} (ha : p.Reg a) (hg : p.Reg g) :
    lieBracket (p.wind t a) g =
      p.z t • (fun y => p.outer t a none y (g y)) +
        ∑ i, der (p.d t i) (fun y => p.outer t a (some i) y (g y)) := by
  funext y
  simp only [p.bracket, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    outer, der_apply _ (ha.map (Mv _)) hg, Pi.sub_apply, sub_apply, smul_apply,
    Finset.sum_add_distrib, sum_apply, map_smul, smul_sub, smul_inv_smul₀ (by pay : p.z t ≠ 0)]
  abel

/-- Encode an outer bracket: derivative out front. -/
theorem encode_wind (ha : p.Calm k a c) (hk : p.Fits k) (hc : ‖c‖ ≤ 1)
    {f : VF} (hf : p.Reg f)
    {B : R3 → Row C3} {b} (hB : p.Small k B b (q ^ (3.95 : ℝ))) (hb : ‖b‖ ≤ 2) :
    p.Encode k t f (lieBracket (p.wind t a) (p.applyRow t B f))
      (fun j => (outer0 c j).comp b) (q ^ (3.9 : ℝ)) := by
  refine ⟨fun j y => (p.outer t a j y).comp (B y), fun j =>
    ((small_outer ha hk j).compose hB).weaken (by pay [hb, hc, norm_outer0 c j]), ?_⟩
  exact bracket_div ha.reg (hB.reg.applyRow hf t)

variable (p)

/-! ## Relative winds -/

abbrev Local (k : ℕ) :=
  DeparturePatch k q p.K L p.V p.F p.v p.a p.b p.x p.h p.r

variable {p}

theorem noise_wind (h : p.Local k) (ht : t ∈ J) (j : Fin 3) :
    ∃ a, p.Small (k + 1) a (unitVec j) (q ^ 5) ∧ p.X t j = p.wind t a := by
  let H := fun y => (p.T t).inverse * noise p.V p.F t y
  have hH : p.Small (k + 1) H 1 (q ^ 5) :=
    ⟨⟨contDiff_const.mul (smooth_noise_at ..),
      (isPer_noise _ _ p.setup.periodic _).comp ((p.T t).inverse * ·)⟩,
      fun y hy => h.noise_jet t ht y hy⟩
  have hj := hH.map_bound _ (norm_apply_unitVec_le ℝ R3 j)
  refine ⟨_, (hj.map_bound (ofRealVec ℂ) norm_ofRealVec_le_one).adjust ?_ ?_, ?_⟩
  · change ofRealVec ℂ (unitVec j) = _
    simp
  · simp
  · funext y
    change ofRealVec ℂ _ = ofRealMat ℂ (p.T t)
      (ofRealVec ℂ ((p.T t).inverse (noise p.V p.F t y (unitVec j))))
    have he : ∀ v, p.T t ((p.T t).inverse v) = v :=
      fun v => DFunLike.congr_fun (noise_mul_inverse (by pay : p.V ≠ 0) p.F t p.x) v
    simp [he, Trial.Y]

theorem small_transport (h : p.Local k) (ht : t ∈ J) :
    p.Small (k + 1) (p.transport t) 0 (q ^ 5) := by
  have hr := p.reg_rel.slice t (Ioo_subset_Icc_self ht)
  have hg : p.Reg (p.rel t ∘ p.F t) :=
    ⟨hr.smooth.comp (p.F.smooth.comp (contDiff_const.prodMk contDiff_id)),
      p.setup.periodic.comp t hr.per⟩
  refine ⟨hg.smul p.V, fun y hy => ?_⟩
  simp only [sub_zero]
  exact h.offset_jet t ht y hy

theorem drift_wind (h : p.Local k) (ht : t ∈ J) :
    ∃ a, p.Calm k a 0 ∧ p.U t = p.wind t a := by
  choose a ha he using noise_wind h ht
  let b (i) := fun y => Mv i (p.transport t y) (a i y)
  have hb (i) : p.Small (k + 1) (b i) 0 (q ^ (4.9 : ℝ)) := by
    refine ((small_transport h ht).bil' (ha i) (Mv i) (fun u v => by pay)).adjust
      (by simp) ?_
    rw [norm_zero, norm_unitVec]
    pay
  refine ⟨∑ i, b i, (Small.sum hb).adjust (by simp) (by pay), ?_⟩
  funext y
  rw [p.drift_repr, wind, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold b
  rw [he, Mv_eq]
  exact (map_smul (ofRealMat ℂ (p.T t)) (p.transport t y i) _).symm

/-! ## Encoding the generator -/

theorem encode_drift (h : p.Local k) (ht : t ∈ J) (hk : p.Fits k) (f : VF) :
    p.Encode k t f (-lieBracket (p.U t) f) 0 (q ^ (4.4 : ℝ)) := by
  obtain ⟨a, ha, he⟩ := drift_wind h ht
  obtain ⟨B, hB, e⟩ := wind_row ha hk t f
  rw [he, e]
  rw [signal_zero] at hB
  exact Encode.lower hB

theorem visc (p : Run) (k : ℕ) (t) :
    p.Small k (fun _ => timesC (p.c t)) (timesC 1) (p.q ^ 4) := by
  refine .const ?_
  rw [← map_sub]
  pay [p.setup.viscosity t]

theorem current_row {a : VF} {i}
    (ha : p.Calm k a (unitVec i)) (hk : p.Fits k)
    (he : p.X t i = p.wind t a) (f : VF) :
    ∃ B, p.Small k B (nominal (some i)) (q ^ (3.95 : ℝ)) ∧
      p.current t i f = p.applyRow t B f := by
  obtain ⟨B, hB, e⟩ := wind_row ha hk t f
  rw [signal_unit] at hB
  refine ⟨_, ((p.visc k t).compose hB).adjust ?_ ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro u
    exact one_smul ℂ _
  · pay
  · rw [Trial.current, he, e]
    rfl

def ray (i : Fin 3) (j : Index) : Row C3 :=
  (outer0 (unitVec i) j).comp (nominal (some i))

theorem ray_sum : ∑ i, ray i = nominal := by
  funext j
  cases j with
  | none => rw [nominal]; simp [ray, outer0]
  | some j =>
    apply ContinuousLinearMap.ext; intro u
    simp only [ray, outer0, Finset.sum_apply, sum_apply, Mv_eq]
    change (∑ i, (unitVec (𝕜 := ℂ) i j) • nominal (some i) u) = _
    simp

theorem encode_noise (h : p.Local k) (ht : t ∈ J) (hk : p.Fits k)
    {f : VF} (hf : p.Reg f) (i) :
    p.Encode k t f (lieBracket (p.X t i) (p.current t i f))
      (ray i) (q ^ (3.9 : ℝ)) := by
  obtain ⟨a, h₀, he⟩ := noise_wind h ht i
  have ha : p.Calm k a (unitVec i) := h₀.weaken (by pay)
  obtain ⟨B, hB, e⟩ := current_row ha hk he f
  rw [he, e]
  exact encode_wind ha hk (by simp) hf hB (by rw [nominal]; pay)

/-- The full operator fits the model format. -/
theorem model (h : p.Local k) (hk : p.Fits k) {w} (hw : p.TruePath w) :
    p.Model k w (fun t => p.op t (w t)) := by
  refine ⟨hw, fun t ht => ?_⟩
  rw [p.op_current, sub_eq_add_neg]
  have hf : p.Reg (w t) := hw.reg.slice t (Ioo_subset_Icc_self ht)
  change p.Encode k t (w t) _ nominal (p.err k)
  exact ((Encode.sum hf (encode_noise h ht hk hf)).add (encode_drift h ht hk _) hf).adjust
    (by rw [ray_sum, add_zero]) (by pay [p.err_lower hk])

end Run

/-! ## Conclusion -/

open Analysis.AsymptoticField

theorem departure_fixed (k : ℕ) (R : Room)
    (hq : R.q ≤ 1 / ((2 ^ k) ^ 100))
    (K : ℝ) (hK : K ≤ R.M) :
    DepartureLaw k R.q K := by
  intro L V F v c a b setup w hw x h r A patch hA crude init
  let p : Run :=
    ⟨⟨R, K, L, V, F, v, c, a, b, hK, setup⟩, x, h, r,
      patch.scale, patch.radius, patch.covariance_le⟩
  have hu : 0 < (2 : ℝ) ^ k := by positivity
  have hk : p.Fits k :=
    ⟨hu, show 2 ^ k ≤ R.q ^ (-(0.01 : ℝ)) by pay [hu, hq]⟩
  exact (Run.model (p := p) patch hk (p.truePath hw)).endpoint hk hA init crude

public theorem departureTheory : DepartureTheory where
  eventual k q K pos small poly := by
    filter_upwards [ready pos small poly (show 0 < 1 / (((2 : ℝ) ^ k) ^ 100) by positivity)]
      with i hi
    obtain ⟨R, e, hr, hk⟩ := hi
    rw [e]
    exact departure_fixed k R hr _ hk

end VorticityPreparation.LocalizedVorticity.Passive

end

end OAI.MathematicalPhysics.NavierStokes
