module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Spec
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Prony.Result
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Three.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore

/-!
# Recovering normalized data from the observations (§CI)

We work directly on test contexts as used in the subsequent computation
(`CI/Main`). Thus each estimate can be checked around just one family of
(admissible) points, while still yielding uniform algorithms.

For calibration we use the Moore-Penrose left inverse as in the manuscript.
We can build the matrix using values instead of derivatives (the approximation
is linear on the full space of internal offsets). And we simply run a fixed
number of steps, to better than the precision needed to separate harmonics.

In detail (inside `Test` with the Raw estimates of `CI/Spec`):

* Calibrate the internal parameters from the vector observations (`alpha`, §CI.1).
  Each step preconditioned with `left` gains a small power in accuracy,
  until the floor set by the approximation of the vector data.
* Use `alpha` to approximate yaw and apply the polar filter
  (`moment`, `recovered`, end of §CI.3). Thus we get approximate moment data,
  after dividing out a coefficient that we can also calibrate, using a dummy scene.
* Invert approximately using geometry (`rough`, §CI.4). We estimate the
  error as a function of the target data and sensor noise on neighborhoods of
  radius comparable to L^(-0.1) (noise parameter in units L^-(M+5)).
  This fits within the buffers for Prony even when the transverse motion is small.
* Correct to the desired precision (`step`, §CI.5), as needed in the encounter
  theorem. Also record exact separability, with power loss independent of target
  precision (`separates`).

To control variations and contraction factors we systematically track
analytic estimates (`AEst`) instead of derivative bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Decode

open Set Filter Metric Asymptotics NC
open Prony (calibration)
open Prony.Probe
open scoped RealInnerProductSpace Topology FastNormed FastBox FastCoord

variable {D : Dim}

structure Early (D : Dim) (k : Knobs) : Prop where
  small : k.A ≤ 0.01
  angle : k.η ≤ 0.01
  bits : k.PM + D.maxMoment + 7 ≤ k.bin

/-- A test as in `Problem.Observation`: source context C (with measurement
functions), extended context (with readings y of admissible v).
We keep the additional computational constraints separate. -/
structure Test (D : Dim) (k : Knobs) where
  early : Early D k
  ι : Type
  C : Ctx ι
  P : Problem D k C
  raw : P.Raw
  K : Set D.CF
  compact : IsCompact K
  sub : K ⊆ D.dataDom
  B : ℝ
  hB : 1 ≤ B
  o : D.Order
  e : Extension C
  v : e.β → D.CF
  y : e.β → Readings D
  u : ℝ
  precision : u ∈ Ioc 0 k.PM
  geom : ∀ᶠ a in e.l, v a ∈ K ∧ (v a).Geometry B (scaleL (e.T.n a) ^ (-1.1 * k.η)) o
  close : ∀ᶠ a in e.l, dist (y a) (P.Y (e.i a) (v a)) ≤
    scaleL (e.T.n a) ^ (-(u + D.maxMoment + 7))

/-! ## The calibrating pseudoinverse -/

namespace Linear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

abbrev H (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] :=
  EuclideanSpace ℝ (Fin (Coord.d E))

def flat (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] :
    E ≃L[ℝ] H E :=
  (Coord.e E).trans (PiLp.continuousLinearEquiv ..).symm

def col (f : E → F) : E →L[ℝ] F :=
  (Coord.columns E F).symm (fun j => f ((Coord.e E).symm (Pi.single j 1)))

def mat (U : E →L[ℝ] F) : H E →L[ℝ] H F :=
  (flat F).toContinuousLinearMap ∘L U ∘L (flat E).symm.toContinuousLinearMap

section
variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

def gram (M : A →L[ℝ] B) : A →L[ℝ] A := M.adjoint ∘L M

def pseudo (M : A →L[ℝ] B) : B →L[ℝ] A := (gram M).inverse ∘L M.adjoint

private theorem gram_ok {M : A →L[ℝ] B} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a, ‖a‖ ≤ t * ‖M a‖) :
    (gram M).IsInvertible ∧ ‖(gram M).inverse‖ ≤ t ^ 2 ∧ ‖pseudo M‖ ≤ t := by
  have idn (a) : ‖M a‖ * ‖M a‖ = ⟪a, gram M a⟫ := by
    rw [gram, ContinuousLinearMap.comp_apply, M.adjoint_inner_right,
      real_inner_self_eq_norm_mul_norm]
  have low (a) : ‖a‖ ≤ t ^ 2 * ‖gram M a‖ := by
    est [ht, h a, idn a]
  have inj : Function.Injective (gram M) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    simpa [ha] using low a
  have surj : Function.Surjective (gram M) :=
    LinearMap.injective_iff_surjective (f := (gram M).toLinearMap) |>.mp inj
  have hi : (gram M).IsInvertible :=
    ⟨(LinearEquiv.ofBijective _ ⟨inj, surj⟩).toContinuousLinearEquiv, rfl⟩
  refine ⟨hi, (gram M).inverse.opNorm_le_bound (sq_nonneg _) (fun a => ?_),
    (pseudo M).opNorm_le_bound ht (fun b => ?_)⟩
  · simpa only [hi.self_apply_inverse] using low ((gram M).inverse a)
  · refine (h _).trans (mul_le_mul_of_nonneg_left ?_ ht)
    rcases (norm_nonneg (M (pseudo M b))).eq_or_lt with hz | hp
    · rw [← hz]; positivity
    apply le_of_mul_le_mul_left _ hp
    rw [idn]
    have he : gram M (pseudo M b) = M.adjoint b := hi.self_apply_inverse _
    rw [he, M.adjoint_inner_right]
    exact real_inner_le_norm ..

end

def pinv (U : E →L[ℝ] F) : F →L[ℝ] E :=
  (flat E).symm.toContinuousLinearMap ∘L pseudo (mat U) ∘L (flat F).toContinuousLinearMap

private theorem pinv_ok :
    ∃ c d : ℝ, ∀ (W U : E →L[ℝ] F) t, 0 ≤ t → (∀ x, ‖x‖ ≤ t * ‖W x‖) →
      t * ‖U - W‖ ≤ 1 / 2 →
      (gram (mat U)).IsInvertible ∧ ‖(gram (mat U)).inverse‖ ≤ c * t ^ 2 ∧
      ‖pinv U‖ ≤ d * t ∧ ∀ x, pinv U (U x) = x := by
  let k := ‖(flat E).toContinuousLinearMap‖ * 2 * ‖(flat F).symm.toContinuousLinearMap‖
  let k' := ‖(flat E).symm.toContinuousLinearMap‖ * k * ‖(flat F).toContinuousLinearMap‖
  refine ⟨k ^ 2, k', fun W U t ht low small => ?_⟩
  have lt (x) : ‖x‖ ≤ (2 * t) * ‖U x‖ := by
    have e : W x = U x - (U - W) x := (sub_sub_cancel _ _).symm
    have n := low x
    rw [e] at n
    est [ht, n, small, (U - W).le_opNorm x]
  have lh (a) : ‖a‖ ≤ (k * t) * ‖mat U a‖ := by
    have n₁ := (flat E).toContinuousLinearMap.le_opNorm ((flat E).symm a)
    rw [ContinuousLinearEquiv.coe_coe, (flat E).apply_symm_apply] at n₁
    have n₂ := (flat F).symm.toContinuousLinearMap.le_opNorm (mat U a)
    have e : (flat F).symm.toContinuousLinearMap (mat U a) = U ((flat E).symm a) :=
      (flat F).symm_apply_apply _
    rw [e] at n₂
    unfold k
    est [ht, lt ((flat E).symm a), n₁, n₂]
  obtain ⟨hi, hg, hp⟩ := gram_ok (by unfold k; positivity) lh
  rw [mul_pow] at hg
  refine ⟨hi, hg, ?_, fun x => ?_⟩
  · unfold pinv k'
    have g := (pseudo (mat U)).opNorm_comp_le (flat F).toContinuousLinearMap
    apply le_trans (ContinuousLinearMap.opNorm_comp_le ..)
    est [hp, g]
  · have e : (flat F).toContinuousLinearMap (U x) = mat U (flat E x) := by
      simp [mat]
    rw [pinv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e,
      show pseudo (mat U) (mat U (flat E x)) = flat E x from hi.inverse_apply_self _]
    exact (flat E).symm_apply_apply _

omit [Coord F] in
private theorem col_bound {α : Type} {l : Filter α}
    {f : α → E → F} {W : α → E →L[ℝ] F} {t : α → ℝ}
    (h : ∀ x, (fun a => f a x - W a x) =O[l] t) :
    (fun a => col (f a) - W a) =O[l] t := by
  let e := Coord.columns E F
  have he : (fun a => e (col (f a) - W a)) =O[l] t := by
    simp only [col, e, map_sub, ContinuousLinearEquiv.apply_symm_apply]
    exact isBigO_pi.mpr fun _ => h _
  simpa only [e.symm_apply_apply] using
    (e.symm.isBigO_comp (fun a => e (col (f a) - W a)) l).trans he

end Linear

/-! ## Weights -/

namespace Test

variable {k : Knobs} (w : Test D k)

abbrev L (a : w.e.β) := scaleL (w.C.n (w.e.i a))

def pow (p : ℝ) (a : w.e.β) := w.L a ^ p

theorem pow_pos (p : ℝ) (a : w.e.β) : 0 < w.pow p a :=
  Real.rpow_pos_of_pos (scaleL.pos _) _

theorem positive (p : ℝ) : ∀ᶠ a in w.e.l, 0 < w.pow p a :=
  .of_forall (w.pow_pos p)

theorem big : Tendsto w.L w.e.l atTop := scaleL.tendsto.comp (w.raw.big.comp w.e.tends)

theorem zero : w.pow 0 = fun _ => 1 := funext fun _ => Real.rpow_zero _

theorem add (p q : ℝ) (a : w.e.β) : w.pow (p + q) a = w.pow p a * w.pow q a :=
  Real.rpow_add (scaleL.pos _) _ _

variable {p q r : ℝ}

theorem mono (h : p ≤ q) : w.pow p =O[w.e.l] w.pow q :=
  IsBigO.of_bound 1 (.of_forall fun a => by
    rw [Real.norm_of_nonneg (w.pow_pos p a).le, Real.norm_of_nonneg (w.pow_pos q a).le,
      one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) h)

theorem strict (h : p < q) : w.pow p =o[w.e.l] w.pow q :=
  by unfold pow; growth [h, w.big]

theorem mul (h : p + q ≤ r) :
    (fun a => w.pow p a * w.pow q a) =O[w.e.l] w.pow r :=
  (w.mono h).congr_left (w.add p q)

theorem unit (h : p ≤ 0) : w.pow p =O[w.e.l] (fun _ => (1 : ℝ)) :=
  w.zero ▸ w.mono h

theorem tiny (h : p < 0) : w.pow p =o[w.e.l] (fun _ => (1 : ℝ)) :=
  w.zero ▸ w.strict h

theorem X (p : ℝ) (a : w.e.β) : k.X (w.e.T.n a) ^ p = w.pow (k.A * p) a :=
  (Real.rpow_mul (scaleL.pos _).le _ _).symm

/-! ## Joint perturbation estimate

The test centers are the desired data and zero perturbation. We allow
a perturbation of size `L^-(M+5)` of a raw measurement. Tracking
joint analyticity makes it easy to later quantify both contraction and
sensitivity with respect to noise.
-/

abbrev Y (a : w.e.β) := w.P.Y (w.e.i a)
abbrev F (a : w.e.β) := w.P.vector₀ (ray D) (w.e.i a)
abbrev delta (a : w.e.β) := w.P.delta (ray D) (w.e.i a)

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem loc {x : w.e.β → E} {S : Set E} {f : w.ι → E → F} {b : w.ι → ℝ}
    (h : LocEst w.C.l S b f) (hx : Lands x w.e.l S) :
    AEst w.e.l x 1 (fun a => f (w.e.i a)) (fun a => b (w.e.i a)) :=
  h.move w.e.tends hx

end

abbrev Domain (D : Dim) := D.CF × Readings D

def center (a : w.e.β) : Domain D := (w.v a, 0)

def noisy (a : w.e.β) (x : Domain D) :=
  w.Y a x.1 + w.pow (-(D.maxMoment + 5)) a • x.2

theorem lands : Lands w.v w.e.l D.dataDom :=
  (Lands.of_mem w.compact (w.geom.mono fun _ h => h.1)).mono w.sub

theorem center_est : AEst w.e.l w.center 1 (fun _ x => x) 1 := by
  exact AEst.id (.of_forall fun _ => one_pos)
    (w.lands.prodMk (Lands.of_tendsto tendsto_const_nhds (mem_univ 0))).isBigO_one

theorem land_alpha : Lands (fun a => (w.v a).1) w.e.l univ :=
  w.lands.map (f := Prod.fst) (fun _ _ => continuousAt_fst) (fun _ _ => trivial)

/-! ## Left inverse -/

def U (a : w.e.β) : Alpha →L[ℝ] D.Z := Linear.col (w.F a)

def left (a : w.e.β) : D.Z →L[ℝ] Alpha := Linear.pinv (w.U a)

def gram (a : w.e.β) := Linear.gram (Linear.mat (w.U a))

private theorem cal_exists :
    ∃ W, w.P.Calibration (ray D) W :=
  w.raw.calibration _ (mem D)

-- Only for the estimates, not used in the algorithm.
private def W (a : w.e.β) : Alpha →L[ℝ] D.Z := w.cal_exists.choose (w.e.i a)

theorem delta_est {x : w.e.β → Alpha} (hx : Lands x w.e.l univ) :
    AEst w.e.l x 1 w.delta 1 :=
  w.loc w.cal_exists.choose_spec.delta hx

private theorem linearize {x : w.e.β → Alpha} (hx : Lands x w.e.l univ) :
    AEst w.e.l x 1 (fun a b => w.F a b - w.W a b) (w.pow (k.A * (-0.00128))) :=
  (w.loc w.cal_exists.choose_spec.linearize hx).mono
    ((isBigO_refl ..).congr_right (w.X _))

private theorem compare :
    (fun a => w.U a - w.W a) =O[w.e.l] w.pow (k.A * (-0.00128)) :=
  Linear.col_bound (fun _ =>
    (w.linearize (Lands.of_tendsto tendsto_const_nhds (mem_univ _))).isBigO)

theorem left_est :
    w.left =O[w.e.l] w.pow (k.A * 0.00103) ∧
    (∀ᶠ a in w.e.l, ∀ b, w.left a (w.U a b) = b) ∧
    (∀ᶠ a in w.e.l, (w.gram a).IsInvertible) ∧
    (fun a => (w.gram a).inverse) =O[w.e.l] w.pow 1 := by
  let t := w.pow (k.A * 0.00103)
  have small : (fun a => t a * ‖w.U a - w.W a‖) =o[w.e.l] (fun _ => (1 : ℝ)) :=
    (((isBigO_refl t _).mul w.compare.norm_left).trans (w.mul le_rfl)).trans_isLittleO
      (w.tiny (by est [show 0 < k.A from k.lo_pos _]))
  obtain ⟨c, d, h⟩ := Linear.pinv_ok (E := Alpha) (F := D.Z)
  have ok : ∀ᶠ a in w.e.l,
      (w.gram a).IsInvertible ∧ ‖(w.gram a).inverse‖ ≤ c * ‖t a ^ 2‖ ∧
      ‖w.left a‖ ≤ d * ‖t a‖ ∧ ∀ b, w.left a (w.U a b) = b := by
    filter_upwards [small.bound (show 0 < (1 : ℝ) / 2 by norm_num),
      w.e.tends.eventually w.cal_exists.choose_spec.lower] with a hs low
    have nt : 0 ≤ t a := (w.pow_pos _ _).le
    rw [Real.norm_of_nonneg (mul_nonneg nt (norm_nonneg _)), norm_one, mul_one] at hs
    rw [Real.norm_of_nonneg nt, Real.norm_of_nonneg (sq_nonneg _)]
    exact h _ _ _ nt (fun x => by rw [show t a = _ from (w.X _ a).symm]; exact low x) hs
  refine ⟨IsBigO.of_bound d (ok.mono fun _ h => h.2.2.1), ok.mono (fun _ h => h.2.2.2),
    ok.mono (fun _ h => h.1), ?_⟩

  apply (IsBigO.of_bound (g := fun a => t a ^ 2) c (ok.mono fun _ h => h.2.1)).trans
  simp only [t, sq]
  exact w.mul (by est [w.early.small])

def residual (a : w.e.β) (x : Alpha) := x - w.left a (w.F a x)

theorem gain {x : w.e.β → Alpha} (hx : Lands x w.e.l univ) :
    AEst w.e.l x 1 w.residual (w.pow (-0.00025 * k.A)) := by
  have pos : ∀ᶠ _ in w.e.l, 0 < (1 : ℝ) := .of_forall fun _ => one_pos
  have compare' : AEst w.e.l x 1 (fun a b => (w.U a - w.W a) b)
      (w.pow (k.A * (-0.00128))) := by
    simpa only [mul_one] using!
      (AEst.const pos w.compare).clm_apply (AEst.id pos hx.isBigO_one)
  apply (((AEst.const pos w.left_est.1).clm_apply (compare'.sub (w.linearize hx))).mono
    (w.mul (by est))).congr
  filter_upwards [tendsto_fst_near.eventually w.left_est.2.1] with z hz
  rw [sub_apply, sub_sub_sub_cancel_right, map_sub, hz, residual]

/-! ## Calibration iteration -/

/-- Calibration iteration. We aim to match the vector readings with the
dummy-data model after applying `left`. -/
def calib (a : w.e.β) (y : Readings D) : ℕ → Alpha
  | 0 => 0
  | n + 1 => w.residual a (calib a y n) + w.left a (vector y)

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem compose_error {x : w.e.β → E} {f : w.e.β → F → G} {a b : w.e.β → E → F}
    {v : w.e.β → ℝ} {p : ℝ}
    (hf : AEst w.e.l (fun i => b i (x i)) 1 f v)
    (hb : AEst w.e.l x 1 b 1)
    (he : AEst w.e.l x 1 (fun i y => a i y - b i y) (w.pow p)) (hp : p < 0) :
    AEst w.e.l x 1 (fun i y => f i (a i y) - f i (b i y)) (fun i => v i * w.pow p i) := by
  simpa only [Pi.one_apply, div_one] using hf.mov.comp_sub hb.mov he (w.tiny hp)

end

theorem noise_est :
    AEst w.e.l w.center 1 (fun a x =>
      w.left a (vector (w.noisy a x) - w.F a x.1.1)) (w.pow (-2.5)) := by
  have add : AEst w.e.l w.center 1 (fun a x =>
      vector (w.pow (-(D.maxMoment + 5)) a • x.2)) (w.pow (-2.9)) :=
    (((AEst.const w.center_est.pos (isBigO_refl _ _)).smul w.center_est.snd).clm vector).mono <| by
      simp only [Pi.one_apply, mul_one]
      exact w.mono (by est)
  have obs : AEst w.e.l w.center 1 (fun a x =>
      vector (w.Y a x.1) - w.F a x.1.1) (w.pow (-2.9)) :=
    w.center_est.fst.post <| w.loc w.cal_exists.choose_spec.vector w.lands
  refine (((AEst.const obs.pos w.left_est.1).clm_apply (obs.add add)).mono
    (w.mul (by est [w.early.small]))).congr (.of_forall fun z => ?_)
  rw [noisy, map_add, add_sub_right_comm]

theorem calib_est (n : ℕ) :
    AEst w.e.l w.center 1 (fun a x => w.calib a (w.noisy a x) n - x.1.1)
      (w.pow (max (-2.5) ((-0.00025 * k.A) * n))) := by
  have hn : -0.00025 * k.A < 0 := mul_neg_of_neg_of_pos (by norm_num) (k.lo_pos _)
  induction n with
  | zero =>
    simp only [calib, zero_sub, Nat.cast_zero, mul_zero,
      max_eq_right (by norm_num : (-2.5 : ℝ) ≤ 0)]
    rw [w.zero]
    exact w.center_est.fst.fst.neg
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    have diff : AEst w.e.l w.center 1
        (fun a x => w.residual a (w.calib a (w.noisy a x) n) - w.residual a x.1.1)
        (w.pow (max (-2.5) ((-0.00025 * k.A) * n + (-0.00025 * k.A)))) := by
      by_cases hz : n = 0
      · subst n
        simp only [calib, Nat.cast_zero, mul_zero, zero_add]
        have err := w.center_est.fst.fst.post (w.gain w.land_alpha)
        exact (((AEst.zero (w := 1) err.pos).post
          (w.gain (Lands.of_tendsto tendsto_const_nhds (mem_univ _)))).sub err).mono
            (w.mono (le_max_right ..))
      · exact (w.compose_error (b := fun _ x => x.1.1) (a := fun a x => w.calib a (w.noisy a x) n)
            (w.gain w.land_alpha) w.center_est.fst.fst ih
            (max_lt (by norm_num) (mul_neg_of_neg_of_pos hn (by positivity)))).mono
              (w.mul (by est [hn]))

    refine (diff.add (w.noise_est.mono (w.mono (le_max_left ..)))).congr
      (.of_forall fun z => ?_)
    rw [calib, map_sub]
    generalize w.residual z.1 (w.calib ..) = u
    rw [residual, ← add_sub_assoc, sub_sub_eq_add_sub]
    abel

theorem calib_bdd (n : ℕ) :
    AEst w.e.l w.center 1 (fun a x => w.calib a (w.noisy a x) n) 1 := by
  have hn : -0.00025 * k.A ≤ 0 :=
    (mul_neg_of_neg_of_pos (by norm_num) (k.lo_pos _)).le
  exact w.center_est.fst.fst.sub_in ((w.calib_est n).mono (w.unit
    (max_le (by norm_num) (mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg _)))))

def calibCount (k : Knobs) := ⌈2.5 / (0.00025 * k.A)⌉₊

def alpha (a : w.e.β) (y : Readings D) :=
  w.calib a y (calibCount k)

theorem alpha_est :
    AEst w.e.l w.center 1 (fun a x => w.alpha a (w.noisy a x) - x.1.1)
      (w.pow (-2.5)) := by
  apply (w.calib_est _).mono
  refine w.mono (max_le le_rfl ?_)
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact (div_le_iff₀' (mul_pos (by norm_num) (k.lo_pos _))).mp (Nat.le_ceil _)

/-! ## Obtaining the moments -/

/-- One filtered measurement at the estimated parameters. -/
def measure (m ℓ : ℕ) (a : w.e.β) (b : Alpha) (y : Readings D) : ℂ :=
  w.L a ^ (m + 1 + ℓ) • filtered m ℓ (w.delta a b) y

/-- Estimate the coefficient using dummy data. -/
def denom (m ℓ : ℕ) (a : w.e.β) (y : Readings D) : ℂ :=
  let b := w.alpha a y
  w.measure m ℓ a b (w.Y a (b, (ray D))) * ((ray D).readout m ℓ)⁻¹

def moment (m ℓ : ℕ) (a : w.e.β) (y : Readings D) : ℂ :=
  w.measure m ℓ a (w.alpha a y) y / w.denom m ℓ a y

def recovered (a : w.e.β) (y : Readings D) : Prony.Data D.p :=
  (fun j => w.moment (2 + j) 0 a y, fun j => w.moment (2 + j) 1 a y,
   fun j => if D.d = 3 then w.moment (2 + j) 2 a y else 0)

abbrev Est {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  AEst (F := F) w.e.l w.center 1

abbrev whole := near w.e.l w.center 1

theorem fixed {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    w.Est (fun _ _ => c) 1 :=
  .const w.center_est.pos (.of_bound ‖c‖ (.of_forall fun _ => by simp))

private theorem times {a b : w.e.β → Domain D → ℂ} {t : w.e.β → ℝ}
    (ha : w.Est a t) (hb : w.Est b 1) :
    w.Est (fun j x => a j x * b j x) t := by
  simpa only [Pi.one_apply, mul_one] using ha.mul hb

-- Perturbative division: a small additive error in estimating
-- an unknown coefficient whose inverse is of controlled growth.
private theorem denom_rule {d c : w.e.β → Domain D → ℂ}
    (diff : w.Est (fun a x => d a x - c a x) (w.pow (-0.9)))
    (inv : w.Est (fun a x => (c a x)⁻¹) (w.pow 0.01))
    (nz : ∀ᶠ z in w.whole, c z.1 z.2 ≠ 0) :
    w.Est (fun a x => (d a x)⁻¹) (w.pow 0.01) ∧
      ∀ᶠ z in w.whole, d z.1 z.2 ≠ 0 := by
  let r a x := d a x * (c a x)⁻¹
  have small : w.Est (fun a x => r a x - 1) (w.pow (-0.89)) := by
    refine ((diff.mul inv).mono (w.mul (by est))).congr ?_
    filter_upwards [nz] with z hz
    rw [sub_mul, mul_inv_cancel₀ hz]
  have est : w.Est r 1 :=
    (w.fixed 1).sub_in (small.mono (w.unit (by norm_num)))
  have near : Tendsto (fun z => r z.1 z.2) w.whole (𝓝 1) :=
    tendsto_sub_nhds_zero_iff.mp <| (isLittleO_one_iff ℝ).mp <|
      small.near.isBigO.trans_isLittleO ((w.tiny (by norm_num)).comp_tendsto tendsto_fst_near)
  have ri := est.post <| AEst.fixed (analyticAt_inv one_ne_zero)
    (near.comp (tendsto_center_near w.center_est.pos))
  refine ⟨(w.times inv ri).congr ?_, (near.eventually_ne one_ne_zero).mono
    (fun _ hr => left_ne_zero_of_mul hr)⟩
  filter_upwards [nz] with z hz
  unfold r
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_left₀ hz]

private theorem filtered_noise (m ℓ : ℕ)
    {y z : w.e.β → Domain D → Readings D} {d : w.e.β → Domain D → ℝ} {t : w.e.β → ℝ}
    (hd : w.Est d 1)
    (h : w.Est (fun a x => y a x - z a x) t) :
    w.Est (fun a x => filtered m ℓ (d a x) (y a x) - filtered m ℓ (d a x) (z a x)) t := by
  unfold filtered project
  generalize polar m ℓ = l
  -- Induct through each polar factor.
  generalize (0 : ℕ) = j
  induction l using List.reverseRecOn generalizing j with
  | nil =>
    simp only [List.foldl_nil, signal]
    split
    · rename_i hj
      refine (((h.apply (.inr ⟨j, hj⟩)).sub (h.apply (.inl D.firstAxis))).clm
        Complex.ofRealCLM).congr (.of_forall fun _ => ?_)
      simp only [Pi.sub_apply, map_sub]
      exact sub_sub_sub_comm ..
    · simp only [sub_self]
      exact .zero h.pos
  | append_singleton l b ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have factor := w.times (w.fixed (Complex.I * b)) (hd.clm Complex.ofRealCLM)
    refine ((ih (j + 1)).sub (w.times (ih j) factor)).congr (.of_forall fun _ => ?_)
    simp only [shift]
    rw [sub_sub_sub_comm, ← mul_sub, mul_comm]
    rfl

private theorem est_nat (n : ℕ) :
    w.Est (fun a _ => w.L a ^ n) (w.pow n) :=
  .const w.center_est.pos ((isBigO_refl ..).congr_right fun _ => (Real.rpow_natCast ..).symm)

private abbrev ahat (a : w.e.β) (x : Domain D) :=
  w.alpha a (w.noisy a x)

private theorem ahat_est : w.Est w.ahat 1 :=
  w.calib_bdd _

private theorem ahat_lands : Lands (fun a => w.ahat a (w.center a)) w.e.l univ :=
  Lands.of_bound w.ahat_est.isBigO

variable {m ℓ : ℕ} {c : w.ι → Alpha → ℂ}

/-- Evaluate a polar numerator on any reading from nearby internal
parameters (the true parameters, or the calibrated ones for dummy data). -/
private theorem measure_est (hc : w.P.PolarEstimate (ray D) m ℓ c)
    {V : w.e.β → Domain D → D.CF}
    (hv : w.Est V 1) (hv' : Lands (fun a => V a (w.center a)) w.e.l D.dataDom)
    (he : w.Est (fun a x => w.ahat a x - (V a x).1) (w.pow (-2.5))) :
    w.Est (fun a x => w.measure m ℓ a (w.ahat a x) (w.Y a (V a x)) -
      c (w.e.i a) (V a x).1 * (V a x).scene.readout m ℓ) (w.pow (-0.9)) := by
  -- The Raw estimate allows yaw error L⁻² times a bounded parameter.
  let t a x := w.L a ^ (2 : ℕ) * (w.delta a (w.ahat a x) - w.delta a (V a x).1)
  have ht : w.Est t 1 := by
    have diff := w.compose_error (a := w.ahat)
      (w.delta_est (Lands.of_bound hv.fst.isBigO)) hv.fst he (by norm_num)
    simp only [Pi.one_apply, one_mul] at diff
    exact ((w.est_nat 2).mul diff).mono
      ((w.mul le_rfl).trans (w.unit (by norm_num)))
  refine ((hv.prodMk ht).post (w.loc hc.signal
    (hv'.prodMk (Lands.of_bound ht.isBigO)))).congr (.of_forall fun z => ?_)
  have nz : w.L z.1 ^ (2 : ℕ) ≠ 0 := pow_ne_zero _ (scaleL.pos _).ne'
  dsimp only [t]
  rw [inv_mul_cancel_left₀ nz, add_sub_cancel]
  rfl

private theorem numerator_est (hc : w.P.PolarEstimate (ray D) m ℓ c)
    (hm : m ≤ D.maxMoment) (hℓ : ℓ ≤ 2) :
    w.Est (fun a x => w.measure m ℓ a (w.ahat a x) (w.noisy a x) -
      c (w.e.i a) x.1.1 * x.1.scene.readout m ℓ) (w.pow (-0.9)) := by
  have hd := w.ahat_est.post (w.delta_est w.ahat_lands)
  have noise : w.Est (fun a x => w.noisy a x - w.Y a x.1) (w.pow (-(D.maxMoment + 5))) := by
    simpa only [noisy, add_sub_cancel_left, Pi.one_apply, mul_one] using
      (AEst.const hd.pos (isBigO_refl (w.pow (-(D.maxMoment + 5))) _)).smul w.center_est.snd
  have diff := ((w.est_nat (m + 1 + ℓ)).smul
      (w.filtered_noise m ℓ hd (y := w.noisy) (z := fun a x => w.Y a x.1) noise)).mono
    (w.mul (r := -0.9) (by
      push_cast
      have hm' := (Nat.cast_le (α := ℝ)).mpr hm
      have hℓ' : (ℓ : ℝ) ≤ 2 := by exact_mod_cast hℓ
      est [hm', hℓ']))
  refine (diff.add (w.measure_est hc w.center_est.fst w.lands w.alpha_est)).congr
    (.of_forall fun _ => ?_)
  rw [smul_sub, measure, measure, ← add_sub_assoc, sub_add_cancel]

private theorem denom_diff (hc : w.P.PolarEstimate (ray D) m ℓ c)
    (hn : (ray D).readout m ℓ ≠ 0) :
    w.Est (fun a x => w.denom m ℓ a (w.noisy a x) - c (w.e.i a) x.1.1)
      (w.pow (-0.9)) := by
  have diff := (w.compose_error (f := fun a => c (w.e.i a)) (a := w.ahat)
    (b := fun _ x => x.1.1) (w.loc hc.coeff w.land_alpha)
    w.center_est.fst.fst w.alpha_est (by norm_num)).mono
      (w.mul (r := -0.9) (p := 0.01) (by norm_num))
  have emp := w.times (w.measure_est hc (V := fun a x => (w.ahat a x, (ray D)))
    (w.ahat_est.prodMk (w.fixed _))
    (w.ahat_lands.map (f := fun a => (a, (ray D)))
      (fun _ _ => continuousAt_id.prodMk_nhds continuousAt_const)
      (fun _ _ => mem D))
    (by simp only [sub_self]; exact .zero w.center_est.pos)) (w.fixed ((ray D).readout m ℓ)⁻¹)
  refine (emp.add diff).congr (.of_forall fun z => ?_)
  simp only [Dim.CF.scene]
  rw [sub_mul, mul_inv_cancel_right₀ hn, ← add_sub_assoc, sub_add_cancel]
  rfl

structure Used (D : Dim) (m ℓ : ℕ) : Prop where
  lo : 2 ≤ m
  hi : m ≤ D.maxMoment
  depth : m + ℓ ≤ D.maxMoment + 1
  order : ℓ ≤ 2
  spatial : ℓ = 2 → D.d = 3

theorem Used.block₀ (j : Fin (2 * D.p)) : Used D (2 + j) 0 := by
  exact ⟨Nat.le_add_right .., by unfold Dim.maxMoment; omega, by unfold Dim.maxMoment; omega,
    by decide, by intro; contradiction⟩

theorem Used.block₁ (j : Fin (2 * D.p)) : Used D (2 + j) 1 :=
  ⟨(block₀ j).lo, (block₀ j).hi, Nat.succ_le_succ (block₀ j).hi,
    by decide, by intro; contradiction⟩

theorem Used.block₂ (hd : D.d = 3) (j : Fin D.p) : Used D (2 + j) 2 :=
  ⟨Nat.le_add_right .., by unfold Dim.maxMoment; omega, by unfold Dim.maxMoment; omega,
    le_rfl, fun _ => hd⟩

theorem denom_est (h : Used D m ℓ) :
    w.Est (fun a x => (w.denom m ℓ a (w.noisy a x))⁻¹) (w.pow 0.01) ∧
      ∀ᶠ z in w.whole, w.denom m ℓ z.1 (w.noisy z.1 z.2) ≠ 0 := by
  obtain ⟨c, hc⟩ := w.raw.polar _ (mem D) m ℓ h.lo h.hi h.order h.depth
  apply w.denom_rule (c := fun a x => c (w.e.i a) x.1.1)
    (w.denom_diff hc ((calibration D).2 m ℓ h.order h.spatial).1)
    (w.center_est.fst.fst.post (w.loc hc.inv w.land_alpha))
  exact ((Lands.of_bound w.center_est.fst.fst.near.isBigO).tendsto_local
    (w.e.tends.comp tendsto_fst_near)).eventually hc.nz

private theorem moment_est (h : Used D m ℓ)
    (hm : w.Est (fun _ x => x.1.scene.readout m ℓ) 1) :
    w.Est (fun a x => w.moment m ℓ a (w.noisy a x) - x.1.scene.readout m ℓ)
      (w.pow (-0.89)) := by
  obtain ⟨c, hc⟩ := w.raw.polar _ (mem D) m ℓ h.lo h.hi h.order h.depth
  have num := w.numerator_est hc h.hi h.order
  have denom := w.denom_diff hc ((calibration D).2 m ℓ h.order h.spatial).1
  obtain ⟨inv, nz⟩ := w.denom_est h
  refine (((num.sub (w.times denom hm)).mul inv).mono (w.mul (by norm_num))).congr ?_
  filter_upwards [nz] with z nz
  rw [moment, div_eq_mul_inv, sub_mul (w.denom ..), sub_sub_sub_cancel_right, sub_mul,
    mul_comm (w.denom ..), mul_inv_cancel_right₀ nz]

def scenes : Set (Prony.Scene D.p D.d) := Dim.CF.scene '' w.K

theorem scenes_c : IsCompact w.scenes := w.compact.image continuous_snd
theorem scenes_p : ∀ x ∈ w.scenes, Prony.Scene.Positive x := by
  rintro _ ⟨_, h, rfl⟩; exact Prony.Scene.Mem.toPositive (w.sub h)

theorem data_est : w.Est (fun _ x => x.1.scene.data) 1 :=
  w.center_est.fst.snd.post (AEst.fixed_compact w.scenes_c
    (fun x hx => Prony.Scene.analytic (w.scenes_p x hx))
    (Lands.of_mem w.scenes_c
      (w.geom.mono (fun _ h => mem_image_of_mem _ h.1))).tendsto_nhdsSet)

/-- End of filtering: the error in the moments from noisy data is
small (as a function jointly of target and noise, around `center`). -/
theorem recovered_est :
    w.Est (fun a x => w.recovered a (w.noisy a x) - x.1.scene.data) (w.pow (-0.89)) := by
  have pos := w.center_est.pos
  refine (AEst.pi pos (fun j =>
    w.moment_est (Used.block₀ j) (w.data_est.fst.apply j))).prodMk <|
      (AEst.pi pos (fun j =>
        w.moment_est (Used.block₁ j) (w.data_est.snd.fst.apply j))).prodMk ?_
  refine AEst.pi pos (fun j => ?_)
  have hj := w.data_est.snd.snd.apply j
  simp only [Prony.Scene.data, recovered] at hj ⊢
  split
  · rename_i hd
    simp only [ite_eq_left hd] at hj
    exact w.moment_est (Used.block₂ hd j) hj
  · simp only [sub_self]
    exact .zero pos

/-! ## Labeled inversion on a shrinking tube -/

abbrev ρ := w.pow (-0.1)
abbrev margin := w.pow (-1.1 * k.η)
abbrev decode := Prony.decode D.d w.o
abbrev scene (a : w.e.β) := (w.v a).scene
abbrev exactData (a : w.e.β) := (w.scene a).data

theorem stable : ∃ c M, Prony.StableOn w.o w.scenes w.B c M :=
  Prony.decode_stable D.hd _ _ w.scenes_c w.scenes_p _ w.hB

theorem margin_good : ∀ᶠ a in w.e.l, w.margin a ∈ Ioc (0 : ℝ) 1 ∧
    w.scene a ∈ w.scenes ∧ (w.scene a).Margin w.o w.B (w.margin a) := by
  filter_upwards [w.geom] with a ha
  refine ⟨⟨w.pow_pos _ _, ?_⟩, mem_image_of_mem _ ha.1, ha.2.toMargin⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos (scaleL.one_le _)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (k.lo_pos _).le)

theorem cost : w.ρ =o[w.e.l] (fun a => w.margin a ^ 2) := by
  simp only [margin, sq, ← w.add]
  exact w.strict (by est [w.early.angle])

theorem margin_cost {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in w.e.l, w.ρ a ≤ c * w.margin a ^ 2 := by
  filter_upwards [w.cost.bound hc] with a ha
  simpa only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (w.pow_pos _ _).le]
    using ha

theorem decode_est : AEst w.e.l w.exactData w.ρ (fun _ => w.decode) 1 := by
  obtain ⟨c, M, h⟩ := w.stable
  apply AEst.of_bound (m := fun _ => M) (w.positive _) one_pos
    (.of_bound ‖M‖ (.of_forall fun _ => by simp))
  filter_upwards [w.margin_good, w.margin_cost h.pos] with a ha lt
  rw [one_mul]
  exact (h.bound ha.2.1 ha.1 ha.2.2).shrink lt

private theorem decode_left :
    ∀ᶠ z in near w.e.l w.center w.ρ, w.decode (z.2.1.scene.data) = z.2.1.scene := by
  obtain ⟨c, M, h⟩ := w.stable
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [w.margin_good, w.margin_cost h.pos] with a ha lt
  intro x hx
  rw [one_mul, mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hx
  exact h.left ha.2.1 ha.1 ha.2.2 _ (mem_ball.mpr (hx.1.2.trans_le lt))

def rough (a : w.e.β) (y : Readings D) : D.CF :=
  (w.alpha a y, w.decode (w.recovered a y))

def error (a : w.e.β) (x : Domain D) : D.CF :=
  w.rough a (w.noisy a x) - x.1

private theorem data_var :
    AMov w.e.l w.center w.ρ (fun _ x => x.1.scene.data) w.ρ := by
  simpa only [Pi.one_apply, one_mul, div_one] using
    w.data_est.mov.variation (w.positive (-0.1)) (w.unit (by norm_num))

theorem quot (p q : ℝ) (a : w.e.β) :
    w.pow (p - q) a = w.pow p a / w.pow q a :=
  Real.rpow_sub (scaleL.pos _) _ _

/-- Rough decoding: to fit in Prony's safety tube we zoom in to radius ρ.
Then the decoder is bounded with variation on this scale (`decode_est`),
exact on noiseless Prony data (`decode_left`). We compose with the perturbed
Prony data (`recovered_est`), losing up to a factor 1/ρ= L^0.1 on the error. -/
private theorem error_est :
    AEst w.e.l w.center w.ρ w.error (w.pow (-0.79)) := by
  have pos := w.positive (-0.1)
  have bd : w.ρ =O[w.e.l] (fun _ => (1 : ℝ)) := w.unit (by norm_num)
  have ha := (w.alpha_est.shrink pos bd).mono (w.mono (q := -0.79) (by norm_num))
  suffices d : AEst w.e.l w.center w.ρ
      (fun a x => w.decode (w.recovered a (w.noisy a x)) - x.1.scene) (w.pow (-0.79)) from
    ha.prodMk d
  have diff := w.decode_est.mov.comp_sub (x := w.center)
    (a := fun a x => w.recovered a (w.noisy a x))
    (b := fun _ x => x.1.scene.data) w.data_var (w.recovered_est.shrink pos bd)
    (w.strict (by norm_num))
  refine (diff.mono ?_).congr ?_
  · simp only [Pi.one_apply, one_mul, ρ, ← w.quot]
    exact w.mono (by norm_num)
  · filter_upwards [w.decode_left] with z hz
    rw [hz]

/-! ## Safe inputs

We will also compute this inverse by circuits. Track the intermediate
arguments where we use the analytic functions, inverses and decoder.
-/

def Close (q : w.e.β → Domain D) :=
  (fun a => q a - w.center a) =o[w.e.l] w.ρ

def Safe (y : w.e.β → Readings D) :=
  ∃ q, w.Close q ∧ y = fun a => w.noisy a (q a)

variable {w} {q : w.e.β → Domain D} {y : w.e.β → Readings D}

theorem Close.tends (h : w.Close q) :
    Tendsto (fun a => (a, q a)) w.e.l (near w.e.l w.center w.ρ) :=
  tendsto_near (w.positive _) h

theorem Close.unit (h : w.Close q) :
    (fun a => q a - w.center a) =o[w.e.l] (fun _ => (1 : ℝ)) :=
  h.trans_isBigO (w.unit (by norm_num))

theorem Safe.calib (h : w.Safe y) (n : ℕ) :
    Lands (fun a => w.calib a (y a) n) w.e.l univ := by
  obtain ⟨q, hq, rfl⟩ := h
  exact Lands.of_bound ((w.calib_bdd n).move hq.unit).isBigO

theorem Safe.denom (h : w.Safe y) (u : Used D m ℓ) :
    (fun a => (w.denom m ℓ a (y a))⁻¹) =O[w.e.l] w.pow 0.01 ∧
      ∀ᶠ a in w.e.l, w.denom m ℓ a (y a) ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨bd, nz⟩ := w.denom_est u
  exact ⟨(bd.move hq.unit).isBigO,
    (tendsto_near w.center_est.pos hq.unit).eventually nz⟩

theorem Safe.recovered (h : w.Safe y) :
    (fun a => w.recovered a (y a) - w.exactData a) =o[w.e.l] w.ρ := by
  obtain ⟨q, hq, rfl⟩ := h
  have n : _ =o[w.e.l] w.ρ := (w.recovered_est.move hq.unit).isBigO.trans_isLittleO
    (w.strict (by norm_num))
  simpa only [Function.comp_def, sub_add_sub_cancel] using!
    n.add (w.data_var.littleO.comp_tendsto hq.tends)

/-! ## High precision correction

Iteratively undo the error of the rough inverse, rather than approximate
the Jacobian for Newton updates. This gains >0.5 power per step (up to
the noise floor), since the Lipschitz estimate on the error divides the
analytic estimate by the radius.
-/

variable (w)

/-- Correction iteration as in §CI.5. -/
def step : ℕ → w.e.β → D.CF
  | 0 => fun a => w.rough a (w.y a)
  | n + 1 => fun a =>
    step n a + (w.rough a (w.y a) - w.rough a (w.Y a (step n a)))

def jitter (a : w.e.β) :=
  (w.pow (-(D.maxMoment + 5)) a)⁻¹ • (w.y a - w.Y a (w.v a))

def spot (a : w.e.β) : Domain D := (w.v a, w.jitter a)

theorem spot_eq (a : w.e.β) : w.noisy a (w.spot a) = w.y a := by
  simp only [spot, jitter, noisy, smul_inv_smul₀ (w.pow_pos _ _).ne', add_sub_cancel]

def floor := -w.u - 2

theorem floor_lt : w.floor < -2 := by unfold floor; est [w.precision.1]

private theorem jitter_bd : w.jitter =O[w.e.l] w.pow w.floor := by
  have yd : (fun a => w.y a - w.Y a (w.v a)) =O[w.e.l]
      w.pow (-(w.u + D.maxMoment + 7)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [w.close] with a h
    rw [one_mul, Real.norm_of_nonneg (w.pow_pos _ _).le, ← dist_eq_norm]
    exact h
  have p : (fun a => (w.pow (-(D.maxMoment + 5)) a)⁻¹) =O[w.e.l] w.pow (D.maxMoment + 5) := by
    simpa only [pow, Real.rpow_neg (scaleL.pos _).le, inv_inv] using!
      isBigO_refl (w.pow (D.maxMoment + 5)) w.e.l
  exact (p.smul yd).trans (w.mul (by unfold floor; est))

private theorem spot_close : w.Close w.spot := by
  apply IsBigO.trans_isLittleO _ (w.strict (p := w.floor) (by est [w.floor_lt]))
  simp only [spot, center, Prod.mk_sub_mk, sub_self, sub_zero]
  exact (isBigO_zero ..).prod_left w.jitter_bd

theorem safe_bus : w.Safe w.y :=
  ⟨_, w.spot_close, funext fun _ => (w.spot_eq _).symm⟩

def trial (n : ℕ) (a : w.e.β) : Domain D :=
  (w.step n a, 0)

theorem trial_eq (n : ℕ) (a : w.e.β) : w.noisy a (w.trial n a) = w.Y a (w.step n a) := by
  simp only [trial, noisy, smul_zero, add_zero]

def grade (n : ℕ) := max w.floor (-0.5 * (n + 1))

theorem grade_lt (n : ℕ) : w.grade n < -0.1 := by unfold grade; est [w.floor_lt]

private theorem step_error (n : ℕ) :
    (fun a => w.step n a - w.v a) =O[w.e.l] w.pow (w.grade n) := by
  have est := w.error_est.move w.spot_close
  induction n with
  | zero =>
    refine ((est.isBigO.congr_left ?_).trans (w.mono (by unfold grade; norm_num)))
    intro a
    rw [error, spot_eq, step]
    rfl
  | succ n ih =>
    have d : (fun a => w.trial n a - w.spot a) =O[w.e.l] w.pow (w.grade n) :=
      ih.prod_left <| by
        simpa only [trial, spot, zero_sub] using
          (w.jitter_bd.trans (w.mono (q := w.grade n) (le_max_left ..))).neg_left
    have diff := est.mov.comp_sub (x := w.spot)
      (a := fun i _ => w.trial n i) (b := fun i _ => w.spot i)
      (.const est.pos _) (.const est.pos d) (w.strict (w.grade_lt n))
    simp only [ρ, ← w.add, ← w.quot] at diff
    have change (a : w.e.β) :
        -(w.error a (w.trial n a) - w.error a (w.spot a)) = w.step (n + 1) a - w.v a := by
      rw [error, error, trial_eq, spot_eq, step]
      simp only [trial, spot]
      abel
    apply (diff.isBigO.neg_left.congr_left change).trans
    apply w.mono
    unfold grade
    rw [Nat.cast_succ]
    est

private theorem step_near (n : ℕ) :
    (fun a => w.step n a - w.v a) =o[w.e.l] w.ρ :=
  (w.step_error n).trans_isLittleO (w.strict (w.grade_lt n))

theorem step_lands (n : ℕ) : Lands (w.step n) w.e.l D.dataDom :=
  w.lands.offset ((isLittleO_one_iff ℝ).mp
    ((w.step_near n).trans_isBigO (w.unit (by norm_num))))

theorem safe_step (n : ℕ) : w.Safe (fun a => w.Y a (w.step n a)) := by
  refine ⟨w.trial n, ?_, funext fun _ => (w.trial_eq n _).symm⟩
  simp only [Close, trial, center, Prod.mk_sub_mk, sub_self]
  exact (w.step_near n).prod_left (isLittleO_zero ..)

def count (k : Knobs) := ⌈2 * (k.PM + 2)⌉₊

abbrev nb (a : w.e.β) := w.P.nb (w.e.i a)

def final (a : w.e.β) : D.CF × D.CF :=
  let x := w.step (count k) a
  (x, (w.nb a).rawCF x)

def target (a : w.e.β) : D.CF × D.CF :=
  (w.v a, (w.nb a).rawCF (w.v a))

private theorem contraction (s : NBScale D) (h₁ : ‖s.ell‖ ≤ 1) (h₂ : ‖s.ellμ‖ ≤ 1)
    (x y : D.CF) : ‖s.rawCF x - s.rawCF y‖ ≤ ‖x - y‖ := by
  simp only [NBScale.rawCF, NBScale.raw, Prod.mk_sub_mk, add_sub_add_left_eq_sub]
  rw [Prod.norm_def, Prod.norm_def (x - y)]
  apply max_le_max _ le_rfl
  rw [Prod.norm_def, Prod.norm_def (x - y).1]
  simp only [Prod.fst_sub, Prod.snd_sub, ← mul_sub, ← smul_sub, norm_mul, norm_smul]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) h₁)
    (mul_le_of_le_one_left (norm_nonneg _) h₂)

/-- High precision (including both offset and raw data),
with slack to cover subsequent computational errors. -/
theorem accurate :
    (fun a => w.final a - w.target a) =o[w.e.l] w.pow (-(w.u + 1)) := by
  have c : (fun a => w.final a - w.target a) =O[w.e.l]
      (fun a => w.step (count k) a - w.v a) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [
      (w.raw.valid.ell.comp w.e.tends).eventually (closedBall_mem_nhds _ one_pos),
      (w.raw.valid.ellμ.comp w.e.tends).eventually (closedBall_mem_nhds _ one_pos)] with a he hm
    rw [one_mul, Prod.norm_def]
    exact max_le le_rfl (contraction _ (mem_closedBall_zero_iff.mp he)
      (mem_closedBall_zero_iff.mp hm) _ _)
  apply (c.trans (w.step_error _)).trans_isLittleO
  apply w.strict
  unfold grade count floor
  est [w.precision.2, Nat.le_ceil (2 * (k.PM + 2))]

end Test

/-! ## Separation even at infinitesimal distances -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Local control of the rough inverse R around x, radius r. Noise is
-- parameterized as n • j. Include also some slack for large distances.
private structure Local (Y : E → F) (R : F → E) (n r L : ℝ) (x : E) : Prop where
  bound : ‖x‖ ≤ L * r / 2
  small : dist (R (Y x)) x ≤ r / 4
  lip (z : E) (j : F) : dist z x ≤ r → ‖j‖ ≤ r →
    dist (R (Y z + n • j) - z) (R (Y x) - x) ≤ (1 / 4) * max (dist z x) ‖j‖

private theorem compare {Y : E → F} {R : F → E} {n r L : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hL : 1 ≤ L)
    {x y : E} (hx : Local Y R n r L x) (hy : Local Y R n r L y) :
    dist x y ≤ L / n * dist (Y x) (Y y) := by
  -- Cost to make readings identical by perturbing the second.
  let j := n⁻¹ • (Y x - Y y)
  have e : Y y + n • j = Y x := by rw [smul_inv_smul₀ hn.ne', add_sub_cancel]
  have cost : ‖j‖ = dist (Y x) (Y y) / n := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hn.le, dist_eq_norm, inv_mul_eq_div]
  rw [div_mul_eq_mul_div, mul_div_assoc, ← cost]
  rcases le_total r ‖j‖ with h | h
  · est [hx.bound, hy.bound, hL, h]
  -- Geometry: the rough recovery places the two points close.
  have hy' := hy.lip y j (by rw [dist_self]; exact hr.le) h
  rw [e, dist_sub_right, dist_self, max_eq_right (norm_nonneg _)] at hy'
  have close : dist y x ≤ r := by
    apply (dist_triangle4 y (R (Y y)) (R (Y x)) x).trans
    rw [dist_comm y, dist_comm (R (Y y)) (R (Y x))]
    est [hy', hy.small, hx.small, h]
  -- Now apply the contraction.
  have hx' := hx.lip y j close h
  rw [e, dist_sub_left, dist_comm y x] at hx'
  est [hx', hL]

end

namespace Test

variable {k : Knobs} (w : Test D k)

private theorem weak {E : Type} [NormedAddCommGroup E] {f : w.e.β → E}
    {p q c : ℝ} (h : f =O[w.e.l] w.pow p) (lt : p < q) (hc : 0 < c) :
    ∀ᶠ a in w.e.l, ‖f a‖ < c * w.pow q a := by
  filter_upwards [(h.trans_isLittleO (w.strict lt)).bound (half_pos hc)] with a ha
  rw [Real.norm_of_nonneg (w.pow_pos _ _).le] at ha
  exact ha.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hc) (w.pow_pos _ _))

private theorem regular :
    ∀ᶠ a in w.e.l, Local (w.Y a) (w.rough a) (w.pow (-(D.maxMoment + 5)) a)
      (w.pow (-0.2) a) (w.L a) (w.v a) := by
  obtain ⟨d, hd, C, hc, lip⟩ := w.error_est.mov.lip
  have hv : w.v =O[w.e.l] w.pow 0 := by
    rw [w.zero]
    exact w.lands.isBigO_one
  have pos : 0 < (1 : ℝ) / 4 := by norm_num
  filter_upwards [
    w.weak hv (q := 1 + -0.2) (by norm_num) (show 0 < (1 : ℝ) / 2 by norm_num),
    w.weak w.error_est.isBigO (q := -0.2) (by norm_num) pos,
    w.weak (isBigO_refl (w.pow (-0.2)) _) (q := -0.1) (by norm_num) hd,
    w.weak (isBigO_refl (w.pow (-0.79)) _) (q := -0.1) (by norm_num) (div_pos pos hc),
    lip] with a bound err rad small lip
  have e : w.error a (w.center a) = w.rough a (w.Y a (w.v a)) - w.v a := by
    simp only [error, center, noisy, smul_zero, add_zero]
  refine ⟨?_, ?_, fun z j hz hj => ?_⟩
  · rw [w.add, show w.pow 1 a = _ from Real.rpow_one _, one_div_mul_eq_div] at bound
    exact bound.le
  · rw [e, ← dist_eq_norm, one_div_mul_eq_div] at err
    exact err.le
  rw [Real.norm_of_nonneg (w.pow_pos _ _).le] at rad
  have dist_eq : dist (z, j) (w.center a) = max (dist z (w.v a)) ‖j‖ := by
    simp only [center, Prod.dist_eq, dist_zero_right]
  specialize lip (z, j) (by
      rw [mem_ball, dist_eq]
      exact (max_le hz hj).trans_lt rad)
    _ (mem_ball_self (mul_pos hd (w.pow_pos _ _)))
  rw [e, dist_eq] at lip
  apply lip.trans (mul_le_mul_of_nonneg_right ?_ (le_max_of_le_left dist_nonneg))
  apply (div_le_iff₀ (w.pow_pos _ _)).mpr
  rw [div_mul_eq_mul_div] at small
  exact (lt_div_iff₀' hc).mp small |>.le

-- The recovery algorithm, though defined in a test, only uses the
-- problem instance and readings (the labels are fixed).
private theorem rough_eq {a b : w.e.β} (h : w.e.i a = w.e.i b) :
    w.rough a = w.rough b := by
  funext y
  have cal (n) : w.calib a y n = w.calib b y n := by
    induction n with
    | zero => simp only [calib]
    | succ n ih => simp only [calib, ih, residual, left, U, F, h]
  simp only [rough, recovered, moment, measure, denom, alpha, cal, L, delta, Y, h]

end Test

variable {ι : Type} {k : Knobs} {C : Ctx ι}

/-- Separation with power loss. -/
theorem separates (hk : Early D k) {P : Problem D k C} (raw : P.Raw)
    {K : Set D.CF} (compact : IsCompact K) (sub : K ⊆ D.dataDom)
    {B : ℝ} (hB : 1 ≤ B) (o : D.Order) :
    ∀ᶠ i in C.l,
      let L := scaleL (C.n i)
      let S := {x ∈ K | x.Geometry B (L ^ (-1.1 * k.η)) o}
      ∀ x ∈ S, ∀ y ∈ S,
        dist x y ≤ L ^ ((D.maxMoment : ℝ) + 6) * dist (P.Y i x) (P.Y i y) := by
  let S i := {x ∈ K | x.Geometry B (scaleL (C.n i) ^ (-1.1 * k.η)) o}
  let t := C.pull (fun a : Σ i, S i => a.1)
  let w : Test D k := ⟨hk, ι, C, P, raw, K, compact, sub, B, hB, o,
    ⟨(Σ i, S i), Sigma.fst, t.l, t.inp, t.small, tendsto_comap, Runs.inp (C := t)⟩,
    fun a => a.2, fun a => P.Y a.1 a.2,
    k.PM, ⟨k.hi_pos _, le_rfl⟩,
    .of_forall fun a => a.2.property, .of_forall fun a => by
      rw [dist_self]
      exact (Real.rpow_pos_of_pos (scaleL.pos _) _).le⟩
  have reg := (eventually_comap (f := w.e.i) (l := C.l)).mp w.regular
  filter_upwards [reg] with i hi
  intro L _ x hx y hy
  let a : w.e.β := ⟨i, x, hx⟩
  let b : w.e.β := ⟨i, y, hy⟩
  have lb := hi b rfl
  rw [w.rough_eq (show w.e.i b = w.e.i a from rfl)] at lb
  have loss : L ^ ((D.maxMoment : ℝ) + 6) = L / w.pow (-(D.maxMoment + 5)) a := by
    rw [show (D.maxMoment : ℝ) + 6 = 1 - -(D.maxMoment + 5) by ring,
      Real.rpow_sub (scaleL.pos _), Real.rpow_one]
    rfl
  rw [loss]
  exact compare (w.pow_pos _ _) (w.pow_pos _ _) (scaleL.one_le _) (hi a rfl) lb

end OAI.MathematicalPhysics.NewtonianGravity.Three.CI.Decode
