module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RSky
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Order of contact with flat development

At dilation scale d the curvature is d⁴ times smooth, by the curvature
shape and smoothness through the vertex. The radial curvature equation
then gives the same order for the connection difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open Cartan Filter Set News G
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

namespace Contact
open SmoothBranching.Extensions NP.Extensions

abbrev Pair := ℝ × V 4
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Axis (f : Pair → E) := ∀ x, ContDiffAt ℝ ∞ f (0, x)

/-- Supply a smooth quotient away from d=0, extending across d=0. -/
def Divides (k : ℕ) (f : Pair → E) :=
  ∃ g : Pair → E, Axis g ∧ ∀ x, ∀ᶠ p : Pair in 𝓝 (0, x), p.1 ≠ 0 → f p = p.1 ^ k • g p

variable {f : Pair → E}

open Dilate renaming slope → step

lemma step_axis (h : Axis f) : Axis (step f) := fun x => Dilate.slope_cd (h x)

lemma step_eq [CompleteSpace E] (h : Axis f) (z : ∀ x, f (0, x) = 0) x :
    ∀ᶠp : Pair in 𝓝 (0, x), f p = p.1 • step f p := by
  filter_upwards [Dilate.ev_slope (h x)] with p e
  rw [e, z, sub_zero]

abbrev M := Mat 6 6

def radial (f : Pair → E) (p : Pair) := fderiv ℝ f p (0, p.2)

lemma vanish (Y : Pair → M) (B : Pair → Fiber) (ys : Axis Y) (bs : Axis B)
    (eq : ∀ x, Y (0, x) + radial Y (0, x) =
      Y (0, x) * evalOne (B (0, x)) x - evalOne (B (0, x)) x * Y (0, x))
    (x : V 4) : Y (0, x) = 0 := by
  let path (t : ℝ) : Pair := (0, t • x)
  have cp : ContDiff ℝ ∞ path := contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  let a (t : ℝ) := evalOne (B (path t)) x
  have ca : ContinuousOn a univ := fun t _ =>
    (cd_evalOne ((bs _).comp (f := path) t cp.contDiffAt) (contDiffAt_const (c := x))).continuousAt.continuousWithinAt
  let R : M→L[ℝ]M→L[ℝ]M := matrixMulB.flip
  let L : M→L[ℝ]M→L[ℝ]M := R - matrixMulB
  have h t : HasDerivAt (fun t => t • Y (path t)) (L (a t) (t • Y (path t))) t := by
    have d : HasDerivAt path (0, x) t := (hasDerivAt_const t (0 : ℝ)).prodMk
      (by simpa only [one_smul] using (hasDerivAt_id' t).smul_const x)
    have v := ((ys (t • x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ d
    refine ((hasDerivAt_id' t).smul v).congr_deriv ?_

    rw [one_smul, add_comm, ← map_smul, show t • ((0, x) : Pair) = (0, t • x) by simp]
    change Y (0, t • x) + radial Y (0, t • x) =
      (t • Y (0, t • x)) * a t - a t * (t • Y (0, t • x))
    rw [eq, evalOne_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
  have e := unique_homogeneous_ode (δ := fun _ => 0) isPreconnected_univ (L.continuous.comp_continuousOn ca)
    (fun t _ => (h t).hasDerivWithinAt)
    (fun t _ => by rw [map_zero]; exact (hasDerivAt_const _ _).hasDerivWithinAt)
    (mem_univ 0) (zero_smul ..) (mem_univ 1)
  simpa [path] using e

def op (B : Pair → Fiber) (Y : Pair → M) (p : Pair) :=
  Y p + radial Y p + evalOne (B p) p.2 * Y p - Y p * evalOne (B p) p.2

lemma op_axis {B Y} (ys : Axis Y) (bs : Axis B) : Axis (op B Y) := by
  intro x
  have r : ContDiffAt ℝ ∞ (radial Y) (0, x) :=
    ((ys x).fderiv_right (by decide)).clm_apply (contDiffAt_const.prodMk contDiffAt_snd)
  have e := cd_evalOne (bs x) contDiffAt_snd
  exact (((ys x).add r).add (e.matrix_mul (ys x))).sub ((ys x).matrix_mul e)

lemma op_factor {Y : Pair → M} (ys : Axis Y) (z : ∀ x, Y (0, x) = 0) (B) (x) :
    ∀ᶠ p : Pair in 𝓝 (0, x), op B Y p = p.1 • op B (step Y) p := by
  have c := ((step_axis ys x).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)).eventually (by decide)
  filter_upwards [c, (step_eq ys z x).eventually_nhds] with p cp e
  have d := cp.differentiableAt (by decide)
  have r : radial Y p = p.1 • radial (step Y) p := by
    rw [radial, Filter.EventuallyEq.fderiv_eq e,
      (hasFDerivAt_fst.fun_smul d.hasFDerivAt).fderiv]
    simp [radial]
  rw [op, r, e.self_of_nhds, op, smul_sub, smul_add, smul_add, mul_smul_comm, smul_mul_assoc]

lemma zero {k} (h : Axis f) (q : Divides (k + 1) f) (x) : f (0, x) = 0 := by
  obtain ⟨g, c, e⟩ := q
  have a : Tendsto (fun d => (d, x)) (𝓝[>] (0 : ℝ)) (𝓝 (0, x)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have b : ContinuousAt (fun p : Pair => p.1 ^ (k + 1) • g p) (0, x) :=
    (continuousAt_fst.pow _).smul (c x).continuousAt
  have m := (h x).continuousAt.tendsto.comp a
  have n := b.tendsto.comp a
  rw [zero_pow (Nat.succ_ne_zero _), zero_smul] at n
  refine tendsto_nhds_unique (m.congr' ?_) n
  filter_upwards [a.eventually (e x), self_mem_nhdsWithin] with d h (hd : 0 < d) using h hd.ne'

lemma factor {B Y} (ys : Axis Y) (bs : Axis B)
    {k} (h : Divides k (op B Y)) : Divides k Y := by
  induction k generalizing Y with
  | zero => exact ⟨_, ys, fun _ => .of_forall fun _ _ => by rw [pow_zero, one_smul]⟩
  | succ k ih =>
    have z := vanish Y B ys bs (fun x => by
      have e := zero (op_axis ys bs) h x
      rwa [op, sub_eq_zero, ← eq_sub_iff_add_eq] at e)
    obtain ⟨g, c, e⟩ := h
    obtain ⟨u, cu, eu⟩ := ih (step_axis ys) ⟨_, c, fun x => by

      filter_upwards [op_factor ys z B x, e x] with p m n dne
      apply smul_right_injective _ dne
      dsimp
      rw [← m, n dne, pow_succ', smul_smul]⟩
    exact ⟨_, cu, fun x => by
      filter_upwards [step_eq ys z x, eu x] with p m n dne
      rw [m, n dne, pow_succ', smul_smul]⟩

variable {k : ℕ}

lemma Divides.congr {h : Pair → E} (hf : Divides k f)
    (e : ∀ x, ∀ᶠp : Pair in 𝓝 (0, x), p.1 ≠ 0 → f p = h p) : Divides k h :=
  let ⟨_, c, a⟩ := hf
  ⟨_, c, fun x => ((e x).and (a x)).mono fun _ m n => (m.1 n).symm.trans (m.2 n)⟩

lemma divides_pi {ι : Type} [Fintype ι] {f : Pair → ι → E}
    (h : ∀ i, Divides k (fun p => f p i)) : Divides k f := by
  choose g c e using h
  refine ⟨fun p i => g i p, fun x => contDiffAt_pi.mpr fun i => c i x, fun x => ?_⟩
  exact (eventually_all.mpr fun i => e i x).mono fun p h n => funext fun i => h i n

def dilate (p : Pair) : V 4 := p.1 • p.2
lemma dilate_zero (x) : dilate (0, x) = 0 := zero_smul _ _
lemma dilate_axis : Axis dilate := fun _ => contDiffAt_fst.smul contDiffAt_snd
lemma dilate_near (x) : Tendsto dilate (𝓝 (0, x)) (𝓝 0) :=
  dilate_zero x ▸ (dilate_axis x).continuousAt

lemma axis_dilate {g : V 4 → E} (c : ContDiffAt ℝ ∞ g 0) : Axis (g ∘ dilate) :=
  fun x => (show ContDiffAt ℝ ∞ g (dilate (0, x)) by rwa [dilate_zero]).comp _ (dilate_axis _)

lemma derivative_zero {f : V 4 → ℝ} (c : DifferentiableAt ℝ f 0)
    (z : ∀ x ∈ scri, f x = 0) : fderiv ℝ f 0 = 0 := by
  have e n (hn : rad n = 1) : fderiv ℝ f 0 (tx 1 n) = 0 := by
    have d : HasDerivAt (fun t : ℝ => t • tx 1 n) (tx 1 n) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (tx 1 n)
    have l := (c.hasFDerivAt.comp_hasDerivAt_of_eq _ d
      (zero_smul ..).symm).tendsto_slope_zero_right
    simp only [Function.comp_apply, zero_add, zero_smul, z _ Face.apex, sub_zero] at l
    refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num [topTime] : 0 < topTime)] with t ht
    rw [← tx_smul, mul_one, z _ (Face.along ht hn).mem, smul_zero]
  have both i : pd 0 f 0 = 0 ∧ pd (Fin.succ i) f 0 = 0 := by
    let n : V 3 := Pi.single i 1
    have a : rad n = 1 := rad_eq_one.mpr (by simp [n])
    have k := e n a
    have m := e (-n) (by rwa [rad_neg])
    rw [show tx 1 n = tx 1 0 + tx 0 n by rw [← tx_add]; simp, map_add,
      tx_single_zero, tx_single_succ] at k

    rw [show tx 1 (-n) = tx 1 0 - tx 0 n by rw [← tx_sub]; simp, map_sub,
      tx_single_zero, tx_single_succ] at m
    unfold pd; constructor <;> linarith only [k, m]
  have pdz (i : Fin 4) : pd i f 0 = 0 := Fin.cases (both 0).1 (fun j => (both j).2) i
  ext v
  rw [fderiv_apply_eq_sum_pd]
  simp [pdz]

lemma curvature_order {f : V 4 → ℝ} (c : ContDiffAt ℝ ∞ f 0) (j : Fin 3)
    (a : f 0 = 0) (b : j = 1 → ∀ x ∈ scri, f x = 0) (z : j = 0 → ∀ᶠx in 𝓝 0, f x = 0) :
    Divides 4 (fun p => p.1 * (p.1 ^ j.val * f (dilate p))) := by
  have cf := axis_dilate c
  have m x := step_eq cf (fun x => by rw [Function.comp_apply, dilate_zero, a]) x
  fin_cases j
  · exact ⟨fun _ => 0, fun _ => contDiffAt_const, fun x =>
      ((dilate_near x).eventually (z rfl)).mono fun _ h _ => by dsimp only; rw [h, mul_zero, mul_zero, smul_zero]⟩
  · have k x : step (f ∘ dilate) (0, x) = 0 := by
      have df := c.differentiableAt (by simp)
      rw [Dilate.slope_zero, fderiv_comp _ _ ((dilate_axis x).differentiableAt (by simp)),
        dilate_zero, derivative_zero df (b rfl)]
      · rfl
      · rwa [dilate_zero]
    refine ⟨_, step_axis (step_axis cf), fun x => ?_⟩
    filter_upwards [m x, step_eq (step_axis cf) k x] with p m n _
    change f (dilate p) = _ at m
    rw [m, n]
    simp only [smul_eq_mul]
    ring
  · refine ⟨_, step_axis cf, fun x => (m x).mono fun p m _ => ?_⟩
    change f (dilate p) = _ at m
    dsimp only
    rw [m]; simp only [smul_eq_mul]; ring

lemma grade_one {u i} (hi : pairGrade i = 1) (e : pair X u = 0) : upper (wedge X u) i = 0 := by
  have d v w : dyad v w * tau = Matrix.vecMulVec v w := by
    rw [dyad, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, transpose_tau,
      Matrix.mulVec_mulVec, tau_mul_tau, Matrix.one_mulVec]
  obtain ⟨⟨j, k⟩, h⟩ := i
  change j < k at h
  have nj : j ≠ 1 := by rintro rfl; simp [pairGrade] at hi
  rw [upper, wedge, sub_mul, d, d, Matrix.sub_apply]
  change X j * u k - u j * X k = 0
  rw [pair_X_left] at e
  by_cases nk : k = 1
  · have : j = 0 := by omega
    rw [this, X_zero, e]; ring
  · simp [X, nj, nk]

lemma grade_zero {m : M} {i} (hi : pairGrade i = 0) (s : skew m) (e : m *ᵥ X = 0) : upper m i = 0 := by
  have a : i.val.1 = 0 := by
    unfold pairGrade at hi
    split_ifs at hi <;> simp_all
  have k : (m * tau) *ᵥ Y₀ = 0 := by
    rw [← Matrix.mulVec_mulVec]
    have r : tau *ᵥ Y₀ = X := by
      rw [tau_mulVec, Y₀_zero, Y₀_one, middle_Y₀, Matrix.mulVec_zero]
      exact slots_ext X_zero.symm X_one.symm (by rw [middle_X, middle, sp_tx, sp_tx])
    rwa [r]
  rw [upper, a, ← Matrix.transpose_apply (m * tau), transpose_mul_tau s, Matrix.neg_apply]
  rw [neg_eq_zero]
  simpa [Y₀] using congrFun k i.val.2

variable {A : Conn} {I : V 4 → V 6} {P : V 4 → Mat 6 6}
variable (g : Developed A I P)

def curvature (A : Conn) (i : Fin 4) (p : Pair) : Fiber :=
  fun j => p.1 • p.1 • boostAdj p.1 (F A (dilate p) j i)

include g in
lemma curvature_divides [GeometryAPI] (kn : ∀ᶠx in 𝓝 0, K A x = 0)
    (i : Fin 4) : Divides 4 (curvature A i) := by
  apply divides_pi
  intro j
  let f (x : V 4) := F A x j i
  have s x (hx : x ∈ g.dom) : skew (f x) :=
    skew_F ((g.par.regular hx).cd.differentiableAt (by simp))
      ((g.par.open'.eventually_mem hx).mono fun _ hy => (g.par.regular hy).good.sk) _ _
  have nb := g.par.open'.eventually_mem (g.mem Face.apex)
  have c : ContDiffAt ℝ ∞ f 0 := contDiffAt_pi.mp
    (contDiffAt_pi.mp (cd_F (g.reg Face.apex).cd) j) i
  have d : Divides 4 (fun p => p.1 • scaleU p.1 (upper (f (dilate p)))) := by
    apply divides_pi
    intro k
    refine curvature_order (contDiffAt_pi.mp (cd_upper c) k) (pairGrade k) ?_ ?_ ?_
    · simp [f, g.F_tip, upper]
    · intro h x hx
      obtain ⟨u, e, m⟩ := g.F_shape hx j i
      rw [show f x = _ from m]; exact grade_one h e
    · intro h
      filter_upwards [nb, kn] with x hx k using grade_zero h (s x hx) (congrFun (congrFun k j) i)

  obtain ⟨u, cu, e⟩ := d
  refine ⟨_, fun x => cd_lower (cu x), fun x => ?_⟩
  filter_upwards [(dilate_near x).eventually nb, e x] with p hp m dne
  rw [← lin_lower.map_smul, ← m dne, lin_lower.map_smul,
    ← upper_boostAdj dne, lower_upper ((skew_boostAdj dne (s _ hp)).smul _)]
  rfl

def dilateA (A : Conn) (p : Pair) : Fiber := regBoostA p.1 (A (dilate p))

lemma radial_dilateA (i : Fin 4) {p : Pair}
    (c : ContDiffAt ℝ ∞ A (dilate p)) (s : ∀ᶠx in 𝓝 (dilate p), ∀ i, skew (A x i)) (h : p.1 ≠ 0) :
    radial (fun p => dilateA A p i) p = boostA p.1 (fderiv ℝ A (dilate p) (dilate p)) i := by
  have cz : ContDiffAt ℝ ∞ dilate p := contDiffAt_fst.smul contDiffAt_snd
  have b : ContDiffAt ℝ ∞ (fun p => dilateA A p i) p :=
    contDiffAt_pi.mp (cd_regBoostA contDiffAt_fst (c.comp p cz)) _
  let path (t : ℝ) : Pair := (p.1, t • p.2)
  have d : HasDerivAt (fun t : ℝ => t • p.2) p.2 1 := by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p.2
  have dp : HasDerivAt path (0, p.2) 1 := (hasDerivAt_const ..).prodMk d
  have e : p = path 1 := by simp [path]
  have dz : HasDerivAt (dilate ∘ path) (dilate p) 1 := d.const_smul p.1
  have ey : dilate p = dilate (path 1) := congrArg dilate e
  have da := (c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ dz ey
  have k := hasDerivAt_pi.mp
    ((lin_boostA p.1).realCLM.hasFDerivAt.comp_hasDerivAt _ da) i
  have v := (b.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ dp e

  exact v.unique (k.congr_of_eventuallyEq ((dz.continuousAt.eventually (ey ▸ s)).mono
    fun _ ht => congrFun (regBoostA_eq h ht) i))

include g

lemma radial_difference (p : Pair) (m : dilate p ∈ g.dom) (h : p.1 ≠ 0) (i : Fin 4) :
    op (dilateA A) (fun p => dilateA (A - pureConn P) p i) p =
      evalOne (curvature A i p) p.2 := by
  let par := g.par
  have c := (par.regular m).cd
  have b := par.pure_cd m
  have e := par.open'.eventually_mem m
  have k := radial_sub (c.differentiableAt (by simp)) (b.differentiableAt (by simp))
    (e.mono fun _ hx => par.pure_radial hx) i
  rw [par.pure_F m] at k
  simp only [Pi.zero_apply, sub_zero] at k
  have s x (hx : x ∈ g.dom) j : skew ((A - pureConn P) x j) :=
    ((par.regular hx).good.sk j).sub (par.pure_skew hx _)
  have v : evalOne (dilateA A p) p.2 = boostAdj p.1 (evalOne (A (dilate p)) (dilate p)) := by
    rw [dilateA, regBoostA_eq h (par.regular m).good.sk]
    simp only [evalOne, boostA, (lin_boostAdj _).map_fsum, (lin_boostAdj _).map_smul,
      dilate, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul, mul_comm]
  rw [op, radial_dilateA (A := A - pureConn P) _ (c.sub b) (e.mono s) h, v, dilateA, regBoostA_eq h (s _ m)]
  dsimp only [boostA]
  rw [← smul_add, ← (lin_boostAdj _).map_add, k]
  rw [(lin_boostAdj _).map_add, (lin_boostAdj _).map_sub, boostAdj_mul h, boostAdj_mul h,
    mul_smul_comm, smul_mul_assoc, ← smul_add, ← smul_sub]
  rw [add_right_comm, sub_add_cancel, add_sub_cancel_right]
  simp only [(lin_boostAdj _).map_fsum, (lin_boostAdj _).map_smul, Finset.smul_sum,
    evalOne, curvature, dilate, Pi.smul_apply, smul_eq_mul, smul_smul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← mul_assoc, mul_comm]

lemma divides [GeometryAPI] (kn : ∀ᶠx in 𝓝 0, K A x = 0) :
    Divides 4 (fun p => boostA p.1 ((A - pureConn P) (dilate p))) := by
  have nb x := (dilate_near x).eventually (g.par.open'.eventually_mem (g.mem Face.apex))
  have ca : Axis (dilateA A) :=
    fun x => cd_regBoostA contDiffAt_fst (axis_dilate (g.reg Face.apex).cd x)
  have c : Axis (dilateA (A - pureConn P)) := fun x => cd_regBoostA contDiffAt_fst (axis_dilate
    ((g.reg Face.apex).cd.sub (g.par.pure_cd (g.mem Face.apex))) x)
  suffices h : Divides 4 (dilateA (A - pureConn P)) from h.congr fun x =>
    (nb x).mono fun p m dne => regBoostA_eq dne (fun i =>
      ((g.par.regular m).good.sk i).sub (g.par.pure_skew m i))
  apply divides_pi
  intro i
  refine factor (fun x => contDiffAt_pi.mp (c x) i) ca ?_
  obtain ⟨u, cu, e⟩ := curvature_divides g kn i
  refine ⟨_, fun x => cd_evalOne (cu x) contDiffAt_snd, fun x => ?_⟩
  filter_upwards [e x, nb x] with p k m dne
  rw [radial_difference g p m dne, k dne]
  simp only [evalOne, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

omit g
open Ultra

lemma jets {d : Hy ℝ} {x : Hy (V 4)} (a : Ev (d ≠ 0)) (b : d≺1) (c : ‖x‖≲1) (h : Divides k f) :
    AllJetAt .base (d ^ k) (fun y => f (d, y)) x := by
  obtain ⟨u, cu, e⟩ := h
  obtain ⟨p, hp⟩ := c.shadowOne_norm
  have dn := near_zero_iff.mpr b
  have j : AllJetAt .base (d ^ k) (fun _ => d ^ k) x :=
    .const (Budget.bound_base.mpr (Bound.refl _).abs)
  have m := j.smul (Dilate.slice_jet (cu p) dn hp)
  simp only [mul_one] at m
  refine m.congr ?_
  filter_upwards [Dilate.ev_slice dn hp (e p), a] with i h nz
  exact h.mono fun _ h => h nz

lemma pds_dilate (f : V 4 → ℝ) (d : ℝ) (l : List (Fin 4)) x
    (c : ContDiffAt ℝ l.length f (d • x)) :
    pds l (fun x => f (d • x)) x = d ^ l.length * pds l f (d • x) := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at c

    let F := pds l f ∘ fun y => d • y
    have k : DifferentiableAt ℝ (fun y => d • y) x := differentiableAt_id.const_smul d
    have e : pds l (fun x => f (d • x))=ᶠ[𝓝 x] fun y => d ^ l.length * F y :=
      (k.continuousAt.eventually
        ((c.of_le (le_self_add)).eventually (by simp))).mono ih
    rw [pds_cons, e.pd_eq, pd_const_mul]
    have b := (c.pds (m := 1) l (by rw [add_comm])).differentiableAt (by decide)
    rw [show pd i F x = _ from pd_comp b k, pd_fun_const_smul,
      show pd i (fun y => y) x = _ from pd_id, map_smul, smul_eq_mul, ← pd,
      List.length_cons, pow_succ, mul_assoc, pds_cons]

lemma pow_strict {d : Hy ℝ} (b : d≺1) (a : Ev (d ≠ 0)) {l k : ℕ} (h : l < k) : d ^ k ≺ d ^ l := by
  have s (i : ℕ) : d ^ (i + 1) ≺ d ^ i := by
    simpa only [pow_succ, mul_one] using
      (Bound.refl (d ^ i)).mul_strict b (a.mono fun h => pow_ne_zero _ h)
  induction k, h using Nat.le_induction with
  | base => exact s _
  | succ i _ ih => exact (s i).trans ih

lemma pds_zero {w : WField} (c : ContDiffAt ℝ ∞ w 0)
    (h : Divides k (fun p => scaleW p.1 (w (dilate p)))) (l : List (Fin 4)) (i : Slot)
    (hl : l.length + (grade i).val < k) : pds l w 0 i = 0 := by
  have e : ∀ᶠ _ : ℝ in 𝓝[>] 0, pds l w 0 i = 0 := by
    apply eventually_iff_near.mpr
    intro d dn
    have a : Ev (d ≠ 0) := (dn.mem self_mem_nhdsWithin).mono fun (h : 0 < _) => h.ne'
    have b := near_zero_iff.mp (dn.mono nhdsWithin_le_nhds)
    let f x := w x i
    have cw : ContDiffAt ℝ l.length w 0 := c.of_le (WithTop.coe_le_coe.mpr le_top)
    have cf : ContDiffAt ℝ l.length f 0 := contDiffAt_pi.mp cw _
    have m := jets (x := 0) a b (by simp; exact Bound.zero) h
    have t := Budget.bound_base.mp ((m.apply i).pds l).val

    change |pds l (fun y => d ^ (grade i).val * f (d • y)) 0| ≲ d ^ k at t
    rw [← pds_apply cw]
    change Ev (pds l f 0 = 0)
    suffices pds l f 0 = 0 from .of_forall this
    by_contra nz
    apply pow_strict b a hl
    refine (((abs_same _).2.trans t).const_mul (pds l f 0)⁻¹).congr
      (.of_forall ?_) (.of_forall rfl)
    intro
    rw [pds_const_mul, pds_dilate f d l 0 (by rwa [smul_zero]), smul_zero,
      ← mul_assoc (_ ^ _), mul_comm (_ ^ _), ← pow_add, mul_comm (_ ^ _), ← mul_assoc,
      inv_mul_cancel₀ nz, one_mul]
  exact e.exists.choose_spec

end Contact

/-! ### Flat comparison data -/

structure Quiet (r : Rig) (P : V 4 → Mat 6 6) : Prop where
  good : r.Good
  dev : Developed r.A0 r.I0 P

namespace Quiet
open Vertex Contact

def star (r : Rig) (P : V 4 → Mat 6 6) : WField := fun x => encode (r.b x) (pureConn P x)

variable {r : Rig} {P : V 4 → Mat 6 6} (q : Quiet r P)
include q

lemma len : Developed.Long P := q.dev.long q.good.sky q.good.stationary

lemma cd_star {x} (hx : x ∈ q.dev.dom) : ContDiffAt ℝ ∞ (star r P) x :=
  cd_encode (cd_coframe (q.dev.par.regular hx).cd) (q.dev.par.pure_cd hx)
    (q.dev.par.regular hx).good.det_coframe

lemma flat [GeometryAPI] [GAPI] :
    ∀ᶠx in 𝓝 (0 : V 4),
      let B := cx r.b (star r P)
      ContDiffAt ℝ ∞ (star r P) x ∧ Regular B ∞ x ∧ F B x = 0 ∧
      (x ∈ scri → e (B x) = e (r.A0 x)) ∧
      ∀ p ∈ cyl, param P p = x → ConfigAt (frame r.A0 P) B (param P) (weight P) (transverse r.A0 P) 0 p := by
  have k {x} (hx : x ∈ q.dev.dom) : cx r.b (star r P) x = pureConn P x :=
    decode_encode (q.dev.par.regular hx).good.det_coframe (q.dev.par.pure_skew hx)
  filter_upwards [q.dev.par.open'.mem_nhds (q.dev.mem Face.apex),
    (q.dev.pure_regular Face.apex).eventually_good.eventually_nhds] with x hx g

  have e : cx r.b (star r P)=ᶠ[𝓝 x] pureConn P :=
    (q.dev.par.open'.eventually_mem hx).mono fun _ => k
  have b := Regular.congr ⟨q.dev.par.pure_cd hx, g⟩ e
  dsimp only
  refine ⟨q.cd_star hx, b, (F_congr e).trans (q.dev.par.pure_F hx),
    fun hs => by rw [k hx, q.dev.pure_e hs], ?_⟩
  rintro p hp rfl
  exact (q.dev.pure_config q.len hp).copy_eq b (k hx)

lemma conn_order [GeometryAPI] :
    Divides 4 (fun p => boostA p.1 ((r.A0 - pureConn P) (dilate p))) :=
  divides q.dev ((q.good.isOpen.eventually_mem (q.good.sub (q.good.lower Face.apex))).mono
    fun _ h => (q.good.normal _ h).1)

lemma order [GeometryAPI] : Divides 4 (fun p => scaleW p.1 ((star r P - r.w0) (dilate p))) := by
  obtain ⟨u, cu, e⟩ := q.conn_order
  have b : Axis (r.b ∘ dilate) := axis_dilate (cd_coframe (q.dev.reg Face.apex).cd)
  refine ⟨_, fun x => (cd_encode (b x) (cu x) ?_).neg, fun x => (e x).mono fun p h n => ?_⟩
  · rw [Function.comp_apply, dilate_zero]; exact (q.dev.reg Face.apex).good.det_coframe
  · dsimp only [star, Rig.w0, Function.comp_apply, Pi.sub_apply, Pi.neg_apply]
    rw [smul_neg, ← (lin_encode _).map_smul, ← h n, encode_boostA n, Pi.sub_apply,
      (lin_encode _).map_sub, ← (lin_scaleW _).map_neg, neg_sub]

lemma tip [GeometryAPI] (l : List (Fin 4)) (i : Slot) (hl : l.length + (grade i).val < 4) :
    pds l (star r P - r.w0) 0 i = 0 := by
  have h := q.dev.reg Face.apex
  exact Contact.pds_zero ((q.cd_star (q.dev.mem Face.apex)).sub
    (cd_encode (cd_coframe h.cd) h.cd h.good.det_coframe)) q.order l i hl

/-! ### Vanishing of news in the stationary end -/

variable [GeometryAPI] [GAPI]
open Developed

lemma silent_end : ∃ t ∈ Ioo 0 topTime, ∀ s ∈ Ioo t topTime, ∀ n ∈ sky,
    Silent r.A0 (put (s, n)) (r.I0 (put (s, n))) := by
  obtain ⟨a, pa, ha, z, w, v, h⟩ := q.good.stationary.1
  let b := tEnd a
  have time R (hR : R ∈ Ioo 0 a) : tEnd R ∈ Ioo 0 topTime := by
    rcases hR with ⟨_, _⟩
    constructor <;> unfold tEnd <;> linarith
  let D := r.h '' Ioo 0 a
  have o : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨R, hR, rfl⟩
    obtain ⟨c, p, _⟩ := h _ hR
    rw [← (c.hasStrictDerivAt (by decide)).map_nhds_eq p.ne']
    exact image_mem_map (isOpen_Ioo.mem_nhds hR)
  have m p (hp : p ∈ cyl) (tp : p 0 ∈ D) :
      MarkAt r.A0 r.g0 r.Ω0 r.I0 z w v p ∧ ShearAt r.g0 z w v 0 p := by
    obtain ⟨R, hR, e⟩ := tp
    obtain ⟨c, k, _, r', s⟩ := (h _ hR).2.2.2 _ hp
    rw [← tx_sp p, ← e]
    refine ⟨q.dev.mark_of_round c ?_ r', s⟩
    rw [k]; exact (Face.along (time R hR) (q.good.sky.1 hp)).mem

  have nb {p : V 4} (tp : p 0 ∈ D) : ∀ᶠp in 𝓝[cyl] p, p ∈ cyl ∧ p 0 ∈ D := eventually_mem_nhdsWithin.and
    (((continuous_apply 0).continuousAt.eventually (o.eventually_mem tp)).filter_mono nhdsWithin_le_nhds)
  have c {p : V 4} (hp : p ∈ cyl) (tp : p 0 ∈ D) :=
    config_of_shear hp ((nb tp).mono fun _ h => (m _ h.1 h.2).1)
      ((nb tp).mono fun _ h => (m _ h.1 h.2).2)
  refine ⟨b, ⟨by dsimp [b, tEnd]; linarith, by dsimp [b, tEnd]; linarith⟩, fun s hs n hn => ?_⟩
  let R := (topTime - s) / 1.4
  have hR : R ∈ Ioo 0 a := by
    have hp : (0 : ℝ) < 1.4 := by norm_num
    refine ⟨div_pos (sub_pos.mpr hs.2) hp, (div_lt_iff₀ hp).mpr ?_⟩
    have e := hs.1
    unfold b tEnd at e
    linarith only [e]
  obtain ⟨χ, hχ, _, _, e⟩ := q.good.sky.2.2
  have hp := tx_mem_cyl (t := r.h R) |>.mpr (hχ hn)
  have tp : r.h R ∈ D := ⟨R, hR, rfl⟩
  have k := GAPI.silent_of_zero hp ((nb (p := tx (r.h R) (χ n)) tp).mono
    fun _ h => (c h.1 h.2).1)
  rw [(c hp tp).2, ((h _ hR).2.2.2 _ (hχ hn)).2.1, e hn,
    show topTime - 1.4 * R = s by unfold R; ring] at k
  exact k

lemma quiet_end : ∃ u : ℝ, ∀ p ∈ cyl, p 0 < u → pd 0 (shear r.A0 P) p = 0 := by
  obtain ⟨t, ht, e⟩ := q.silent_end
  have c : ContinuousOn (fun n => U P (t, n)) sky := fun n hn =>
    ((q.dev.cd_U ht hn).continuousAt.comp (f := fun n => (t, n))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have k : IsCompact sky := isCompact_rad_eq _
  obtain ⟨u, h⟩ := k.bddBelow_image c
  refine ⟨u, GAPI.pd_zero_of_silent isOpen_Iio (fun p hp hpu => ⟨(q.dev.config q.len hp).1, ?_⟩)⟩
  have b := (q.dev.config q.len hp).2
  obtain ⟨s, hs⟩ := q.dev.time_eq q.len hp (p 0)
  have gt : t < time P (p 0, sp p) := by
    by_contra! hn
    have lo := (h (mem_image_of_mem _ hp)).trans ((q.dev.decreasing hp).antitoneOn s ht hn)
    exact (hs.trans_lt hpu).not_ge lo
  rw [b, param, toPoint_eq hp]
  exact e _ ⟨gt, s.2⟩ _ hp

end Quiet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
