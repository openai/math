module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# Tight packet analyzers: elementary rules

Includes matrix calculus with exact support and Gram identities.

* `Rake.Tight.readFiber_mbd`, `readFiber_gram`
* `matrix_smooth` with API for C¹ paths of matrices
* `Structured.conj_readFiber`
* `Rake.pair_inner` and `Rake.wnorm_ofLp`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra RM
open scoped ComplexConjugate Real

namespace Rake

/-! ## Some finite matrix lemmas -/

section

variable {I J : Type} [Finite J]

theorem finite_finSupp (u : Arr J) : FinSupp u := Set.toFinite _

theorem finite_fits (w : Wt J) (u : Arr J) : Fits w u :=
  (finite_finSupp u).fits w

theorem finite_colFin (T : MatOp I J) : T.ColFin :=
  fun _ => finite_finSupp _

theorem finite_rowFin (T : MatOp J I) : T.RowFin :=
  finite_colFin _

theorem mbd_of_gram (T : MatOp I J) (h : MBd 1 1 (T† ⊚ T) 1) :
    MBd 1 1 T 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro x r hx
  have h₁ := hx.pair_le_one (h.ap hx)
  rw [(finite_rowFin _).mul_ap,
    ← MatOp.pair_finSupp' (finite_finSupp _)] at h₁
  rw [(finite_fits _ _).ball_iff_wpair, wpair_one]
  refine ⟨mul_nonneg zero_le_one hx.nonneg, (Complex.re_le_norm _).trans ?_⟩
  simpa only [one_mul, sq] using h₁

end

section

variable {J : Type} [Fintype J]

theorem pair_inner (x y : EuclideanSpace ℂ J) :
    pair x.ofLp y.ofLp = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
    ← ((finite_fits 1 _).hasSum_pair_one (finite_fits _ _)).tsum_eq, tsum_fintype]
  rfl

theorem wnorm_ofLp (x : EuclideanSpace ℂ J) :
    wnorm 1 x.ofLp = ‖x‖ := by
  apply sq_eq_sq₀ (wnorm_nonneg ..) (norm_nonneg _) |>.mp
  have h := pair_inner x x
  rw [(finite_fits 1 _).pair_self, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow ‖x‖]
  exact h

theorem norm_toLp (x : Arr J) :
    ‖WithLp.toLp 2 x‖ = wnorm 1 x :=
  (wnorm_ofLp _).symm

theorem ball_ofLp (x : EuclideanSpace ℂ J) :
    Ball 1 x.ofLp ‖x‖ := by
  rw [← wnorm_ofLp]
  exact (finite_fits 1 _).self

theorem inner_toLp (x y : Arr J) :
    inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = pair x y :=
  (pair_inner _ _).symm

end

/-! ## Gram and norm -/

variable {I : Type}

open Classical in
theorem readFiber_entry (r : Rake) (t) (sg : I → Sense) (a b : I) :
    (r.readFiber t sg).entry a b = if a = b then r.read t (sg a) else 0 :=
  MatOp.ext fun _ _ => by
    rw [MatOp.entry_get, readFiber_get]
    split
    · rfl
    · rw [MatOp.zero_get]

theorem norm_rakeDiag (p k) : ‖rakeDiag p k‖ ≤ 1 := by
  rw [rakeDiag, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (rakeCut_nonneg _) (rakeCut_le_one _)

theorem rakeDiag_one {p : ℝ} (hp : 0 < p) {k}
    (h : slam k ∈ Set.Icc (p / 2 ^ 20) (2 ^ 20 * p)) : rakeDiag p k = 1 := by
  rw [rakeDiag, rakeCut_one ⟨_, (div_le_iff₀ hp).mpr h.2⟩, one_pow, Complex.ofReal_one]
  exact (le_div_iff₀ hp).mpr (by simpa only [one_div, ← div_eq_inv_mul] using h.1)

namespace Tight

variable {p : ℝ} {r : Rake} (h : r.Tight p)
include h

theorem read_mbd (t s) : MBd 1 1 (r.read t s) 1 := by
  apply mbd_of_gram
  rw [h.gram]
  exact MBd.diag zero_le_one fun _ => by
    rw [Wt.one_apply, one_mul, one_mul]
    exact norm_rakeDiag ..

theorem readFiber_gram [Fintype I] (t) (sg : I → Sense) :
    (r.readFiber t sg)† ⊚ r.readFiber t sg = MatOp.diag (fun k => rakeDiag p k.1) := by
  classical
  refine MatOp.ext_entry fun a b => ?_
  rw [(finite_rowFin _).entry_mul, Finset.sum_eq_single a, MatOp.entry_dag, readFiber_entry,
    readFiber_entry, MatOp.entry_diag, ite_eq_left rfl, unit_apply]
  · split
    · rw [one_smul, h.gram]
      rfl
    · rw [MatOp.mul_zero, zero_smul]
  · intro i _ hn
    rw [MatOp.entry_dag, readFiber_entry, ite_eq_right hn, MatOp.dag_zero, MatOp.zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem readFiber_mbd [Fintype I] (t) (sg : I → Sense) :
    MBd 1 1 (r.readFiber t sg) 1 := by
  apply mbd_of_gram
  rw [h.readFiber_gram]
  exact MBd.diag zero_le_one fun _ => by
    rw [Wt.one_apply, one_mul, one_mul]
    exact norm_rakeDiag ..

theorem readFiber_resolution [Fintype I] (t) (sg : I → Sense) (x : SField I) (k) :
    (r.readFiber t sg)† (r.readFiber t sg x) k = rakeDiag p k.1 * x k := by
  rw [← (finite_rowFin _).mul_ap, h.readFiber_gram, MatOp.diag_ap]

theorem matrix_gram (t) :
    (r.matrix t)† ⊚ r.matrix t = MatOp.diag (fun k => rakeDiag p k.1) :=
  h.readFiber_gram ..

theorem matrix_mbd (t) : MBd 1 1 (r.matrix t) 1 :=
  h.readFiber_mbd ..

theorem matrix_resolution (t) (x : SField WaveIx) (k) :
    (r.matrix t)† (r.matrix t x) k = rakeDiag p k.1 * x k :=
  h.readFiber_resolution ..

theorem synth_ball (t) (a : r.Fiber) :
    Ball 1 (r.synth t a) ‖a‖ := by
  have H := (h.matrix_mbd t).dag_one.ap (ball_ofLp a)
  rwa [synth_apply, ← one_mul ‖a‖]

theorem synth_coeff [Period] (t) (x : Wave) (k) :
    r.synth t (r.coeff x t) k = rakeDiag p k.1 * atTime x t k := by
  rw [synth_apply, coeff_apply]
  exact h.matrix_resolution ..

theorem coeff_bound [Period] {x : Wave} {t A : ℝ} (hx : Ball 1 (atTime x t) A) :
    ‖r.coeff x t‖ ≤ A := by
  rw [coeff_apply, norm_toLp, ← one_mul A]
  exact ((h.matrix_mbd t).ap hx).wnorm_le

end Tight

theorem pair_synth [Period] (r : Rake) (t) (a : r.Fiber) (x : Wave) :
    pair (r.synth t a) (atTime x t) = inner ℂ a (r.coeff x t) := by
  rw [synth_apply, coeff_apply, MatOp.pair_finSupp (finite_finSupp _), MatOp.dag_dag,
    ← pair_inner]

/-! ## Band and regularity -/

namespace Tight

variable {p : ℝ} {r : Rake} (h : r.Tight p)
include h

theorem read_rowFin [BaseAPI] (t s) :
    (r.read t s).RowFin :=
  .of_row fun _ => (finite_slam_le _).subset fun _ hk => (h.support _ _ _ _ hk).2

theorem readFiber_support (t) (sg : I → Sense) (j k)
    (hjk : (r.readFiber t sg).get j k ≠ 0) :
    slam k.1 ∈ Set.Icc (p / 2 ^ 22) (2 ^ 22 * p) := by
  rcases j with ⟨j,a⟩
  rcases k with ⟨k,b⟩
  rw [readFiber_get] at hjk
  split at hjk
  · exact h.support _ _ _ _ hjk
  · exact (hjk rfl).elim

theorem readDeriv_support (t) (sg : I → Sense) (j k)
    (hjk : (r.readDeriv t sg).get j k ≠ 0) :
    slam k.1 ∈ Set.Icc (p / 2 ^ 22) (2 ^ 22 * p) := by
  by_contra hh
  have hf : ∀ s, (r.readFiber s sg).get j k = 0 :=
    fun s => by_contra fun hn => hh (h.readFiber_support _ _ _ _ hn)
  exact hjk (by rw [readDeriv_get, funext hf, deriv_const])

theorem readFiber_diff (sg : I → Sense) (j k) :
    ContDiff ℝ 1 (fun t => (r.readFiber t sg).get j k) := by
  rcases j with ⟨j,a⟩
  rcases k with ⟨k,b⟩
  by_cases hab : a = b
  · simpa only [readFiber_get, ite_eq_left hab] using h.contDiff (sg a) j k
  · simp only [readFiber_get, ite_eq_right hab]
    exact contDiff_const

theorem readDeriv_cont (sg : I → Sense) (j k) :
    Continuous (fun t => (r.readDeriv t sg).get j k) := by
  simp only [readDeriv_get]
  exact (h.readFiber_diff ..).continuous_deriv_one

theorem matrix_support (t j k) (hjk : (r.matrix t).get j k ≠ 0) :
    slam k.1 ∈ Set.Icc (p / 2 ^ 22) (2 ^ 22 * p) :=
  h.readFiber_support _ _ _ _ hjk

end Tight

/-! ## Differentiating

We collect rules for time paths of matrices with uniformly finite row support.
-/

variable {J : Type}

/-- C¹ family with row-finite support. -/
structure SmoothRows (A D : ℝ → MatOp I J) : Prop where
  finite (j) : {i | ∃ t, (A t).get j i ≠ 0}.Finite
  deriv (t j i) : HasDerivAt (fun s => (A s).get j i) ((D t).get j i) t
  continuous (j i) : Continuous (fun t => (D t).get j i)

namespace SmoothRows

variable {A D : ℝ → MatOp I J} (h : SmoothRows A D)
include h

theorem rowFin (t) : (A t).RowFin :=
  .of_row fun j => (h.finite j).subset fun _ hi => ⟨_, hi⟩

theorem rowDeriv (t j) {i} (hi : (D t).get j i ≠ 0) : ∃ s, (A s).get j i ≠ 0 := by
  by_contra! hn
  have hd := h.deriv t j i
  rw [funext hn] at hd
  exact hi (hd.unique (hasDerivAt_const ..))

theorem rowFin_deriv (t) : (D t).RowFin :=
  .of_row fun j => (h.finite j).subset fun _ hi => h.rowDeriv _ _ hi

theorem ap (t x j) :
    A t x j = ∑ i ∈ (h.finite j).toFinset, (A t).get j i * x i := by
  rw [← ((h.rowFin t).hasSum x j).tsum_eq]
  refine tsum_eq_sum fun i hi => ?_
  rw [show (A t).get j i = 0 from by_contra fun hn =>
      hi ((h.finite j).mem_toFinset.mpr ⟨_, hn⟩),
    zero_mul]

theorem deriv_ap_eq (t x j) :
    D t x j = ∑ i ∈ (h.finite j).toFinset, (D t).get j i * x i := by
  rw [← ((h.rowFin_deriv t).hasSum x j).tsum_eq]
  refine tsum_eq_sum fun i hi => ?_
  rw [show (D t).get j i = 0 from by_contra fun hn =>
      hi ((h.finite j).mem_toFinset.mpr (h.rowDeriv _ _ hn)),
    zero_mul]

theorem contDiff (j i) : ContDiff ℝ 1 (fun t => (A t).get j i) := by
  rw [contDiff_one_iff_deriv, funext fun t => (h.deriv t j i).deriv]
  exact ⟨fun t => (h.deriv t j i).differentiableAt, h.continuous j i⟩

variable {x : ℝ → Arr I}

theorem cont_ap (hx : Continuous x) : Continuous (fun t => A t (x t)) := by
  refine continuous_pi fun j => ?_
  rw [funext fun _ => h.ap _ _ j]
  exact continuous_finsetSum _ fun i _ =>
    (h.contDiff j i).continuous.mul (continuous_pi_iff.mp hx i)

theorem cont_deriv_ap (hx : Continuous x) : Continuous (fun t => D t (x t)) := by
  refine continuous_pi fun j => ?_
  rw [funext fun _ => h.deriv_ap_eq _ _ j]
  exact continuous_finsetSum _ fun i _ =>
    (h.continuous j i).mul (continuous_pi_iff.mp hx i)

theorem deriv_ap {t x'} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => A s (x s)) (D t (x t) + A t x') t := by
  refine hasDerivAt_pi.mpr fun j => ?_
  rw [funext fun _ => h.ap _ _ j, Pi.add_apply, h.deriv_ap_eq, h.ap, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (h.deriv _ j i).mul (hasDerivAt_pi.mp hx i)

theorem dag (hc : ∀ i, {j | ∃ t, (A t).get j i ≠ 0}.Finite) :
    SmoothRows (fun t => (A t)†) (fun t => (D t)†) where
  finite i := by simpa only [MatOp.dag_get, ne_eq, map_eq_zero] using hc i
  deriv t j i := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (h.deriv t i j)
  continuous j i := (h.continuous i j).star

theorem dag_fin [Finite J] :
    SmoothRows (fun t => (A t)†) (fun t => (D t)†) :=
  h.dag fun _ => Set.toFinite _

end SmoothRows

namespace Tight

variable [BaseAPI] {p : ℝ} {r : Rake} (h : r.Tight p)
include h

theorem readFiber_smooth [Finite I] (sg : I → Sense) :
    SmoothRows (fun t => r.readFiber t sg) (fun t => r.readDeriv t sg) where
  finite j := (finite_spat_le _).subset fun _ ⟨_, hk⟩ => (h.readFiber_support _ _ _ _ hk).2
  deriv t j k := by
    rw [readDeriv_get]
    exact ((h.readFiber_diff sg j k).differentiable one_ne_zero t).hasDerivAt
  continuous j k := h.readDeriv_cont sg j k

theorem readFiber_rowFin [Finite I] (t) (sg : I → Sense) : (r.readFiber t sg).RowFin :=
  (h.readFiber_smooth sg).rowFin t

theorem readDeriv_rowFin [Finite I] (t) (sg : I → Sense) : (r.readDeriv t sg).RowFin :=
  (h.readFiber_smooth sg).rowFin_deriv t

theorem matrix_smooth : SmoothRows r.matrix r.matrixDeriv :=
  h.readFiber_smooth _

theorem matrix_rowFin (t) : (r.matrix t).RowFin :=
  h.matrix_smooth.rowFin t

theorem matrixDeriv_rowFin (t) : (r.matrixDeriv t).RowFin :=
  h.matrix_smooth.rowFin_deriv t

end Tight

/-! ## Supports for synthesis -/

theorem exists_ne_of_ap_dag {A : MatOp I J} {x : Arr J} {i} (h : A† x i ≠ 0) :
    ∃ j, A.get j i ≠ 0 := by
  by_contra! hn
  exact h (by rw [MatOp.ap_eq, MatOp.dag_dag,
    show A.col i = 0 from funext hn, pair_zero_left])

namespace Tight

variable {p : ℝ} {r : Rake} (h : r.Tight p)
include h

theorem fiber_synth_support (t) (sg : I → Sense) (x k)
    (hk : (r.readFiber t sg)† x k ≠ 0) :
    slam k.1 ∈ Set.Icc (p / 2 ^ 22) (2 ^ 22 * p) :=
  let ⟨_, hj⟩ := exists_ne_of_ap_dag hk
  h.readFiber_support _ _ _ _ hj

theorem fiber_deriv_synth_support (t) (sg : I → Sense) (x k)
    (hk : (r.readDeriv t sg)† x k ≠ 0) :
    slam k.1 ∈ Set.Icc (p / 2 ^ 22) (2 ^ 22 * p) :=
  let ⟨_, hj⟩ := exists_ne_of_ap_dag hk
  h.readDeriv_support _ _ _ _ hj

theorem synth_support (t x k) (hk : r.synth t x k ≠ 0) :
    slam k.1 ∈ Set.Icc (p / 2 ^ 22) (2 ^ 22 * p) := by
  rw [synth_apply] at hk
  exact h.fiber_synth_support _ _ _ _ hk

theorem synth_finSupp [BaseAPI] (t x) : FinSupp (r.synth t x) := by
  rw [synth_apply]
  exact (h.matrix_rowFin t).dag.ap (finite_finSupp _)

end Tight

/-! ## Fiber operations -/

theorem readFiber_same (r : Rake) {t} {sg : I → Sense} {j k}
    (h : (r.readFiber t sg).get j k ≠ 0) : j.2 = k.2 := by
  rcases j with ⟨j,a⟩
  rcases k with ⟨k,b⟩
  rw [readFiber_get] at h
  exact by_contra fun hn => h (ite_eq_right hn)

theorem readDeriv_same (r : Rake) {t} {sg : I → Sense} {j k}
    (h : (r.readDeriv t sg).get j k ≠ 0) : j.2 = k.2 := by
  by_contra hn
  have hzero : ∀ s, (r.readFiber s sg).get j k = 0 :=
    fun _ => by_contra fun hne => hn (r.readFiber_same hne)
  exact h (by rw [readDeriv_get, funext hzero, deriv_const])

theorem diag_comm {A : MatOp I J} {f : Arr J} {g : Arr I}
    (h : ∀ j i, A.get j i ≠ 0 → f j = g i) :
    MatOp.diag f ⊚ A = A ⊚ MatOp.diag g := by
  refine MatOp.ext fun j i => ?_
  rw [MatOp.diag_mul_get, MatOp.mul_diag_get]
  by_cases h0 : A.get j i = 0
  · rw [h0, mul_zero, zero_mul]
  rw [h j i h0, mul_comm]

theorem diag_readFiber (r : Rake) (t) (sg : I → Sense) (g : I → ℂ) :
    MatOp.diag (fun j => g j.2) ⊚ r.readFiber t sg =
      r.readFiber t sg ⊚ MatOp.diag (fun k => g k.2) :=
  diag_comm fun _ _ hn => congrArg g (r.readFiber_same hn)

theorem diag_readDeriv (r : Rake) (t) (sg : I → Sense) (g : I → ℂ) :
    MatOp.diag (fun j => g j.2) ⊚ r.readDeriv t sg =
      r.readDeriv t sg ⊚ MatOp.diag (fun k => g k.2) :=
  diag_comm fun _ _ hn => congrArg g (r.readDeriv_same hn)

theorem Tight.pr_readFiber [BaseAPI] [Fintype I] {p} {r : Rake} (h : r.Tight p)
    (t) (sg : I → Sense) (x) (i : I) :
    pr i (r.readFiber t sg x) = r.read t (sg i) (pr i x) := by
  rw [(h.readFiber_rowFin t sg).pr_ap, Finset.sum_eq_single i]
  · rw [readFiber_entry, ite_eq_left rfl]
  · intro j _ hn
    rw [readFiber_entry, ite_eq_right (Ne.symm hn), MatOp.zero_ap]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

theorem pr_readFiber_dag [Fintype I] (r : Rake) (t) (sg : I → Sense) (x) (i : I) :
    pr i ((r.readFiber t sg)† x) = (r.read t (sg i))† (pr i x) := by
  rw [(finite_rowFin _).pr_ap, Finset.sum_eq_single i]
  · rw [MatOp.entry_dag, readFiber_entry, ite_eq_left rfl]
  · intro j _ hn
    rw [MatOp.entry_dag, readFiber_entry, ite_eq_right hn, MatOp.dag_zero, MatOp.zero_ap]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

namespace Structured

variable [Fintype I] [Fintype J]
variable {p R tc : ℝ} {r : Rake} (h : r.Structured p R tc)
include h

/-- Reading respects conjugation componentwise on opposite signs. -/
theorem conj_readFiber [BaseAPI] (t) {sg : I → Sense} {sh : J → Sense}
    {u : SField I} {v : SField J}
    {a : I} {b : J} (hs : sg a = -sh b)
    (hu : ∀ k, u (k,a) = sbarOp v (k,b)) (j) :
    r.readFiber t sg u (j,a) = conj (r.readFiber t sh v (j,b)) := by
  let e : S3.Freq ≃ S3.Freq := ⟨sbarIdx, sbarIdx, sbarIdx_sbarIdx, sbarIdx_sbarIdx⟩
  rw [← pr_apply _ (r.readFiber t sg _), ← pr_apply _ (r.readFiber t sh _),
    h.toTight.pr_readFiber, h.toTight.pr_readFiber, hs,
    ← ((h.toTight.read_rowFin _ _).hasSum _ _).tsum_eq,
    ← ((h.toTight.read_rowFin _ _).hasSum _ _).tsum_eq, Complex.conj_tsum]
  refine Eq.trans ?_ (e.tsum_eq _)
  apply tsum_congr
  intro k
  rw [h.conj_read, pr_apply, pr_apply, hu, sbarOp_apply, mul_mul_mul_comm, sbarSign_mul_self,
    one_mul, map_mul]
  rfl

theorem conj_readFiber_dag (t) {sg : I → Sense} {sh : J → Sense}
    {u : Arr (Fin r.n × I)} {v : Arr (Fin r.n × J)}
    {a : I} {b : J} (hs : sg a = -sh b)
    (hu : ∀ j, u (j,a) = conj (v (j,b))) (k) :
    (r.readFiber t sg)† u (k,a) = sbarOp ((r.readFiber t sh)† v) (k,b) := by
  rw [sbarOp_apply, ← pr_apply _ ((r.readFiber t sg)† _), ← pr_apply _ ((r.readFiber t sh)† _),
    pr_readFiber_dag, pr_readFiber_dag, hs]
  rw [← ((finite_rowFin _).hasSum _ _).tsum_eq, ← ((finite_rowFin _).hasSum _ _).tsum_eq,
    Complex.conj_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [MatOp.dag_get, pr_apply, h.conj_read, hu, map_mul,
    conj_sbarSign, RingHomCompTriple.comp_apply, mul_assoc]

end Structured

theorem norm_iSign (r : Rake) (j : r.Label) : ‖r.iSign j‖ = 1 := by
  rw [iSign, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Sense.abs_val, one_mul]

theorem conj_iSign (r : Rake) (j : r.Label) : conj (r.iSign j) = -r.iSign j := by
  rw [iSign, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

theorem iSign_mul (r : Rake) (j : r.Label) : r.iSign j * r.iSign j = -1 := by
  rw [iSign, mul_mul_mul_comm, Complex.I_mul_I,
    ← Complex.ofReal_mul, ← sq, ← sq_abs, Sense.abs_val, one_pow, Complex.ofReal_one, mul_one]

end Rake

section

variable {p R : ℝ}

theorem rakeWidth_pos (hp : 0 < p) (hR : 0 < R) : 0 < rakeWidth p R :=
  Real.sqrt_pos.mpr (div_pos hR hp)

theorem rakeWidth_sq (hp : 0 < p) (hR : 0 < R) : rakeWidth p R ^ 2 = R / p :=
  Real.sq_sqrt (div_pos hR hp).le

theorem mul_rakeWidth (hp : 0 < p) (R : ℝ) : p * rakeWidth p R = √(p * R) := by
  unfold rakeWidth
  conv_lhs => lhs; rw [← Real.sqrt_sq hp.le]
  rw [← Real.sqrt_mul (sq_nonneg _), sq, mul_assoc,
    mul_div_cancel₀ _ hp.ne']

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
