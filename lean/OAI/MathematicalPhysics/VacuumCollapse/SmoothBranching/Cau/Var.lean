module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.Order

/-!
# Elementary calculus and algebra for the second variation

* Uniform second derivative test with a compact parameter set.
* Second order limit form of Taylor's formula for the difference of
  curves with first order contact.
* Comparing second derivatives of a pair of paths differing by an
  acceleration term at zero, postcomposed with a fixed map.
* C³ primitive for controlling an acceleration correction.
* Orthonormal frames for positive definite forms.
* Frame calculation of a trace in null geometry via the screen quotient.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Var

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped ContDiff Topology

section Max

private lemma lt_of_strictConcave {f : ℝ → ℝ} {S : Set ℝ} {x y : ℝ}
    (hc : StrictConcaveOn ℝ S f) (h : HasDerivAt f 0 x)
    (hx : x ∈ S) (hy : y ∈ S) (hne : y ≠ x) : f y < f x := by
  rcases hne.lt_or_gt with h' | h'
  · simpa only [slope_def_field, lt_div_iff₀ (sub_pos.mpr h'), zero_mul, sub_pos]
      using hc.lt_slope_of_hasDerivAt hy hx h' h
  · simpa only [slope_def_field, div_lt_iff₀ (sub_pos.mpr h'), zero_mul, sub_neg]
      using hc.slope_lt_of_hasDerivAt hx hy h' h

variable {F : ℝ × ℝ → ℝ}

lemma cd_deriv {n m : ℕ∞ω} {z : ℝ × ℝ} (h : ContDiffAt ℝ n F z)
    (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun q : ℝ × ℝ ↦ deriv (fun x ↦ F (x, q.2)) q.1) z := by
  simp_rw [← fderiv_apply_one_eq_deriv]
  apply ContDiffAt.clm_apply _ contDiffAt_const
  apply ContDiffAt.fderiv (f := fun q x ↦ F (x, q.2)) _ contDiffAt_fst hmn
  exact h.comp _ (contDiffAt_snd.prodMk contDiffAt_fst.snd)

/-- Strict second derivative test with a compact set of parameters. -/
lemma uniform_max {K : Set ℝ} {x : ℝ} (hK : IsCompact K)
    (hc : ∀ t ∈ K, ContDiffAt ℝ 2 F (x, t))
    (h1 : ∀ t ∈ K, deriv (fun s ↦ F (s, t)) x = 0)
    (h2 : ∀ t ∈ K, deriv (deriv (fun s ↦ F (s, t))) x < 0) :
    ∀ᶠ s in 𝓝[≠] x, ∀ t ∈ K, F (s, t) < F (x, t) := by
  have h : ∀ᶠ s in 𝓝 x, ∀ t ∈ K, ContDiffAt ℝ 2 F (s, t) ∧
      deriv (deriv (fun y ↦ F (y, t))) s < 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro t ht
    refine ((hc t ht).eventually (by decide)).and ?_
    exact (cd_deriv (m := 0) (cd_deriv (m := 1) (hc t ht) le_rfl) le_rfl).continuousAt.eventually
      (gt_mem_nhds (h2 t ht))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr), self_mem_nhdsWithin]
    with s hs hne t ht
  let f : ℝ → ℝ := fun y ↦ F (y, t)
  have hx := Metric.mem_ball_self (x := x) hr
  have hf (y : ℝ) (hy : y ∈ Metric.ball x r) : ContDiffAt ℝ 2 f y :=
    (hb hy t ht).1.comp y (contDiffAt_id.prodMk contDiffAt_const)
  have conc : StrictConcaveOn ℝ (Metric.ball x r) f :=
    strictConcaveOn_of_deriv2_neg' (convex_ball _ _)
      (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
      (fun _ hy ↦ (hb hy t ht).2)
  have hderiv : HasDerivAt f 0 x := by
    rw [← h1 t ht]
    exact ((hf x hx).differentiableAt (by decide)).hasDerivAt
  exact lt_of_strictConcave conc hderiv hx hs hne

end Max

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {x : ℝ}

private lemma taylor_two {s : Set ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (y : ℝ) :
    taylorWithinEval f 2 s x y =
      (f x + (y - x) • deriv f x) + (2⁻¹ * (y - x) ^ 2) • deriv (deriv f) x := by
  have hf1 : ContDiffAt ℝ (↑(1 : ℕ)) f x := hf.of_le (by decide)
  rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval,
    iteratedDerivWithin_eq_iteratedDeriv hs hf1 hx,
    iteratedDerivWithin_eq_iteratedDeriv (n := 2) hs hf hx,
    iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  norm_num

lemma tendsto_second (hf : ContDiffAt ℝ 2 f x) :
    Tendsto (fun y ↦ ((y - x) ^ 2)⁻¹ • (f y - (f x + (y - x) • deriv f x))) (𝓝[≠] x)
      (𝓝 ((2 : ℝ)⁻¹ • deriv (deriv f) x)) := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by decide))
  have hf' : ContDiffOn ℝ 2 f (Metric.ball x r) :=
    fun _ hy ↦ (hb hy).contDiffWithinAt
  have hx := Metric.mem_ball_self (x := x) hr
  have h := taylor_tendsto (n := 2) (convex_ball x r) hx hf'
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at h
  apply tendsto_sub_nhds_zero_iff.mp
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hy
  rw [taylor_two hf Metric.isOpen_ball.uniqueDiffOn hx,
    ← sub_sub, smul_sub, smul_smul, mul_comm (2 : ℝ)⁻¹,
    inv_mul_cancel_left₀ (pow_ne_zero _ hne)]

/-- Second order difference quotient for curves with first order contact. -/
lemma tendsto_second_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h0 : f x = g x) (h1 : deriv f x = deriv g x) :
    Tendsto (fun y ↦ ((y - x) ^ 2)⁻¹ • (f y - g y)) (𝓝[≠] x)
      (𝓝 ((2 : ℝ)⁻¹ • (deriv (deriv f) x - deriv (deriv g) x))) := by
  rw [smul_sub]
  refine ((tendsto_second hf).sub (tendsto_second hg)).congr' (Eventually.of_forall fun y ↦ ?_)
  rw [← smul_sub, h0, h1, sub_sub_sub_cancel_right]

lemma second_nonneg {h : ℝ → ℝ} (hc : ContDiffAt ℝ 2 h x) (hm : IsLocalMin h x) :
    0 ≤ deriv (deriv h) x := by
  have lim := tendsto_second hc
  simp only [hm.deriv_eq_zero, mul_zero, add_zero, smul_eq_mul] at lim
  have nn : 0 ≤ (2 : ℝ)⁻¹ * deriv (deriv h) x :=
    ge_of_tendsto lim ((hm.filter_mono nhdsWithin_le_nhds).mono fun y hy ↦
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sub_nonneg.mpr hy))
  exact nonneg_of_mul_nonneg_right nn (by norm_num)

end Taylor

section Quad

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] (v a : E)

/-- Quadratic path at zero, with initial velocity `v` and acceleration `a`. -/
def quad (v a : E) (s : ℝ) : E := s • v + (s ^ 2 / 2) • a

lemma quad_zero : quad v a 0 = 0 := by simp [quad]

lemma quad_line : quad v 0 = fun s ↦ s • v := by
  funext
  simp [quad]

private lemma quad_cd : ContDiffAt ℝ 2 (quad v a) 0 :=
  (contDiffAt_id.smul contDiffAt_const).add
    (((contDiffAt_id.pow 2).div_const _).smul contDiffAt_const)

private lemma quad_hasDeriv (s : ℝ) : HasDerivAt (quad v a) (v + s • a) s := by
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
    convert! ((hasDerivAt_id' s).pow 2).div_const 2 using 1
    ring
  have h' : HasDerivAt (fun x : ℝ ↦ x • v) v s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const v
  exact h'.add (h.smul_const _)

private lemma quad_deriv : HasDerivAt (quad v a) v 0 := by
  simpa only [zero_smul, add_zero] using quad_hasDeriv v a 0

private lemma quad_second : iteratedDeriv 2 (quad v a) 0 = a := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (quad v a) = fun s ↦ v + s • a from
    funext fun s ↦ (quad_hasDeriv v a s).deriv]
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add v).deriv

variable {f : E → F}

lemma deriv_comp_quad (hf : ContDiffAt ℝ 2 f 0) :
    deriv (f ∘ quad v a) 0 = fderiv ℝ f 0 v := by
  have hd : HasFDerivAt f (fderiv ℝ f 0) (quad v a 0) := by
    rw [quad_zero]
    exact (hf.differentiableAt (by decide)).hasFDerivAt
  exact (hd.comp_hasDerivAt 0 (quad_deriv _ _)).deriv

lemma second_comp_quad (hf : ContDiffAt ℝ 2 f 0) :
    deriv (deriv (f ∘ quad v a)) 0 =
      iteratedFDeriv ℝ 2 f 0 (fun _ ↦ v) + fderiv ℝ f 0 a := by
  have hf' : ContDiffAt ℝ 2 f (quad v a 0) := (quad_zero v a).symm ▸ hf
  rw [← iteratedDeriv_one (f := f ∘ quad v a), ← iteratedDeriv_succ,
    iteratedDeriv_vcomp_two hf' (quad_cd _ _),
    quad_zero, (quad_deriv _ _).deriv, quad_second]

lemma line_jet {y : E} (hf : ContDiffAt ℝ 2 f y) :
    deriv (fun s : ℝ ↦ f (y + s • v)) 0 = fderiv ℝ f y v ∧
    deriv (deriv (fun s : ℝ ↦ f (y + s • v))) 0 =
      iteratedFDeriv ℝ 2 f y (fun _ ↦ v) := by
  have h : ContDiffAt ℝ 2 (fun z ↦ f (y + z)) 0 := by
    have h' : ContDiffAt ℝ 2 f (y + 0) := by rwa [add_zero]
    exact h'.comp _ (contDiffAt_const.add contDiffAt_id)
  constructor
  · simpa only [quad_line, Function.comp_def, fderiv_comp_add_left, add_zero]
      using deriv_comp_quad v 0 h
  · simpa only [quad_line, Function.comp_def, iteratedFDeriv_comp_add_left, map_zero, add_zero]
      using second_comp_quad v 0 h

end Quad

section Shift

/-- Acceleration correction: an initial timelike shift `ε`, then the primitive
of the sectional curvature term `r` plus a further small tilt. -/
def shift (r : ℝ → ℝ) (a ε t : ℝ) : ℝ :=
  ε * (1 + (t - a)) + ∫ s in a..t, r s

lemma shift_start (r : ℝ → ℝ) (a ε : ℝ) : shift r a ε a = ε := by
  simp [shift]

lemma shift_limit (r : ℝ → ℝ) (a b : ℝ) :
    Tendsto (fun ε ↦ shift r a ε b) (𝓝[>] 0) (𝓝 (∫ s in a..b, r s)) := by
  have lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [shift, zero_mul, zero_add] using
    (lim.mul_const (1 + (b - a))).add_const (∫ s in a..b, r s)

lemma shift_spec {I : Set ℝ} (ho : IsOpen I) (hi : I.OrdConnected)
    {r : ℝ → ℝ} (hr : ContDiffOn ℝ 2 r I) {a : ℝ} (ha : a ∈ I) (ε : ℝ) :
    ContDiffOn ℝ 3 (shift r a ε) I ∧
    ∀ t ∈ I, HasDerivAt (shift r a ε) (ε + r t) t := by
  have hc (t) (ht : t ∈ I) : ContinuousAt r t :=
    (hr.contDiffAt (ho.mem_nhds ht)).continuousAt
  have hd (t) (ht : t ∈ I) : HasDerivAt (shift r a ε) (ε + r t) t := by
    have hd1 : HasDerivAt (fun t ↦ ε * (1 + (t - a))) ε t := by
      simpa only [mul_one] using
        ((((hasDerivAt_id' t).sub_const a).const_add 1).const_mul ε)
    exact hd1.add (intervalIntegral.integral_hasDerivAt_right
      (hr.continuousOn.mono (hi.uIcc_subset ha ht)).intervalIntegrable
      (ContinuousAt.stronglyMeasurableAtFilter ho hc t ht)
      (hc t ht))
  refine ⟨?_, hd⟩
  exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 2) ho).mpr
    ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, by simp,
    (contDiffOn_const.add hr).congr (fun t ht ↦ (hd t ht).deriv)⟩

end Shift

section Frame

open Matrix

variable {n : ℕ}

private lemma expand_col (B : Mat n n) (v : V n) :
    B *ᵥ v = ∑ i, v i • B.col i := by
  ext j
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

private lemma bil_col (h B : Mat n n) (i j : Fin n) :
    bil h (B.col i) (B.col j) = (Bᵀ * h * B) i j := by
  rw [Matrix.mul_assoc]
  rfl

open scoped MatrixOrder in
private lemma factor_inv {h : Mat n n} (hp : h.PosDef) :
    ∃ B : Mat n n, h⁻¹ = B * Bᵀ := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.inv.posSemidef.nonneg

/-- Positive definite orthonormal frame, for testing traces on a surface. -/
lemma exists_frame {h : Mat n n} (hp : h.PosDef) :
    ∃ e : Fin n → V n,
      (∀ i j, bil h (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ v, ∃ c : V n, v = ∑ i, c i • e i) ∧
      (∀ a : Mat n n, ∑ i, bil a (e i) (e i) = (h⁻¹ * a).trace) := by
  obtain ⟨B, hB⟩ := factor_inv hp
  have hi : B * (Bᵀ * h) = 1 := by
    rw [← Matrix.mul_assoc, ← hB]
    exact nonsing_inv_mul h ((isUnit_iff_isUnit_det h).mp hp.isUnit)
  refine ⟨B.col, fun i j ↦ ?_, fun v ↦ ⟨(Bᵀ * h) *ᵥ v, ?_⟩, fun a ↦ ?_⟩
  · rw [bil_col, mul_eq_one_comm.mp hi, one_apply]
  · rw [← expand_col, mulVec_mulVec, hi, one_mulVec]
  · simp_rw [bil_col]
    rw [hB, ← trace_mul_cycle]
    rfl

end Frame

section Screen

open Matrix

variable {n : ℕ}

private lemma bil_expand (g : Mat n n) (u : V n) (B : Mat n n) (v : V n) :
    bil g u (B *ᵥ v) = ∑ i, v i * bil g u (B.col i) := by
  rw [expand_col]
  simp only [bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private lemma exists_screen_basis {g : Mat (n + 2) (n + 2)} {k T : V (n + 2)}
    {e : Fin n → V (n + 2)} (hk : k ≠ 0) (hn : bil g k k = 0)
    (hT : bil g k T = -1)
    (ho : ∀ i j, bil g (e i) (e j) = if i = j then 1 else 0)
    (hke : ∀ i, bil g k (e i) = 0) (hek : ∀ i, bil g (e i) k = 0) :
    ∃ B : Mat (n + 2) (n + 2), B.col 0 = k ∧ (∀ i, B.col (Fin.succ (Fin.succ i)) = e i) ∧
      IsUnit B.det ∧ ∀ v, bil g k (B *ᵥ v) = 0 →
        v (Fin.succ 0) = 0 ∧ ∀ i : Fin n, v i.succ.succ = bil g (e i) (B *ᵥ v) := by
  let B : Mat (n + 2) (n + 2) := (of (Fin.cases k (Fin.cases T e)))ᵀ
  have b0 : B.col 0 = k := rfl
  have b1 : B.col (Fin.succ 0) = T := rfl
  have be (i : Fin n) : B.col i.succ.succ = e i := rfl
  have project (v : V (n + 2)) (hv : bil g k (B *ᵥ v) = 0) :
      v (Fin.succ 0) = 0 ∧ ∀ i : Fin n, v i.succ.succ = bil g (e i) (B *ᵥ v) := by
    have h1 : v (Fin.succ 0) = 0 := by
      rw [bil_expand, Fin.sum_univ_succ, Fin.sum_univ_succ, b0, b1, hn, hT] at hv
      simpa only [be, hke, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
        mul_neg, mul_one, neg_eq_zero] using hv
    refine ⟨h1, fun i ↦ ?_⟩
    rw [bil_expand, Fin.sum_univ_succ, Fin.sum_univ_succ, b0, hek, h1]
    simp only [mul_zero, zero_mul, zero_add, be, ho, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨B, b0, be, isUnit_iff_ne_zero.mpr fun hd ↦ ?_, project⟩
  obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨h1, he⟩ := project v (by rw [hz, bil, mulVec_zero, dotProduct_zero])
  simp only [hz, bil, mulVec_zero, dotProduct_zero] at he
  rw [expand_col, Fin.sum_univ_succ, Fin.sum_univ_succ, b0, h1] at hz
  simp only [he, zero_smul, Finset.sum_const_zero, add_zero, smul_eq_zero] at hz
  exact hv (funext (Fin.cases (hz.resolve_right hk) (Fin.cases h1 he)))

/-- Screen trace: `A` kills the null vector and maps into its orthogonal.
Thus the trace is that of the block on the screen quotient. We compute
using the basis `k,T,e₀,...` where only the pairing `g(k,T)=-1` matters
(`T` needn't be orthogonal to the screen representatives). -/
lemma screen_trace {g : Mat (n + 2) (n + 2)} {k T : V (n + 2)}
    {e : Fin n → V (n + 2)} (hk : k ≠ 0) (hn : bil g k k = 0)
    (hT : bil g k T = -1)
    (ho : ∀ i j, bil g (e i) (e j) = if i = j then 1 else 0)
    (hke : ∀ i, bil g k (e i) = 0) (hek : ∀ i, bil g (e i) k = 0)
    {A : Mat (n + 2) (n + 2)} (hAk : A *ᵥ k = 0) (hA : ∀ v, bil g k (A *ᵥ v) = 0) :
    ∑ i, bil g (e i) (A *ᵥ e i) = A.trace := by
  obtain ⟨B, b0, be, hb, project⟩ := exists_screen_basis hk hn hT ho hke hek
  let C := B⁻¹ * A * B
  have htr : C.trace = A.trace := by
    unfold C
    rw [trace_mul_cycle, mul_nonsing_inv B hb, one_mul]
  have hc (j) : C.col j = B⁻¹ *ᵥ A *ᵥ (B.col j) := by
    rw [mulVec_mulVec]
    rfl
  have un (j) : B *ᵥ (C.col j) = A *ᵥ (B.col j) := by
    rw [hc, mulVec_mulVec, mul_nonsing_inv B hb, one_mulVec]
  have proj (j) := project (C.col j) (by rw [un, hA])
  have h0 : C.col 0 = 0 := by rw [hc, b0, hAk, mulVec_zero]
  rw [← htr]
  change _ = ∑ j, C.col j j
  rw [Fin.sum_univ_succ (fun j ↦ C.col j j),
    Fin.sum_univ_succ (fun j ↦ C.col j.succ j.succ),
    h0, Pi.zero_apply, (proj _).1, zero_add, zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(proj _).2 i, un, be]

end Screen

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Var
