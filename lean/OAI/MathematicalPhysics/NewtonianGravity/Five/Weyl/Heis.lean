module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl.Op
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Sobolev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl

open MeasureTheory Filter Function Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate FastNormed FastWave
open Hamilton

set_option maxSynthPendingDepth 3

/-! ### Heisenberg derivatives on operator-domain vectors -/

section Evolution
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The underlying continuous linear operator. -/
def asOp (L : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H := L.toLinearIsometry.toContinuousLinearMap

lemma asOp_norm (L : H ≃ₗᵢ[ℂ] H) : ‖asOp L‖ ≤ 1 :=
  (asOp L).opNorm_le_bound zero_le_one fun v =>
    (L.norm_map v).le.trans_eq (one_mul _).symm

/-- Conjugation by U(t); the Egorov expression is this at -t. -/
def rot (U : ℝ → H ≃ₗᵢ[ℂ] H) (t : ℝ) (B : H →L[ℂ] H) : H →L[ℂ] H :=
  asOp (U t) ∘L B ∘L asOp (U (-t))

variable {A : H → H → Prop} {h : ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H}

lemma rot_apply (t : ℝ) (B : H →L[ℂ] H) (x : H) :
    rot U t B x = U t (B (U (-t) x)) := rfl

lemma rot_sub (t : ℝ) (B C : H →L[ℂ] H) :
    rot U t (B-C) = rot U t B - rot U t C := by
  unfold rot
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

lemma rot_norm (t : ℝ) (B : H →L[ℂ] H) : ‖rot U t B‖ ≤ ‖B‖ := by
  refine (rot U t B).opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [rot_apply, LinearIsometryEquiv.norm_map]
  exact (B.le_opNorm _).trans_eq (congrArg _ ((U (-t)).norm_map _))

lemma rot_zero (u : IsEvolution A h U) (B : H →L[ℂ] H) : rot U 0 B = B := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [rot_apply, neg_zero, u.zero, u.zero]

lemma rot_cancel (u : IsEvolution A h U) (t : ℝ) (B : H →L[ℂ] H) :
    rot U (-t) (rot U t B) = B := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [rot_apply, rot_apply, ← u.add, neg_add_cancel, u.zero, neg_neg,
    ← u.add, neg_add_cancel, u.zero]

/-- Strong Heisenberg derivative on operator-domain vectors. The generator and
the propagator are fixed; argument `C` predicts the derivative after pulling out
unitaries at both ends. -/
def Heis (A : H → H → Prop) (U : ℝ → H ≃ₗᵢ[ℂ] H) (t : ℝ)
    (B : ℝ → H →L[ℂ] H) (C : H →L[ℂ] H) : Prop :=
  ∀ x y, A x y → HasDerivAt (fun s => rot U s (B s) x) (rot U t C x) t

variable {t : ℝ} {B B' : ℝ → H →L[ℂ] H} {C C' : H →L[ℂ] H}

lemma Heis.add (h : Heis A U t B C) (h' : Heis A U t B' C') :
    Heis A U t (fun s => B s + B' s) (C+C') := by
  intro x y ha
  simpa only [rot_apply, add_apply, map_add]
    using! (h x y ha).add (h' x y ha)

lemma Heis.smul (h : Heis A U t B C) (a : ℂ) :
    Heis A U t (fun s => a • B s) (a • C) := by
  intro x y ha
  simpa only [rot_apply, smul_apply, map_smul]
    using! (h x y ha).const_smul a

lemma Heis.zero : Heis A U t (fun _ => 0) 0 := by
  intro x y ha
  simp only [rot_apply, zero_apply, map_zero]
  exact hasDerivAt_const _ _

private lemma evo_deriv (u : IsEvolution A h U)
    {f : ℝ → H} {f' g : H} (df : HasDerivAt f f' t) (ha : A (f t) g) :
    HasDerivAt (fun s => U s (f s)) (U t (f' + (-Complex.I / h) • g)) t := by
  rw [map_add, map_smul, hasDerivAt_iff_tendsto_slope]
  rw [hasDerivAt_iff_tendsto_slope] at df
  have he := hasDerivAt_iff_tendsto_slope.mp (u.equation ha t)
  have h : Tendsto (fun s => U s (slope f t s)) (𝓝[≠] t) (𝓝 (U t f')) := by
    refine ((u.continuous f').continuousWithinAt).congr_dist ?_
    simp_rw [LinearIsometryEquiv.dist_map, dist_comm f', dist_eq_norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp df
  refine (h.add he).congr (fun s => ?_)
  simp only [slope_def_module]
  rw [← algebraMap_smul ℂ _ (f s - f t), map_smul, algebraMap_smul, map_sub, ← smul_add,
    sub_add_sub_cancel]

lemma heis_of_graph (u : IsEvolution A h U) (db : HasDerivAt B C t)
    (X Y : H →L[ℂ] H) (hx : ∀ v, A (B t v) (X v))
    (hy : ∀ v w, A v w → B t w = Y v) :
    Heis A U t B (C - (Complex.I / h) • (X - Y)) := by
  intro x y ha
  have hv : HasDerivAt (fun s => U (-s) x) ((Complex.I / h) • U (-t) y) t := by
    simpa only [neg_smul, one_smul, neg_div, neg_neg]
      using! (u.equation ha (-t)).scomp t (hasDerivAt_id' t).neg
  have hd : HasDerivAt (fun s => B s (U (-s) x))
      (C (U (-t) x) + B t ((Complex.I / h) • U (-t) y)) t :=
    ((ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt t db).clm_apply hv
  refine (evo_deriv u hd (hx _)).congr_deriv ?_
  rw [rot_apply, sub_apply, smul_apply, sub_apply, smul_sub, map_smul,
    hy _ _ (u.comm ha _), neg_div, neg_smul, sub_sub_eq_add_sub, ← sub_eq_add_neg]

lemma heis_bound (u : IsEvolution A h U) (sa : SelfAdjointGraph A)
    {C : ℝ → H →L[ℂ] H} {J : Set ℝ} (cv : Convex ℝ J) (h0 : 0 ∈ J)
    (d : ∀ t ∈ J, Heis A U t B (C t))
    {M : ℝ} (hc : ∀ t ∈ J, ‖C t‖ ≤ M) (ht : t ∈ J) :
    ‖rot U (-t) (B 0) - B t‖ ≤ M * ‖t‖ := by
  conv_lhs => rw [← rot_cancel u t (B t), ← rot_sub]
  refine (rot_norm _ _).trans ((B 0 - rot U t (B t)).opNorm_le_bound
    (mul_nonneg ((norm_nonneg _).trans (hc t ht)) (norm_nonneg _)) ?_)
  intro x
  refine closure_minimal ?_ (isClosed_le
    (continuous_norm.comp (B 0 - rot U t (B t)).continuous)
    (continuous_const.mul continuous_norm)) (sa.dense x)
  rintro x ⟨y, ha⟩
  have db s hs : HasDerivWithinAt (fun s => rot U s (B s) x) (rot U s (C s) x) J s :=
    (d s hs x y ha).hasDerivWithinAt
  have bound s hs : ‖rot U s (C s) x‖ ≤ M * ‖x‖ :=
    ((rot U s (C s)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((rot_norm _ _).trans (hc s hs)) (norm_nonneg _))
  have h := cv.norm_image_sub_le_of_norm_hasDerivWithin_le db bound ht h0
  rw [rot_zero u, zero_sub, norm_neg, mul_right_comm] at h
  exact h

end Evolution

/-! ### Second derivatives -/

section D

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Differentiate first along u, then along v. -/
def dd (f : X → ℂ) (u v x : X) : ℂ :=
  fderiv ℝ (fun y => fderiv ℝ f y u) x v

lemma dd_comp {f : Y → ℂ} (hf : ContDiff ℝ ∞ f)
    {p : X → Y} (hp : ContDiff ℝ ∞ p)
    {u v x : X} {w z : Y} (hu : ∀ x, fderiv ℝ p x u = w) (hv : fderiv ℝ p x v = z) :
    dd (fun x => f (p x)) u v x = dd f w z (p x) := by
  have e (x) : fderiv ℝ (fun x => f (p x)) x u = fderiv ℝ f (p x) w := by
    fd lhs [hf, hp]; rw [hu]
  unfold dd
  simp_rw [e]
  have hd : ContDiff ℝ ∞ (fun y => fderiv ℝ f y w) := by cd [hf]
  -- use chain rule
  have h := ((hd.differentiable (by simp) (p x)).hasFDerivAt.comp x
    ((hp.differentiable (by simp) x).hasFDerivAt)).fderiv
  rw [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, hv]

variable {f : X → ℂ}

lemma dd_star (hf : ContDiff ℝ ∞ f) (u v x : X) :
    dd (fun x => conj (f x)) u v x = conj (dd f u v x) := by
  have h {g : X → ℂ} (hg : ContDiff ℝ ∞ g) (x u) :
      fderiv ℝ (fun x => conj (g x)) x u = conj (fderiv ℝ g x u) := by fd lhs [hg]
  unfold dd
  simp_rw [h hf]
  exact h (by cd [hf]) _ _

private lemma dd_hess (hf : ContDiff ℝ ∞ f) (u v x : X) :
    dd f u v x = fderiv ℝ (fderiv ℝ f) x v u := by
  unfold dd
  fd lhs [hf]

private lemma dd_polar (hf : ContDiff ℝ ∞ f) (u v x : X) :
    dd f u u x - dd f v v x = dd f (u+v) (u-v) x := by
  simp only [dd_hess hf, map_sub, sub_apply, map_add]
  rw [hf.contDiffAt.isSymmSndFDerivAt (by simp) u v]
  abel

end D

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped SchwartzMap Laplacian LineDeriv

variable (E) in
abbrev basis := stdOrthonormalBasis ℝ E

/-- Differential expression for the Hamiltonian with potential W instead of the
original U; V is used below for U. -/
private def expr (h : ℝ) (W : E → ℝ) (f : E → ℂ) (x : E) : ℂ :=
  -(h ^ 2 / 2 : ℝ) * (∑ i, dd f (basis E i) (basis E i) x) - W x * f x

variable {V W : E → ℝ} {h : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma lap_eq (f : 𝓢(E, ℂ)) (x : E) :
    (Δ f) x = ∑ i, dd f (basis E i) (basis E i) x := by
  rw [f.laplacian_eq_sum (basis E), sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [funext (SchwartzMap.lineDerivOp_apply_eq_fderiv (basis E i) f)]
  rfl

private lemma expr_graph (hw : Nice W) {f : E → ℂ} (hf : Nice f)
    (e : ∀ x, f x ≠ 0 → V x = W x) (h : ℝ) :
    ∃ u v : Wave E, u =ᵐ[volume] f ∧ v =ᵐ[volume] expr h W f ∧ graph V h u v := by
  let g := hf.compact.toSchwartzMap hf.smooth
  let u := g.toLp 2 volume
  let l := (Δ g).toLp 2 volume
  let B := fun x => (W x : ℂ)
  have hw' : MemLp W ⊤ := hw.cont.memLp_of_hasCompactSupport hw.compact
  have hu : u =ᵐ[volume] f := g.coeFn_toLp 2 volume
  let c : ℂ := -(h ^ 2 / 2 : ℝ)
  refine ⟨u, c • l - mult B u, hu, (Lp.coeFn_sub _ _).trans ?_,
    graph_test hw' g hf.compact e⟩
  filter_upwards [Lp.coeFn_smul c l, (Δ g).coeFn_toLp 2 volume, mult_ae hw'.ofReal u, hu]
    with y h1 h2 h3 h4
  change mult B u y = _ at h3
  rw [Pi.sub_apply, h1, h3, h4, Pi.smul_apply, h2, lap_eq]
  rfl

variable {u v : Wave E}

private lemma expr_test (wp : WellPosed V h) (hw : Nice W) (ha : graph V h u v)
    {f : E → ℂ} (hf : Nice f) (e : ∀ x, f x ≠ 0 → V x = W x) :
    (∫ x, conj (f x) * v x) = ∫ x, conj (expr h W f x) * u x := by
  obtain ⟨F, G, hf, hg, p⟩ := expr_graph hw hf e h
  have eqn := ((wp.selfAdjoint.iff_adjoint _ _).mp ha _ _ p).symm
  rw [Wave.inner_eq, Wave.inner_eq] at eqn
  refine Eq.trans (integral_congr_ae ?_) (eqn.trans (integral_congr_ae ?_))
  · filter_upwards [hf] with x hx; rw [hx]
  · filter_upwards [hg] with x hx; rw [hx]

private lemma expr_test' (wp : WellPosed V h) (hw : Nice W) (ha : graph V h u v)
    {f : E → ℂ} (hf : Nice f) (e : ∀ x, f x ≠ 0 → V x = W x) :
    (∫ x, f x * v x) = ∫ x, expr h W f x * u x := by
  have he (x) (hx : conj (f x) ≠ 0) : V x = W x := e x (by simpa using hx)
  simpa only [expr, dd_star hf.smooth, map_sub, map_mul, map_neg, map_sum,
    Complex.conj_ofReal, starRingEnd_self_apply] using expr_test wp hw ha hf.star he

/-! ### Left and right action on a kernel -/

/-- Insert in the first spatial slot. -/
def vx (x : E) : ST E := (0, x, 0)

/-- Insert in the second spatial slot (meaning depends on coordinates: second endpoint,
displacement or momentum). -/
def vy (y : E) : ST E := (0, 0, y)

variable {K : ST E → ℂ}

private def act (h : ℝ) (W : E → ℝ) (K : ST E → ℂ) (p : ST E → E)
    (d : E → ST E) (z : ST E) : ℂ :=
  -(h^2 / 2 : ℝ) * (∑ i, dd K (d (basis E i)) (d (basis E i)) z) - W (p z) * K z

omit [MeasurableSpace E] [BorelSpace E] in
private lemma act_nice (hw : Nice W) (hk : Nice K) (h : ℝ) {p : ST E → E}
    (hp : ContDiff ℝ ∞ p) (d : E → ST E) : Nice (act h W K p d) := by
  unfold act
  refine Nice.sub (Nice.mul_left (Nice.sum (fun i => ?_) _) contDiff_const)
    (hk.mul_left (by cd [hw.smooth, hp]))
  exact (hk.D _).D _

private def left (h : ℝ) (W : E → ℝ) (K : ST E → ℂ) :=
  act h W K (fun z => z.2.1) vx

private def right (h : ℝ) (W : E → ℝ) (K : ST E → ℂ) :=
  act h W K (fun z => z.2.2) vy

lemma Nice.kernel (hk : Nice K) (t : ℝ) : IsKernel (Weyl.slice K t) :=
  compact_kernel (hk.slice t).cont (hk.slice t).compact

private lemma rows {K L : E × E → ℂ} (hk : IsKernel K) (hl : IsKernel L)
    (eqn : ∀ x, (∫ y, K (x, y) * v y) = ∫ y, L (x, y) * u y) :
    kernelOp K v = kernelOp L u :=
  Lp.ext ((hk.ae v).trans ((EventuallyEq.of_eq (funext eqn)).trans (hl.ae u).symm))

private lemma on_right (wp : WellPosed V h) (hw : Nice W) (hk : Nice K)
    (he : ∀ z, K z ≠ 0 → V z.2.2 = W z.2.2)
    (ha : graph V h u v) (t : ℝ) :
    kernelOp (slice K t) v = kernelOp (slice (right h W K) t) u := by
  have nr : Nice (right h W K) := act_nice hw hk _ (by cd) _
  refine rows (hk.kernel t) (nr.kernel t) (fun x => ?_)
  have row : Nice (fun y => K (t, x, y)) := (hk.slice t).slice x
  refine (expr_test' wp hw ha row (fun y => he (t, x, y))).trans ?_
  have ddRow e y : dd (fun y => K (t, x, y)) e e y = dd K (vy e) (vy e) (t, x, y) :=
    dd_comp hk.smooth (by cd) (fun _ => by fd; rfl) (by fd; rfl)
  simp only [expr, ddRow]
  rfl

private lemma on_left (wp : WellPosed V h) (hw : Nice W) (hk : Nice K)
    (he : ∀ z, K z ≠ 0 → V z.2.1 = W z.2.1) (t : ℝ) (w : Wave E) :
    graph V h (kernelOp (slice K t) w) (kernelOp (slice (left h W K) t) w) := by
  apply (wp.selfAdjoint.iff_adjoint _ _).mpr
  have nl : Nice (left h W K) := act_nice hw hk _ (by cd) _
  intro u v ha
  rw [(hk.kernel t).inner, (nl.kernel t).inner]
  suffices kernelOp (adj (slice K t)) v = kernelOp (adj (slice (left h W K) t)) u by
    rw [this]
  refine rows (hk.kernel t).adj (nl.kernel t).adj (fun y => ?_)
  have col : Nice (fun x => K (t, x, y)) :=
    hk.comp (by cd) _ (continuous_fst.comp continuous_snd) (fun _ => rfl)
  refine (expr_test wp hw ha col (fun x => he (t, x, y))).trans ?_
  have ddCol e x : dd (fun x => K (t, x, y)) e e x = dd K (vx e) (vx e) (t, x, y) :=
    dd_comp hk.smooth (by cd) (fun _ => by fd; rfl) (by fd; rfl)
  simp only [expr, ddCol]
  rfl

/-! ### Commutator in centered coordinates -/

/-- Positive time direction. -/
def vt : ST E := (1, 0, 0)

def potDiff (W : E → ℝ) (x d : E) : ℝ :=
  W (x + (2:ℝ)⁻¹ • d) - W (x - (2:ℝ)⁻¹ • d)

/-- Heisenberg kernel derivative in centered coordinates. -/
def P (h : ℝ) (W : E → ℝ) (F : ST E → ℂ) (z : ST E) : ℂ :=
  fderiv ℝ F z vt +
    Complex.I * h * (∑ i, dd F (vx (basis E i)) (vy (basis E i)) z) +
    Complex.I / h * potDiff W z.2.1 z.2.2 * F z

variable {F : ST E → ℂ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma dd_center (hf : Nice F) (hk : Nice K)
    (he : K = fun z => F (center z)) (e : E) (z : ST E) :
    dd K (vx e) (vx e) z - dd K (vy e) (vy e) z = 2 * dd F (vx e) (vy e) (center z) := by
  have plus (z) : fderiv ℝ center z (vx e + vy e) = vx e := by
    unfold center mid
    fd
    simp only [vx, vy, Prod.mk_add_mk, add_zero, zero_add, sub_self]
    rw [← two_smul ℝ e, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have minus : fderiv ℝ center z (vx e - vy e) = vy e + vy e := by
    unfold center mid
    fd
    simp only [vx, vy, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, zero_sub,
      sub_neg_eq_add, add_neg_cancel, smul_zero]
  rw [dd_polar hk.smooth, he,
    dd_comp hf.smooth (by unfold center mid; cd) plus minus]
  rw [dd, map_add, two_mul]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma P_center (hf : Nice F) (hk : Nice K)
    (he : K = fun z => F (center z)) (W : E → ℝ) (hh : 0 < h) (z : ST E) :
    P h W F (center z) = fderiv ℝ K z vt -
      Complex.I / h * (left h W K z - right h W K z) := by
  have pd : potDiff W (center z).2.1 (center z).2.2 = W z.2.1 - W z.2.2 := by
    change W (endpoints (center z)).2.1 - W (endpoints (center z)).2.2 = _
    rw [endpoints_center]
  have td : fderiv ℝ K z vt = fderiv ℝ F (center z) vt := by
    rw [he]; unfold center mid vt; fd lhs [hf.smooth]
    simp only [add_zero, smul_zero, sub_zero]
  rw [P, td, pd, Complex.ofReal_sub, left, right, act, act,
    sub_sub_sub_comm (_ * _) (_ * _), ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [dd_center hf hk he, ← Finset.mul_sum]
  rw [he]
  suffices ∀ a b s u v : ℂ,
      a + Complex.I * h * s + Complex.I / h * (u-v) * b =
      a - Complex.I / h * (-(h ^ 2 / 2 : ℝ) * (2 * s) - (u * b - v * b)) from
    this _ _ _ _ _
  intro a b s u v
  push_cast
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring

lemma heis_kernel (hh : 0 < h) (wp : WellPosed V h) (hw : Nice W)
    (hk : Nice K) (hf : Nice F) (he : K = fun z => F (center z))
    (hs : ∀ z, K z ≠ 0 → V z.2.1 = W z.2.1 ∧ V z.2.2 = W z.2.2) (t : ℝ) :
    Heis (graph V h) (evolution V h) t (fun s => kernelOp (slice K s))
      (kernelOp (fun z => P h W F (center (t, z)))) := by
  let K' := fun z => fderiv ℝ K z vt
  have ht : Nice K' := hk.D vt
  have X : Nice (left h W K) := act_nice hw hk _ (by cd) _
  have Y : Nice (right h W K) := act_nice hw hk _ (by cd) _
  have e : (fun z => P h W F (center (t, z))) = slice K' t -
      (Complex.I / h) • (slice (left h W K) t - slice (right h W K) t) :=
    funext fun z => P_center hf hk he W hh _
  have D := (X.kernel t).sub (Y.kernel t)
  rw [e, kernelOp_sub (ht.kernel t) (D.smul _), kernelOp_smul D,
    kernelOp_sub (X.kernel t) (Y.kernel t)]
  refine heis_of_graph wp.isEvolution ?_ _ _
    (on_left wp hw hk (fun z hz => (hs z hz).1) t)
    (fun _ _ ha => on_right wp hw hk (fun z hz => (hs z hz).2) ha t)
  exact kernelOp_time hk t

/-! ### Action on a Weyl kernel

Compute the centered derivative P exactly at amplitude level. The Laplacian
difference has become mixed derivatives, giving momentum transport plus a term
involving a derivative of the cutoff. A secant for the smooth potential replacement
allows exact integration by parts, producing force transport at the diagonal.
-/

variable {b : ST E → ℂ} {c : E → ℂ} {s : E × E → E}

section
omit [MeasurableSpace E] [BorelSpace E]

/-- The amplitude extending the transport derivative; if the secant and cutoff are even
so is this amplitude. The Heisenberg derivative of a cutoff Weyl operator corresponds to this
amplitude plus `ih` times `fringe` (below). -/
def principal (c : E → ℂ) (b : ST E → ℂ) (s : E × E → E) (q : More E) : ℂ :=
  c q.2 * fderiv ℝ b q.1 (1, -q.1.2.2, -s (q.1.2.1, q.2))

/-- Terms involving a derivative of the cutoff. Odd when the cutoff is even. -/
def fringe (c : E → ℂ) (b : ST E → ℂ) (q : More E) : ℂ :=
  ∑ i, fderiv ℝ c q.2 (basis E i) * fderiv ℝ b q.1 (vx (basis E i))

private def pushTerm (c : E → ℂ) (b : ST E → ℂ) (s : E × E → E) (q : More E) : ℂ :=
  c q.2 * fderiv ℝ b q.1 (vy (s (q.1.2.1, q.2)))

omit [FiniteDimensional ℝ E] in
private lemma coupled (hc : Nice c) (hb : Nice b)
    {v : More E → ST E} (hv : ContDiff ℝ ∞ v) :
    Nice (fun q => c q.2 * fderiv ℝ b q.1 (v q)) := by
  refine ⟨by cd [hc.smooth, hb.smooth, hv], ?_⟩
  refine .of_support_subset_isCompact (hb.compact.prod hc.compact) (fun q h => ?_)
  exact ⟨d_mem (right_ne_zero_of_mul h), subset_tsupport c (left_ne_zero_of_mul h)⟩

omit [FiniteDimensional ℝ E] in
lemma nice_principal (hc : Nice c) (hb : Nice b) (ds : ContDiff ℝ ∞ s) :
    Nice (principal c b s) :=
  coupled hc hb (by cd [ds])

omit [FiniteDimensional ℝ E] in
private lemma nice_pushTerm (hc : Nice c) (hb : Nice b) (ds : ContDiff ℝ ∞ s) :
    Nice (pushTerm c b s) :=
  coupled hc hb (by unfold vy; cd [ds])

lemma nice_fringe (hc : Nice c) (hb : Nice b) : Nice (fringe c b) :=
  Nice.sum (fun _ => (hb.D _).sep (hc.D _)) _

omit [FiniteDimensional ℝ E] in
lemma principal_mem {q} (h : principal c b s q ≠ 0) : q.1 ∈ tsupport b :=
  d_mem (right_ne_zero_of_mul h)

lemma fringe_mem {q} (h : fringe c b q ≠ 0) : q.1 ∈ tsupport b := by
  unfold fringe at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact d_mem (right_ne_zero_of_mul hi)

omit [FiniteDimensional ℝ E] in
private lemma first (hc : Nice c) (hb : Nice b)
    (r : ℝ) (e : E) (q : ST E × E) :
    fderiv ℝ (integrand h (cut c b)) q ((r, e, 0), 0) =
      integrand h (cut c (fun z => fderiv ℝ b z (r, e, 0))) q := by
  unfold integrand atMid cut
  fd lhs [hc.smooth, hb.smooth, smooth_cisH h]
  simp only [inner_zero_left, inner_zero_right, map_zero, add_zero, zero_mul, zero_add]

omit [FiniteDimensional ℝ E] in
private lemma second (hc : Nice c) (hb : Nice b)
    (t : ℝ) (x d p e : E) :
    fderiv ℝ (integrand h (cut c b)) ((t, x, d), p) (vy e, 0) =
      factor E h * cisH h ⟪d, p⟫_ℝ *
       (fderiv ℝ c d e * b (t, x, p) +
        (Complex.I / h) * c d * (⟪e, p⟫_ℝ : ℂ) * b (t, x, p)) := by
  unfold integrand atMid cut vy
  fd lhs [hc.smooth, hb.smooth, deriv_cisH h]
  rw [inner_zero_right, add_zero, show ((0, 0, 0) : ST E) = 0 from rfl, map_zero,
    mul_zero, add_zero, Complex.real_smul]
  ring

private lemma sum_vx (L : ST E →L[ℝ] ℂ) (p : E) :
    ∑ i, (⟪basis E i, p⟫_ℝ : ℂ) * L (vx (basis E i)) = L (vx p) := by
  let P : E →L[ℝ] ST E :=
    (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
  have e := congrArg (fun x => L (P x)) ((basis E).sum_repr' p)
  simp only [map_sum, map_smul, Complex.real_smul] at e
  exact e

private lemma mixed (hc : Nice c) (hb : Nice b) (t : ℝ) (x d p : E) :
    (∑ i, dd (integrand h (cut c b)) (vx (basis E i), 0) (vy (basis E i), 0) ((t, x, d), p)) =
      factor E h * cisH h ⟪d, p⟫_ℝ *
        (fringe c b ((t, x, p), d) + (Complex.I/h) * c d * fderiv ℝ b (t, x, p) (vx p)) := by
  simp only [dd, vx, first hc hb]
  simp_rw [second hc (hb.D _), ← Finset.mul_sum, Finset.sum_add_distrib]
  simp_rw [mul_assoc (Complex.I / h * c d), ← Finset.mul_sum]
  rw [show ((0, p, 0) : ST E) = vx p from rfl, ← sum_vx]
  rfl

private lemma kinetic_alg (hh : 0 < h) (a b c t x y f : ℂ) :
    a * (b * (c * t)) + Complex.I * h * (a*b * (f + Complex.I / h * c * x))
      - a * (b * (c * y)) =
      a * (b * (c * (t-x-y))) + Complex.I * h * (a * (b * f)) := by
  linear_combination a*b*c*x * phase_cancel hh

private lemma kinetic (hh : 0 < h) (hc : Nice c) (hb : Nice b) (z : ST E) (p : E) :
    fderiv ℝ (integrand h (cut c b)) (z, p) (vt, 0) + Complex.I * h *
      (∑ i, dd (integrand h (cut c b)) (vx (basis E i), 0) (vy (basis E i), 0) (z, p))
      - integrand h (pushTerm c b s) (z, p) =
    integrand h (principal c b s) (z, p) + Complex.I * h * integrand h (fringe c b) (z, p) := by
  obtain ⟨t, x, d⟩ := z
  rw [vt, first hc hb, mixed hc hb]
  simp only [integrand, atMid, cut, pushTerm, principal]
  have sum (q : E) : ((1, -p, -q) : ST E) = vt - vx p - vy q := by simp [vt, vx, vy]
  rw [sum, map_sub, map_sub]
  exact kinetic_alg hh _ _ _ _ _ _ _

end

private lemma potential (hh : 0 < h) (hc : IsCutoff c) (hb : Nice b)
    (hs : ∀ x d, potDiff W x d = ⟪d, s (x, d)⟫_ℝ) (z : ST E) :
    Complex.I / h * potDiff W z.2.1 z.2.2 * ampMid h (cut c b) z =
      -ampMid h (pushTerm c b s) z := by
  obtain ⟨t, x, d⟩ := z
  have dn (p : E) : fderiv ℝ (atMid (cut c b) (t, x, d)) p (s (x, d)) =
      atMid (pushTerm c b s) (t, x, d) p := by
    unfold atMid cut pushTerm
    fd lhs [hb.smooth]
    rfl
  have ha : Nice (atMid (cut c b) (t, x, d)) :=
    (nice_atMid (hc.cut hb)).slice _
  rw [hs, ampMid, mul_assoc, osc_ibp ha hh]
  simp only [dn]
  rw [← mul_assoc, mul_comm _ (Complex.I * _), phase_cancel hh, neg_one_mul]
  rfl

private lemma dd_integral {f : ST E × E → ℂ} (hf : Nice f) (u v z : ST E) :
    dd (fun z => ∫ p, f (z, p)) u v z = ∫ p, dd f (u, 0) (v, 0) (z, p) := by
  rw [dd]
  simp_rw [hf.D_integral]
  exact (hf.D (u, 0)).D_integral z v

private lemma integrate_eq {ι : Type} [Fintype ι]
    {f g a b : E → ℂ} {d : ι → E → ℂ} {k : ℂ}
    (h : ∀ p, f p + k * (∑ i, d i p) - g p = a p + k * b p)
    (hf : Integrable f) (hg : Integrable g) (ha : Integrable a) (hb : Integrable b)
    (hd : ∀ i, Integrable (d i)) :
    (∫ p, f p) + k * (∑ i, ∫ p, d i p) - (∫ p, g p) = (∫ p, a p) + k * ∫ p, b p := by
  have hi := (integrable_finsetSum Finset.univ (fun i _ => hd i)).const_mul k
  rw [← integral_finsetSum _ (fun i _ => hd i), ← integral_const_mul, ← integral_add hf hi,
    ← integral_sub _ hg, ← integral_const_mul, ← integral_add ha (hb.const_mul _)]
  · exact integral_congr_ae (.of_forall h)
  · exact hf.add hi

/-- Exact amplitude-level commutator formula. See `heis_kernel` for the kernel
derivative it computes. -/
lemma P_cut (hh : 0 < h) (hc : IsCutoff c) (hb : Nice b)
    (ds : ContDiff ℝ ∞ s) (hs : ∀ x d, potDiff W x d = ⟪d, s (x, d)⟫_ℝ) (z : ST E) :
    P h W (ampMid h (cut c b)) z =
      ampMid h (principal c b s) z + Complex.I * h * ampMid h (fringe c b) z := by
  have n := nice_integrand (hc.cut hb) h
  rw [P, potential hh hc hb hs, ← sub_eq_add_neg]
  simp only [ampMid_eq, n.D_integral, dd_integral n]
  refine integrate_eq (kinetic hh hc.nice hb z) (((n.D _).slice z).integrable)
    (((nice_integrand (nice_pushTerm hc.nice hb ds) h).slice z).integrable)
    (((nice_integrand (nice_principal hc.nice hb ds) h).slice z).integrable)
    (((nice_integrand (nice_fringe hc.nice hb) h).slice z).integrable) ?_
  exact fun i => (((n.D _).D _).slice z).integrable

end OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl
