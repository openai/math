module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Arc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterShootImpl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.Fine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Stencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Emitter arc for chamber I

A variant of V's backward shooting for the emitter arc. Here we work
on a *tail* and use slope variables, with one component shot forward
(the stable direction transverse to the null cone). We solve the
resulting recurrence along with the clock matching equation and the
marker for normalization of the squared speed on the initial seam.

The metric error decays exponentially; we zoom in on the red ray
by another exponential to obtain limiting update rules which are
linear, strictly contractive. These rules asymptotically decouple:
forward update for one slope component and backward updates for the
rest, including the clock. We also handle dependence on a real
parameter to shoot an arc.

`Arcs.seams` gives families of these matched orbits. We join up the
physical geodesics in `Arcs.Matched.track`, and check that launch
data for the timelike family form a regular C¹ arc. See `ArcAPI.shoot`
for the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

namespace Arcs

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## A recurrence lemma

Families of one-sided orbits of a contractive stencil (depending on
neighboring rows and a common parameter), with a distinguished update
for the initial row.
-/

namespace Solve

open SmoothBranching.Hb.Stencil Metric

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {κ : ℝ}

def Small (κ : ℝ) (f : ℝ × Tray S → S) : Prop :=
  ∀ x ∈ closedBall 0 1, ContDiffAt ℝ 2 f x ∧ jnorm 2 f x ≤ κ

abbrev Gate (S : Type) := ℝ × Tray S → S

lemma small [ProperSpace S] {f : ℕ → Gate S} {L : ℝ × Tray S →L[ℝ] S}
    (hf : ∀ x, TendsCAt 2 atTop f L x) (hk : ‖L‖ < κ) :
    Small κ L ∧ ∀ᶠ n in atTop, Small κ (f n) := by
  have h x (hx : x ∈ closedBall 0 1) : jnorm 2 L x < κ := by
    rw [jnorm_succ', show fderiv ℝ ⇑L = fun _ => L from funext fun _ => L.fderiv, jnorm_const]
    refine (max_le ?_ le_rfl).trans_lt hk
    exact (L.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hx))
  refine ⟨fun x hx => ⟨L.contDiff.contDiffAt, (h x hx).le⟩, ?_⟩
  apply (isCompact_closedBall _ _).eventually_all
  intro x hx
  exact ((hf x).eventually_contDiffAt le_rfl (by decide)).and
    (((hf x).tendsto_jnorm le_rfl).eventually (ge_mem_nhds (h x hx)))

def frame (h : κ ∈ Ico 0 1) : Frame S where
  K _ := closedBall 0 1
  closed _ := isClosed_closedBall
  convex _ := convex_closedBall _ _
  zero _ := mem_closedBall_self zero_le_one
  R := 1
  bound := mem_closedBall_zero_iff.mp
  τ := 1
  τ_ge := le_rfl
  κ := κ
  κ_nn := h.1
  κ_lt := h.2

lemma bounds (h : κ ∈ Ico 0 1) {f : ℝ → Update S} (hf : ∀ i, Small κ (joint f i))
    {t : ℝ} (ht : ‖t‖ ≤ 1) :
    Bounds (frame h) 1 κ f t := by
  have each i x (hx : x ∈ (frame h).domain i) := hf i (t, x)
    (mem_closedBall_zero_iff.mpr (by
      simp only [Prod.norm_def, max_le_iff]
      exact ⟨ht, mem_closedBall_zero_iff.mp hx.1,
        mem_closedBall_zero_iff.mp hx.2.1, mem_closedBall_zero_iff.mp hx.2.2⟩))
  have df i x hx := (((each i x hx).1.differentiableAt (by decide)).hasFDerivAt).comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  refine ⟨⟨?_, fun i x hx => (df i x hx).differentiableAt, ?_⟩,
    fun i x hx => (each i x hx).1, fun i x hx => (each i x hx).2⟩
  · intro i x hx
    exact mem_closedBall_zero_iff.mpr ((norm_le_jnorm 2 (joint f i) (t, x)).trans
      ((each i x hx).2.trans h.2.le))
  · intro d _ _ C hC i x hx v hv
    have ew (j : ℤ) : ((frame h : Frame S).w j) = 1 := one_pow _
    simp only [Frame.Fits, ew, one_pow, mul_one] at hv ⊢
    change ‖fderiv ℝ (joint f i ∘ fun y => (t, y)) x v‖ ≤ κ * C
    rw [(df i x hx).fderiv]
    have hb := (fderiv_le_jnorm (by decide)).trans (each i x hx).2
    refine (ContinuousLinearMap.le_of_opNorm_le _ hb (0, v)).trans
      (mul_le_mul_of_nonneg_left ?_ h.1)
    simpa only [Prod.norm_def, norm_zero, max_le_iff] using And.intro hC hv

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
def rows (a : ℤ → Gate S) : ℝ → Update S :=
  fun t i x => a i (t, x)

omit [NormedAddCommGroup S] [NormedSpace ℝ S] in
lemma joint_rows (a : ℤ → Gate S) (i : ℤ) : joint (rows a) i = a i := rfl

structure Solution (head reg : ℕ → Gate S) (N : ℕ) (t : ℝ) (w : ℕ → S) : Prop where
  bound (n : ℕ) : ‖w n‖ ≤ 1
  first : ∃ x, head N (t, x, w N, w (N+1)) = w N
  later (n : ℕ) : N ≤ n → reg n (t, w n, w (n+1), w (n+2)) = w (n+1)

/-- Solve starting at a late initial row N (with the head gate);
get C¹ dependence on t, even as N goes to infinity. To use
`Hb.Stencil` we offset by N and pad with extra rows, also using
the head gate on those rows. -/
lemma exists_solution [ProperSpace S] {head reg : ℕ → Gate S}
    {L R : ℝ × Tray S →L[ℝ] S}
    (hL : ‖L‖ < 1) (hR : ‖R‖ < 1)
    (hh : ∀ x, TendsCAt 2 atTop head L x)
    (hr : ∀ x, TendsCAt 2 atTop reg R x) :
    ∃ (w : ℕ → ℝ → ℕ → S) (w₀ : ℝ → S),
      (∀ᶠ N in atTop, ∀ t : ℝ, ‖t‖ ≤ 1 → Solution head reg N t (w N t)) ∧
      (∀ t : ℝ, ‖t‖ < 1 → TendsCAt 1 atTop (fun N x => w N x N) w₀ t) := by
  obtain ⟨κ, hlo, hhi⟩ := exists_between (max_lt hL hR)
  have hk : κ ∈ Ico 0 1 := ⟨(norm_nonneg L).trans ((le_max_left ..).trans hlo.le), hhi⟩
  obtain ⟨sl, sh⟩ := small hh ((le_max_left ..).trans_lt hlo)
  obtain ⟨sr, sg⟩ := small hr ((le_max_right ..).trans_lt hlo)
  let outer i : Gate S := if i ≤ (0 : ℤ) then L else R
  let inner N i := if i ≤ (0 : ℤ) then head N else reg (N + (i-1).toNat)
  have so i : Small κ (joint (rows outer) i) := by
    rw [joint_rows]; unfold outer; split <;> assumption
  have si : ∀ᶠ N in atTop, ∀ i, Small κ (joint (rows (inner N)) i) := by
    filter_upwards [sh, eventually_forall_ge_atTop.mpr sg] with N hh hg i
    rw [joint_rows]
    unfold inner
    split
    · exact hh
    · exact hg _ (Nat.le_add_right ..)
  refine ⟨fun N t n => solve (rows (inner N) t) (n - (N : ℤ)),
    fun t => solve (rows outer t) 0, ?_, ?_⟩
  · filter_upwards [si] with N h t ht
    let y := solve (rows (inner N) t)
    have hy := (bounds hk h ht).good.solves
    have eqn i : inner N i (t, y (i-1), y i, y (i+1)) = y i := hy.eqn i
    refine ⟨fun n => mem_closedBall_zero_iff.mp (hy.mem _), ⟨y (0-1), ?_⟩, ?_⟩
    · simpa [inner, y] using eqn 0
    · intro n hn
      let i : ℤ := ↑(n+1 : ℕ) - N
      specialize eqn i
      unfold inner at eqn
      rw [ite_eq_right (show ¬ i ≤ 0 by dsimp [i]; omega),
        show N + (i-1).toNat = n by dsimp [i]; omega,
        show i - 1 = n - (N : ℤ) by dsimp [i]; omega,
        show i + 1 = ↑(n+2 : ℕ) - N by dsimp [i]; omega] at eqn
      exact eqn
  · intro t ht
    have hn := (continuous_norm.tendsto t).eventually (ge_mem_nhds ht)
    simp only [sub_self]
    apply tends_solve _ hk.1 (hn.mono fun _ => bounds hk so)
    · filter_upwards [prod_mem_prod si hn] with z hz using bounds hk hz.1 hz.2
    · intro i x _
      simp only [joint_rows]
      refine TendsCAt.of_le (n := 2) ?_ (by decide)
      by_cases hi : i ≤ 0
      · simp only [inner, outer, ite_eq_left hi]
        exact hh _
      · simp only [inner, outer, ite_eq_right hi]
        exact (hr _).reindex (tendsto_add_atTop_nat _)

end Solve

/-! ## Linearized limit in C² -/

lemma zoom {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ i, r i ≠ 0)
    {f : ℕ → E → F} {g : E → F} {x : E}
    (h : TendsCAt 2 atTop f g x) (y : E) :
    TendsCAt 2 atTop
      (fun i z => (r i)⁻¹ • (f i (x + r i • z) - f i x))
      (fderiv ℝ g x) y := by
  have h₁ := h.of_le (m := 1) (by decide)
  have ha : TendsCAt 1 atTop (fun i z => x + r i • z) (fun _ => x) y := by
    simpa only [zero_smul, add_zero] using (tendsCAt_fixed (n := 1) (x := y) (c := x)).add
      ((tendsCAt_const hr).smul tendsCAt_id)
  refine .succ_of_hasFDerivAt (N := 1) ?_ ?_ (.of_forall fun _ => (fderiv ℝ g x).hasFDerivAt)
    (ha.andThen (h.fderiv_right le_rfl))
  · refine (h₁.reindex tendsto_fst).tendsto_smul_sub tendsto_const_nhds ha.tendsto ?_
    simpa [inv_smul_smul₀ (hn _)] using
      (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 y))
  · filter_upwards [(tendsto_fst.prodMk ha.tendsto).eventually
        (h₁.eventually_contDiffAt le_rfl (by decide))] with ⟨i, z⟩ cd
    have dz := (cd.differentiableAt (by decide)).hasFDerivAt.comp z
      (((hasFDerivAt_id _).const_smul (r i)).const_add x)
    refine ((dz.sub_const (f i x)).const_smul (r i)⁻¹).congr_fderiv ?_
    ext
    simp [inv_smul_smul₀ (hn _)]

open SmoothBranching.Emitter SmoothBranching.Slope SmoothBranching.Emitter.Facet

abbrev Phase := ℝ × V 5
abbrev State := Phase × ℝ

/-- Zoom coordinates. The metric error is small on scale `δ^n`.
We zoom at red by a slower exponential `u^n`, also chosen slower than
the decay allowed in the stable component. For the log of the clock
speed, we allow a yet slower exponential `v^n`. -/
structure Glass (p : Profile) (s : Station p) (g : MatField) (r : ℝ)
    extends GoodBasic p s g r where
  e : Phase ≃L[ℝ] Z
  A : ℝ →L[ℝ] ℝ
  B : V 5 ≃L[ℝ] V 5
  ds x : fderiv ℝ s.step s.z (e x) = e (A x.1, B x.2)
  db x : fderiv ℝ (b s.g 0) s.z (e x) = x.1
  δ : ℝ
  δpos : 0 < δ
  fine t : t ∈ uIcc 0 p.P →
    Fine (δ ^ ·) (s.window g) (fun _ => s.g) s.g (Slope.pos t (s.red t))
  u : ℝ
  v : ℝ
  hδ : δ < u
  huv : u < v
  hv : v < 1
  hθ : (s.θ / r) ^ 2 < u
  hA : ‖A‖ < u
  hB : ‖B.symm.toContinuousLinearMap‖ < 1

variable {p : Profile} {s : Station p} {g : MatField} {r ρ : ℝ}

lemma glass (h : Refined ρ p s g) : Nonempty (Glass p s g (Real.exp (-ρ * p.P))) := by
  obtain ⟨e, A, B, hA, hB, he, hb⟩ := h.hyperbolic
  obtain ⟨k, hk, hf⟩ := h.fast
  have hδ : Real.exp (-k) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hk)
  have hθ := pow_lt_one₀ (div_pos h.θ_pos h.ρ_pos).le
    ((div_lt_one h.ρ_pos).mpr h.strong) (show 2 ≠ 0 by decide)
  obtain ⟨u, hu, hul⟩ := exists_between (max_lt hδ (max_lt hθ hA))
  obtain ⟨v, huv, hv⟩ := exists_between hul
  rw [max_lt_iff, max_lt_iff] at hu
  refine ⟨⟨h.toGoodBasic, e, A, B, he, hb, _, Real.exp_pos (-k), ?_, u, v,
    hu.1, huv, hv, hu.2.1, hu.2.2, hB⟩⟩
  intro t ht
  have hp : sp (pos t (s.red t)) ∈ p.D := by
    rw [pos, sp_tx]
    exact h.stays.mem t ht
  refine ⟨h.high _ hp, (h.high _ hp).metric.tendsMetricAt, ?_⟩
  have eq n : (Real.exp (-k) ^ n)⁻¹ = Real.exp (k * (n : ℕ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, mul_neg, neg_neg, mul_comm]
  simp only [eq]
  exact hf _ hp

namespace Glass

variable (a : Glass p s g r)

/-- Decoded slope state on seam n. -/
def slope (n : ℕ) (x : Phase) : Z :=
  s.z + a.u ^ n • a.e x

lemma upos : 0 < a.u := a.δpos.trans a.hδ
lemma vpos : 0 < a.v := a.upos.trans a.huv

lemma u0 : Tendsto (a.u ^ ·) (atTop : Filter ℕ) (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one a.upos.le (a.huv.trans a.hv)

lemma v0 : Tendsto (a.v ^ ·) (atTop : Filter ℕ) (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one a.vpos.le a.hv

/-- A metric-window functional converging on the line from station to
actual window. When zooming, the step along the line to reach that window
is only `δ^n/u^n`: in the limit we just see the derivative along the
phase variation. -/
lemma zoom_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : MatField → Z → F)
    (hf : TendsCAt 2 atTop
      (fun n v => f (Fine.line (a.δ ^ ·) (s.window g) (fun _ => s.g) n v.1) v.2)
      (fun v => f s.g v.2) (0, s.z)) (x : Phase) :
    TendsCAt 2 atTop
      (fun n y => (a.u ^ n)⁻¹ • (f (s.window g n) (a.slope n y) - f s.g s.z))
      (fun y => fderiv ℝ (f s.g) s.z (a.e y)) x := by
  have δ0 := ((Ratio.geom a.δpos).div (Ratio.geom a.upos)).tendsto_zero
    ((div_lt_one a.upos).mpr a.hδ)
  have m := (tendsCAt_const (x := x) (n := 2) δ0).prodMk a.e.contDiff.contDiffAt.tendsCAt
  refine (m.andThen (zoom a.u0 (pow_ne_zero · a.upos.ne') hf _)).congr ?_ ?_
  · filter_upwards with z
    simp only [Prod.fst_add, Prod.smul_fst, zero_add, smul_eq_mul,
      mul_div_cancel₀ _ (pow_ne_zero _ a.upos.ne'), Fine.start]
    rw [Fine.finish (pow_ne_zero · a.δpos.ne')]
    rfl
  · have h := (hf.contDiffAt.differentiableAt (by decide)).hasFDerivAt.comp s.z
      ((hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_id _))
    filter_upwards with y
    exact congrArg (fun L : Z →L[ℝ] F => L (a.e y)) h.fderiv.symm

/- Encoded return (before next zoom), marker and log speed change. -/

def advance (n : ℕ) (x : Phase) : Phase :=
  a.e.symm ((a.u ^ n)⁻¹ • (p.step g n (a.slope n x) - s.z))

def mark (n : ℕ) (x : Phase) : ℝ :=
  (a.u ^ n)⁻¹ * b (s.window g n) 0 (a.slope n x)

def increment (n : ℕ) (x : Phase) : ℝ :=
  (a.v ^ n)⁻¹ * (Real.log (theta g (p.a n) (a.slope n x) (p.a (n+1))) - Real.log s.θ)

lemma mark_tends [Slope.API] (x : Phase) :
    TendsCAt 2 atTop a.mark Prod.fst x := by
  have h := a.fine 0 left_mem_uIcc
  rw [s.red_zero] at h
  have t := a.zoom_line (fun G => b G 0) h.b_line x
  simp only [a.null, sub_zero, a.db] at t
  exact t

lemma advance_tends [Slope.API] (x : Phase) :
    TendsCAt 2 atTop a.advance (fun y => (a.A y.1, a.B y.2)) x := by
  have h := a.zoom_line (fun G y => flow G 0 y p.P)
    (Fine.step_line a.stay.lives a.fine) x
  refine (h.post a.e.symm.contDiff.contDiffAt).congr ?_ ?_
  · filter_upwards with z
    rw [advance, ← a.step_window, show flow s.g 0 s.z p.P = s.z from a.fixed]
  · filter_upwards with y
    change a.e.symm (fderiv ℝ s.step s.z (a.e y)) = _
    rw [a.ds, a.e.symm_apply_apply]

lemma increment_tends [Slope.API] [AffAPI] (x : Phase) :
    TendsCAt 2 atTop a.increment (fun _ => 0) x := by
  have h := a.zoom_line (fun G y => Real.log (theta G 0 y p.P))
    ((Fine.theta_line a.stay.lives a.fine).post (Real.contDiffAt_log.mpr a.θ_pos.ne')) x
  have rat := ((Ratio.geom a.upos).div (Ratio.geom a.vpos)).tendsto_zero
    ((div_lt_one a.vpos).mpr a.huv)
  refine ((tendsCAt_const rat).mul h).congr ?_ (.of_forall (fun _ => zero_mul _))
  filter_upwards with z
  rw [Station.window, theta_window (a.scale _).ne', add_zero, ← p.a_succ, smul_eq_mul,
    div_mul_eq_mul_div, mul_inv_cancel_left₀ (pow_ne_zero _ a.upos.ne'), div_eq_inv_mul]
  rfl

/-! ## Update gates

The unknowns on seam n are:
* phase `xₙ`, meaning the physical slope state is `a.slope n xₙ`;
* `yₙ`, meaning the affine speed is `D θ^n exp(v^n yₙ)` (for desired
  asymptotic coefficient D).

The equations are

* `advance n xₙ = u • xₙ₊₁`;
* `yₙ + increment n xₙ = v * yₙ₊₁`.

To set up the gates for a convergent iteration: shoot forward for the
first phase coordinate; for the other phase coordinates, feed back using
`B⁻¹`; and shoot backward for y.

We also prescribe on the initial seam that the slope marker `b` is
zero or the square of the affine speed, as needed in the null or unit
massive case. For that seam this gives the update in the first phase
coordinate.
-/

abbrev Inputs := ℝ × Hb.Stencil.Tray State

open ContinuousLinearMap in
/-- Limit gate with stable component T. -/
def limit (T : ℝ →L[ℝ] ℝ) : Inputs →L[ℝ] State :=
  let tray := snd ℝ ℝ (Hb.Stencil.Tray State)
  let prev := fst ℝ _ _ ∘L tray
  let next := snd ℝ _ _ ∘L snd ℝ _ _ ∘L tray
  let forward := T ∘L fst ℝ _ _ ∘L fst ℝ _ _ ∘L prev
  let backward := a.u • (a.B.symm.toContinuousLinearMap ∘L
    snd ℝ _ _ ∘L fst ℝ _ _ ∘L next)
  (forward.prod backward).prod (a.v • (snd ℝ _ _ ∘L next))

lemma limit_lt {T : ℝ →L[ℝ] ℝ} (hT : ‖T‖ < 1) : ‖a.limit T‖ < 1 := by
  refine lt_of_le_of_lt ?_ (max_lt hT a.hv)
  refine ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg _).trans (le_max_left ..)) ?_
  rintro ⟨t, x, y, z⟩
  let R := ‖(t, x, y, z)‖
  have h : ‖(t, x, y, z)‖ ≤ R := le_rfl
  change ‖((T x.1.1, a.u • a.B.symm z.1.2), a.v • z.2)‖ ≤ max ‖T‖ a.v * R
  simp only [Prod.norm_def, max_le_iff] at h ⊢
  have hr : 0 ≤ R := norm_nonneg _
  refine ⟨⟨(T.le_opNorm_of_le h.2.1.1.1).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hr), ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg a.upos.le]
    apply mul_le_mul (a.huv.le.trans (le_max_right ..)) _ (norm_nonneg _)
      (a.vpos.le.trans (le_max_right ..))
    exact (a.B.symm.toContinuousLinearMap.le_opNorm_of_le h.2.2.2.1.2).trans
      (mul_le_of_le_one_left hr a.hB.le)
  · rw [norm_smul, Real.norm_of_nonneg a.vpos.le]
    exact mul_le_mul (le_max_right ..) h.2.2.2.2 (norm_nonneg _)
      (a.vpos.le.trans (le_max_right ..))

/-- The common, backward part of the gate (first coordinate supplied
separately). At seam n, current state x and next state y. -/
def update (n : ℕ) (x y : State) (w : ℝ) : State :=
  ((w, x.1.2 - a.B.symm ((a.advance n x.1).2 - a.u • y.1.2)),
    a.v * y.2 - a.increment n x.1)

/-- Ordinary update for seam n+1. -/
def gate (n : ℕ) (z : Inputs) : State :=
  a.update (n+1) z.2.2.1 z.2.2.2 (a.u⁻¹ * (a.advance n z.2.1.1).1)

/-- Log-speed correction. -/
def adjust (n : ℕ) (y : ℝ) := a.v ^ n * y

def coeff (n : ℕ) := (s.θ ^ n / s.L n) ^ 2 / a.u ^ n

/-- To enforce the marker: t=0 targets a null ray; Ct>0 targets
a unit timelike emitter with speed coefficient D=Ct. -/
def shoot (C : ℝ) (n : ℕ) (t : ℝ) (x : State) : ℝ :=
  x.1.1 - (a.mark n x.1 - a.coeff n * (C * t * Real.exp (a.adjust n x.2)) ^ 2)

/-- Initial update for seam n. -/
def head (C : ℝ) (n : ℕ) (z : Inputs) : State :=
  a.update n z.2.2.1 z.2.2.2 (a.shoot C n z.1 z.2.2.1)

lemma coeff0 : Tendsto a.coeff atTop (𝓝 0) :=
  ((((Ratio.geom a.θ_pos).div a.ratio_L).pow 2).div (Ratio.geom a.upos)).tendsto_zero
    ((div_lt_one a.upos).mpr a.hθ)

lemma adjust0 (y : ℝ) : TendsCAt 2 atTop a.adjust (fun _ => 0) y := by
  simpa only [zero_mul] using! ((tendsCAt_const a.v0).mul
    (tendsCAt_id (n := 2) (x := y)))

section
variable [Slope.API] [AffAPI]

lemma update_tends {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {z : Inputs} {T : ℝ →L[ℝ] ℝ} {w : ℕ → Inputs → ℝ}
    (hw : TendsCAt 2 atTop w (fun i => T i.2.1.1.1) z) :
    TendsCAt 2 atTop (fun n i => a.update (k n) i.2.2.1 i.2.2.2 (w n i)) (a.limit T) z := by
  have xy := (tendsCAt_id (x := z) (n := 2) (l := (atTop : Filter ℕ))).snd.snd
  have x := xy.fst.fst
  have y := xy.snd
  have err := (x.andThen ((a.advance_tends _).reindex hk)).snd.sub
    ((tendsCAt_fixed (c := a.u)).smul y.fst.snd)
  have b := x.snd.sub (err.post a.B.symm.contDiff.contDiffAt)
  have c := ((tendsCAt_fixed (c := a.v)).mul y.snd).sub
    (x.andThen ((a.increment_tends _).reindex hk))
  refine ((hw.prodMk b).prodMk c).congr (.of_forall fun _ => rfl) ?_
  filter_upwards with i
  rw [map_sub, map_smul, a.B.symm_apply_apply, sub_sub_cancel, sub_zero]
  rfl

lemma gate_tends (z : Inputs) :
    TendsCAt 2 atTop a.gate (a.limit (a.u⁻¹ • a.A)) z := by
  have x := (tendsCAt_id (x := z) (n := 2) (l := (atTop : Filter ℕ))).snd.fst.fst
  exact a.update_tends (T := a.u⁻¹ • a.A) (tendsto_add_atTop_nat 1)
    ((tendsCAt_fixed (c := a.u⁻¹)).mul (x.andThen (a.advance_tends _)).fst)

lemma head_tends (C : ℝ) (z : Inputs) :
    TendsCAt 2 atTop (a.head C) (a.limit 0) z := by
  have i := tendsCAt_id (x := z) (n := 2) (l := (atTop : Filter ℕ))
  have x := i.snd.snd.fst
  have d := ((tendsCAt_fixed (c := C)).mul i.fst).mul
    ((x.snd.andThen (a.adjust0 _)).post Real.contDiff_exp.contDiffAt)
  have w := x.fst.fst.sub ((x.fst.andThen (a.mark_tends _)).sub
    ((tendsCAt_const a.coeff0).mul (d.pow 2)))
  simp only [zero_mul, sub_zero, sub_self] at w
  exact a.update_tends (T := 0) tendsto_id w

end
end Glass

/-! ## Decoding -/

/-- Desired affine speed on seam n, given speed coefficient D and
log-speed correction j. -/
def speed (s : Station p) (D : ℝ) (n : ℕ) (j : ℝ) :=
  s.θ ^ n * (D * Real.exp j)

/-- A matched seam orbit; data pairs (slope, correction). -/
structure Matched (p : Profile) (s : Station p) (g : MatField)
    (N : ℕ) (d : ℝ) (u : ℕ → Z × ℝ) : Prop where
  tends : Tendsto u atTop (𝓝 (s.z, 0))
  stays : ∀ n ≥ N, Stays g (p.a n) (u n).1 (p.a (n+1)) (interior p.D)
  advance : ∀ n ≥ N, p.step g n (u n).1 = (u (n+1)).1
  tick : ∀ n ≥ N, ∀ D, speed s D n (u n).2 * theta g (p.a n) (u n).1 (p.a (n+1))
    = speed s D (n+1) (u (n+1)).2
  marker : b g (p.a N) (u N).1 = speed s d N (u N).2 ^ 2

namespace Glass

variable (a : Glass p s g r)

def decode (n : ℕ) (x : State) : Z × ℝ :=
  (a.slope n x.1, a.adjust n x.2)

lemma decode_tends (x : State) :
    TendsCAt 1 atTop a.decode (fun _ => (s.z, 0)) x := by
  have i := tendsCAt_id (x := x) (n := 1) (l := (atTop : Filter ℕ))
  have z := (tendsCAt_fixed (c := s.z)).add
    ((tendsCAt_const a.u0).smul (i.fst.post a.e.contDiff.contDiffAt))
  simp only [zero_smul, add_zero] at z
  exact z.prodMk (i.snd.andThen ((a.adjust0 _).of_le (by decide)))

/-- Any open-asymptotic test eventually holds uniformly on the state ball. -/
lemma uniform {Q : ℕ → Z × ℝ → Prop}
    (h : ∀ᶠ z in atTop ×ˢ 𝓝 (s.z, (0 : ℝ)), Q z.1 z.2) :
    ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall 0 1, Q n (a.decode n x) :=
  (isCompact_closedBall _ _).eventually_all fun x _ =>
    (tendsto_fst.prodMk (a.decode_tends x).tendsto).eventually h

def Late (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ x ∈ Metric.closedBall 0 1,
    Stays g (p.a n) (a.decode n x).1 (p.a (n+1)) (interior p.D)

lemma late [Slope.API] : ∀ᶠ N in atTop, a.Late N := by
  apply eventually_forall_ge_atTop.mpr
  apply a.uniform (Q := fun n z => Stays g (p.a n) z.1 (p.a (n+1)) (interior p.D))
  have h := a.stay.eventually_stays isOpen_interior (a.stays.along a.conv)
  have t : Tendsto (fun z : ℕ × Z × ℝ => (z.1, (0 : ℝ), z.2.1, p.P))
      (atTop ×ˢ 𝓝 (s.z, (0 : ℝ))) (atTop ×ˢ 𝓝 ((0 : ℝ), s.z, p.P)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds
      (tendsto_snd.fst_nhds.prodMk_nhds tendsto_const_nhds))
  exact (t.eventually h).mono fun _ hz => (a.stays_window ..).mp hz

lemma move {n : ℕ} {x y : Phase} (h : a.advance n x = a.u • y) :
    p.step g n (a.slope n x) = a.slope (n+1) y := by
  have k := congrArg a.e h
  rw [advance, a.e.apply_symm_apply, map_smul] at k
  symm
  rw [slope, pow_succ, mul_smul, ← k,
    smul_inv_smul₀ (pow_ne_zero _ a.upos.ne'), add_sub_cancel]

lemma tick {n : ℕ} {x y : State}
    (h : a.v * y.2 - a.increment n x.1 = x.2) (D : ℝ) :
    speed s D n (a.adjust n x.2) *
      theta g (p.a n) (a.slope n x.1) (p.a (n+1)) =
      speed s D (n+1) (a.adjust (n+1) y.2) := by
  let t := theta g (p.a n) (a.slope n x.1) (p.a (n+1))
  have log : a.adjust n x.2 + Real.log t = Real.log s.θ + a.adjust (n+1) y.2 := by
    rw [adjust, ← h, mul_sub, increment, mul_inv_cancel_left₀ (pow_ne_zero _ a.vpos.ne'),
      adjust, pow_succ]
    unfold t
    ring
  have ht : 0 < t := theta_pos ..
  change _ * t = _
  rw [speed, speed, pow_succ, mul_assoc, mul_assoc, ← Real.exp_log ht,
    ← Real.exp_add, log, Real.exp_add, Real.exp_log a.θ_pos]
  ring

lemma target [Slope.API] {n : ℕ} {C t : ℝ} {x : State}
    (h : a.shoot C n t x = x.1.1) :
    b g (p.a n) (a.slope n x.1) = speed s (C * t) n (a.adjust n x.2) ^ 2 := by
  rw [shoot, sub_eq_self, sub_eq_zero, mark, coeff, div_eq_inv_mul, mul_assoc] at h
  rw [a.b_window, mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ a.upos.ne')) h,
    ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (a.scale n).ne', ← mul_pow]
  rfl

lemma matched [Slope.API] {N : ℕ} {C t : ℝ} {w : ℕ → State}
    (hn : a.Late N) (hw : Solve.Solution (a.head C) a.gate N t w) :
    Matched p s g N (C * t) (fun n => a.decode n (w n)) := by
  obtain ⟨_, start⟩ := hw.first
  have fix n (h : N ≤ n) : ∃ u, a.update n (w n) (w (n+1)) u = w n := by
    rcases h.eq_or_lt with rfl | h
    · exact ⟨_, start⟩
    cases n with
    | zero => omega
    | succ n => exact ⟨_, hw.later n (by omega)⟩
  have ball n := mem_closedBall_zero_iff.mpr (hw.bound n)
  refine ⟨?_, fun n h => hn n h _ (ball n), ?_, ?_,
    a.target (congrArg (fun x => x.1.1) start)⟩
  · rw [tendsto_iff_forall_eventually_mem]
    intro U hU
    have := a.uniform (Q := fun _ z => z ∈ U) (tendsto_snd.eventually hU)
    exact this.mono fun n h => h _ (ball n)
  · intro n h
    apply a.move
    refine Prod.ext ?_ ?_
    · exact (inv_mul_eq_iff_eq_mul₀ a.upos.ne').mp
        (congrArg (fun x => x.1.1) (hw.later n h))
    · obtain ⟨_, eq⟩ := fix n h
      have := congrArg (fun x => x.1.2) eq
      simpa only [update, sub_eq_self, EmbeddingLike.map_eq_zero_iff, sub_eq_zero] using! this
  · intro n h
    obtain ⟨_, eq⟩ := fix n h
    exact a.tick (congrArg Prod.snd eq)

end Glass

variable [Slope.API] [AffAPI]

lemma seams (h : Refined ρ p s g) (C : ℝ) :
    ∃ u : ℕ → ℝ → ℕ → Z × ℝ,
      (∀ᶠ N in atTop, ∀ t : ℝ, ‖t‖ < 1 → Matched p s g N (C * t) (u N t)) ∧
      (∀ t : ℝ, ‖t‖ < 1 → TendsCAt 1 atTop (fun N y => u N y N) (fun _ => (s.z, 0)) t) := by
  obtain ⟨a⟩ := glass h
  have hs : ‖a.u⁻¹ • a.A‖ < 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg a.upos.le, ← div_eq_inv_mul]
    exact (div_lt_one a.upos).mpr a.hA
  obtain ⟨w, w₀, hw, ht⟩ := Solve.exists_solution
    (a.limit_lt (T := 0) (by simp)) (a.limit_lt hs) (a.head_tends C) a.gate_tends
  refine ⟨fun N t n => a.decode n (w N t n), ?_,
    fun t h => (ht t h).andThen (a.decode_tends _)⟩
  filter_upwards [a.late, hw] with N h hw t ht using a.matched h (hw t ht.le)

lemma Matched.track [GeoAPI] (hg : GoodBasic p s g r)
    {massive : Bool} {N : ℕ} {D : ℝ} (hD : 0 < D) {u : ℕ → Z × ℝ}
    (h : Matched p s g N (if massive then D else 0) u) :
    ∃ T, Strong p s g (p.a N) massive D T ∧
      launch T = (pos (p.a N) (u N).1, (speed s D N (u N).2)⁻¹ • vec (u N).1) := by
  let c := speed s D N (u N).2
  have hc := mul_pos (pow_pos hg.θ_pos N) (mul_pos hD (Real.exp_pos (u N).2))
  change 0 < c at hc
  have hb : b g (p.a N) (u N).1 = if massive then c ^ 2 else 0 := by
    rw [h.marker]
    split
    · rfl
    · simp [speed]
  let a := p.a N
  let z := (u N).1
  let w t := c * theta g a z t
  let l t := c * aff g a z t
  have hw t : 0 < w t := mul_pos hc (theta_pos ..)
  obtain ⟨hs, hf⟩ := concat_windows (v := fun n => (u n).1) hg.a_tendsto h.advance h.stays
  have hl t ht := (hs t ht).lives
  have hn := h.tends.fst_nhds.congr'
    ((eventually_ge_atTop N).mono fun n h => (hf n h).symm)
  obtain ⟨b, hb⟩ := track_of_seed hg hc hb (fun t ht => (hs t ht).mono interior_subset) hn
  refine ⟨⟨a, flow g a z, (fun t => l t - b), w⟩,
    ⟨hb, rfl, fun t ht => (hs t ht).finish, ?_⟩, ?_⟩
  · have seam n (hne : N ≤ n) : w (p.a n) = speed s D n (u n).2 := by
      induction n, hne using Nat.le_induction with
      | base =>
        rw [show p.a N = a from rfl, show w a = c by simp [w, theta_refl]]
      | succ n hne ih =>
        have ok m hm := hl (p.a m) (hg.a_strict.monotone hm)
        have eq := (ok n hne).theta_comp (ok (n+1) (Nat.le_succ_of_le hne))
        rw [hf n hne] at eq
        rw [← h.tick n hne, ← ih]
        exact (congrArg (c * ·) eq).trans (mul_assoc ..).symm
    have ws : Tendsto (fun n => w (p.a n) / s.θ ^ n) atTop (𝓝 D) := by
      have hd := h.tends.snd_nhds.rexp.const_mul D
      rw [Real.exp_zero, mul_one] at hd
      apply hd.congr'
      filter_upwards [eventually_ge_atTop N] with n hne
      rw [seam n hne, speed, mul_div_cancel_left₀ _ (pow_pos hg.θ_pos n).ne']
    intro t ht
    obtain ⟨wt, lt⟩ := (window_limits hg hc hl hn t ht).2
    have ws' := ws.comp (tendsto_fst (g := 𝓝 t))
    apply Tendsto.prodMk_nhds
    · apply (ws'.mul wt).congr
      rintro ⟨n, x⟩
      change w (p.a n) / _ * (_ / w (p.a n)) = _
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (hw _).ne']
    · apply (ws'.mul lt).congr
      rintro ⟨n, x⟩
      change w (p.a n) / _ * (_ / w (p.a n)) =
        (l (p.a n + x) - b - (l (p.a n) - b)) / _
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (hw _).ne', sub_sub_sub_cancel_right]
  · change (pos a (flow g a z a), (c * theta g a z a)⁻¹ • vec (flow g a z a)) = _
    rw [flow_self, theta_refl, mul_one]

/-! ## The initial launches form a regular arc

After constant normalization, the time component of launch velocity
is the following scalar probe. Its C¹ limit is `exp`.
-/
def probe (v : ℝ → Z × ℝ) (x : ℝ) : ℝ :=
  Real.exp (x - (v x).2)

omit [AffAPI] in
lemma regular {D : ℝ} (hD : 0 < D) (hθ : 0 < s.θ)
    {v : ℝ → Z × ℝ}
    (hv : ∀ x ∈ Ioo (-1) 2, ContDiffAt ℝ 1 v x ∧ 0 < deriv (probe v) x)
    {N : ℕ} {f : ℝ → V 4 × V 4}
    (hf : ∀ x ∈ Ioo (-1) 2, f x =
      (pos (p.a N) (v x).1, (speed s (D * Real.exp (-x)) N (v x).2)⁻¹ • vec (v x).1)) :
    InjOn f (Ioo (-1) 2) ∧ ∀ x ∈ Ioo (-1) 2, ContDiffAt ℝ 1 f x ∧ deriv f x ≠ 0 := by
  let c := s.θ ^ N * D
  have hc : 0 < c := mul_pos (pow_pos hθ N) hD
  have eq x (hx : x ∈ Ioo (-1) 2) : f x =
      (pos (p.a N) (v x).1, (c⁻¹ * probe v x) • vec (v x).1) := by
    have hz : speed s (D * Real.exp (-x)) N (v x).2 = c * (probe v x)⁻¹ := by
      rw [speed, probe, ← Real.exp_neg, show -(x - (v x).2) = -x + (v x).2 by ring, Real.exp_add]
      simp [c, mul_assoc]
    rw [hf x hx, hz, mul_inv, inv_inv]
  let L : V 4 × V 4 →L[ℝ] ℝ :=
    c • (ContinuousLinearMap.proj 0 ∘L ContinuousLinearMap.snd ℝ _ _)
  have test x (hx : x ∈ Ioo (-1) 2) : L (f x) = probe v x := by
    change c * (f x).2 0 = _
    rw [eq x hx]
    change c * (c⁻¹ * probe v x * 1) = _
    rw [mul_one, mul_inv_cancel_left₀ hc.ne']
  have cp x (hx : x ∈ Ioo (-1) 2) : ContDiffAt ℝ 1 (probe v) x :=
    (contDiffAt_id.sub (hv x hx).1.snd).exp
  constructor
  · have hi := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => (cp x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hv x (interior_subset hx)).2)
    intro x hx y hy h
    apply hi.injOn hx hy
    rw [← test x hx, ← test y hy, h]
  · intro x hx
    have nb := isOpen_Ioo.eventually_mem hx
    have cd := (hv x hx).1.fst
    have cf : ContDiffAt ℝ 1 f x :=
      ((contDiff_pos.contDiffAt.comp x ((contDiffAt_const (c := p.a N)).prodMk cd)).prodMk
        (((contDiffAt_const (c := c⁻¹)).mul (cp x hx)).smul
          (contDiff_vec.contDiffAt.comp x cd))).congr_of_eventuallyEq (nb.mono eq)
    refine ⟨cf, fun h => (hv x hx).2.ne' ?_⟩
    have e : (L ∘ f) =ᶠ[𝓝 x] probe v := nb.mono test
    rw [← e.deriv_eq, (L.hasFDerivAt.comp_hasDerivAt x
      (cf.differentiableAt (by decide)).hasDerivAt).deriv, h, map_zero]

omit [Slope.API] [AffAPI] in
lemma regular_test {v : ℕ → ℝ → Z × ℝ} {z : Z}
    (hv : ∀ x ∈ Icc (-1) 2, TendsCAt 1 atTop v (fun _ => (z, 0)) x) :
    ∀ᶠ N in atTop, ∀ x ∈ Icc (-1) 2,
      ContDiffAt ℝ 1 (v N) x ∧ 0 < deriv (probe (v N)) x := by
  apply isCompact_Icc.eventually_all
  intro x hx
  refine ((hv x hx).eventually_contDiffAt le_rfl (by decide)).and ?_
  have pr : TendsCAt 1 atTop (fun N => probe (v N)) Real.exp x := by
    have := (tendsCAt_id.sub (hv x hx).snd).post Real.contDiff_exp.contDiffAt
    simp only [sub_zero] at this
    exact this
  have hd : Tendsto (fun y : ℕ × ℝ => deriv (probe (v y.1)) y.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (deriv Real.exp x)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto _).comp
      (pr.fderiv_right (m := 0) (by decide)).tendsto
  rw [Real.deriv_exp] at hd
  exact hd.eventually (lt_mem_nhds (Real.exp_pos _))

end Arcs

open SmoothBranching.Emitter SmoothBranching.Slope Arcs

public theorem arcAPI [Slope.API] [AffAPI] [GeoAPI] : ArcAPI where
  shoot := by
    intro ρ p s g h D hD t
    let C := D * Real.exp 2
    obtain ⟨u, hu, ht⟩ := seams h C
    let k (x : ℝ) := Real.exp (-x - 2)
    have hk x (hx : x ∈ Icc (-1) 2) : ‖k x‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      linarith only [hx.1]
    let v N x := u N (k x) N
    have hv x (hx : x ∈ Icc (-1) 2) :
        TendsCAt 1 atTop v (fun _ => (s.z, 0)) x :=
      ((contDiffAt_id.neg.sub contDiffAt_const).exp.tendsCAt).andThen (ht _ (hk x hx))
    obtain ⟨N, hu, hr, hm⟩ := (hu.and ((regular_test hv).and
      (h.a_tendsto.eventually (eventually_ge_atTop t)))).exists
    have null := hu 0 (by simp)
    rw [mul_zero] at null
    obtain ⟨T, hT, _⟩ := Matched.track (massive := false) h.toGoodBasic hD null
    have arc (x : ℝ) (hx : x ∈ Ioo (-1) 2) := by
      have m := hu _ (hk x (Ioo_subset_Icc_self hx))
      have e : C * k x = D * Real.exp (-x) := by
        dsimp [C, k]
        rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
      rw [e] at m
      exact Matched.track (massive := true) h.toGoodBasic (mul_pos hD (Real.exp_pos (-x))) m
    let : Nonempty Track := ⟨T⟩
    choose! A hA hL using arc
    exact ⟨p.a N, hm, T, A, hT, hA,
      regular (v := v N) hD h.θ_pos
        (fun x hx => hr x (Ioo_subset_Icc_self hx)) hL⟩

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Emit.arcAPI
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit
