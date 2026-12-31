module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Conformal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools

/-!
# Projection through a limit of homotheties

Smooth step to smooth step, into the vacuum region. Though the projection
needn't be full rank at the limit, it's affine. Moreover, vanishing curvature
in the source limit gives vanishing **screen tidal curvature** along the
projection of any null vector. This survives all rates of collapse and
boost; one must work on the screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.Coord

/-- Null velocity and its acceleration in the profile metric. -/
def Flight (q : Coeff) (x v a : X) :=
  bil (eta 4) v v = 0 ∧ Q q x • a = (2 * fderiv ℝ (Q q) x v) • v

structure Free (g : Field) (x v a : X) : Prop where
  null : bil (g x) v v = 0
  flat : FlatTide g x v
  geo : a = -christApply g x v v

/-- Acceleration under a map. -/
def accel (F : X → X) (x v a : X) :=
  (fderiv ℝ (jacmat F) x v) *ᵥ v + jacmat F x *ᵥ a

structure Projects (q : Coeff) (F : X → X) (g : Field) (x : X) : Prop where
  diff : ContDiffAt ℝ 2 F x
  map : ∀ v a, Flight q x v a → Free g (F x) (jacmat F x *ᵥ v) (accel F x v a)

variable {q : Coeff} {m g : Field} {F : X → X} {x v w : X}

lemma Projects.scale (h : Projects q F g x) {r : ℝ} (hr : r ≠ 0) :
    Projects (r • q) F g x := by
  refine ⟨h.diff, ?_⟩
  rintro v a ⟨nv,e⟩
  refine h.map _ _ ⟨nv, smul_right_injective X hr ?_⟩
  have df := (((Q_contDiff q 1).differentiable one_ne_zero x).hasFDerivAt.const_mul r).fderiv
  rw [Q_smul, show Q (r • q) = _ from funext (fun y => Q_smul q y r), df,
    _root_.smul_apply, smul_eq_mul, mul_left_comm (2:ℝ) r] at e
  dsimp only
  rwa [smul_smul, smul_smul]

namespace Projection
open SmoothBranching.Extensions

structure Move (m : Field) (F : X → X) (g : Field) (x : X) : Prop where
  target : IsMetricAt 2 g (F x)
  vacuum : ricci g (F x) = 0
  factor : ∃ r : ℝ, r ≠ 0 ∧ pullback F g =ᶠ[𝓝 x] (r^2 • m)

structure Limit (l : Ultrafilter ℕ) (M : ℕ → Field) (m : Field)
    (T : ℕ → X → X) (F : X → X) (G : ℕ → Field) (g : Field) (x : X) : Prop where
  source : TendsCAt 3 l M m x
  metric : IsMetricAt 3 m x
  maps : TendsCAt 3 l T F x
  target : TendsCAt 2 l G g (F x)
  det : (g (F x)).det ≠ 0
  move : ∀ᶠ i in l, Move (M i) (T i) (G i) x

/-- Active steps have nonsingular derivative. -/
structure Step (m : Field) (F : X → X) (g : Field) (x : X) : Prop extends Move m F g x where
  diff : ContDiffAt ℝ 3 F x
  det : (jacmat F x).det ≠ 0

namespace Step

variable (s : Step m F g x)
include s

private lemma null (hv : bil (m x) v v = 0) :
    bil (g (F x)) (jacmat F x *ᵥ v) (jacmat F x *ᵥ v) = 0 := by
  obtain ⟨r,-,e⟩ := s.factor
  have a := congrArg (bil · v v) e.self_of_nhds
  simpa only [pullback, bil_pull, Pi.smul_apply, smul_bil, hv, mul_zero] using a

variable [CurvatureAPI]

private lemma vacuum_source : ricci m x = 0 := by
  obtain ⟨r,hr,e⟩ := s.factor
  rw [← ricci_smul (pow_ne_zero 2 hr) m, ← ricci_congr e,
    s.target.ricci_pullback s.diff s.det, pullback, s.vacuum, zero_pull]

private lemma affine (v : X) :
    jacmat F x *ᵥ christApply m x v v =
      christApply g (F x) (jacmat F x *ᵥ v) (jacmat F x *ᵥ v) +
        (fderiv ℝ (jacmat F) x v) *ᵥ v := by
  obtain ⟨r,hr,e⟩ := s.factor
  rw [← christApply_smul (pow_ne_zero 2 hr) m, ← christApply_congr e]
  exact (s.target.of_le (by decide)).christApply_pullback (s.diff.of_le (by decide)) s.det _ _

omit s in
private lemma tide_shift (h : IsMetricAt 2 m x) (t r : ℝ) (k w : X) :
    riemannApply m x k (t • k + r • w) k (t • k + r • w) =
      r^2 * riemannApply m x k w k w := by
  have a z := neg_eq_self.mp (h.riemannApply_skew_left k k k z).symm
  have b z := neg_eq_self.mp (h.riemannApply_skew_right k z k k).symm
  rw [riemannApply_linear2.map_add, riemannApply_linear2.map_smul, a, smul_zero, zero_add,
    riemannApply_linear2.map_smul, riemannApply_linear4.map_add, riemannApply_linear4.map_smul,
    b, smul_zero, zero_add, riemannApply_linear4.map_smul, smul_smul, sq, smul_eq_mul]

/-- A horizontal representative of a screen vector; same squared norm
and same tidal component. -/
private lemma lift (hv : bil (m x) v v = 0) (v₀ : v 0 ≠ 0)
    (hw : bil (g (F x)) (jacmat F x *ᵥ v) w = 0) :
    ∃ b, b 0 = 0 ∧ bil (m x) b b = bil (g (F x)) w w ∧
      riemannApply m x v b v b =
        riemannApply g (F x) (jacmat F x *ᵥ v) w (jacmat F x *ᵥ v) w := by
  obtain ⟨r,hr,e⟩ := s.factor
  obtain ⟨d, hd⟩ := mulVec_surjective_iff_det_ne.mpr s.det (r • w)
  let t := -(d 0) / v 0
  let b := t • v + d
  have hb : jacmat F x *ᵥ b = t • (jacmat F x *ᵥ v) + r • w := by
    rw [← hd, ← mulVec_smul, ← mulVec_add]
  have n := pow_ne_zero 2 hr
  refine ⟨b, ?_, mul_left_cancel₀ n ?_, mul_left_cancel₀ n ?_⟩
  · exact (show t * v 0 + d 0 = 0 by dsimp [t]; rw [div_mul_cancel₀ _ v₀, neg_add_cancel])
  · have eq := e.self_of_nhds
    rw [Pi.smul_apply] at eq
    rw [← smul_bil, ← eq, pullback, bil_pull, hb, bil_add_self s.target.isSymm,
      bil_smul_smul, s.null hv, bil_smul_smul, bil_smul_left, bil_smul_right, hw]
    simp only [mul_zero, zero_add]
  · calc
      _ = riemannApply (pullback F g) x v b v b := by
        rw [riemannApply_congr e, riemannApply_smul n]; rfl
      _ = _ := by
        rw [riemannApply, s.target.riemann_pullback s.diff s.det, eval4_pull4, hb]
        exact tide_shift s.target _ _ _ _

end Step

section

variable {l : Filter ℕ} {G : ℕ → Field} {y k b : ℕ → X}

private lemma tide_limit (tg : TendsCAt 2 l G g x) (det : (g x).det ≠ 0)
    (ty : Tendsto y l (𝓝 x)) (tk : Tendsto k l (𝓝 v)) (tb : Tendsto b l (𝓝 w)) :
    Tendsto (fun i => riemannApply (G i) (y i) (k i) (b i) (k i) (b i)) l
      (𝓝 (riemannApply g x v w v w)) := by
  have t := (tg.riemann (k := 0) (by decide) det).tendsto_apply ty
  simp only [riemannApply, eval4]
  simp only [tendsto_pi_nhds] at t tk tb
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k' _ => tendsto_finsetSum _ fun a _ => ?_
  exact ((((t i j k' a).mul (tk i)).mul (tb j)).mul (tk k')).mul (tb a)

lemma flat_limit [l.NeBot] (tg : TendsCAt 2 l G g x) (det : (g x).det ≠ 0)
    (ty : Tendsto y l (𝓝 x)) (tk : Tendsto k l (𝓝 v))
    (h : v ≠ 0 → ∀ b : ℕ → X, ∀ w, Tendsto b l (𝓝 w) →
      (∀ᶠ i in l, bil (G i (y i)) (k i) (b i) = 0) →
      Tendsto (fun i => riemannApply (G i) (y i) (k i) (b i) (k i) (b i)) l (𝓝 0)) :
    FlatTide g x v := by
  intro w hw
  by_cases hv : v = 0
  · subst v
    exact riemannApply_linear1.map_zero
  have : ∃ a, bil (g x) v a ≠ 0 := by
    by_contra! h'
    exact hv (ext_bil_left det fun u => (h' u).trans (bil_zero_left _ _).symm)
  obtain ⟨a,ha⟩ := this
  let B i := bil (G i (y i)) (k i)
  let b i := w - (B i w / B i a) • a
  have t z : Tendsto (fun i => B i z) l (𝓝 (bil (g x) v z)) :=
    (tg.tendsto_apply ty).bil tk tendsto_const_nhds
  have tb : Tendsto b l (𝓝 w) := by
    simpa only [hw, zero_div, zero_smul, sub_zero] using!
      (tendsto_const_nhds (x := w)).sub (((t w).div (t a) ha).smul (tendsto_const_nhds (x := a)))
  refine tendsto_nhds_unique (tide_limit tg det ty tk tb) (h hv _ _ tb ?_)
  filter_upwards [(t a).eventually_ne ha] with i hi
  rw [show b i = w - _ from rfl, bil_sub_right, bil_smul_right]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm

end

variable {l : Ultrafilter ℕ}

private lemma horizontal {b : ℕ → X} (hb : ∀ᶠ i in l, b i 0 = 0) {R : ℝ}
    (t : Tendsto (fun i => bil (eta 4) (b i) (b i)) l (𝓝 R)) :
    ∃ v, Tendsto b l (𝓝 v) := by
  have h : ∀ᶠ i in l, b i ∈ Metric.closedBall 0 (√(R+1)) := by
    filter_upwards [hb,t.eventually (ge_mem_nhds (lt_add_one R))] with i hi e
    have id : eta 4 *ᵥ b i = b i := funext fun j => by
      rw [eta_mulVec_apply]
      split
      · subst j; rw [hi,neg_zero]
      · rfl
    change bil _ _ _ ≤ R + 1 at e
    rw [bil,id] at e
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, sq]
    exact (Finset.single_le_sum (f := fun j => b i j * b i j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ j)).trans e
  obtain ⟨v,-,t⟩ := compact_lim (isCompact_closedBall ..) h
  exact ⟨v,t⟩

private lemma ev_choose {P : ℕ → X → Prop} (h : ∀ᶠ i in l, ∃ b, P i b) :
    ∃ b : ℕ → X, ∀ᶠ i in l, P i (b i) := by
  classical
  exact ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

namespace Limit

variable {M G : ℕ → Field} {T : ℕ → X → X}
  (h : Limit l M m T F G g x)
include h

private lemma step : ∀ᶠ i in l, Step (M i) (T i) (G i) x := by
  have d := (h.source.tendsto_apply tendsto_const_nhds).matrix_det.eventually_ne h.metric.det_ne
  filter_upwards [d, h.move,
    (h.maps.eventually_contDiffAt le_rfl (by decide)).curry] with i di mi ci
  refine ⟨mi,ci.self_of_nhds,?_⟩
  obtain ⟨r,hr,e⟩ := mi.factor
  have a := congrArg Matrix.det e.self_of_nhds
  rw [pullback, det_pull, Pi.smul_apply,det_smul] at a
  intro z
  rw [z, zero_pow two_ne_zero, zero_mul] at a
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hr)) di a.symm

private lemma jac : TendsCAt 2 l (fun i => jacmat (T i)) (jacmat F) x :=
  (h.maps.fderiv_right le_rfl).clm (matCL 4 4).symm.toContinuousLinearMap

lemma tends_jac : Tendsto (fun i => jacmat (T i) x) l (𝓝 (jacmat F x)) :=
  h.jac.tendsto_apply tendsto_const_nhds

variable [CurvatureAPI]

lemma vacuum : ricci m x = 0 := by
  have t := (h.source.riemannUp (k := 0) (by decide) h.metric.det_ne).tendsto_apply tendsto_const_nhds
  simp only [tendsto_pi_nhds] at t
  ext a b
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum Finset.univ fun i _ => t i a i b)
    tendsto_const_nhds ?_
  filter_upwards [h.step] with i s
  exact congrArg (fun A : Matrix4 => A a b) s.vacuum_source

private lemma affine (v : X) :
    jacmat F x *ᵥ christApply m x v v =
      christApply g (F x) (jacmat F x *ᵥ v) (jacmat F x *ᵥ v) +
        (fderiv ℝ (jacmat F) x v) *ᵥ v := by
  have ty := h.maps.tendsto_apply tendsto_const_nhds
  have tk := h.tends_jac.matrix_mulVec (tendsto_const_nhds (x := v))
  have ts := (h.source.christApply (k := 0) (by decide) h.metric.det_ne v v).tendsto_apply
    tendsto_const_nhds
  have tt := (h.target.christApply (k := 0) (by decide) h.det _ _).tendsto_apply
    (ty.prodMk_nhds (tk.prodMk_nhds tk))
  have td := ((h.jac.fderiv_right (m := 0) (by decide)).clm_apply
    (tendsCAt_fixed (c := v))).tendsto_apply tendsto_const_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (h.tends_jac.matrix_mulVec ts)
    (tt.add (td.matrix_mulVec tendsto_const_nhds)) ?_
  filter_upwards [h.step] with i s
  exact s.affine v

lemma projects [ConformalAPI]
    (center : ∀ᶠ i in l, M i x = m x)
    (sh : Shape m q x) (zero : riemann m x = 0) :
    Projects q F g x := by
  refine ⟨h.maps.contDiffAt.of_le (by decide), ?_⟩
  rintro v a ⟨nv,ha⟩
  have src : ∀ᶠ i in l, bil (M i x) v v = 0 := by
    have e := nv
    rw [sh.self_of_nhds.2, smul_bil] at e
    filter_upwards [center] with i hi
    rw [hi]
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ sh.pos.ne')
  have ty := h.maps.tendsto_apply tendsto_const_nhds
  have tk := h.tends_jac.matrix_mulVec (tendsto_const_nhds (x := v))
  have tg := h.target.tendsto_apply ty
  refine ⟨?_, ?_, ?geo⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (tg.bil tk tk) tendsto_const_nhds ?_
    filter_upwards [h.step, src] with i s n
    exact s.null n
  case geo =>
    have e : a = -christApply m x v v := by
      apply smul_right_injective X sh.pos.ne'
      dsimp only
      rw [ha, smul_neg, sh.christ_null (h.metric.of_le (by decide)) nv, neg_smul, neg_neg]
    rw [accel,e,mulVec_neg,h.affine]
    abel
  refine flat_limit h.target h.det ty tk ?_
  intro kn w u tw hw
  have vn : v 0 ≠ 0 := by
    intro e
    apply kn
    rw [(sliced_eta 4).spacelikeTime _ nv.le e, mulVec_zero]
  obtain ⟨b,hb⟩ := ev_choose (((h.step.and src).and hw).mono fun _ z => z.1.1.lift z.1.2 vn z.2)
  -- Compactness of the horizontal representatives
  have th := (tendsto_const_nhds (x := Q q x ^ 2)).mul (tg.bil tw tw)
  obtain ⟨b',tb⟩ := horizontal (hb.mono fun _ e => e.1) (th.congr' (by
    filter_upwards [center,hb] with i e z
    rw [sh.self_of_nhds.2, ← e, smul_bil, z.2.1]))
  have ts := tide_limit (h.source.of_le (by decide)) h.metric.det_ne tendsto_const_nhds
    (tendsto_const_nhds (x := v)) tb
  have e : riemannApply m x v b' v b' = 0 := by simp [riemannApply,zero,eval4]
  rw [e] at ts
  exact ts.congr' (hb.mono fun _ z => z.2.2)

end Limit
end Projection

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
