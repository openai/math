module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConnectorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationProvider
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# An expanding piece of null cone contradicts the index inequality

We only need a *local* parametrized null sheet; the construction from a
chamber is in `Index`. Use adapted coordinates `(r,t,y)` where

* the sheet has `r = 0`, and increasing `r` is a timelike transverse direction;
* `t` is along generators (needn't be affine) and `y` labels them.

At first we need only a *map* of the parameters into spacetime, not an
actual coordinate system. The pullback metric has a screen 2×2 block.
By hypothesis on our sheet, along the generator `y = 0`,

* the determinant of this block (a `C¹` function of `t`) is larger
  at some later time than an earlier one;
* these points are reachable from the trap;
* no nearby point of the sheet is chronologically reachable from the trap.

Pick a point with invertible block and strictly increasing determinant.
These are local coordinates there. Then the test function `r` has the
upper-test property on the future of the trap. Hence by the index
argument, its Hessian has a nonnegative screen trace on some orthonormal
pair. But this is incompatible with the growth of the determinant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

open SmoothBranching SmoothBranching.Extensions

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace Sheet

open scoped Matrix.Norms.Elementwise

variable {M : Mfd 4}

/-- Coordinate vector fields (transverse and generator) and axis. -/
def R : V 4 := tx 1 0
def K : V 4 := tx 0 (tx 1 0)
def axis (t : ℝ) : V 4 := tx 0 (tx t 0)

/-- Inclusion of the two y coordinate directions. -/
def Y : Mat 4 2 := sliceIncl 3 * sliceIncl 2

/-- Determinant of the screen block along the axis. -/
def δ (G : V 4 → Mat 4 4) (t : ℝ) := (pull (G (axis t)) Y).det

def Radical (G : Mat 4 4) : Prop :=
  ∀ w : V 4, w 0 = 0 → bil G K w = 0

structure WorksAt (g : Lor M) (U S : Set M) (f : V 4 → M) (x : V 4) : Prop where
  cd : CdAt (flat 4) M 2 f x
  reach : ∃ p ∈ S, g.Causal U p (f x)
  time : g.time (f x) (jac (flat 4) M f x *ᵥ R)
  causal : g.causal (f x) (jac (flat 4) M f x *ᵥ K)
  ne : jac (flat 4) M f x *ᵥ K ≠ 0
  near : ∀ᶠ y in 𝓝 x, y 0 = 0 →
    Radical ((flat 4).pullback M f g.mat y) ∧ ∀ p ∈ S, ¬ g.Chron U p (f y)

lemma d_axis (t : ℝ) : HasDerivAt axis K t :=
  (hasDerivAt_const ..).tx ((hasDerivAt_id' _).tx (hasDerivAt_const ..))

lemma incl (z : V 2) : Y *ᵥ z = tx 0 (tx 0 z) := by
  rw [Y, ← Matrix.mulVec_mulVec, sliceIncl_mulVec, sliceIncl_mulVec]

def ang (w : V 4) := sp (sp w)

lemma decomp {w : V 4} (hw : w 0 = 0) :
    sp w 0 • K + Y *ᵥ ang w = w := by
  rw [incl, K, ← tx_smul, ← tx_smul, smul_zero, mul_one, mul_zero, ← tx_add, ← tx_add,
    zero_add, add_zero, zero_add, ang, tx_sp, ← hw, tx_sp]

section

variable {G : Mat 4 4}

lemma Radical.pair (h : Radical G) (w : V 4) :
    bil G K w = w 0 * bil G K R := by
  have t := h (w - w 0 • R) (by simp [R])
  rwa [bil_sub_right, bil_smul_right, sub_eq_zero] at t

lemma Radical.screen (h : Radical G) (hs : G.IsSymm)
    {v w : V 4} (hv : v 0 = 0) (hw : w 0 = 0) :
    bil G v w = bil (pull G Y) (ang v) (ang w) := by
  calc
    _ = bil G (Y *ᵥ ang v) w := by
      nth_rw 1 [← decomp hv]
      rw [bil_add_left, bil_smul_left, h w hw, mul_zero, zero_add]
    _ = _ := by
      nth_rw 1 [← decomp hw]
      rw [bil_add_right, bil_smul_right, bil_comm hs _ K, h _ (by rw [incl]; rfl),
        mul_zero, zero_add, bil_pull]

/-- A map to a spacetime tangent with the given pullback metric
is invertible when the screen block is. -/
lemma Radical.invertible (h : Radical G) (hs : G.IsSymm)
    (hn : bil G K R ≠ 0) (hd : (pull G Y).det ≠ 0)
    (A J : Mat 4 4) (hg : G = pull A J) :
    J.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  suffices ∀ w : V 4, J *ᵥ w = 0 → w = 0 from fun x y he =>
    sub_eq_zero.mp (this (x - y) (by rw [Matrix.mulVec_sub, he, sub_self]))
  intro w hw
  have z v : bil G v w = 0 := by rw [hg, bil_pull, hw, bil_zero_right]
  have hz : w 0 = 0 := (mul_eq_zero.mp ((h.pair w).symm.trans (z K))).resolve_right hn
  have ang_z : ang w = 0 := by
    apply ext_bil_right hd
    intro v
    have e := h.screen hs (v := Y *ᵥ v) (by rw [incl]; rfl) hz
    rw [z, incl] at e
    simpa [ang, bil_zero_right] using e.symm
  have eq := decomp hz
  rw [ang_z, Matrix.mulVec_zero, add_zero] at eq
  have m : sp w 0 * bil G K R = 0 := by rw [← bil_smul_left, eq, bil_comm hs w, z]
  rw [(mul_eq_zero.mp m).resolve_right hn, zero_smul] at eq
  exact eq.symm

end

/-- Diagonal value of the covariant Hessian of coordinate r. -/
def B (G : V 4 → Mat 4 4) (x w : V 4) := -(Coord.christApply G x w w 0)

section

variable {G : V 4 → Mat 4 4}

lemma diff_δ {t : ℝ} (h : ContDiffAt ℝ 1 G (axis t)) :
    DifferentiableAt ℝ (δ G) t := by
  have hf : ContDiffAt ℝ 1 (fun x ↦ pull (G x) Y) (axis t) :=
    (contDiffAt_const.matrix_mul h).matrix_mul contDiffAt_const
  exact (hf.matrix_det.differentiableAt one_ne_zero).comp t (d_axis t).differentiableAt

lemma d_bil {c : ℝ → V 4} {s : ℝ} {u : V 4}
    (h : Coord.IsMetricAt 1 G (c s)) (hc : HasDerivAt c u s) (v w : V 4) :
    HasDerivAt (fun t ↦ bil (G (c t)) v w) (bil (fderiv ℝ G (c s) u) v w) s := by
  let L : Mat 4 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ bil A v w
      map_add' := fun _ _ ↦ add_bil ..
      map_smul' := fun _ _ ↦ smul_bil .. }
  exact L.hasFDerivAt.comp_hasDerivAt s
    ((h.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hc)

/-- The derivative of metric on a screen vector is the Hessian value
times a strictly negative factor. -/
lemma d_B [CurvatureAPI] {x : V 4} (h : Coord.IsMetricAt 1 G x) (hx : x 0 = 0)
    (rad : ∀ᶠ y in 𝓝 x, y 0 = 0 → Radical (G y))
    {w : V 4} (hw : w 0 = 0) :
    bil (fderiv ℝ G x K) w w = 2 * bil (G x) K R * B G x w := by
  -- Differentiate g(K,w)=0 in direction w.
  let c (t : ℝ) := x + t • w
  have hc : HasDerivAt c w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  have cz : c 0 = x := by simp [c]
  have dc := d_bil (cz.symm ▸ h) hc K w
  rw [cz] at dc
  have ev := hc.continuousAt.eventually (cz.symm ▸ rad)
  have z : bil (fderiv ℝ G x w) K w = 0 := by
    apply HasDerivAt.unique dc
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    exact ev.mono fun t r ↦ r (by simp [c, hx, hw]) _ hw
  have eq := h.bil_christApply K w w
  rw [z, (rad.self_of_nhds hx).pair] at eq
  unfold B
  linarith only [eq]

variable {t : ℝ}

/-- Positive determinant derivative implies negative Hessian trace
in every orthonormal screen pair. Compare the Gram determinant in that
pair along the axis. -/
lemma neg_trace [CurvatureAPI] (h : Coord.IsMetricAt 1 G (axis t))
    (rad : ∀ᶠ y in 𝓝 (axis t), y 0 = 0 → Radical (G y))
    (hn : bil (G (axis t)) K R < 0) (hg : 0 < deriv (δ G) t)
    (w : Fin 2 → V 4)
    (ho : ∀ i j, bil (G (axis t)) (w i) (w j) = if i = j then 1 else 0)
    (hw : ∀ i, w i 0 = 0) :
    ∑ i, B G (axis t) (w i) < 0 := by
  let H s : Mat 2 2 := Matrix.of fun i j ↦ bil (G (axis s)) (w i) (w j)
  let Q : Mat 2 2 := Matrix.of fun i j ↦ ang (w j) i
  have ht : H t = 1 := by ext; simpa [H, Matrix.one_apply] using ho _ _
  have ev : (fun s ↦ (H s).det) =ᶠ[𝓝 t] fun s ↦ Q.det ^ 2 * δ G s := by
    filter_upwards [(d_axis t).continuousAt.eventually (rad.and h.eventually_isSymm)]
      with s ⟨hr, hs⟩
    have eq : H s = pull (pull (G (axis s)) Y) Q := by
      ext i j
      rw [pull_apply]
      exact (hr rfl).screen hs (hw i) (hw j)
    rw [eq, pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, δ]
    ring
  have sq : 0 < Q.det ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) ?_
    intro z
    have e : (H t).det = _ := ev.eq_of_nhds
    rw [ht, Matrix.det_one, ← z, zero_mul] at e
    exact one_ne_zero e
  have dh i j : HasDerivAt (fun s ↦ H s i j)
      (bil (fderiv ℝ G (axis t) K) (w i) (w j)) t := d_bil h (d_axis t) _ _
  have d : HasDerivAt (fun s ↦ (H s).det)
      (2 * bil (G (axis t)) K R * (∑ i, B G (axis t) (w i))) t := by
    simp only [Matrix.det_fin_two, Fin.sum_univ_two, mul_add]
    have d := ((dh 0 0).mul (dh 1 1)).sub ((dh 0 1).mul (dh 1 0))
    simpa [ht, d_B h rfl rad (hw 0), d_B h rfl rad (hw 1)] using! d
  have pos : 0 < deriv (fun s ↦ (H s).det) t := by
    rw [ev.deriv_eq, deriv_const_mul _ (diff_δ h.contDiffAt)]
    exact mul_pos sq hg
  rw [d.deriv] at pos
  exact not_le.mp fun hn' => pos.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_neg_of_pos_of_neg two_pos hn).le hn')

end
/-- A mean-value point avoiding zeros (apply to the cube). -/
lemma choose_point {a b : ℝ} (hab : a < b) {d : ℝ → ℝ} (hd : d a < d b)
    (h : ∀ t ∈ Icc a b, DifferentiableAt ℝ d t) :
    ∃ t ∈ Icc a b, d t ≠ 0 ∧ 0 < deriv d t := by
  obtain ⟨t, ht, e⟩ := exists_deriv_eq_slope (fun t ↦ d t ^ 3) hab
    (fun t ht ↦ ((h _ ht).pow _).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((h _ (Ioo_subset_Icc_self ht)).pow _).differentiableWithinAt)
  refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
  have pos : 0 < deriv (fun t ↦ d t ^ 3) t := by
    rw [e]
    exact div_pos (sub_pos.mpr ((by decide : Odd 3).strictMono_pow hd)) (sub_pos.mpr hab)
  rw [deriv_fun_pow (h t (Ioo_subset_Icc_self ht))] at pos
  exact ⟨fun z ↦ by simp [z] at pos, pos_of_mul_pos_right pos
    (mul_nonneg (by positivity) (sq_nonneg _))⟩

/-! ## Second variation input -/

section

open SmoothBranching.Cau.Var SmoothBranching.Lor

variable [PathTheory] [GeoAPI] [NormalAPI] [ConnectAPI] [ParallelAPI] [VariationAPI] [CurvatureAPI]
variable {g : Lor M} {U S : Set M}

/-- Hessian upper test at a point in the reachable frontier from a trap.
A connecting null segment gives a screen trace bound (the differential
of the test necessarily aligns with the segment). -/
lemma trace_test (vac : g.RicciFlat 8 U) (trap : g.OuterTrapSet U S)
    {p x : M} (hp : p ∈ S) (h : g.Causal U p x) (hnc : ¬ g.Chron U p x)
    {k : V 4} (hk : g.causal x k) (kn : k ≠ 0) (kz : bil (g.mat x) k k = 0)
    {u : M → ℝ} {r : ℝ} {Q : V 4 → ℝ}
    (test : UpperTest g ⟨x, k⟩ u r Q)
    (hm : ∀ᶠ y in 𝓝 x, (∃ s ∈ S, g.Causal U s y) → u x ≤ u y) :
    ∃ v : Fin 2 → V 4, (∀ i j, bil (g.mat x) (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, bil (g.mat x) k (v i) = 0) ∧
      0 ≤ ∑ i, Q (v i) := by
  obtain ⟨γ, I, b, H, hs, rfl, hb⟩ :
      ∃ γ I b, Segment g U γ I b ∧ γ 0 ∈ S ∧ γ b = x ∧
        (0 < b ∨ vel M γ b = k) := by
    have reg : g.Regular 2 U := vac.toRegular.of_le (by decide)
    have aux v b := segment vac.toRegular (Λ := 0) (p := ⟨p, v⟩) (b := b)
      (fun q hq ↦ by rw [vac.ricci q hq, zero_smul]) h.left_mem
    by_cases e : p = x
    · subst x
      obtain ⟨s, eq⟩ := aux k 0 hk kn kz le_rfl (reg.lives_zero h.left_mem)
      rw [flow_zero] at eq
      exact ⟨_, _, _, s, by rw [pos_zero]; exact hp, g.pos_zero ..,
        Or.inr (congrArg Tangent.vec eq)⟩
    obtain ⟨v, vn, vc, vz, vl, eq⟩ := reg.exists_null h hnc e
    exact ⟨_, _, _, (aux v 1 vc vn vz zero_le_one vl).1,
      by rw [pos_zero]; exact hp, eq, Or.inl one_pos⟩
  have ray : SameRay ℝ k (vel M γ b) := by
    rcases hb with hb | hb
    swap; · rw [hb]
    have hv := (H.cd _ H.end_mem).hasVelAt (by decide)
    have min : IsLocalMin (u ∘ γ) b := by
      filter_upwards [hv.continuousAt.eventually hm, H.openI.eventually_mem H.end_mem,
        le_mem_nhds hb] with t ht ht' ht₀
      have hi := H.interval.out H.z ht'
      exact ht ⟨_, hs, Causal.of_vel ht₀ (fun _ hr ↦ (H.cd _ (hi hr)).of_le (by decide))
        (fun _ hr ↦ H.mem _ (hi hr)) (fun _ hr ↦ H.causal _ (hi hr))⟩
    have hd := min.hasDerivAt_eq_zero (hasVelAt_line_iff.mp
      ((test.cd.hasJacAt (by decide)).comp_hasVelAt _ hv))
    rw [test.du] at hd
    by_contra hn
    have ng := (vac.good _ h.right_mem).bil_neg_of_not_sameRay hk (H.causal _ H.end_mem) hn
    exact (mul_ne_zero (neg_ne_zero.mpr test.r_pos.ne') ng.ne) hd
  obtain ⟨a, ha, e⟩ := ray.symm.exists_pos_left (H.ne _ H.end_mem) kn
  subst k
  have test' : UpperTest g ⟨γ b, vel M γ b⟩ u (r * a) Q := by
    refine ⟨test.cd, mul_pos test.r_pos ha, fun v ↦ ?_, fun c hc hc0 hc1 ho ↦ ?_⟩
    · rw [test.du, bil_smul_left, ← neg_mul, mul_assoc]
    · rw [mul_assoc, ← bil_smul_left]
      exact test.hess c hc hc0 hc1 (by rw [bil_smul_left, ho, mul_zero])
  obtain ⟨v, orth, hv, nn⟩ := H.outer_index trap hs test' hm (fun _ ↦ 0)
  simp only [mul_zero, zero_smul, add_zero] at nn
  exact ⟨v, orth, by simp [bil_smul_left, hv], nn⟩

end

/-! ## Adapted coordinates -/

open SmoothBranching.Cau.Var SmoothBranching.Lor

variable {g : Lor M} {U S : Set M}

lemma chart {f : V 4 → M} {x : V 4}
    (hf : CdAt (flat 4) M 2 f x) (hr : Reg M 2)
    (hd : (jac (flat 4) M f x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph M (V 4),
      IsChart M 2 e ∧ x ∈ e.target ∧ f = e.symm := by
  obtain ⟨u, hx, rfl, hi⟩ := hf.local_inverse' (by decide) hd
  let D := {y | CdAt (flat 4) M 2 u y ∧ CdAt M (flat 4) 2 u.symm (u y)}
  have hD : D ∈ 𝓝 x := (hf.eventually reg_flat hr (by decide)).and
    (hf.continuousAt.eventually (hi.eventually hr reg_flat (by decide)))
  let v := u.restr D
  have src : v.source = u.source ∩ interior D := u.restr_source _
  have cd {y} (hy : y ∈ v.source) : y ∈ D := by
    rw [src] at hy; exact interior_subset hy.2
  refine ⟨v.symm, ⟨fun y hy ↦ ?_, fun y hy ↦ (cd hy).1.cdWithinAt⟩,
    show x ∈ v.source from src.symm ▸ ⟨hx, mem_interior_iff_mem_nhds.mpr hD⟩, rfl⟩
  rw [← v.right_inv hy]
  exact (cd (v.map_target hy)).2.cdWithinAt

variable {e : OpenPartialHomeomorph M (V 4)}

lemma chart_test [ConnectAPI]
    {x : M} (met : M.IsMetricAt 1 g.mat x)
    (he : IsChart M 2 e) (hx : x ∈ e.source)
    {k : V 4} {r : ℝ} (hr : 0 < r)
    (hk : ∀ v, (jac M (flat 4) e x *ᵥ v) 0 = -r * bil (g.mat x) k v) :
    UpperTest g ⟨x, k⟩ (fun p ↦ e p 0) r
      (fun v ↦ B (M.inChart g.mat e) (e x) (jac M (flat 4) e x *ᵥ v)) := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let J := jac M (flat 4) e
  have cd : CdAt (flat 4) line 2 L (e x) :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr L.contDiff.contDiffAt
  refine ⟨cd.comp _ (he.cdAt hx), hr, fun v ↦ ?_, ?_⟩
  · change (jac M line (L ∘ e) x *ᵥ v) 0 = _
    rw [((cd.hasJacAt (by decide)).comp x ((he.cdAt hx).hasJacAt (by decide))).jac,
      ← Matrix.mulVec_mulVec, jac_mulVec, L.hasFDerivAt.fderiv]
    exact hk v
  rintro c hc (hc0 : c 0 = x) - -
  subst x
  have cov := ((Mfd.hasCov_chart_iff met he hx).mp (hc.hasCovAt_accel g.mat)).2
  have d := hasDerivWithinAt_univ.mp (Mfd.hasCov_flat_iff.mp cov).2
  have eq : deriv (fun t ↦ e (c t) 0) =ᶠ[𝓝 0] L ∘ (fun t ↦ J (c t) *ᵥ vel M c t) := by
    have ev := (hc.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).eventually reg_line M.reg_one (by decide)
    filter_upwards [ev, hc.continuousAt (e.open_source.mem_nhds hx)] with t ht ht'
    exact (L.hasFDerivAt.comp_hasDerivAt t (hasVelAt_flat_iff.mp
      (((he.cdAt ht').hasJacAt (by decide)).comp_hasVelAt t (ht.hasVelAt le_rfl)))).deriv
  change deriv (deriv (fun t ↦ e (c t) 0)) 0 ≤ _
  rw [eq.deriv_eq, (L.hasFDerivAt.comp_hasDerivAt 0 d).deriv]
  change (_ - _ : V 4) 0 ≤ _
  rw [Pi.sub_apply, hk, neg_mul, sub_eq_add_neg, add_comm]
  exact le_rfl
variable [PathTheory] [PushAPI]

lemma minimum {x : V 4} (hg : g.Regular 1 U)
    (he : IsChart M 1 e) (hx : x ∈ e.target) (hx0 : x 0 = 0)
    (hu : e.symm x ∈ U) (w : WorksAt g U S e.symm x) :
    ∀ᶠ p in 𝓝 (e.symm x), (∃ s ∈ S, g.Causal U s p) →
      e (e.symm x) 0 ≤ e p 0 := by
  obtain ⟨T, hT, D, hD, c⟩ := PathTheory.chron_displacement hg.toGoodOn
    (hg.isOpen.mem_nhds hu) he (e.map_target hx)
    (v := R) (by rw [e.right_inv hx]; exact w.time)
  let P p := e p + (-(e p 0)) • R
  have lim : Tendsto P (𝓝 (e.symm x)) (𝓝 x) := by
    have ce := e.continuousAt (e.map_target hx)
    have cp : ContinuousAt P (e.symm x) := ce.add
      (((continuous_apply _).continuousAt.comp ce).neg.smul continuousAt_const)
    simpa only [P, e.right_inv hx, hx0, neg_zero, zero_smul, add_zero] using cp.tendsto
  rw [e.right_inv hx, hx0]
  filter_upwards [hT, lim (e.open_target.mem_nhds hx),
    lim ((e.continuousAt_symm hx) hT), lim.eventually w.near]
      with p hp hq hp' h ⟨s, hs, hc⟩
  by_contra! hn
  have z := neg_pos.mpr hn
  refine (h (by simp [P, R])).2 s hs (hg.pushUp.right hc
    (c _ hp _ hp' _ (inv_pos.mpr z) ?_))
  rw [e.right_inv hq]
  unfold P
  rw [add_sub_cancel_left, inv_smul_smul₀ z.ne']
  exact mem_of_mem_nhds hD

variable [GeoAPI] [NormalAPI] [ConnectAPI] [ParallelAPI] [VariationAPI] [CurvatureAPI]

lemma at_axis {f : V 4 → M} {t : ℝ} (vac : g.RicciFlat 8 U) (trap : g.OuterTrapSet U S)
    (w : WorksAt g U S f (axis t))
    (hd : δ ((flat 4).pullback M f g.mat) t ≠ 0)
    (hg : 0 < deriv (δ ((flat 4).pullback M f g.mat)) t) :
    False := by
  let x := axis t
  have reg : g.Regular 1 U := vac.toRegular.of_le (by decide)
  obtain ⟨p, hp, hc⟩ := w.reach
  let G := (flat 4).pullback M f g.mat
  let J := jac (flat 4) M f x
  have met := reg.isMetricAt hc.right_mem
  have hb : bil (G x) K R < 0 := by
    rw [show G x = pull (g.mat (f x)) J from rfl, bil_pull]
    exact (reg.good _ hc.right_mem).bil_causal_time w.causal w.time w.ne
  have near := w.near.self_of_nhds rfl
  have j : J.det ≠ 0 := near.1.invertible (met.isSymm.pull J) hb.ne hd _ J rfl
  obtain ⟨e, he, hx, eq⟩ := chart w.cd reg.reg₂ j
  subst f
  let k := J *ᵥ K
  let r := -(bil (G x) K R)⁻¹
  let A := jac M (flat 4) e (e.symm x)
  have hr : 0 < r := neg_pos.mpr (inv_neg''.mpr hb)
  have he₁ := he.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have can v : J *ᵥ (A *ᵥ v) = v := by
    have h := he₁.jac_left_inv (e.map_target hx)
    rw [e.right_inv hx] at h
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have g_eq v w : bil (G x) v w =
      bil (g.mat (e.symm x)) (J *ᵥ v) (J *ᵥ w) := bil_pull ..
  have eq v : (A *ᵥ v) 0 = -r * bil (g.mat (e.symm x)) k v := by
    have h := near.1.pair (A *ᵥ v)
    rw [g_eq, can] at h
    rw [h, show -r = _ from neg_neg _, mul_left_comm, inv_mul_cancel₀ hb.ne, mul_one]
  have test := chart_test met he (e.map_target hx) hr eq
  rw [e.right_inv hx] at test
  have min := minimum reg he₁ hx rfl hc.right_mem w
  have kz : bil (g.mat (e.symm x)) k k = 0 := (g_eq K K).symm.trans (near.1 _ rfl)
  obtain ⟨v, hv, hk, nn⟩ :=
    trace_test vac trap hp hc (near.2 p hp) w.causal w.ne kz test min
  have hg' : Coord.IsMetricAt 1 G (axis t) := by
    exact Mfd.isMetricAt_flat_iff.mp (met.pullback w.cd j)
  refine not_lt_of_ge nn (neg_trace hg'
    (w.near.mono (fun _ h hz ↦ (h hz).1)) hb hg (fun i ↦ A *ᵥ v i)
    (fun i j ↦ ?_) (fun i ↦ ?_))
  · rw [g_eq, can, can]; exact hv ..
  · rw [eq, hk, mul_zero]

/-- The expanding-sheet obstruction. -/
lemma obstruction (vac : g.RicciFlat 8 U) (trap : g.OuterTrapSet U S)
    (f : V 4 → M) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, WorksAt g U S f (axis t))
    (hd : δ ((flat 4).pullback M f g.mat) a < δ ((flat 4).pullback M f g.mat) b) :
    False := by
  have reg : g.Regular 1 U := vac.toRegular.of_le (by decide)
  obtain ⟨t, ht, nn, dg⟩ := choose_point hab hd (by
    intro t ht
    obtain ⟨_, _, hc⟩ := (h t ht).reach
    exact diff_δ (Mfd.tensorAt_flat_iff.mp ((reg.isMetricAt hc.right_mem).tensorAt.pullback
      (h t ht).cd)))
  exact at_axis vac trap (h t ht) nn dg

end Sheet

/-!
## From a rising cone to an expanding sheet

A rising cone is phrased in terms of rays, chamber metric normalized.
In the interior of the tested piece of generator we have a chart
(or local diffeomorphism) giving the physical metric.
Use two parameters y varying momentum at the vertex v, producing nearby
rays; thicken transversely and push forward. Sheets need not be immersed
at this stage. The resulting sheet is C², null by the contact identity
for rays. The sheet hypotheses hold near the generator, in particular:

* the Gram determinant comparison, since in the chart the two
  y derivatives are exactly the variations appearing in `coneDet`;
* exclusion of chronological accessibility even on nearby generators,
  as these also lead to v.

`Sheet.obstruction` now gives the contradiction.
-/

namespace Index

open Sheet SmoothBranching.Bichar SmoothBranching.World.Signal
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

/-- A two-parameter vertical perturbation of phase at a vertex. -/
structure Launch where
  g : Met
  v : ℝ
  z : Phase
  add : V 2 →L[ℝ] V 3

namespace Launch

variable (L : Launch)

def start (y : V 2) : Phase := (L.z.1, L.z.2 + L.add y)

def beam (t : ℝ) (y : V 2) := event L.g L.v (L.start y) t

def thick (x : V 4) : V 4 :=
  let b := L.beam (sp x 0) (ang x)
  b + x 0 • sliceFlow (L.g b)

def mom (t : ℝ) (y : V 2) := (ray L.g L.v (L.start y) t).2
def tan (t : ℝ) (y : V 2) := tang (L.g (L.beam t y)) (L.mom t y)
def J (t : ℝ) (y : V 2) (u : V 2) :=
  tx 0 (phaseD (ray L.g) L.v (L.start y) t (0, L.add u)).1

lemma start_zero : L.start 0 = L.z := by simp [start]
lemma vertex (y) : L.beam L.v y = tx L.v L.z.1 := by rw [beam, event_self]; rfl

lemma cd_start : ContDiff ℝ 2 L.start :=
  contDiff_const.prodMk (contDiff_const.add L.add.contDiff)

def P (t : ℝ) (y : V 2) := tx 0 (tx t y)

lemma thick_P (t y) : L.thick (P t y) = L.beam t y := by
  simp [thick, P, ang]

variable {L} {t : ℝ} {y : V 2}

/-- Regularity and derivative description of the thickened beam. -/
structure BeamOK (L : Launch) (t : ℝ) (y : V 2) : Prop where
  cd : ContDiffAt ℝ 2 L.thick (P t y)
  lives : Lives L.g L.v (L.start y) t

lemma BeamOK.mk' (live : Lives L.g L.v (L.start y) t)
    (cd : Along L.g L.v (L.start y) t (ContDiffAt ℝ 3 L.g)) :
    BeamOK L t y := by
  refine ⟨?_, live⟩
  let x := P t y
  let T (x : V 4) := sp x 0
  have ct : ContDiffAt ℝ 2 T x := contDiffAt_apply ℝ ℝ _ _
  have ci : ContDiffAt ℝ 2 (fun p ↦ (L.v, L.start (ang p), T p)) x :=
    contDiffAt_const.prodMk
      ((L.cd_start.contDiffAt.comp _ (show ContDiffAt ℝ 2 ang x from
        contDiffAt_id.sp.sp)).prodMk ct)
  have tx' : T x = t := rfl
  have ax : ang x = y := by simp [ang, x, P]
  have cb : ContDiffAt ℝ 2 (fun p ↦ L.beam (T p) (ang p)) x := by
    have cr : ContDiffAt ℝ 2 (inputs (ray L.g)) (L.v, L.start (ang x), T x) := by
      rw [tx', ax]
      exact live.cd (by decide) (by decide) cd
    exact ct.tx (cr.comp (g := inputs (ray L.g)) x ci).fst
  have flow : ContDiffAt ℝ 2 (fun z ↦ sliceFlow (L.g z)) (L.beam (T x) (ang x)) := by
    rw [tx', ax]
    exact live.finish.1.cd.sliceFlow live.finish.1.sliced
  exact cb.add ((contDiffAt_apply ℝ ℝ 0 x).smul (flow.comp (g := fun z ↦ sliceFlow (L.g z)) x cb))

namespace BeamOK

variable (ok : BeamOK L t y)
include ok

lemma sliced : Sliced (L.g (L.beam t y)) := ok.lives.finish.1.sliced
lemma nz : L.mom t y ≠ 0 := ok.lives.finish.2

lemma along_line {c : ℝ → V 4} {a : ℝ} {v w : V 4}
    (ha : c a = P t y) (dc : HasDerivAt c v a) (dw : HasDerivAt (L.thick ∘ c) w a) :
    jac (flat 4) (flat 4) L.thick (P t y) *ᵥ v = w := by
  rw [jac_mulVec]
  have h := (ok.cd.differentiableAt (by decide)).hasFDerivAt
  rw [← ha] at h ⊢
  exact (h.comp_hasDerivAt _ dc).unique dw

lemma transverse :
    jac (flat 4) (flat 4) L.thick (P t y) *ᵥ R = sliceFlow (L.g (L.beam t y)) := by
  apply ok.along_line (c := fun r ↦ tx r (tx t y)) (a := 0) rfl
  · exact (hasDerivAt_id' _).tx (hasDerivAt_const ..)
  · simpa only [Function.comp_def, thick, ang, sp_tx, tx_zero, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (sliceFlow (L.g (L.beam t y)))).const_add (L.beam t y)

lemma generator :
    jac (flat 4) (flat 4) L.thick (P t y) *ᵥ K = L.tan t y := by
  apply ok.along_line (c := fun r ↦ P r y) rfl
  · exact (hasDerivAt_const ..).tx ((hasDerivAt_id' _).tx (hasDerivAt_const ..))
  · simp only [Function.comp_def, thick_P]
    exact ok.lives.base_deriv

lemma angular (u) :
    jac (flat 4) (flat 4) L.thick (P t y) *ᵥ (Y *ᵥ u) = L.J t y u := by
  let l (s : ℝ) := y + s • u
  have hz : l 0 = y := by simp [l]
  have dl : HasDerivAt l u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add y
  apply ok.along_line (c := fun s ↦ P t (l s)) (a := 0) (by rw [hz])
  · rw [incl]
    exact (hasDerivAt_const ..).tx ((hasDerivAt_const ..).tx dl)
  simp only [Function.comp_def, thick_P]
  have d : HasDerivAt (fun s ↦ L.start (l s)) (0, L.add u) 0 :=
    (hasDerivAt_const ..).prodMk ((L.add.hasFDerivAt.comp_hasDerivAt _ dl).const_add _)
  have p := phaseD_deriv ok.lives.cd1
  rw [← hz] at p ⊢
  have dc := p.comp_hasDerivAt 0 d
  exact (hasDerivAt_const ..).tx dc.fst

/-- The angular Jacobi vectors are screen by tautological-form invariance. -/
lemma screen (u) : bil (L.g (L.beam t y)) (L.tan t y) (L.J t y u) = 0 := by
  have dot : wav (L.g (L.beam t y)) (L.mom t y) ⬝ᵥ L.J t y u = 0 := by
    rw [J, dot_tx, mul_zero, zero_add, sp_wav]
    exact (ok.lives.taut_ray _).trans (dotProduct_zero _)
  rw [dotProduct_comm, lower_tang ok.sliced ok.nz, dotProduct_smul, smul_eq_mul] at dot
  rw [bil_comm ok.sliced.isSymm]
  exact (mul_eq_zero.mp dot).resolve_left (aff_neg ok.sliced ok.nz).ne

lemma radical (w : V 4) (hw : w 0 = 0) :
    bil (L.g (L.beam t y)) (L.tan t y)
      (jac (flat 4) (flat 4) L.thick (P t y) *ᵥ w) = 0 := by
  have null : bil _ (L.tan t y) (L.tan t y) = 0 := tang_null ok.sliced ok.nz
  rw [← decomp hw, Matrix.mulVec_add, Matrix.mulVec_smul, ok.generator, ok.angular,
    bil_add_right, bil_smul_right, null, ok.screen, mul_zero, zero_add]

end BeamOK
end Launch

/-! ## Carry the cone into spacetime -/

open SmoothBranching.Lor Launch

variable {M : Mfd 4}

/-- Hypotheses at a chamber point. -/
def patch (h : Lor M) (U : Set M) (f : V 4 → M) (L : Launch) :=
  {x | CdAt (flat 4) M 2 f x ∧ f x ∈ U ∧
    (h.cone (f x)).pull (jac (flat 4) M f x) =
      Cone.ofSlice (Real.exp (2 * x 0) • L.g x) ∧
    ContDiffAt ℝ 3 L.g x}

/-- A (possibly degenerate) piece of cone up to a vertex, in the patch. -/
structure ConeOK (h : Lor M) (U : Set M) (f : V 4 → M) (L : Launch)
    (t : ℝ) (y : V 2) : Prop where
  th : Through L.g (interior (patch h U f L)) L.v (L.start y) t

variable {h : Lor M} {U : Set M} {f : V 4 → M} {L : Launch} {t : ℝ} {y : V 2}

local notation "F" => f ∘ L.thick
local notation "G" => Mfd.pullback (flat 4) M F h.mat

namespace ConeOK

variable (hC : ConeOK h U f L t y)
include hC

lemma in_patch : L.beam t y ∈ patch h U f L := interior_subset hC.th.finish

lemma beam_ok : BeamOK L t y :=
  .mk' hC.th.lives fun _ hu ↦ (interior_subset (hC.th.mem _ hu)).2.2.2

lemma cd : CdAt (flat 4) M 2 F (P t y) :=
  CdAt.comp _ (by rw [thick_P]; exact hC.in_patch.1)
    ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr hC.beam_ok.cd)

lemma mem : F (P t y) ∈ U := by
  rw [Function.comp_apply, thick_P]
  exact hC.in_patch.2.1

local notation "Df" => jac (flat 4) M f (L.beam t y)
local notation "Dt" => jac (flat 4) (flat 4) L.thick (P t y)

lemma eq_iso :
    (h.cone (f (L.beam t y))).pull Df =
      Cone.ofSlice (Real.exp (2 * t) • L.g (L.beam t y)) :=
  hC.in_patch.2.2.1

lemma eq_mat :
    pull (h.mat (f (L.beam t y))) Df = Real.exp (2 * t) • L.g (L.beam t y) :=
  congrArg Cone.g hC.eq_iso

lemma eq_jac : jac (flat 4) M F (P t y) = Df * Dt := by
  have hf : CdAt (flat 4) M 1 f (L.thick (P t y)) := by
    rw [thick_P]
    exact hC.in_patch.1.of_le (by decide)
  have ht := (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr hC.beam_ok.cd
  rw [jac_comp _ hf (ht.of_le (by decide)), thick_P]

lemma eq_G : G (P t y) = pull (Real.exp (2 * t) • L.g (L.beam t y)) Dt := by
  rw [Mfd.pullback, hC.eq_jac, pull_mul, Function.comp_apply, thick_P, hC.eq_mat]

lemma radical : Radical (G (P t y)) := by
  intro w hw
  rw [hC.eq_G, bil_pull, hC.beam_ok.generator, smul_bil, hC.beam_ok.radical _ hw, mul_zero]

lemma time : h.time (F (P t y)) (jac (flat 4) M F (P t y) *ᵥ R) := by
  rw [hC.eq_jac, ← Matrix.mulVec_mulVec, hC.beam_ok.transverse, Function.comp_apply, thick_P]
  change ((h.cone (f (L.beam t y))).pull Df).time _
  rw [hC.eq_iso, Cone.ofSlice_smul (Real.exp_pos _)]
  exact hC.beam_ok.sliced.sliceFlow_time

lemma nonsing : (pull (h.mat (f (L.beam t y))) Df).det ≠ 0 := by
  rw [hC.eq_mat, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') hC.beam_ok.sliced.det_ne

lemma ne : jac (flat 4) M F (P t y) *ᵥ K ≠ 0 := by
  rw [hC.eq_jac, ← Matrix.mulVec_mulVec, hC.beam_ok.generator]
  intro z
  have e := injective_of_pull_det_ne hC.nonsing (z.trans (Matrix.mulVec_zero _).symm)
  exact one_ne_zero (congrFun e 0)

lemma causal : h.causal (F (P t y)) (jac (flat 4) M F (P t y) *ᵥ K) := by
  rw [hC.eq_jac, ← Matrix.mulVec_mulVec, hC.beam_ok.generator, Function.comp_apply, thick_P]
  apply (Cone.pull_causal _ (pull_det_ne_iff.mp hC.nonsing).2).mp
  rw [hC.eq_iso, Cone.ofSlice_smul (Real.exp_pos _), Cone.scale_causal _ (Real.exp_pos _)]
  exact tang_causal hC.beam_ok.sliced hC.beam_ok.nz

lemma vertex [PathTheory] (ht : t ≤ L.v) :
    h.Causal U (F (P t y)) (f (tx L.v L.z.1)) := by
  have last : F (P L.v y) = f (tx L.v L.z.1) := by
    rw [Function.comp_apply, thick_P, L.vertex]
  have ok s (hs : s ∈ Icc t L.v) : ConeOK h U f L s y :=
    ⟨hC.th.sub (by rwa [uIcc_of_ge ht])⟩
  have cdP s : CdAt line (flat 4) 1 (fun r ↦ P r y) s :=
    (cdAt_iff_contDiffAt line (flat 4)).mpr
      (contDiffAt_const.tx (contDiffAt_id.tx contDiffAt_const))
  rw [← last]
  apply Causal.of_vel (p := F ∘ fun s ↦ P s y) ht
    (fun s hs ↦ ((ok s hs).cd.of_le (by decide)).comp _ (cdP s))
    (fun s hs ↦ (ok s hs).mem)
  intro s hs
  have v : HasVelAt (flat 4) (fun r ↦ P r y) K s := hasVelAt_flat_iff.mpr
    ((hasDerivAt_const ..).tx ((hasDerivAt_id' _).tx (hasDerivAt_const ..)))
  rw [(((ok s hs).cd.hasJacAt (by decide)).comp_hasVelAt _ v).vel]
  exact (ok s hs).causal

lemma nearby (ht : t < L.v) :
    ∀ᶠ x in 𝓝 (P t y),
      sp x 0 < L.v ∧ ConeOK h U f L (sp x 0) (ang x) := by
  let N := 𝓝 (P t y)
  have ta : Tendsto ang N (𝓝 y) := by
    have ha : Continuous ang := continuous_id'.sp.sp
    simpa only [P, ang, sp_tx] using! ha.tendsto (P t y)
  have tt : Tendsto (fun x ↦ sp x 0) N (𝓝 t) :=
    (continuous_apply _).tendsto (P t y)
  have tq : Tendsto (fun x ↦ (L.v, L.start (ang x), sp x 0)) N
      (𝓝 (L.v, L.start y, t)) :=
    tendsto_const_nhds.prodMk_nhds
      (((L.cd_start.continuous.tendsto y).comp ta).prodMk_nhds tt)
  filter_upwards [tt.eventually (gt_mem_nhds ht),
    tq.eventually (hC.th.eventually isOpen_interior)] with x hx h
  exact ⟨hx, ⟨h⟩⟩

lemma works [PathTheory] {S : Set M} (pu : h.PushUp U) (ht : t < L.v)
    (reach : ∃ p ∈ S, h.Causal U p (f (L.beam t y)))
    (hn : ∀ p ∈ S, ¬ h.Chron U p (f (tx L.v L.z.1))) :
    WorksAt h U S F (P t y) := by
  refine ⟨hC.cd, ?_, hC.time, hC.causal, hC.ne, ?_⟩
  · rw [Function.comp_apply, thick_P]
    exact reach
  · filter_upwards [hC.nearby ht] with x ⟨hx, ok⟩ hz
    have eq : P (sp x 0) (ang x) = x := by rw [P, ang, tx_sp, ← hz, tx_sp]
    rw [← eq]
    exact ⟨ok.radical, fun p hp c ↦ hn p hp (pu.left c (ok.vertex hx.le))⟩

end ConeOK

lemma eq_δ (hC : ConeOK h U f L t 0)
    (w : Fin 2 → V 3) (hw : ∀ i, L.add (Pi.single i 1) = w i) :
    δ G t = coneDet L.g L.v L.z w t := by
  unfold δ coneDet
  congr 1
  ext i j
  rw [show axis t = P t 0 from rfl, pull_apply, hC.eq_G, bil_pull,
    ← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one,
    hC.beam_ok.angular, hC.beam_ok.angular, J, J, hw, hw, beam, start_zero]
  rfl

end Index

open Sheet SmoothBranching.Bichar Index SmoothBranching.Lor

open SmoothBranching.World.Signal
open scoped Matrix.Norms.Elementwise

/--
A ray in an expanding-chamber chart is in the causal future but not the
chronological future of the putative trap. A past cone along that ray
has strictly increasing screen area somewhere. There the cone itself
gives a barrier in the second variation trap obstruction. This localized
test does not need quantitative control of a whole causal development.
-/
public theorem index [PathTheory] [PushAPI] [GeoAPI] [NormalAPI] [ConnectAPI]
    [ParallelAPI] [VariationAPI] [CurvatureAPI]
    {M : Mfd 4} {h : Lor M} {U S : Set M}
    (vac : h.RicciFlat 8 U)
    (trap : h.OuterTrapSet U S)
    {g : Met} {s : ℝ} {e : Phase} {t : ℝ}
    (lives : Lives g s e t)
    (rise : ConeRise g s e t)
    (f : V 4 → M)
    (iso : ∀ u ∈ Ioo s t, ∀ᶠ x in 𝓝 (tx u (ray g s e u).1),
      CdAt (flat 4) M 2 f x ∧ f x ∈ U ∧
      (h.cone (f x)).pull (jac (flat 4) M f x) =
        Cone.ofSlice (Real.exp (2 * x 0) • g x) ∧
      ContDiffAt ℝ 3 g x)
    (reach : ∀ u ∈ Ioo s t,
      (∃ p ∈ S, h.Causal U p (f (tx u (ray g s e u).1))) ∧
      (∀ p ∈ S, ¬ h.Chron U p (f (tx u (ray g s e u).1)))) :
    False := by
  obtain ⟨a, b, v, w, ha, hab, hb, hv, hd⟩ := rise
  let A : Mat 3 2 := Matrix.of fun i j ↦ w j i
  let L : Launch := ⟨g, v, ray g s e v, A.toLin'.toContinuousLinearMap⟩
  have hw i : L.add (Pi.single i 1) = w i :=
    A.mulVec_single_one i
  have inside : Icc a v ⊆ Ioo s t :=
    fun u hu ↦ ⟨ha.trans_le hu.1, hu.2.trans_lt hv⟩
  have live u (hu : u ∈ Icc a v) : Bichar.Lives g s e u :=
    lives.sub (Icc_subset_uIcc (Ioo_subset_Icc_self (inside hu)))
  have hv' : v ∈ Icc a v := right_mem_Icc.mpr (hab.trans hb).le
  have eq u (hu : u ∈ Icc a v) : L.beam u 0 = tx u (ray g s e u).1 := by
    rw [Launch.beam, L.start_zero, event]
    rw [(live v hv').comp (live u hu)]
  have ok u (hu : u ∈ Icc a v) : ConeOK h U f L u 0 := by
    refine ⟨?_, ?_⟩
    · rw [L.start_zero]
      exact (live v hv').changeStart (live u hu)
    · intro r hr
      have hr' : r ∈ Icc a v := by
        change _ ∈ uIcc v u at hr
        rw [uIcc_of_ge hu.2] at hr
        exact ⟨hu.1.trans hr.1, hr.2⟩
      change L.beam r 0 ∈ _
      rw [eq r hr', mem_interior_iff_mem_nhds]
      exact iso r (inside hr')
  apply obstruction vac trap (f ∘ L.thick) hab
  · intro u hu
    have lt : u < v := hu.2.trans_lt hb
    have hu' : u ∈ Icc a v := ⟨hu.1, lt.le⟩
    have reg : h.Regular 1 U := vac.toRegular.of_le (by decide)
    refine (ok u hu').works reg.pushUp lt ?_ (reach v (inside hv')).2
    rw [eq u hu']
    exact (reach u (inside hu')).1
  · rw [eq_δ (ok a ⟨le_rfl, hv'.1⟩) w hw, eq_δ (ok b ⟨hab.le, hb.le⟩) w hw]
    exact hd

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap
