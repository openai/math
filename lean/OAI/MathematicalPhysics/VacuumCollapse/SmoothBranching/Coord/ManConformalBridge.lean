module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Conformal change

Coordinate Hessian identities and conformal change of curvature.
Also consequences for Einstein scales (including divided Weyl).
Provides `ConformalAPI` (using `CurvatureAPI`).

We write `g = u² h`. To compute curvature, use the map `u id` from the
first tangent bundle to the second. Lowering with `g`, the map's covariant
derivative involves just `g` and `du` in a simple skew combination.
Taking the covariant curl gives curvature difference times `u`; computing
the other way gives a pure Kulkarni–Nomizu product. The Schouten change
and Weyl invariance follow by uniqueness of the Weyl decomposition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions
open scoped TensorRing.Gen
section
open _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
variable {n : ℕ}
variable {g h : V n → Mat n n} {u : V n → ℝ} {x : V n}

public section
variable {r : ℕ∞ω}

lemma hessian_apply (g : V n → Mat n n) (u : V n → ℝ) (x : V n) (k j : Fin n) :
    hessian g u x k j = pd k (pd j u) x - ∑ a, christ g x a k j * pd a u x := rfl
lemma pd_pd_eq (g : V n → Mat n n) (u : V n → ℝ) (x : V n) (k j : Fin n) :
    pd k (pd j u) x = hessian g u x k j + ∑ a, christ g x a k j * pd a u x := by
  rw [hessian_apply, sub_add_cancel]

lemma gradUp_apply (g : V n → Mat n n) (u : V n → ℝ) (x : V n) (i : Fin n) :
    gradUp g u x i = ∑ j, (g x)⁻¹ i j * pd j u x := rfl

namespace IsMetricAt

lemma gradUp_contDiffAt (hg : IsMetricAt r g x) (hu : ContDiffAt ℝ (r + 1) u x) :
    ContDiffAt ℝ r (gradUp g u) x :=
  (hg.contDiffAt.matrix_inv hg.det_ne).matrix_mulVec
    (contDiffAt_pi.mpr fun i => hu.pd i le_rfl)

lemma hessian_contDiffAt (hg : IsMetricAt (r + 1) g x) (hu : ContDiffAt ℝ (r + 2) u x) :
    ContDiffAt ℝ r (hessian g u) x := by
  have ch := hg.christ_contDiffAt (s := r) le_rfl
  simp only [contDiffAt_pi] at ch
  have z (i) : ContDiffAt ℝ (r + 1) (pd i u) x := hu.pd _ (by rw [add_assoc]; exact le_rfl)
  refine contDiffAt_matrix.mpr fun k j => ((z j).pd k le_rfl).sub ?_
  exact ContDiffAt.sum fun a _ => (ch a k j).mul ((z a).of_le le_self_add)

lemma lower_gradUp (hg : IsMetricAt r g x) (u : V n → ℝ) (i : Fin n) :
    ∑ j, g x i j * gradUp g u x j = pd i u x :=
  congrFun (mulVec_inv_mulVec₀ hg.det_ne _) i
variable [CurvatureAPI]

lemma pd_metric (hg : IsMetricAt 1 g x) (k i j : Fin n) :
    pd k g x i j = ∑ a, (christ g x a k i * g x a j + christ g x a k j * g x i a) :=
  sub_eq_zero.mp (congrFun (congrFun (congrFun hg.nabla_metric k) i) j)

lemma isSymm_hessian (hg : IsMetricAt 1 g x) (hu : ContDiffAt ℝ 2 u x) :
    (hessian g u x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessian_apply, pd_comm hu, hg.christ_symm]

lemma pd_gradUp (hg : IsMetricAt 1 g x) (hu : ContDiffAt ℝ 2 u x) (k i : Fin n) :
    pd k (gradUp g u) x i =
      (∑ a, (g x)⁻¹ i a * hessian g u x k a) - ∑ a, christ g x i k a * gradUp g u x a := by
  have dg := hg.contDiffAt.differentiableAt (by decide)
  have dz (i) := (hu.pd (m := 1) i le_rfl).differentiableAt (by decide)
  conv_lhs =>
    unfold gradUp
    rw [pd_matrix_mulVec (dg.matrix_inv hg.det_ne) (differentiableAt_pi.mpr dz),
      pd_matrix_inv dg hg.det_ne, pd_pi dz]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.neg_apply, Matrix.mul_apply,
    hg.pd_metric, hessian_apply, gradUp_apply]
  tensor_ring! [hg.isSymm.apply, hg.isSymm.inv.apply, inv_mul_delta hg.det_ne]

end IsMetricAt
end
namespace IsMetricAt

lemma diff_christ (hg : IsMetricAt 2 g x) :
    DifferentiableAt ℝ (christ g) x :=
  (hg.christ_contDiffAt (s := 1) le_rfl).differentiableAt (by decide)

lemma diff_christ_component (hg : IsMetricAt 2 g x) :
    ∀ i j k, DifferentiableAt ℝ (fun y => christ g y i j k) x := by
  simpa only [differentiableAt_pi] using hg.diff_christ

lemma pd_christ_component (hg : IsMetricAt 2 g x) (k i l j : Fin n) :
    pd k (fun y => christ g y i l j) x = pd k (christ g) x i l j := by
  have d := differentiableAt_pi.mp hg.diff_christ i
  rw [pd_apply (differentiableAt_pi.mp d l), pd_apply d, pd_apply hg.diff_christ]

lemma pd_hessian (hg : IsMetricAt 2 g x) (hu : ContDiffAt ℝ 3 u x) (k l j : Fin n) :
    pd k (hessian g u) x l j =
      pd k (pd l (pd j u)) x -
      ∑ a, (pd k (christ g) x a l j * pd a u x + christ g x a l j * pd k (pd a u) x) := by
  have hd := (hg.hessian_contDiffAt (r := 1) hu).differentiableAt (by decide)
  have z (i) := hu.pd (m := 2) i le_rfl
  have zp (i) := (z i).differentiableAt (by decide)
  have term (a) := (hg.diff_christ_component a l j).fun_mul (zp a)
  rw [← pd_matrix_elem hd]
  simp only [hessian_apply]
  rw [pd_fun_sub, pd_fun_sum]
  · simp only [pd_fun_mul (hg.diff_christ_component _ _ _) (zp _), hg.pd_christ_component]
  · exact fun a _ => term a
  · exact ((z j).pd (m := 1) l le_rfl).differentiableAt (by decide)
  · exact DifferentiableAt.fun_sum fun a _ => term a
/-- Commutator applied to the differential of a scalar function. -/
public lemma curl_hessian [CurvatureAPI] (hg : IsMetricAt 2 g x)
    (hu : ContDiffAt ℝ 3 u x) (k l j : Fin n) :
    nabla g (hessian g u) x k l j - nabla g (hessian g u) x l k j =
      -∑ i, riemann g x i j k l * gradUp g u x i := by
  have hg₁ := hg.of_le (show 1 ≤ (2 : ℕ∞ω) by decide)
  simp only [nabla, hg.pd_hessian hu, hessian_apply, riemann, riemannUp]
  rw [pd_comm (hu.pd j le_rfl)]
  tensor_ring! [hg.isSymm.apply, hg.lower_gradUp u, hg₁.christ_symm]

end IsMetricAt
/-! ### Connection change -/

structure Change (r : ℕ∞ω) (g h : V n → Mat n n) (u : V n → ℝ) (x : V n) : Prop where
  g_met : IsMetricAt r g x
  h_met : IsMetricAt r h x
  scale : ContDiffAt ℝ r u x
  ne : u x ≠ 0
  eq : g =ᶠ[𝓝 x] fun y => u y ^ 2 • h y

namespace Change

lemma lower (H : Change 2 g h u x) : Change 1 g h u x :=
  have le : (1 : ℕ∞ω) ≤ 2 := by decide
  ⟨H.g_met.of_le le, H.h_met.of_le le, H.scale.of_le le, H.ne, H.eq⟩

lemma eventually (H : Change 2 g h u x) : ∀ᶠ y in 𝓝 x, Change 2 g h u y := by
  have fin : (2 : ℕ∞ω) ≠ ∞ := by decide
  filter_upwards [H.g_met.eventually fin, H.h_met.eventually fin, H.scale.eventually fin,
    H.scale.continuousAt.eventually_ne H.ne, H.eq.eventually_nhds]
    with y hg hh hu hn he using ⟨hg, hh, hu, hn, he⟩

lemma at_eq {r : ℕ∞ω} (H : Change r g h u x) :
    g x = u x ^ 2 • h x := H.eq.self_of_nhds
lemma inv_eq {r : ℕ∞ω} (H : Change r g h u x) :
    (h x)⁻¹ = u x ^ 2 • (g x)⁻¹ := by
  rw [H.at_eq, inv_smul, smul_inv_smul₀ (pow_ne_zero _ H.ne)]

lemma pd_eq (H : Change 1 g h u x) (k i j : Fin n) :
    u x * pd k g x i j =
      2 * pd k u x * g x i j + u x ^ 3 * pd k h x i j := by
  have dh := H.h_met.contDiffAt.differentiableAt (by decide)
  have du := H.scale.differentiableAt (by decide)
  rw [H.eq.pd_eq, H.at_eq]
  simp only [pow_two, pd_fun_smul (du.fun_mul du) dh, pd_fun_mul du du, Matrix.smul_apply,
    Matrix.add_apply]
  tensor_ring!

lemma christ_eq (H : Change 1 g h u x) (i j k : Fin n) :
    u x * (christ g x i j k - christ h x i j k) =
      pd j u x * (if i = k then 1 else 0) + pd k u x * (if i = j then 1 else 0) -
        g x j k * gradUp g u x i := by
  unfold christ
  simp only [H.inv_eq, Matrix.smul_apply, gradUp_apply]
  tensor_ring! [H.pd_eq, H.g_met.isSymm.apply, inv_mul_delta H.g_met.det_ne]
lemma scaled_christ (H : Change 1 g h u x) (i j k : Fin n) :
    u x * christ h x i j k = u x * christ g x i j k -
      (pd j u x * (if i = k then 1 else 0) + pd k u x * (if i = j then 1 else 0) -
        g x j k * gradUp g u x i) := by
  rw [← H.christ_eq, mul_sub, sub_sub_cancel]

lemma christApply_eq (H : Change 1 g h u x) (v w : V n) :
    u x • (christApply g x v w - christApply h x v w) =
      fderiv ℝ u x v • w + fderiv ℝ u x w • v - bil (g x) v w • gradUp g u x := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, christApply, fderiv_apply_eq_sum_pd,
    bil, Matrix.mulVec, dotProduct]
  tensor_ring! [H.scaled_christ]
/-! ### Mixed curl -/

/-- Covariant derivative of `u id` (target index `i`). -/
def T (g h : V n → Mat n n) (u : V n → ℝ) (l i j : Fin n) (x : V n) :=
  pd l u x * (if i = j then 1 else 0) +
    u x * (christ h x i l j - christ g x i l j)

/-- One more covariant derivative; treat `l` as a parameter (only the curl matters). -/
def M (g h : V n → Mat n n) (u : V n → ℝ) (x : V n) (k l i j : Fin n) :=
  pd k (T g h u l i j) x +
    ∑ a, (christ h x i k a * T g h u l a j x - T g h u l i a x * christ g x a k j)

lemma pd_T (H : Change 2 g h u x) (k l i j : Fin n) :
    pd k (T g h u l i j) x =
      pd k (pd l u) x * (if i = j then 1 else 0) +
      (pd k u x * (christ h x i l j - christ g x i l j) +
        u x * (pd k (christ h) x i l j - pd k (christ g) x i l j)) := by
  have gh := H.h_met.diff_christ_component i l j
  have gg := H.g_met.diff_christ_component i l j
  have du := H.scale.differentiableAt (by decide)
  have dz := (H.scale.pd (m := 1) l le_rfl).differentiableAt (by decide)
  unfold T
  rw [pd_fun_add (dz.fun_mul (differentiableAt_const _)) (du.fun_mul (gh.fun_sub gg)),
    pd_fun_mul dz (differentiableAt_const _), pd_const, mul_zero, add_zero,
    pd_fun_mul du (gh.fun_sub gg), pd_fun_sub gh gg,
    H.h_met.pd_christ_component, H.g_met.pd_christ_component]

lemma curl (H : Change 2 g h u x) (k l i j : Fin n) :
    M g h u x k l i j - M g h u x l k i j =
      u x * (riemannUp h x i j k l - riemannUp g x i j k l) := by
  simp only [M, H.pd_T, riemannUp]
  unfold T
  tensor_ring! [pd_comm H.scale]

lemma T_eq (H : Change 2 g h u x) (l i j : Fin n) :
    T g h u l i j x =
      gradUp g u x i * g x l j - pd j u x * (if i = l then 1 else 0) := by
  unfold T
  tensor_ring! [H.lower.scaled_christ]

lemma pd_T' (H : Change 2 g h u x) (k l i j : Fin n) :
    pd k (T g h u l i j) x =
      (pd k (gradUp g u) x i * g x l j + gradUp g u x i * pd k g x l j) -
      pd k (pd j u) x * (if i = l then 1 else 0) := by
  have eq : T g h u l i j =ᶠ[𝓝 x] fun y =>
      gradUp g u y i * g y l j - pd j u y * (if i = l then 1 else 0) :=
    H.eventually.mono fun _ h => h.T_eq ..
  have dv := (H.lower.g_met.gradUp_contDiffAt H.scale).differentiableAt (by decide)
  have dg := H.g_met.contDiffAt.differentiableAt (by decide)
  have a := differentiableAt_pi.mp dv i
  have b := differentiableAt_matrix.mp dg l j
  have c := (H.scale.pd (m := 1) j le_rfl).differentiableAt (by decide)
  rw [eq.pd_eq, pd_fun_sub (a.fun_mul b) (c.fun_mul (differentiableAt_const _)),
    pd_fun_mul a b, pd_apply dv, pd_matrix_elem dg,
    pd_fun_mul c (differentiableAt_const _), pd_const, mul_zero, add_zero]

def B (g h : V n → Mat n n) (u : V n → ℝ) (x : V n) (k i : Fin n) :=
  pd k (gradUp g u) x i + ∑ a, christ h x i k a * gradUp g u x a

variable [CurvatureAPI]

-- In taking the curl, torsion-freeness means no correction terms
-- are needed for treating the l-slot sometimes as a h-index and
-- sometimes as a g-index.

lemma curl' (H : Change 2 g h u x) (k l i j : Fin n) :
    u x * (riemannUp h x i j k l - riemannUp g x i j k l) =
      (B g h u x k i * g x l j - hessian g u x k j * (if i = l then 1 else 0)) -
      (B g h u x l i * g x k j - hessian g u x l j * (if i = k then 1 else 0)) := by
  rw [← H.curl]
  simp only [M, H.pd_T', H.T_eq, H.lower.g_met.pd_metric, B, hessian_apply]
  tensor_ring! [H.lower.g_met.christ_symm, H.lower.h_met.christ_symm]
def q (g : V n → Mat n n) (u : V n → ℝ) (x : V n) :=
  ∑ a, pd a u x * gradUp g u x a

lemma scaled_B (H : Change 2 g h u x) (k i : Fin n) :
    u x * B g h u x k i =
      (∑ a, (g x)⁻¹ i a * (u x * hessian g u x k a)) -
      q g u x * (if i = k then 1 else 0) := by
  rw [B, H.lower.g_met.pd_gradUp H.scale, q]
  tensor_ring! [H.lower.scaled_christ, H.g_met.lower_gradUp u]

def S (g : V n → Mat n n) (u : V n → ℝ) (x : V n) :=
  (2 * u x) • hessian g u x - q g u x • g x

lemma curvature (H : Change 2 g h u x) :
    (2 * u x ^ 2) • (u x ^ 2 • riemann h x - riemann g x) =
      kulkarni (g x) (S g u x) := by
  funext i j k l
  calc
    _ = 2 * u x * ∑ a, g x i a * (u x * (riemannUp h x a j k l - riemannUp g x a j k l)) := by
      simp only [Pi.sub_apply, Pi.smul_apply, riemann, H.at_eq, Matrix.smul_apply]
      tensor_ring!
    _ = _ := by
      simp only [H.curl', kulkarni, S, Matrix.sub_apply, Matrix.smul_apply]
      tensor_ring! [H.scaled_B, H.g_met.isSymm.apply, H.g_met.isSymm.inv.apply,
        inv_mul_delta H.g_met.det_ne, (H.lower.g_met.isSymm_hessian H.scale).apply]
section
variable {g h : V 4 → Mat 4 4} {u : V 4 → ℝ} {x : V 4}

lemma split_eq (H : Change 2 g h u x) :
    (2 * u x ^ 2) • (u x ^ 2 • weyl h x - weyl g x) =
      kulkarni (g x) (S g u x - (2 * u x ^ 2) • (schouten h x - schouten g x)) := by
  unfold weyl
  rw [smul_sub (u x ^ 2), sub_sub_sub_comm, smul_sub, H.curvature,
    kulkarni_sub, kulkarni_smul, kulkarni_sub, ← smul_kulkarni, ← H.at_eq]
lemma schouten_eq (H : Change 2 g h u x) :
    (2 * u x ^ 2) • (schouten h x - schouten g x) = S g u x := by
  have tr := H.h_met.trace_weyl
  simp only [H.inv_eq, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at tr
  symm
  rw [← sub_eq_zero]
  refine eq_zero_of_kulkarni_trace H.g_met.isSymm H.g_met.det_ne (fun j l => ?_)
  rw [← H.split_eq]
  simp only [Pi.smul_apply, Pi.sub_apply]
  have tz : ∀ j l, ∑ k, ∑ i, (g x)⁻¹ k i * weyl h x i j k l = 0 :=
    fun j l => (mul_eq_zero.mp (tr j l)).resolve_left (pow_ne_zero _ H.ne)
  tensor_ring! [tz, H.g_met.trace_weyl]

lemma weyl_eq (H : Change 2 g h u x) : weyl g x = u x ^ 2 • weyl h x := by
  have eq := H.split_eq
  rw [H.schouten_eq, sub_self, kulkarni_zero, smul_eq_zero] at eq
  exact (sub_eq_zero.mp (eq.resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero _ H.ne)))).symm

end
end Change

public theorem makeConformalAPI [CurvatureAPI] : ConformalAPI where
  conformal_christApply hg hh hu hn he := Change.christApply_eq ⟨hg, hh, hu, hn, he⟩
  conformal_christ hg hh hu hn he := Change.christ_eq ⟨hg, hh, hu, hn, he⟩
  conformal_schouten hg hh hu hn he := Change.schouten_eq ⟨hg, hh, hu, hn, he⟩
  conformal_weyl hg hh hu hn he := Change.weyl_eq ⟨hg, hh, hu, hn, he⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Coord.makeConformalAPI

end

/-! ## Covariant derivative algebra -/

open _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

public section
variable {n : ℕ} {g h p : V n → Mat n n} {x : V n}

lemma nabla_fun_sub (g : V n → Mat n n)
    (hh : DifferentiableAt ℝ h x) (hp : DifferentiableAt ℝ p x) (k i j : Fin n) :
    nabla g (fun y => h y - p y) x k i j =
      nabla g h x k i j - nabla g p x k i j := by
  simp only [nabla, pd_fun_sub hh hp, Matrix.sub_apply]
  tensor_ring!

lemma nabla_fun_smul (g : V n → Mat n n) {u : V n → ℝ}
    (hu : DifferentiableAt ℝ u x) (hh : DifferentiableAt ℝ h x) (k i j : Fin n) :
    nabla g (fun y => u y • h y) x k i j =
      pd k u x * h x i j + u x * nabla g h x k i j := by
  simp only [nabla, pd_fun_smul hu hh, Matrix.smul_apply, Matrix.add_apply]
  tensor_ring!

lemma nabla_fun_const_smul (c : ℝ) (g h : V n → Mat n n) (x : V n) (k i j : Fin n) :
    nabla g (fun y => c • h y) x k i j = c * nabla g h x k i j := by
  simp only [nabla, pd_fun_const_smul, Matrix.smul_apply]
  tensor_ring!
lemma nabla_symm (g : V n → Mat n n)
    (hh : ∀ᶠ y in 𝓝 x, (h y).IsSymm) (k i j : Fin n) :
    nabla g h x k i j = nabla g h x k j i := by
  unfold nabla
  tensor_ring! [hh.self_of_nhds.apply, (pd_symm hh k).apply]

variable {R S : V n → T4 n}

lemma nabla4_congr (hg : g =ᶠ[𝓝 x] h) (hr : R =ᶠ[𝓝 x] S) :
    nabla4 g R x = nabla4 h S x := by
  funext m i j k l
  unfold nabla4
  rw [christ_congr hg, hr.pd_eq, hr.self_of_nhds]

lemma nabla4_fun_sub (g : V n → Mat n n)
    (hr : DifferentiableAt ℝ R x) (hs : DifferentiableAt ℝ S x) (m i j k l : Fin n) :
    nabla4 g (fun y => R y - S y) x m i j k l =
      nabla4 g R x m i j k l - nabla4 g S x m i j k l := by
  simp only [nabla4, pd_fun_sub hr hs, Pi.sub_apply]
  tensor_ring!

lemma nabla4_fun_smul (g : V n → Mat n n) {u : V n → ℝ}
    (hu : DifferentiableAt ℝ u x) (hr : DifferentiableAt ℝ R x) (m i j k l : Fin n) :
    nabla4 g (fun y => u y • R y) x m i j k l =
      pd m u x * R x i j k l + u x * nabla4 g R x m i j k l := by
  simp only [nabla4, pd_fun_smul hu hr, Pi.smul_apply, Pi.add_apply]
  tensor_ring!
lemma diff_component4 (hr : DifferentiableAt ℝ R x) :
    ∀ i j k l, DifferentiableAt ℝ (fun y => R y i j k l) x := by
  simpa only [differentiableAt_pi] using hr

lemma pd_component4 (hr : DifferentiableAt ℝ R x) (m i j k l : Fin n) :
    pd m (fun y => R y i j k l) x = pd m R x i j k l := by
  have r₁ := differentiableAt_pi.mp hr i
  have r₂ := differentiableAt_pi.mp r₁ j
  rw [pd_apply (differentiableAt_pi.mp r₂ k), pd_apply r₂, pd_apply r₁, pd_apply hr]

lemma nabla4_skew_left (g : V n → Mat n n) (hr : DifferentiableAt ℝ R x)
    (sk : ∀ᶠ y in 𝓝 x, ∀ i j k l, R y i j k l = -R y j i k l)
    (m i j k l : Fin n) :
    nabla4 g R x m i j k l = -nabla4 g R x m j i k l := by
  have e : (fun y => R y i j k l) =ᶠ[𝓝 x] fun y => -R y j i k l :=
    sk.mono fun _ h => h ..
  unfold nabla4
  rw [← pd_component4 hr, e.pd_eq, pd_fun_neg, pd_component4 hr]
  tensor_ring! [sk.self_of_nhds]
lemma nabla4_skew_right (g : V n → Mat n n) (hr : DifferentiableAt ℝ R x)
    (sk : ∀ᶠ y in 𝓝 x, ∀ i j k l, R y i j k l = -R y i j l k)
    (m i j k l : Fin n) :
    nabla4 g R x m i j k l = -nabla4 g R x m i j l k := by
  have e : (fun y => R y i j k l) =ᶠ[𝓝 x] fun y => -R y i j l k :=
    sk.mono fun _ h => h ..
  unfold nabla4
  rw [← pd_component4 hr, e.pd_eq, pd_fun_neg, pd_component4 hr]
  tensor_ring! [sk.self_of_nhds]

lemma IsMetricAt.nabla4_kulkarni [CurvatureAPI] (hg : IsMetricAt 1 g x)
    (hp : ContDiffAt ℝ 1 p x) (m i j k l : Fin n) :
    nabla4 g (fun y => kulkarni (g y) (p y)) x m i j k l =
      kulkarni (g x) (Matrix.of (nabla g p x m)) i j k l := by
  have dk := (hg.contDiffAt.kulkarni hp).differentiableAt (by decide)
  have dg := hg.contDiffAt.differentiableAt (by decide)
  have dp := hp.differentiableAt (by decide)
  have a := differentiableAt_matrix.mp dg
  have b := differentiableAt_matrix.mp dp
  rw [nabla4, ← pd_component4 dk]
  simp only [kulkarni, Matrix.of_apply]
  have gp (i j k l) := (a i j).fun_mul (b k l)
  have pg (i j k l) := (b i j).fun_mul (a k l)
  have s := (gp i k j l).fun_add (pg i k j l)
  rw [pd_fun_sub (s.fun_sub (gp ..)) (pg ..), pd_fun_sub s (gp ..),
    pd_fun_add (gp ..) (pg ..)]
  simp only [pd_fun_mul (a ..) (b ..), pd_fun_mul (b ..) (a ..),
    pd_matrix_elem dg, pd_matrix_elem dp, hg.pd_metric, nabla]
  tensor_ring!
lemma IsMetricAt.pd_inv [CurvatureAPI] (hg : IsMetricAt 1 g x) (m i j : Fin n) :
    pd m (fun y => (g y)⁻¹) x i j =
      -∑ a, (christ g x i m a * (g x)⁻¹ a j + christ g x j m a * (g x)⁻¹ i a) := by
  rw [pd_matrix_inv (hg.contDiffAt.differentiableAt (by decide)) hg.det_ne]
  simp only [Matrix.neg_apply, Matrix.mul_apply, hg.pd_metric]
  tensor_ring! [hg.isSymm.apply, hg.isSymm.inv.apply, inv_mul_delta hg.det_ne]

lemma IsMetricAt.trace_nabla4_zero [CurvatureAPI] (hg : IsMetricAt 1 g x)
    (hr : DifferentiableAt ℝ R x)
    (ht : ∀ᶠ y in 𝓝 x, ∀ j l, ∑ k, ∑ i, (g y)⁻¹ k i * R y i j k l = 0)
    (m j l : Fin n) :
    ∑ k, ∑ i, (g x)⁻¹ k i * nabla4 g R x m i j k l = 0 := by
  let tr y := ∑ k, ∑ i, (g y)⁻¹ k i * R y i j k l
  have z : tr =ᶠ[𝓝 x] fun _ => 0 := ht.mono fun _ h => h ..
  have eq : pd m tr x = 0 := by rw [z.pd_eq, pd_const]
  have di := (hg.contDiffAt.differentiableAt (by decide)).matrix_inv hg.det_ne
  have a := differentiableAt_matrix.mp di
  have b := diff_component4 hr
  have d (k i) := (a k i).fun_mul (b i j k l)
  rw [← eq]
  unfold tr
  rw [pd_fun_sum (fun k _ => DifferentiableAt.fun_sum fun i _ => d k i)]
  simp only [pd_fun_sum (fun i _ => d _ i), pd_fun_mul (a ..) (b ..), pd_matrix_elem di,
    hg.pd_inv, pd_component4 hr, nabla4]
  tensor_ring! [ht.self_of_nhds]

end

/-! ## Cotton tensor -/

variable {g h : V 4 → Mat 4 4} {x : V 4}
local notation "I" => Fin 4

/-- Cotton tensor; skew in last two indices. -/
@[expose] public def cotton (g : V 4 → Mat 4 4) (x : V 4) : T3 4 :=
  fun j k l => nabla g (schouten g) x k j l - nabla g (schouten g) x l j k

public lemma cotton_skew (g : V 4 → Mat 4 4) (x : V 4) (j k l : I) :
    cotton g x j k l = -cotton g x j l k := (neg_sub ..).symm

namespace IsMetricAt

lemma weyl_diff (hg : IsMetricAt 3 g x) : DifferentiableAt ℝ (weyl g) x :=
  (hg.weyl_contDiffAt (s := 1) le_rfl).differentiableAt (by decide)

lemma schouten_diff (hg : IsMetricAt 3 g x) : DifferentiableAt ℝ (schouten g) x :=
  (hg.schouten_contDiffAt (s := 1) le_rfl).differentiableAt (by decide)

lemma near2 (hg : IsMetricAt 3 g x) : ∀ᶠ y in 𝓝 x, IsMetricAt 2 g y :=
  (hg.of_le (by decide)).eventually (by decide)

variable [CurvatureAPI]

public lemma nabla_schouten_symm (hg : IsMetricAt 3 g x) (k i j : I) :
    nabla g (schouten g) x k i j = nabla g (schouten g) x k j i :=
  nabla_symm g (hg.near2.mono fun _ h => h.isSymm_schouten) ..

public lemma nabla_weyl_skew_left (hg : IsMetricAt 3 g x) (m i j k l : I) :
    nabla4 g (weyl g) x m i j k l = -nabla4 g (weyl g) x m j i k l :=
  nabla4_skew_left g hg.weyl_diff (hg.near2.mono fun _ h => h.weyl_skew_left) ..

public lemma nabla_weyl_skew_right (hg : IsMetricAt 3 g x) (m i j k l : I) :
    nabla4 g (weyl g) x m i j k l = -nabla4 g (weyl g) x m i j l k :=
  nabla4_skew_right g hg.weyl_diff (hg.near2.mono fun _ h => h.weyl_skew_right) ..
public lemma trace_nabla_weyl (hg : IsMetricAt 3 g x) (m j l : I) :
    ∑ k, ∑ i, (g x)⁻¹ k i * nabla4 g (weyl g) x m i j k l = 0 :=
  (hg.of_le (by decide)).trace_nabla4_zero hg.weyl_diff
    (hg.near2.mono fun _ h => h.trace_weyl) ..

lemma nabla_weyl (hg : IsMetricAt 3 g x) (m i j k l : I) :
    nabla4 g (weyl g) x m i j k l =
      nabla4 g (riemann g) x m i j k l -
        kulkarni (g x) (Matrix.of (nabla g (schouten g) x m)) i j k l := by
  have g₁ : IsMetricAt 1 g x := hg.of_le (by decide)
  have p := hg.schouten_contDiffAt (s := 1) le_rfl
  have r := (hg.riemann_contDiffAt (s := 1) le_rfl).differentiableAt (by decide)
  unfold weyl
  rw [nabla4_fun_sub g r ((g₁.contDiffAt.kulkarni p).differentiableAt (by decide)),
    g₁.nabla4_kulkarni p]

variable [BianchiAPI]

lemma bianchi_weyl (hg : IsMetricAt 3 g x) (m i j k l : I) :
    nabla4 g (weyl g) x m i j k l =
      -(nabla4 g (weyl g) x k i j l m + nabla4 g (weyl g) x l i j m k) -
      (g x i k * cotton g x j m l - g x j k * cotton g x i m l +
       (g x i l * cotton g x j k m - g x j l * cotton g x i k m) +
       (g x i m * cotton g x j l k - g x j m * cotton g x i l k)) := by
  simp only [hg.nabla_weyl, kulkarni, Matrix.of_apply, cotton]
  rw [← sub_eq_zero, ← hg.differential_bianchi i j k l m]
  tensor_ring!

def t (g : V 4 → Mat 4 4) (x : V 4) (l : I) :=
  ∑ m, ∑ i, (g x)⁻¹ m i * cotton g x i m l

lemma div_weyl_aux (hg : IsMetricAt 3 g x) (j k l : I) :
    ∑ m, ∑ i, (g x)⁻¹ m i * nabla4 g (weyl g) x m i j k l =
      cotton g x j k l + (g x j k * t g x l - g x j l * t g x k) := by
  conv_lhs =>
    enter [2, m, 2, i]
    rw [hg.bianchi_weyl]
  unfold t
  tensor_ring! [hg.nabla_weyl_skew_right, hg.trace_nabla_weyl, cotton_skew g x,
    hg.isSymm.apply, hg.isSymm.inv.apply, inv_mul_delta hg.det_ne]
public lemma trace_cotton (hg : IsMetricAt 3 g x) (l : I) :
    ∑ m, ∑ i, (g x)⁻¹ m i * cotton g x i m l = 0 := by
  calc
    _ = (∑ k, ∑ j, (g x)⁻¹ k j *
        ∑ m, ∑ i, (g x)⁻¹ m i * nabla4 g (weyl g) x m i j k l) / 4 := by
      simp only [hg.div_weyl_aux, t]
      tensor_ring! [hg.isSymm.apply, hg.isSymm.inv.apply, inv_mul_delta hg.det_ne]
    _ = 0 := by tensor_ring! [hg.nabla_weyl_skew_left, hg.trace_nabla_weyl]

public lemma div_weyl (hg : IsMetricAt 3 g x) (j k l : I) :
    ∑ m, ∑ i, (g x)⁻¹ m i * nabla4 g (weyl g) x m i j k l = cotton g x j k l := by
  simp only [hg.div_weyl_aux, t, hg.trace_cotton, mul_zero, sub_self, add_zero]

end IsMetricAt

/-! ## Einstein scales -/

@[expose] public section

/-- Local Einstein-scale equation on the unphysical metric.
No nonvanishing assumption. The scalar `s` can also be recovered by tracing. -/
structure EinsteinScaleAt (g : V 4 → Mat 4 4) (u s : V 4 → ℝ) (x : V 4) : Prop where
  metric : IsMetricAt 3 g x
  regU : ContDiffAt ℝ 3 u x
  regS : ContDiffAt ℝ 1 s x
  eq : hessian g u =ᶠ[𝓝 x] fun y => s y • g y - u y • schouten g y

/-- Candidate `s` given a cosmological constant for the physical metric.
Formula used only where `u ≠ 0`. -/
def scaleSlot (g : V 4 → Mat 4 4) (u : V 4 → ℝ) (Λ : ℝ) (x : V 4) :=
  (Λ / 3 + ∑ i, pd i u x * gradUp g u x i) / (2 * u x)

variable {u s : V 4 → ℝ}

lemma scaleSlot_eq (g : V 4 → Mat 4 4) (hu : u x ≠ 0) (Λ : ℝ) :
    2 * u x * scaleSlot g u Λ x = Λ / 3 + ∑ i, pd i u x * gradUp g u x i :=
  mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu)

lemma IsMetricAt.scaleSlot_contDiffAt (hg : IsMetricAt 1 g x) (hu : ContDiffAt ℝ 2 u x)
    (hne : u x ≠ 0) (Λ : ℝ) : ContDiffAt ℝ 1 (scaleSlot g u Λ) x := by
  have gv := contDiffAt_pi.mp (hg.gradUp_contDiffAt hu)
  exact (contDiffAt_const.add (ContDiffAt.sum fun i _ =>
      (hu.pd i le_rfl).mul (gv i))).div
    (contDiffAt_const.mul (hu.of_le (by decide))) (mul_ne_zero two_ne_zero hne)
lemma IsMetricAt.conformal_ricci_iff [CurvatureAPI]
    (hg : IsMetricAt 2 g x) (hh : IsMetricAt 2 h x) (hu : ContDiffAt ℝ 2 u x)
    (hne : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y) (Λ : ℝ) :
    ricci h x = Λ • h x ↔
      hessian g u x = scaleSlot g u Λ x • g x - u x • schouten g x := by
  rw [← hh.schouten_eq_iff]
  have change : (2 * u x ^ 2) • (schouten h x - schouten g x) =
      (2 * u x) • hessian g u x - (∑ i, pd i u x * gradUp g u x i) • g x :=
    Change.schouten_eq ⟨hg, hh, hu, hne, he⟩
  have same : (2 * u x ^ 2) • ((Λ / 6) • h x - schouten g x) =
      (2 * u x) • (scaleSlot g u Λ x • g x - u x • schouten g x) -
        (∑ i, pd i u x * gradUp g u x i) • g x := by
    rw [smul_sub (2 * u x), smul_smul (2 * u x), scaleSlot_eq g hne, he.self_of_nhds]
    ext
    simp only [Matrix.smul_apply, Matrix.sub_apply]
    tensor_ring!
  rw [← sub_left_inj (a := schouten g x),
    ← smul_right_inj (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne)),
    change, same, sub_left_inj, smul_right_inj (mul_ne_zero two_ne_zero hne)]
lemma IsMetricAt.einsteinScaleAt [CurvatureAPI]
    (hg : IsMetricAt 3 g x) (hh : IsMetricAt 2 h x) (hu : ContDiffAt ℝ 3 u x)
    (hne : u x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = u y ^ 2 • h y) {Λ : ℝ}
    (ric : ∀ᶠ y in 𝓝 x, ricci h y = Λ • h y) :
    EinsteinScaleAt g u (scaleSlot g u Λ) x := by
  have hu₂ : ContDiffAt ℝ 2 u x := hu.of_le (by decide)
  have H : Change 2 g h u x := ⟨hg.of_le (by decide), hh, hu₂, hne, he⟩
  refine ⟨hg, hu, H.lower.g_met.scaleSlot_contDiffAt hu₂ hne Λ, ?_⟩
  filter_upwards [H.eventually, ric] with _ h hy
  exact (h.g_met.conformal_ricci_iff h.h_met h.scale h.ne h.eq Λ).mp hy

end

namespace EinsteinScaleAt
variable {u s : V 4 → ℝ} [CurvatureAPI]

lemma dn_hessian (H : EinsteinScaleAt g u s x) (k i j : I) :
    nabla g (hessian g u) x k i j =
      pd k s x * g x i j -
        (pd k u x * schouten g x i j + u x * nabla g (schouten g) x k i j) := by
  have dg := H.metric.contDiffAt.differentiableAt (by decide)
  have du := H.regU.differentiableAt (by decide)
  have ds := H.regS.differentiableAt (by decide)
  have dp := H.metric.schouten_diff
  rw [nabla_congr .rfl H.eq, nabla_fun_sub g (ds.fun_smul dg) (du.fun_smul dp),
    nabla_fun_smul g ds dg, nabla_fun_smul g du dp, (H.metric.of_le (by decide)).nabla_metric]
  simp

def error (g : V 4 → Mat 4 4) (u s : V 4 → ℝ) (x : V 4) (k : I) :=
  pd k s x + ∑ i, schouten g x i k * gradUp g u x i

lemma curl (H : EinsteinScaleAt g u s x) (j k l : I) :
    error g u s x k * g x l j - error g u s x l * g x k j =
      u x * cotton g x j k l - ∑ i, weyl g x i j k l * gradUp g u x i := by
  have hg₂ : IsMetricAt 2 g x := H.metric.of_le (by decide)
  rw [← sub_eq_zero, ← sub_self (-∑ i, riemann g x i j k l * gradUp g u x i)]
  nth_rw 1 [← hg₂.curl_hessian H.regU k l j]
  simp only [H.dn_hessian, error, cotton, weyl, Pi.sub_apply, kulkarni]
  tensor_ring! [H.metric.isSymm.apply, hg₂.isSymm_schouten.apply,
    H.metric.lower_gradUp u, H.metric.nabla_schouten_symm]
variable [BianchiAPI]

lemma error_zero (H : EinsteinScaleAt g u s x) (l : I) : error g u s x l = 0 := by
  have hg₂ : IsMetricAt 2 g x := H.metric.of_le (by decide)
  calc
    _ = -(∑ k, ∑ j, (g x)⁻¹ k j *
        (error g u s x k * g x l j - error g u s x l * g x k j)) / 3 := by
      tensor_ring! [H.metric.isSymm.apply, H.metric.isSymm.inv.apply,
        inv_mul_delta H.metric.det_ne]
    _ = 0 := by
      simp only [H.curl]
      tensor_ring! [H.metric.trace_cotton, H.metric.trace_weyl, hg₂.weyl_skew_left]

public lemma ds (H : EinsteinScaleAt g u s x) (k : I) :
    pd k s x = -∑ i, schouten g x i k * gradUp g u x i :=
  eq_neg_of_add_eq_zero_left (H.error_zero k)

public lemma cotton_eq (H : EinsteinScaleAt g u s x) (j k l : I) :
    u x * cotton g x j k l = ∑ i, weyl g x i j k l * gradUp g u x i := by
  rw [← sub_eq_zero, ← H.curl, H.error_zero, H.error_zero, zero_mul, zero_mul, sub_self]

end EinsteinScaleAt
/-! ### Closure from divergence (dimension four) -/

lemma trace_free_23_metric {g : Mat 4 4} (hs : g.IsSymm) (hd : g.det ≠ 0)
    (A : I → I → I → I → I → ℝ)
    (left : ∀ i j a b c, A i j a b c = -A j i a b c)
    (right : ∀ i j a b c, A i j a b c = -A i j b a c)
    (rot : ∀ i j a b c, A i j a b c = A i j b c a)
    (tr : ∀ j b c, ∑ a, ∑ i, g⁻¹ a i * A i j a b c = 0)
    (i j a b c : I) : A i j a b c = 0 := by
  let B i j a b c := ∑ r, ∑ s, g⁻¹ i r * g⁻¹ j s * A r s a b c
  have z : ∀ i j a b c, B i j a b c = 0 := by
    apply DoubleForm.trace_free_23 <;> intros <;> unfold B
    · tensor_ring [left]
    · tensor_ring [right]
    · tensor_ring [rot]
    · tensor_ring [tr]
  calc
    _ = ∑ r, ∑ s, g i r * g j s * B r s a b c := by
      unfold B
      tensor_ring! [hs.apply, hs.inv.apply, inv_mul_delta hd]
    _ = 0 := by simp only [z, mul_zero, Finset.sum_const_zero]
/-- A divergence-free trace-free double two-form satisfies the
differential Bianchi identity (dimension four). -/
public lemma IsMetricAt.closed_of_div_zero [CurvatureAPI] (hg : IsMetricAt 1 g x)
    {R : V 4 → T4 4} (hr : DifferentiableAt ℝ R x)
    (left : ∀ᶠ y in 𝓝 x, ∀ i j k l, R y i j k l = -R y j i k l)
    (right : ∀ᶠ y in 𝓝 x, ∀ i j k l, R y i j k l = -R y i j l k)
    (trace : ∀ᶠ y in 𝓝 x, ∀ j l, ∑ k, ∑ i, (g y)⁻¹ k i * R y i j k l = 0)
    (dv : ∀ j k l, ∑ a, ∑ i, (g x)⁻¹ a i * nabla4 g R x a i j k l = 0)
    (i j a b c : I) :
    nabla4 g R x a i j b c + nabla4 g R x b i j c a + nabla4 g R x c i j a b = 0 := by
  refine trace_free_23_metric hg.isSymm hg.det_ne
    (fun i j a b c => nabla4 g R x a i j b c + nabla4 g R x b i j c a +
      nabla4 g R x c i j a b) ?_ ?_ ?_ ?_ i j a b c <;> intros
  · tensor_ring [nabla4_skew_left g hr left]
  · tensor_ring [nabla4_skew_right g hr right]
  · tensor_ring
  · tensor_ring [nabla4_skew_right g hr right, hg.trace_nabla4_zero hr trace, dv]
/-! ### Divided Weyl on the physical side -/

namespace EinsteinScaleAt
variable {u s : V 4 → ℝ} {R : V 4 → T4 4}

lemma divided_diff (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0)
    (he : R =ᶠ[𝓝 x] fun y => (u y)⁻¹ • weyl g y) :
    DifferentiableAt ℝ R x :=
  (((H.regU.differentiableAt (by decide)).inv hne).smul H.metric.weyl_diff).congr_of_eventuallyEq he

variable [CurvatureAPI] [BianchiAPI]

public lemma cotton_divided (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0) {W : T4 4}
    (he : W = (u x)⁻¹ • weyl g x) (j k l : I) :
    cotton g x j k l = ∑ i, W i j k l * gradUp g u x i := by
  rw [he]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← H.cotton_eq,
    inv_mul_cancel_left₀ hne]

public lemma div_divided (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0)
    (he : R =ᶠ[𝓝 x] fun y => (u y)⁻¹ • weyl g y) (j k l : I) :
    ∑ a, ∑ i, (g x)⁻¹ a i * nabla4 g R x a i j k l = 0 := by
  have he' : weyl g =ᶠ[𝓝 x] fun y => u y • R y := by
    filter_upwards [he, H.regU.continuousAt.eventually_ne hne] with y hy hn
    rw [hy, smul_inv_smul₀ hn]
  apply (mul_eq_zero.mp _).resolve_left hne
  rw [← sub_self (cotton g x j k l)]
  nth_rw 1 [← H.metric.div_weyl j k l]
  rw [nabla4_congr .rfl he', H.cotton_divided hne he.self_of_nhds]
  simp only [nabla4_fun_smul g (H.regU.differentiableAt (by decide))
    (H.divided_diff hne he), gradUp_apply]
  tensor_ring! [H.metric.isSymm.inv.apply]
public lemma closed_divided (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0)
    (he : R =ᶠ[𝓝 x] fun y => (u y)⁻¹ • weyl g y) (i j a b c : I) :
    nabla4 g R x a i j b c + nabla4 g R x b i j c a + nabla4 g R x c i j a b = 0 := by
  refine (H.metric.of_le (by decide)).closed_of_div_zero (H.divided_diff hne he)
    ?_ ?_ ?_ (H.div_divided hne he) i j a b c
  · filter_upwards [H.metric.near2, he] with y hg hy i j k l
    simp only [hy, Pi.smul_apply]
    rw [hg.weyl_skew_left, smul_neg]
  · filter_upwards [H.metric.near2, he] with y hg hy i j k l
    simp only [hy, Pi.smul_apply]
    rw [hg.weyl_skew_right, smul_neg]
  · filter_upwards [H.metric.near2, he] with y hg hy j l
    simp only [hy, Pi.smul_apply]
    tensor_ring! [hg.trace_weyl]

end EinsteinScaleAt
/-! ### Weyl transport in conformal vacuum -/

variable {u : V 4 → ℝ} {r t : ℕ∞ω}

public lemma IsMetricAt.cotton_contDiffAt (hg : IsMetricAt r g x) (ht : t + 3 ≤ r) :
    ContDiffAt ℝ t (cotton g) x := by
  have ht' : t + 1 + 2 ≤ r := by rw [add_assoc]; exact ht
  have h := hg.nabla_contDiffAt (le_self_add.trans ht') (hg.schouten_contDiffAt ht')
  simp only [cotton, contDiffAt_pi] at h ⊢
  exact fun _ _ _ => (h ..).sub (h ..)
public lemma IsMetricAt.nabla4_contDiffAt {n : ℕ} {g : V n → Mat n n} {x : V n}
    {R : V n → T4 n} (hg : IsMetricAt r g x) (ht : t + 1 ≤ r)
    (hr : ContDiffAt ℝ (t + 1) R x) :
    ContDiffAt ℝ t (nabla4 g R) x := by
  have hc := hg.christ_contDiffAt ht
  have h := hr.of_le (self_le_add_right t 1)
  simp only [nabla4, contDiffAt_pi]
  intro m i j k l
  refine ((hr.pd m le_rfl).t4 _ _ _ _).sub (.sum fun a _ => ?_)
  refine ContDiffAt.add (ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_) ?_ <;>
    exact (hc.t3 _ _ _).mul (h.t4 _ _ _ _)

namespace Transport

-- Covariant derivative of Cotton plus a Weyl-Schouten contraction

@[expose] public def A (g : V 4 → Mat 4 4) (x : V 4) (i j k l : I) :=
  (pd k (fun y => cotton g y l i j) x -
    ∑ a, (christ g x a k l * cotton g x a i j +
      christ g x a k i * cotton g x l a j +
      christ g x a k j * cotton g x l i a)) +
    ∑ m, ∑ p, weyl g x i j m l * (g x)⁻¹ m p * schouten g x k p

public lemma A_contDiffAt (hg : IsMetricAt r g x) (hk : t + 4 ≤ r) (i j k l : I) :
    ContDiffAt ℝ t (fun y => A g y i j k l) x := by
  have hc := hg.christ_contDiffAt
    ((add_le_add_right (show (1 : ℕ∞ω) ≤ 4 by decide) t).trans hk)
  have ht := hg.cotton_contDiffAt (t := t+1) (by rw [add_assoc]; exact hk)
  have ht₀ := ht.of_le (self_le_add_right t 1)
  have hk₂ : t + 2 ≤ r :=
    (add_le_add_right (show (2 : ℕ∞ω) ≤ 4 by decide) t).trans hk
  have hw := hg.weyl_contDiffAt hk₂
  have hp := hg.schouten_contDiffAt hk₂
  have hi := ((hg.contDiffAt.matrix_inv hg.det_ne).of_le ((self_le_add_right t 4).trans hk))
  unfold A
  refine ContDiffAt.add ?_ ?_
  · refine ((ht.t3 _ _ _).pd k le_rfl).sub (.sum fun a _ => ?_)
    refine ContDiffAt.add (ContDiffAt.add ?_ ?_) ?_ <;>
      exact (hc.t3 _ _ _).mul (ht₀.t3 _ _ _)
  · exact ContDiffAt.sum fun _ _ => .sum fun _ _ =>
      ((hw.t4 _ _ _ _).mul (hi.matrix_elem _ _)).mul (hp.matrix_elem _ _)

def d (g : V 4 → Mat 4 4) (u : V 4 → ℝ) (x : V 4) :=
  (u x)⁻¹ • weyl g x

variable {s : V 4 → ℝ}

lemma eventually (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0) :
    ∀ᶠ y in 𝓝 x, EinsteinScaleAt g u s y ∧ u y ≠ 0 := by
  filter_upwards [H.metric.eventually (by decide), H.regU.eventually (by decide),
    H.regS.eventually (by decide), H.eq.eventually_nhds,
    H.regU.continuousAt.eventually_ne hne] with _ hg hu hs he hn
  exact ⟨⟨hg, hu, hs, he⟩, hn⟩
lemma weyl_eq (g : V 4 → Mat 4 4) (hne : u x ≠ 0) :
    weyl g x = u x • d g u x := (smul_inv_smul₀ hne _).symm

variable [CurvatureAPI] [BianchiAPI]

lemma cot (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0) (l i j : I) :
    cotton g x l i j = ∑ m, d g u x i j m l * gradUp g u x m := by
  have hg₂ : IsMetricAt 2 g x := H.metric.of_le (by decide)
  rw [H.cotton_divided hne rfl]
  simp only [d, Pi.smul_apply]
  tensor_ring! [hg₂.weyl_swap]

lemma pd_cot (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0) (k l i j : I) :
    pd k (fun y => cotton g y l i j) x =
      ∑ m, (pd k (d g u) x i j m l * gradUp g u x m +
        d g u x i j m l * pd k (gradUp g u) x m) := by
  have e : (fun y => cotton g y l i j) =ᶠ[𝓝 x]
      fun y => ∑ m, d g u y i j m l * gradUp g u y m :=
    (eventually H hne).mono fun _ hy => cot hy.1 hy.2 ..
  have hv := ((H.metric.of_le (by decide)).gradUp_contDiffAt (r := 2) H.regU).differentiableAt
    (by decide)
  have hd := H.divided_diff (R := d g u) hne .rfl
  have a := diff_component4 hd
  have b := differentiableAt_pi.mp hv
  rw [e.pd_eq, pd_fun_sum (fun m _ => (a ..).fun_mul (b m))]
  simp only [pd_fun_mul (a ..) (b _), pd_component4 hd, pd_apply hv]
lemma contracted (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0) (i j k l : I) :
    (∑ m, nabla4 g (d g u) x k i j m l * gradUp g u x m) =
      A g x i j k l - s x * d g u x i j k l := by
  have hg₁ : IsMetricAt 1 g x := H.metric.of_le (by decide)
  have hu₂ : ContDiffAt ℝ 2 u x := H.regU.of_le (by decide)
  simp only [nabla4, A, pd_cot H hne, cot H hne, hg₁.pd_gradUp hu₂, H.eq.self_of_nhds,
    Matrix.sub_apply, Matrix.smul_apply, weyl_eq g hne, Pi.smul_apply]
  tensor_ring! [hg₁.isSymm.apply, inv_mul_delta hg₁.det_ne]
lemma transport_d (H : EinsteinScaleAt g u s x) (hne : u x ≠ 0) (i j k l : I) :
    (∑ m, gradUp g u x m * nabla4 g (d g u) x m i j k l) =
      A g x i j k l - A g x i j l k - 2 * s x * d g u x i j k l := by
  have skew : ∀ᶠ y in 𝓝 x, ∀ i j k l, d g u y i j k l = -d g u y i j l k := by
    filter_upwards [H.metric.near2] with y hg i j k l
    simp only [d, Pi.smul_apply]
    rw [hg.weyl_skew_right, smul_neg]
  have nd := nabla4_skew_right g (H.divided_diff (R := d g u) hne .rfl) skew
  have cl (m) : nabla4 g (d g u) x m i j k l =
      nabla4 g (d g u) x k i j m l - nabla4 g (d g u) x l i j m k := by
    rw [eq_sub_iff_add_eq, nd k, ← add_eq_zero_iff_eq_neg, add_right_comm]
    exact H.closed_divided hne .rfl ..
  conv_lhs =>
    enter [2, m]
    rw [cl]
  tensor_ring! [contracted H hne, skew.self_of_nhds]
public lemma transport (H : EinsteinScaleAt g u (scaleSlot g u 0) x)
    (hne : u x ≠ 0) (i j k l : I) :
    (∑ m, gradUp g u x m * nabla4 g (weyl g) x m i j k l) =
      u x * (A g x i j k l - A g x i j l k) := by
  have e : weyl g =ᶠ[𝓝 x] fun y => u y • d g u y :=
    (H.regU.continuousAt.eventually_ne hne).mono fun _ hy => weyl_eq g hy
  have norm : ∑ m, pd m u x * gradUp g u x m = 2 * u x * scaleSlot g u 0 x := by
    rw [scaleSlot_eq g hne, zero_div, zero_add]
  rw [nabla4_congr .rfl e]
  simp only [nabla4_fun_smul g (H.regU.differentiableAt (by decide))
    (H.divided_diff (R := d g u) hne .rfl)]
  tensor_ring! [transport_d H hne, norm]

end Transport
open Transport in
/-- The Weyl tensor of the unphysical metric is parallel in the direction
`grad u` on the conformal boundary of a vacuum metric. The metric and scale
are regular through the boundary point; we need it approximated by points on
the physical side (vacuum in a neighborhood of each of the approximating points).

On the physical side the transport derivative is divisible by `u` with
regular quotient: differentiate the Cotton contraction with divided Weyl
and use closure of divided Weyl. -/
public theorem IsMetricAt.weyl_transport [CurvatureAPI] [BianchiAPI]
    (hg : IsMetricAt 4 g x) (hu : ContDiffAt ℝ 3 u x) (hz : u x = 0)
    (hv : ∃ᶠ y in 𝓝 x, u y ≠ 0 ∧ IsMetricAt 2 h y ∧
      (∀ᶠ z in 𝓝 y, g z = u z ^ 2 • h z) ∧ (∀ᶠ z in 𝓝 y, ricci h z = 0))
    (i j k l : I) :
    ∑ m, gradUp g u x m * nabla4 g (weyl g) x m i j k l = 0 := by
  have hg₃ : IsMetricAt 3 g x := hg.of_le (by decide)
  let lhs y := ∑ m, gradUp g u y m * nabla4 g (weyl g) y m i j k l
  let rhs y := u y * (A g y i j k l - A g y i j l k)
  have cr : ContinuousAt rhs x :=
    hu.continuousAt.mul ((A_contDiffAt (t := 0) hg (by decide) i j k l).continuousAt.sub
      (A_contDiffAt (t := 0) hg (by decide) i j l k).continuousAt)
  have cl : ContinuousAt lhs x := by
    have d := hg₃.nabla4_contDiffAt (t := 0) (by decide) (hg₃.weyl_contDiffAt le_rfl)
    have v := (hg.of_le (by decide)).gradUp_contDiffAt (r := 2) hu
    refine ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0) (ContDiffAt.sum fun m _ => ?_)
    exact ((contDiffAt_pi.mp v m).of_le (by decide)).mul
      ((contDiffAt_pi.mp d m).t4 i j k l)
  suffices lhs x = rhs x by simpa only [rhs, hz, zero_mul] using this
  by_contra hn
  apply hv
  filter_upwards [(cl.sub cr).eventually_ne (sub_ne_zero.mpr hn),
    hg₃.eventually (by decide), hu.eventually (by decide)] with y hy g₃ u₃
  rintro ⟨ne, hh, he, ric⟩
  have H := g₃.einsteinScaleAt hh u₃ ne he (Λ := 0) (by simpa only [zero_smul] using ric)
  exact sub_ne_zero.mp hy (transport H ne ..)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord
