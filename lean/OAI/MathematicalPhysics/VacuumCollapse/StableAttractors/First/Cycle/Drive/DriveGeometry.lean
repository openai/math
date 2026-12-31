module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorVariation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Homothety curvature on a stationary horizon

For the high-mode driving argument.

Write `twist` for the two-form d(T♭)/2. We prove vanishing at a fixed
point of horizontal components Ric′(T,·) provided

* the perturbed horizon is stationary to first order
  (T remains normal to first order and its rate is unchanged),
* the metric and twist variations both vanish at the point.

It is a linearized null hypersurface constraint. Proof ingredients:

* the endomorphism A=Γ(·,T) is twist with an index raised; R(·,·)T
  is its covariant curl;
* twist restricts to zero to first order, so A maps tangents to
  span(T) to first order; the rate determines A(T);
* at our point the horizon section and its tangent frame are stationary
  even without linearization, and likewise A. This greatly simplifies
  the curvature formula there, especially in its use to compute
  curvature variation on tangent vectors;
* variation of u ↦ R(u,v)T for tangent v maps everything to tangent,
  tangent to span(T), and T to zero.

`horizon` is the resulting constraint.
`Flat` means vanishing to first order in the perturbation parameter.

Also, `Clean.pole_sum` is the principal symbol input: vanishing of
certain error jets forces vanishing of the angular Hessian trace of
the twist.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive

set_option autoImplicit false

namespace Engine
open scoped Est TensRing

open Filter Topology Cyl
open scoped Accelerate

variable {g h : Met} {s : Side} {x : X 4} {n : X 3}

/-! ## Nice variations -/

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.zero : Nice 0 :=
  ⟨fun _ _ => .const _, fun _ _ _ => rfl, fun _ => .zero⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.symm_ev
    (hg : Nice g) (x : X 4) : ∀ᶠ y in 𝓝 x, (g y).Symm :=
  Eventually.of_forall hg.symm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.metric
    (hg : Nice g) (hx : x ≠ 0) (hd : (g x).det ≠ 0) : MetricAt 12 g x :=
  ⟨hg.reg _ hx, hg.symm_ev _, hd⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Base.metric
    (hg : Base g) (hx : x ≠ 0) : MetricAt 12 g x :=
  hg.toNice.metric hx (hg.temporal _ hx).lorentz.det

/-! ## Twist -/

/-- d(T♭)/2 for a rotational or nonrotational nice tensor. -/
def twist (s : Side) (g : Met) : Met :=
  fun x i j => ∑ k, (pd i g x j k - pd j g x i k) * T s x k / 2

def A (s : Side) (g : Met) : Met :=
  fun x a i => ∑ j, christ g x a i j * T s x j

def alpha (s : Side) (g : Met) (x : X 4) : X 4 :=
  (g x).mv (T s x)

lemma twist_skew (s : Side) (g : Met) (x u v : X 4) :
    (twist s g x).bil u v = - (twist s g x).bil v u := by
  unfold Mat.bil twist
  tens_ring

lemma T_reg (s : Side) {k : ℕ∞} : CAt k (T s) x := by unfold T; est

lemma T_fderiv (s : Side) (x u : X 4) : fderiv ℝ (T s) x u = T s u := by
  unfold T
  rw [fderiv_fun_const_smul (show DifferentiableAt ℝ (fun x => x) x from differentiableAt_id)]
  simp

attribute [local est] T_reg

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.twist_reg
    (hg : Nice g) (s : Side) (hx : x ≠ 0) : CAt 11 (twist s g) x := by
  unfold twist
  est [hg.reg _ hx]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.alpha_reg
    (hg : Nice g) (s : Side) (hx : x ≠ 0) : CAt 12 (alpha s g) x := by
  unfold alpha
  est [hg.reg _ hx]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma deriv_T_of_css {f : X 4 → E} (s : Side)
    (h : ∀ t : ℝ, 0 < t → f (t • x) = f x) :
    fderiv ℝ f x (T s x) = 0 := by
  rw [T, map_smul, radial_zero h, smul_zero]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.deriv_T
    (hg : Nice g) (s : Side) (x : X 4) (i j : Fin 4) :
    ∑ k, T s x k * pd k g x i j = 0 := by
  have h := deriv_T_of_css s (f := g) fun _ ht => hg.css _ ht x
  rw [fderiv_eq_sum] at h
  simpa using congrFun (congrFun h i) j

/-- Also useful without nondegeneracy. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.A_eq
    (hg : Nice g) (s : Side) (x : X 4) :
    A s g x = (g x).inv.mm (twist s g x).tp := by
  funext a i
  unfold Mat.mm Mat.tp A twist christ
  tens_ring [hg.deriv_T s x, pd_symm (hg.symm_ev x)]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.bil_A
    (hg : Nice g) (s : Side) (x : X 4) (hd : (g x).det ≠ 0) (u v : X 4) :
    (g x).bil v ((A s g x).mv u) = (twist s g x).bil u v := by
  rw [hg.A_eq s x, Mat.mm_mv, Mat.bil_eq_dot, Mat.mv_inv_mv hd,
    ← Mat.bil_eq_dot, Mat.tp_bil]

lemma fderiv_mv {z : E} {a : E → Mat 4} {v : E → X 4}
    (ha : DifferentiableAt ℝ a z) (hv : DifferentiableAt ℝ v z) (u : E) :
    fderiv ℝ (fun y => (a y).mv (v y)) z u =
      (fderiv ℝ a z u).mv (v z) + (a z).mv (fderiv ℝ v z u) := by
  have h := ((Mat.clmEquiv.hasFDerivAt.comp z ha.hasFDerivAt).clm_apply hv.hasFDerivAt).fderiv
  rw [add_comm]
  exact DFunLike.congr_fun h u

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.d_alpha
    (hg : Nice g) (s : Side) (hx : x ≠ 0) (u v : X 4) :
    fderiv ℝ (alpha s g) x u ⬝ᵥ v - fderiv ℝ (alpha s g) x v ⬝ᵥ u =
      2 * (twist s g x).bil u v := by
  unfold alpha
  simp_rw [fderiv_mv ((hg.reg _ hx).diff (by decide))
    ((T_reg s).diff le_rfl), T_fderiv, fderiv_eq_sum]
  unfold dotProduct Mat.mv Mat.bil twist T
  simp only [Finset.sum_apply, Axes.coord_pi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring [hg.symm x]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.deriv_T_alpha
    (hg : Nice g) (s : Side) (hx : x ≠ 0) :
    fderiv ℝ (alpha s g) x (T s x) = s.sign • alpha s g x := by
  have hd := (hg.reg _ hx).diff (by decide)
  unfold alpha
  rw [fderiv_mv hd ((T_reg s).diff le_rfl),
    deriv_T_of_css s (f := g) (fun _ ht => hg.css _ ht x), T_fderiv]
  simp [T, Mat.mv_smul]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.alpha_dot
    (hg : Nice g) (s : Side) (x v : X 4) :
    alpha s g x ⬝ᵥ v = (g x).bil (T s x) v := by
  rw [alpha, dotProduct_comm, ← Mat.bil_eq_dot, (hg.symm x).bil]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.twist_add
    (hg : Nice g) (hh : Nice h) (s : Side) (hx : x ≠ 0) :
    twist s (g + h) x = twist s g x + twist s h x := by
  funext i j
  have p i : pd i (g + h) x = pd i g x + pd i h x :=
    pd_add _ ((hg.reg _ hx).diff (by decide)) ((hh.reg _ hx).diff (by decide))
  simp only [twist, Pi.add_apply, p]
  tens_ring

lemma twist_smul (s : Side) (c : ℝ) (h : Met) (x : X 4) :
    twist s (c • h) x = c • twist s h x := by
  funext i j
  simp only [twist, pd, fderiv_const_smul_field,
    smul_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.twist_css
    (hg : Nice g) (s : Side) (x : X 4) (t : ℝ) (ht : 0 < t) :
    twist s g (t • x) = twist s g x := by
  have p i : pd i g x = t • pd i g (t • x) := by
    have e := fderiv_comp_smul (f := g) (x := x) t
    rw [funext (hg.css t ht)] at e
    exact DFunLike.congr_fun e _
  funext i j
  unfold twist T
  simp only [p, Pi.smul_apply, smul_eq_mul]
  tens_ring

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Nice.A_css
    (hg : Nice g) (s : Side) (x : X 4) (t : ℝ) (ht : 0 < t) :
    A s g (t • x) = A s g x := by
  rw [hg.A_eq, hg.A_eq, hg.twist_css _ _ t ht, hg.css t ht]

/-! ## Homothety curvature -/

def Gamma (g : Met) (x u v : X 4) : X 4 :=
  fun k => (christ g x k).bil u v

/-- R(u,v)T. -/
def RT (s : Side) (g : Met) (x u v : X 4) : X 4 :=
  fun a => ∑ b, ∑ i, ∑ j, curvature (christ g) x a b i j * T s x b * u i * v j

lemma A_reg (s : Side) (hg : MetricAt 2 g x) : CAt 1 (A s g) x := by
  unfold A
  est [christ_reg (k := 1) hg.reg hg.det]

lemma RT_eq (s : Side) (hg : MetricAt 2 g x) (u v : X 4) :
    RT s g x u v =
      (fderiv ℝ (A s g) x u).mv v - (fderiv ℝ (A s g) x v).mv u +
      Gamma g x u ((A s g x).mv v) - Gamma g x v ((A s g x).mv u) := by
  have h := (christ_reg (k := 1) hg.reg hg.det).diff le_rfl
  have p k a :
      pd k (A s g) x a =
        (pd k (christ g) x a).mv (T s x) +
        (christ g x a).mv (s.sign • axis (X 4) k) := by
    rw [← pd_apply _ ((A_reg s hg).diff le_rfl)]
    change pd k (fun y => (christ g y a).mv (T s y)) x = _
    rw [pd_mv _ (differentiableAt_pi.mp h a) ((T_reg s).diff le_rfl), pd_apply _ h]
    rw [show pd k (T s) x = _ from T_fderiv s x (axis (X 4) k)]
    rfl
  funext a
  simp only [RT, curvature, Gamma, Mat.bil, Mat.mv, Pi.add_apply, Pi.sub_apply, fderiv_eq_sum,
    Axes.coord_pi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, p, axis_apply]
  unfold A
  tens_ring [christ_symm (hg.lower (by decide))]

lemma Gamma_smul_T (s : Side) (g : Met) (x u : X 4) (c : ℝ) :
    Gamma g x u (c • T s x) = c • (A s g x).mv u := by
  funext a
  simp only [Gamma, Mat.mv, Mat.bil, A, Pi.smul_apply, smul_eq_mul]
  tens_ring

lemma RT_horz (s : Side) (hg : MetricAt 2 g x) (u v : X 4) :
    (g x).bil (T s x) (RT s g x u v) = 0 := by
  calc
    _ = ∑ a, ∑ b, ∑ i, ∑ j, riem g x a b i j * T s x a * T s x b * u i * v j := by
      unfold riem Mat.bil RT
      tens_ring
    _ = 0 := by tens_ring [riem_skew_left hg]

lemma ric_RT (s : Side) (g : Met) (x v : X 4) :
    (ric g x).bil (T s x) v = ∑ i, RT s g x (axis (X 4) i) v i := by
  simp only [RT, Mat.bil, ric, axis_apply]
  tens_ring

/-! ## The round section -/

lemma T_time (s : Side) (f : Profile) (n : X 3) : T s (event s f n) 0 = 1 := by
  cases s <;> norm_num [T, event, Side.sign]

def ray (n : X 3) := X.cons 0 (ang n)

def loc (s : Side) := event s round

def edge (s : Side) (n : X 3) := fderiv ℝ (loc s) n

lemma loc_ne (s : Side) (n : X 3) : loc s n ≠ 0 := event_ne_zero _ _ _

lemma loc_time (s : Side) (n : X 3) : T s (loc s n) 0 = 1 := T_time ..

lemma loc_reg (s : Side) (hn : n ≠ 0) {k : ℕ∞} : CAt k (loc s) n := by
  unfold loc event round
  est
  exact contDiffAt_ang hn

lemma edge_formula (s : Side) (hn : n ≠ 0) (u : X 3) :
    edge s n u = X.cons 0 ((0.25 : ℝ) • (len n)⁻¹ • tanPart (ang n) u) := by
  unfold edge loc event round
  have d : DifferentiableAt ℝ (fun n => (0.25 : ℝ) • ang n) n :=
    (differentiableAt_ang hn).const_smul (0.25 : ℝ)
  rw [X.fderiv_cons (differentiableAt_const _) d,
    fderiv_fun_const_smul (differentiableAt_ang hn), smul_apply, fderiv_ang hn]
  simp

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Base.through
    (hg : Base g) (s : Side) (hn : n ≠ 0) :
    (g (loc s n)).bil (T s (loc s n)) (T s (loc s n)) = 0 :=
  hg.nullTest s n hn

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Base.across
    (hg : Base g) (s : Side) (hn : n ≠ 0) (u : X 3) :
    (g (loc s n)).bil (T s (loc s n)) (edge s n u) = 0 :=
  hg.drag s n hn u

def offset (s : Side) (n : X 3) (v : X 4) :=
  ang n ⬝ᵥ (v - v 0 • T s (loc s n)).tail

lemma span_loc (s : Side) (hn : n ≠ 0) (v : X 4) :
    ∃ u : X 3, v = v 0 • T s (loc s n) + edge s n u + offset s n v • ray n := by
  let w := v - v 0 • T s (loc s n)
  refine ⟨(4 * len n) • w.tail, ?_⟩
  change _ = _ + (ang n ⬝ᵥ w.tail) • _
  rw [add_assoc, ← sub_eq_iff_eq_add', map_smul, edge_formula s hn]
  apply X.ext_tail
  · simp [loc_time, ray]
  change w.tail = _
  simp only [X.tail_add, X.tail_smul, X.tail_cons, tanPart, ray, smul_smul]
  rw [show 4 * len n * (0.25 * (len n)⁻¹) = 1 by
    field_simp [len_ne_zero.mpr hn]; norm_num, one_smul, sub_add_cancel]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Base.normal
    (hg : Base g) (s : Side) (hn : n ≠ 0) (v : X 4) :
    (g (loc s n)).bil (T s (loc s n)) v =
      offset s n v * (g (loc s n)).bil (T s (loc s n)) (ray n) := by
  obtain ⟨u, hu⟩ := span_loc s hn v
  nth_rw 1 [hu]
  simp [Mat.bil_add_right, Mat.bil_smul_right, hg.through s hn, hg.across s hn]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Base.outward
    (hg : Base g) (s : Side) (hn : n ≠ 0) :
    (g (loc s n)).bil (T s (loc s n)) (ray n) ≠ 0 := by
  intro hz
  have e : T s (loc s n) = 0 := by
    apply Mat.mv_injective (hg.metric (loc_ne s n)).det
    funext i
    rw [← Mat.bil_axis_left, (hg.symm _).bil, hg.normal s hn, hz, mul_zero, Mat.mv_zero]
    rfl
  simpa [loc_time] using congrFun e 0

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Base.separate
    (hg : Base g) (s : Side) (hn : n ≠ 0) {v : X 4}
    (ht : (g (loc s n)).bil (T s (loc s n)) v = 0)
    (he : ∀ u, (g (loc s n)).bil (edge s n u) v = 0)
    (h0 : v 0 = 0) : v = 0 := by
  rw [hg.normal s hn, mul_eq_zero_iff_right (hg.outward s hn)] at ht
  obtain ⟨u, hu⟩ := span_loc s hn v
  rw [ht, h0, zero_smul, zero_add, zero_smul, add_zero] at hu
  by_contra hv
  have p := (hg.temporal _ (loc_ne s n)).pos hv (by simpa [dtCov] using h0)
  exact p.ne' (by simpa only [← hu] using he u)

/-! We will evaluate at the pole; tangential directions in the section
are then spanned by axes 2 and 3. -/

def pole : X 3 := axis (X 3) 0

lemma pole_mem : pole ∈ shell 3 := by simp [pole]

lemma pole_ne : pole ≠ 0 := ne_zero_of_mem_shell pole_mem

lemma T_pole (s : Side) :
    T s (loc s pole) = axis (X 4) 0 + (s.sign * 0.25) • axis (X 4) 1 := by
  apply X.ext_tail
  · simp [loc_time, axis_apply]
  rw [T, loc, event, round, X.tail_smul, X.tail_cons, ang_of_mem pole_mem]
  funext i
  fin_cases i <;> simp [pole, axis_apply, X.tail]

lemma offset_pole (s : Side) (v : X 4) :
    offset s pole v = v 1 - s.sign * 0.25 * v 0 := by
  rw [offset, T_pole, ang_of_mem pole_mem, pole]
  simp [X.tail, axis_apply]
  ring

lemma edge_axis (s : Side) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    ∃ u, edge s pole u = axis (X 4) i := by
  obtain ⟨u, hu⟩ := span_loc s pole_ne (axis (X 4) i)
  refine ⟨u, ?_⟩
  rcases hi with rfl | rfl <;> simpa [offset_pole, axis_apply] using hu.symm

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.Base.tangent
    (hg : Base g) (s : Side) {v : X 4}
    (h : (g (loc s pole)).bil (T s (loc s pole)) v = 0) :
    v 1 = s.sign * 0.25 * v 0 := by
  rw [hg.normal s pole_ne, mul_eq_zero_iff_right (hg.outward s pole_ne),
    offset_pole, sub_eq_zero] at h
  exact h

/-- Trace in adapted frame at pole. -/
lemma ric_pole (hg : Base g) (s : Side)
    (hh : MetricAt 2 h (loc s pole)) (he : h (loc s pole) = g (loc s pole))
    (v : X 4) :
    (ric h (loc s pole)).bil (T s (loc s pole)) v =
      RT s h (loc s pole) (T s (loc s pole)) v 0 +
      RT s h (loc s pole) (axis (X 4) 2) v 2 +
      RT s h (loc s pole) (axis (X 4) 3) v 3 := by
  have e := RT_horz s hh (axis (X 4) 1) v
  rw [he] at e
  rw [ric_RT, Fin.sum_univ_four, hg.tangent s e, T_pole]
  simp only [RT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

/-! ## Flatness calculus in the perturbation parameter -/

structure Flat (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  stat : HasDerivAt f 0 0

namespace Flat

variable {a b : ℝ → ℝ}

lemma congr (ha : Flat a) (he : b =ᶠ[𝓝 0] a) : Flat b :=
  ⟨he.self_of_nhds.trans ha.zero, ha.stat.congr_of_eventuallyEq he⟩

lemma sub (ha : Flat a) (hb : Flat b) : Flat (fun z => a z - b z) :=
  ⟨by simp [ha.zero, hb.zero], by simpa using ha.stat.fun_sub hb.stat⟩

lemma mul (ha : Flat a) (hb : DifferentiableAt ℝ b 0) : Flat (fun z => b z * a z) :=
  ⟨by simp [ha.zero], by simpa [ha.zero] using hb.hasDerivAt.fun_mul ha.stat⟩

lemma scale (ha : Flat a) (c : ℝ) : Flat (fun z => c * a z) :=
  ha.mul (differentiableAt_const _)

/-- Differentiate flatness in section parameters. -/
lemma along (hn : n ≠ 0) (f : ℝ → X 3 → ℝ)
    (hf : CAt 2 (fun z => f z.1 z.2) (0, n))
    (he : ∀ y, y ≠ 0 → Flat (fun z => f z y)) (u : X 3) :
    Flat (fun z => fderiv ℝ (f z) n u) where
  zero := by
    have e : f 0 =ᶠ[𝓝 n] (fun _ => 0) :=
      (eventually_ne_nhds hn).mono fun _ hy => (he _ hy).zero
    rw [e.fderiv_eq]
    simp
  stat := by
    have e : (fun y => fderiv ℝ (fun z => f z y) 0 1) =ᶠ[𝓝 n] (fun _ => 0) :=
      (eventually_ne_nhds hn).mono fun _ hy => (he _ hy).stat.deriv
    have d : DifferentiableAt ℝ (fun z => fderiv ℝ (f z) n u) 0 :=
      (hf.fderiv_snd le_rfl).left.diff1.clm_apply (differentiableAt_const _)
    have h := d.hasFDerivAt.hasDerivAt
    rw [fderiv_interchange f hf, e.fderiv_eq] at h
    simpa using h

end Flat

/-! ## The graph family -/

/-- Bundle static data while working with this family. -/
structure Study where
  side : Side
  g : Met
  h : Met
  base : Base g
  nice : Nice h
  silent : Silent g h

namespace Study

variable (S : Study)

def G (z : ℝ) : Met := S.g + z • S.h

def ht := height S.side S.g S.h

def point (z : ℝ) := event S.side (round + z • S.ht)

def e (z : ℝ) (n : X 3) := fderiv ℝ (S.point z) n

def t (z : ℝ) (n : X 3) := T S.side (S.point z n)

def met (z : ℝ) (n : X 3) := S.G z (S.point z n)

def pot (z : ℝ) (n : X 3) := alpha S.side (S.G z) (S.point z n)

def curl (z : ℝ) (n : X 3) := A S.side (S.G z) (S.point z n)

lemma G_zero : S.G 0 = S.g := by simp [G]
lemma point_zero : S.point 0 = loc S.side := by simp [point, loc]
lemma met_zero (n : X 3) : S.met 0 n = S.g (loc S.side n) := by
  rw [met, point_zero, G_zero]

lemma good (z : ℝ) : Nice (S.G z) := S.base.toNice.plus (S.nice.scale z)

lemma ne (z : ℝ) (n : X 3) : S.point z n ≠ 0 := event_ne_zero _ _ _
lemma time (z : ℝ) (n : X 3) : S.t z n 0 = 1 := T_time ..

lemma G_reg {x : X 4} (hx : x ≠ 0) (z : ℝ) : CAt 12 (fun p => S.G p.1 p.2) (z, x) := by
  simp only [G, Pi.add_apply, Pi.smul_apply]
  est [S.base.reg _ hx, S.nice.reg _ hx]

lemma ht_reg (hn : n ≠ 0) : CAt 3 S.ht n := by
  have ha : CAt 3 (fun y : X 3 => ang y) n := contDiffAt_ang hn
  have he : CAt 3 (event S.side round) n := loc_reg _ hn
  have hx : event S.side round n ≠ 0 := event_ne_zero _ _ _
  have hg : CAt 4 (scaleNorm S.side S.g) (event S.side round n) := by
    unfold scaleNorm
    est [S.base.reg _ hx]
  have hh : CAt 3 (scaleNorm S.side S.h) (event S.side round n) := by
    unfold scaleNorm
    est [S.nice.reg _ hx]
  unfold ht height radial nullTest
  est
  exact S.base.radial _ _ hn

lemma point_reg (hn : n ≠ 0) (z : ℝ) : CAt 3 (fun p => S.point p.1 p.2) (z, n) := by
  have ha : CAt 3 (fun y : X 3 => ang y) n := contDiffAt_ang hn
  simp only [point, event, round, Pi.add_apply, Pi.smul_apply]
  est [S.ht_reg hn]

lemma t_reg (hn : n ≠ 0) (z : ℝ) : CAt 2 (fun p => S.t p.1 p.2) (z, n) :=
  (T_reg _).chain ((S.point_reg hn z).lower (by decide))

lemma e_reg (hn : n ≠ 0) (z : ℝ) (u : X 3) : CAt 2 (fun p => S.e p.1 p.2 u) (z, n) :=
  ((S.point_reg hn z).fderiv_snd le_rfl).clm_apply contDiffAt_const

lemma met_reg (hn : n ≠ 0) : CAt 2 (fun p => S.met p.1 p.2) (0, n) :=
  ((S.G_reg (S.ne 0 n) 0).lower (by decide)).chain
    (x := (0, n)) (f := fun p => (p.1, S.point p.1 p.2))
    (contDiffAt_fst.prodMk ((S.point_reg hn 0).lower (by decide)))

lemma pot_reg (hn : n ≠ 0) : CAt 2 (fun p => S.pot p.1 p.2) (0, n) :=
  (S.met_reg hn).mv (S.t_reg hn 0)

lemma det_zero (n : X 3) : (S.met 0 n).det ≠ 0 := by
  rw [met_zero]
  exact (S.base.metric (loc_ne _ _)).det

lemma det_ev (hn : n ≠ 0) : ∀ᶠ z in 𝓝 (0 : ℝ), (S.met z n).det ≠ 0 :=
  (S.met_reg hn).left.det.continuousAt.eventually_ne (S.det_zero n)

lemma curl_reg (hn : n ≠ 0) : CAt 2 (fun p => S.curl p.1 p.2) (0, n) := by
  have hr : CAt 2 (fun p => A S.side (S.G p.1) p.2) (0, S.point 0 n) := by
    have hg := S.G_reg (S.ne 0 n) 0
    have hp (i : Fin 4) : CAt 2 (fun p => pd i (S.G p.1) p.2) (0, S.point 0 n) :=
      hg.pd_snd i (by decide)
    unfold A christ
    est
    exact S.det_zero n
  exact hr.chain (x := (0, n)) (f := fun p => (p.1, S.point p.1 p.2))
    (contDiffAt_fst.prodMk ((S.point_reg hn 0).lower (by decide)))

lemma point_diff (hn : n ≠ 0) (z : ℝ) : DifferentiableAt ℝ (S.point z) n :=
  (S.point_reg hn z).right.diff (by decide)

lemma t_diff (hn : n ≠ 0) (z : ℝ) : DifferentiableAt ℝ (S.t z) n :=
  (S.t_reg hn z).right.diff (by decide)

lemma e_diff (hn : n ≠ 0) (z : ℝ) (u : X 3) :
    DifferentiableAt ℝ (fun y => S.e z y u) n :=
  (S.e_reg hn z u).right.diff (by decide)

lemma e_symm (hn : n ≠ 0) (z : ℝ) (u v : X 3) :
    fderiv ℝ (fun y => S.e z y v) n u = fderiv ℝ (fun y => S.e z y u) n v := by
  have h : CAt 2 (S.point z) n := (S.point_reg hn z).right.lower (by decide)
  unfold e
  simp_rw [fderiv_eval_const (h.fderiv_c le_rfl).diff1]
  exact h.isSymmSndFDerivAt (by simp) u v

lemma t_deriv (hn : n ≠ 0) (z : ℝ) (u : X 3) :
    fderiv ℝ (S.t z) n u = S.side.sign • S.e z n u := by
  unfold t
  rw [fderiv_chain (T_reg _).diff1 (S.point_diff hn z), T_fderiv]; rfl

lemma pot_chain (hn : n ≠ 0) (z : ℝ) {w : X 3 → X 4}
    (hw : DifferentiableAt ℝ w n) (u : X 3) :
    fderiv ℝ (fun y => S.pot z y ⬝ᵥ w y) n u =
      S.pot z n ⬝ᵥ fderiv ℝ w n u +
      fderiv ℝ (alpha S.side (S.G z)) (S.point z n) (S.e z n u) ⬝ᵥ w n := by
  have ha := ((S.good z).alpha_reg S.side (S.ne z n)).diff (by decide)
  rw [fderiv_dot (show DifferentiableAt ℝ (S.pot z) n from ha.comp n (S.point_diff hn z)) hw]
  unfold pot
  rw [fderiv_chain ha (S.point_diff hn z)]
  rfl

/-! ## Twist restricts to zero to first order -/

lemma norm_flat (hn : n ≠ 0) : Flat (fun z => S.pot z n ⬝ᵥ S.t z n) := by
  unfold pot t
  simp_rw [fun z => (S.good z).alpha_dot]
  refine ⟨?_, S.silent.nullTest S.side n hn⟩
  rw [G_zero, point_zero]
  exact S.base.through S.side hn

lemma drag_flat (hn : n ≠ 0) (u : X 3) : Flat (fun z => S.pot z n ⬝ᵥ S.e z n u) := by
  unfold pot e
  simp_rw [fun z => (S.good z).alpha_dot]
  refine ⟨?_, S.silent.drag S.side n hn u⟩
  rw [G_zero, point_zero]
  exact S.base.across S.side hn u

def pulled (z : ℝ) (n : X 3) := twist S.side (S.G z) (S.point z n)

lemma twist_ee (hn : n ≠ 0) (u v : X 3) :
    Flat (fun z => (S.pulled z n).bil (S.e z n u) (S.e z n v)) := by
  have d u v := Flat.along hn (fun z n => S.pot z n ⬝ᵥ S.e z n v)
    (by est [S.pot_reg hn, S.e_reg hn 0 v]) (fun _ h => S.drag_flat h v) u
  apply (((d u v).sub (d v u)).scale (1/2)).congr
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [S.pot_chain hn z (S.e_diff hn z v), S.pot_chain hn z (S.e_diff hn z u),
    S.e_symm hn, add_sub_add_left_eq_sub, (S.good z).d_alpha _ (S.ne z n)]
  unfold pulled
  ring

lemma twist_et (hn : n ≠ 0) (u : X 3) :
    Flat (fun z => (S.pulled z n).bil (S.e z n u) (S.t z n)) := by
  have d := Flat.along hn (fun z n => S.pot z n ⬝ᵥ S.t z n)
    (by est [S.pot_reg hn, S.t_reg hn 0]) (fun _ h => S.norm_flat h) u
  apply ((d.scale (1/2)).sub ((S.drag_flat hn u).scale S.side.sign)).congr
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [S.pot_chain hn z (S.t_diff hn z), S.t_deriv hn, dotProduct_smul, smul_eq_mul]
  unfold pulled t pot
  have e := (S.good z).d_alpha S.side (S.ne z n) (S.e z n u) (T S.side (S.point z n))
  rw [(S.good z).deriv_T_alpha _ (S.ne z n), smul_dotProduct, smul_eq_mul] at e
  linear_combination - e / 2

lemma twist_te (hn : n ≠ 0) (u : X 3) :
    Flat (fun z => (S.pulled z n).bil (S.t z n) (S.e z n u)) := by
  apply ((S.twist_et hn u).scale (-1)).congr
  unfold pulled
  exact Eventually.of_forall fun z => by dsimp only; rw [neg_one_mul, twist_skew]

lemma twist_tt (n : X 3) :
    Flat (fun z => (S.pulled z n).bil (S.t z n) (S.t z n)) := by
  have e z : (S.pulled z n).bil (S.t z n) (S.t z n) = 0 :=
    eq_zero_of_neg_eq (twist_skew ..).symm
  simp only [e]
  exact ⟨rfl, hasDerivAt_const ..⟩

lemma pot_dot (z : ℝ) (n : X 3) (v : X 4) :
    S.pot z n ⬝ᵥ v = (S.met z n).bil v (S.t z n) := by
  rw [dotProduct_comm, Mat.bil_eq_dot]
  rfl

/-! ## The curl endomorphism maps tangents into the T line -/

lemma bil_test {g : ℝ → Mat 4} {v w : ℝ → X 4}
    (hg : DifferentiableAt ℝ g 0) (hv : DifferentiableAt ℝ v 0) (hw : DifferentiableAt ℝ w 0)
    (hz : w 0 = 0)
    (hf : Flat (fun z => (g z).bil (v z) (w z))) :
    (g 0).bil (v 0) (deriv w 0) = 0 := by
  have h : pd () (fun z => (g z).bil (v z) (w z)) 0 = 0 := by
    simpa [pd] using hf.stat.deriv
  rw [pd_bil _ hg hv hw, hz] at h
  simpa [pd] using h

/-- First-order version of `Base.separate`: apply first to value, then to derivative. -/
lemma flat_separate (hn : n ≠ 0) {w : ℝ → X 4}
    (hw : DifferentiableAt ℝ w 0)
    (ht : Flat (fun z => (S.met z n).bil (S.t z n) (w z)))
    (he : ∀ u, Flat (fun z => (S.met z n).bil (S.e z n u) (w z)))
    (h0 : Flat (fun z => w z 0)) (i : Fin 4) :
    Flat (fun z => w z i) := by
  have sep (b : X 4)
      (ht : (S.met 0 n).bil (S.t 0 n) b = 0)
      (he : ∀ u, (S.met 0 n).bil (S.e 0 n u) b = 0)
      (h0 : b 0 = 0) : b = 0 := by
    simp only [met_zero, t, e, point_zero] at ht he
    exact S.base.separate S.side hn ht he h0
  have h : w 0 = 0 := sep (w 0) ht.zero (fun u => (he u).zero) h0.zero
  have hg := (S.met_reg hn).left.diff (by decide)
  have d := hasDerivAt_pi.mp hw.hasDerivAt
  have h' : deriv w 0 = 0 := sep (deriv w 0)
    (bil_test (g := fun z => S.met z n) (v := fun z => S.t z n) (w := w)
      hg ((S.t_reg hn 0).left.diff (by decide)) hw h ht)
    (fun u => bil_test (g := fun z => S.met z n) (v := fun z => S.e z n u) (w := w)
      hg ((S.e_reg hn 0 u).left.diff (by decide)) hw h (he u))
    ((d 0).unique h0.stat)
  rw [h'] at d
  exact ⟨congrFun h i, d i⟩

/-- To prove A(v)=m T through first order, given first-order orthogonality,
just check the time component (`h0`). -/
lemma defect_flat (hn : n ≠ 0) (v : ℝ → X 4) (m : ℝ → ℝ)
    (hv : CAt 2 v 0) (hm : CAt 2 m 0)
    (ht : Flat (fun z => (S.pulled z n).bil (v z) (S.t z n)))
    (he : ∀ u, Flat (fun z => (S.pulled z n).bil (v z) (S.e z n u)))
    (h0 : Flat (fun z => (S.curl z n).mv (v z) 0 - m z)) (i : Fin 4) :
    Flat (fun z => (S.curl z n).mv (v z) i - m z * S.t z n i) := by
  let w z := (S.curl z n).mv (v z) - m z • S.t z n
  have hw : CAt 2 w 0 :=
    ((S.curl_reg hn).left.mv hv).sub (hm.smul (S.t_reg hn 0).left)
  have pair (b : ℝ → X 4)
      (hb : Flat (fun z => (S.pulled z n).bil (v z) (b z)))
      (hp : Flat (fun z => S.pot z n ⬝ᵥ b z)) :
      Flat (fun z => (S.met z n).bil (b z) (w z)) := by
    apply (hb.sub (hp.mul (hm.diff (by decide)))).congr
    filter_upwards [S.det_ev hn] with z hd
    rw [pot_dot]
    unfold w met curl
    rw [Mat.bil_sub_right, Mat.bil_smul_right, (S.good z).bil_A _ _ hd]
    rfl
  exact S.flat_separate hn (hw.diff (by decide))
    (pair (fun z => S.t z n) ht (S.norm_flat hn))
    (fun u => pair (fun z => S.e z n u) (he u) (S.drag_flat hn u))
    (by simpa [w, time] using h0) i

def touch (z : ℝ) (n : X 3) (u : X 3) := (S.curl z n).mv (S.e z n u)

lemma touch_reg (hn : n ≠ 0) (u : X 3) :
    CAt 2 (fun p => S.touch p.1 p.2 u) (0, n) :=
  (S.curl_reg hn).mv (S.e_reg hn 0 u)

lemma edge_defect (hn : n ≠ 0) (u : X 3) (i : Fin 4) :
    Flat (fun z => S.touch z n u i - S.touch z n u 0 * S.t z n i) := by
  refine S.defect_flat hn (fun z => S.e z n u) (fun z => S.touch z n u 0)
    (S.e_reg hn 0 u).left ?_ (S.twist_et hn u) (S.twist_ee hn u) ?_ i
  · exact CAt.pi_iff.mp (S.touch_reg hn u).left _
  · simp only [touch, sub_self]
    exact ⟨rfl, hasDerivAt_const ..⟩

def push (z : ℝ) (n : X 3) := (S.curl z n).mv (S.t z n)

lemma push_reg (hn : n ≠ 0) : CAt 2 (fun p => S.push p.1 p.2) (0, n) :=
  (S.curl_reg hn).mv (S.t_reg hn 0)

def kappa := (S.base.rate S.side).choose + S.side.sign

lemma T_defect (hn : n ≠ 0) (i : Fin 4) :
    Flat (fun z => S.push z n i - S.kappa * S.t z n i) := by
  refine S.defect_flat hn (fun z => S.t z n) (fun _ => S.kappa)
    (S.t_reg hn 0).left (.const _) (S.twist_tt n) (S.twist_te hn) ?_ i
  have e z :
      (S.curl z n).mv (S.t z n) 0 =
        rateTest S.side (S.G z) (round + z • S.ht) n + S.side.sign := by
    unfold Mat.mv curl t A point rateTest Mat.bil
    tens_ring
  simp_rw [e]
  refine ⟨?_, ((S.silent.rate S.side n hn).add_const _).sub_const _⟩
  rw [zero_smul, add_zero, G_zero, (S.base.rate S.side).choose_spec n hn]
  exact sub_self _

/-! ## Vanishing data at a single point -/

structure Still : Prop where
  val : S.h (loc S.side pole) = 0
  twist : twist S.side S.h (loc S.side pole) = 0

def site := loc S.side pole
def τ := T S.side S.site
def edgeAt := edge S.side pole
def fixed := A S.side S.g S.site

lemma ht_zero (hs : S.Still) : S.ht pole = 0 := by
  rw [ht, height, nullTest, scaleNorm, ← loc, hs.val, Mat.zero_bil, neg_zero, zero_div]

lemma point_at (hs : S.Still) (z : ℝ) : S.point z pole = S.site := by
  simp [point, site, loc, event, S.ht_zero hs]

lemma G_at (hs : S.Still) (z : ℝ) : S.G z S.site = S.g S.site := by
  simp [site, G, hs.val]

lemma metric_at (hs : S.Still) (z : ℝ) : MetricAt 2 (S.G z) S.site := by
  have hx := loc_ne S.side pole
  exact ((S.good z).metric hx
    (show (S.G z S.site).det ≠ 0 by rw [S.G_at hs]; exact (S.base.metric hx).det)).lower (by decide)

lemma t_at (hs : S.Still) (z : ℝ) : S.t z pole = S.τ := by
  rw [t, S.point_at hs]; rfl

lemma A_at (hs : S.Still) (z : ℝ) : A S.side (S.G z) S.site = S.fixed := by
  have hx : S.site ≠ 0 := loc_ne _ _
  rw [(S.good z).A_eq, S.G_at hs, fixed, S.base.toNice.A_eq, G,
    S.base.toNice.twist_add (S.nice.scale z) _ hx, twist_smul, site, hs.twist, smul_zero, add_zero]

lemma curl_at (hs : S.Still) (z : ℝ) : S.curl z pole = S.fixed := by
  rw [curl, S.point_at hs, S.A_at hs]

lemma point_formula (z : ℝ) :
    S.point z = fun n => loc S.side n + S.ht n • z • ray n := by
  funext n
  apply X.ext_tail
  · simp [point, event, loc, ray]
  simp [point, event, loc, ray, add_smul, smul_smul, mul_comm z]

/-- With height variation zero here, the tangent variations are radial, hence
zero by drag. Moreover the dependences are affine in z. -/
lemma e_at (hs : S.Still) (z : ℝ) (u : X 3) :
    S.e z pole u = S.edgeAt u := by
  let a := fderiv ℝ S.ht pole u
  have eq z : S.e z pole u = S.edgeAt u + (a * z) • ray pole := by
    have hr : DifferentiableAt ℝ (fun n => z • ray n) pole := by
      unfold ray; fun_prop (disch := exact pole_ne)
    have hh := (S.ht_reg pole_ne).diff (by decide)
    rw [e, S.point_formula, fderiv_fun_add (loc_reg S.side pole_ne).diff1 (hh.fun_smul hr),
      fderiv_fun_smul hh hr, S.ht_zero hs]
    simp [a, edgeAt, edge, smul_smul]
  let c := (S.g S.site).bil S.τ (ray pole)
  have p z : S.pot z pole ⬝ᵥ S.e z pole u =
      (S.g S.site).bil S.τ (S.edgeAt u) + a * z * c := by
    rw [pot, (S.good z).alpha_dot, S.point_at hs, S.G_at hs, eq,
      Mat.bil_add_right, Mat.bil_smul_right]
    rfl
  have h := (S.drag_flat pole_ne u).stat
  simp only [p] at h
  have hn : c ≠ 0 := S.base.outward S.side pole_ne
  have ha : a = 0 := by
    have d := h.unique ((((hasDerivAt_id' (0 : ℝ)).const_mul a).mul_const c).const_add _)
    simpa [hn] using d.symm
  rw [eq, ha, zero_mul, zero_smul, add_zero]

lemma fixed_T : S.fixed.mv S.τ = S.kappa • S.τ := by
  funext i
  have e := sub_eq_zero.mp (S.T_defect pole_ne i).zero
  simp only [push, curl, t, point_zero, G_zero] at e
  exact e

lemma fixed_edge (u : X 3) :
    S.fixed.mv (S.edgeAt u) = S.fixed.mv (S.edgeAt u) 0 • S.τ := by
  funext i
  have h := sub_eq_zero.mp (S.edge_defect pole_ne u i).zero
  simp only [touch, curl, t, e, point_zero, G_zero] at h
  exact h

/-! ## Curl derivatives and curvature variations

We may now ignore the motion of section and frame at the point. The
connection terms in `RT_eq` cancel for tangent pairs. So it remains to
control dA, by differentiating `T_defect` and `edge_defect` in the
section parameters and plugging in our point. -/

def slope (z : ℝ) := fderiv ℝ (A S.side (S.G z)) S.site

lemma slope_T (z : ℝ) : S.slope z S.τ = 0 :=
  deriv_T_of_css _ ((S.good z).A_css _ _)

lemma curl_deriv (hs : S.Still) (z : ℝ) (u : X 3) :
    fderiv ℝ (S.curl z) pole u = S.slope z (S.edgeAt u) := by
  have hd : DifferentiableAt ℝ (A S.side (S.G z)) (S.point z pole) := by
    rw [S.point_at hs]; exact (A_reg _ (S.metric_at hs z)).diff1
  unfold curl
  rw [fderiv_chain hd (S.point_diff pole_ne z), S.point_at hs, ← e, S.e_at hs]
  rfl

lemma curl_diff (hs : S.Still) (z : ℝ) : CAt 1 (S.curl z) pole := by
  apply CAt.chain _ ((S.point_reg pole_ne z).right.lower (by decide))
  rw [S.point_at hs]
  exact A_reg _ (S.metric_at hs z)

lemma project_deriv {w t : X 3 → X 4} {m : X 3 → ℝ}
    (hw : DifferentiableAt ℝ w pole) (hm : DifferentiableAt ℝ m pole)
    (ht : DifferentiableAt ℝ t pole) (i : Fin 4) (u : X 3) :
    fderiv ℝ (fun y => w y i - m y * t y i) pole u =
      fderiv ℝ w pole u i - (fderiv ℝ m pole u * t pole i + m pole * fderiv ℝ t pole u i) := by
  have f {v : X 3 → X 4} (hv : DifferentiableAt ℝ v pole) :
      fderiv ℝ (fun y => v y i) pole u = fderiv ℝ v pole u i :=
    fderiv_clm (ContinuousLinearMap.proj i) hv u
  have hw' := differentiableAt_pi.mp hw i
  have ht' := differentiableAt_pi.mp ht i
  rw [fderiv_fun_sub hw' (hm.fun_mul ht'), fderiv_fun_mul hm ht']
  simp [f hw, f ht]
  ring

/-- The angular derivatives of A, applied to T, are stationary by rate silence. -/
lemma slope_on_T (hs : S.Still) (u : X 3) (i : Fin 4) :
    HasDerivAt (fun z => (S.slope z (S.edgeAt u)).mv S.τ i) 0 0 := by
  have h := Flat.along pole_ne (fun z y => S.push z y i - S.kappa * S.t z y i)
    (by est [S.push_reg pole_ne, S.t_reg pole_ne 0])
    (fun _ hy => S.T_defect hy i) u
  let d := S.side.sign • S.edgeAt u
  apply ((h.stat.add_const (S.kappa * d i)).sub_const (S.fixed.mv d i)).congr_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  have ht := S.t_diff pole_ne z
  have hp : DifferentiableAt ℝ (S.push z) pole :=
    ((S.curl_diff hs z).mv ((S.t_reg pole_ne z).right.lower (by decide))).diff1
  dsimp only
  rw [project_deriv hp (differentiableAt_const _) ht]
  unfold push
  rw [fderiv_mv (S.curl_diff hs z).diff1 ht,
    S.t_deriv pole_ne, S.curl_deriv hs, S.t_at hs, S.curl_at hs, S.e_at hs]
  simp [d]

/-- In angular slots, dA projected mod T is stationary by normal silence. -/
lemma slope_on_edge (hs : S.Still) (u v : X 3) {i : Fin 4} (hi : S.τ i = 0) :
    HasDerivAt (fun z =>
      (S.slope z (S.edgeAt u)).mv (S.edgeAt v) i -
      (S.slope z (S.edgeAt v)).mv (S.edgeAt u) i) 0 0 := by
  -- Include second derivative of section; cancels when antisymmetrizing.
  let d (z : ℝ) (u v : X 3) :=
    (S.slope z (S.edgeAt u)).mv (S.edgeAt v) i +
      S.fixed.mv (fderiv ℝ (fun y => S.e z y v) pole u) i
  have h u v : HasDerivAt (fun z => d z u v) 0 0 := by
    have f := Flat.along pole_ne
      (fun z y => S.touch z y v i - S.touch z y v 0 * S.t z y i)
      (by est [S.touch_reg pole_ne v, S.t_reg pole_ne 0])
      (fun _ hy => S.edge_defect hy v i) u
    let k := S.fixed.mv (S.edgeAt v) 0 * (S.side.sign • S.edgeAt u) i
    apply (f.stat.add_const k).congr_of_eventuallyEq
    refine Eventually.of_forall fun z => ?_
    have hp : DifferentiableAt ℝ (fun y => S.touch z y v) pole :=
      ((S.curl_diff hs z).mv ((S.e_reg pole_ne z v).right.lower (by decide))).diff1
    dsimp only [d, k]
    rw [project_deriv hp (differentiableAt_pi.mp hp 0) (S.t_diff pole_ne z),
      S.t_at hs, hi, mul_zero, zero_add, S.t_deriv pole_ne]
    unfold touch
    rw [fderiv_mv (S.curl_diff hs z).diff1 (S.e_diff pole_ne z v), S.curl_deriv hs,
      S.curl_at hs, S.e_at hs, S.e_at hs, sub_add_cancel]
    rfl
  simpa only [d, S.e_symm pole_ne _ u v, add_sub_add_right_eq_sub, sub_zero]
    using (h u v).fun_sub (h v u)

/-- For tangent pairs, curvature applied to T has the same variation as dA. -/
lemma RT_stat (hs : S.Still) {u v : X 4} {a b : ℝ}
    (hu : S.fixed.mv u = a • S.τ) (hv : S.fixed.mv v = b • S.τ) {i : Fin 4}
    (h : HasDerivAt (fun z => (S.slope z u).mv v i - (S.slope z v).mv u i) 0 0) :
    HasDerivAt (fun z => RT S.side (S.G z) S.site u v i) 0 0 := by
  apply h.congr_of_eventuallyEq
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [RT_eq _ (S.metric_at hs z), S.A_at hs, hu, hv]
  unfold τ
  rw [Gamma_smul_T, Gamma_smul_T, S.A_at hs, hu, hv, smul_comm b a,
    add_sub_cancel_right]
  rfl

lemma RT_T (hs : S.Still) (v : X 3) (i : Fin 4) :
    HasDerivAt (fun z => RT S.side (S.G z) S.site S.τ (S.edgeAt v) i) 0 0 := by
  apply S.RT_stat hs S.fixed_T (S.fixed_edge v)
  simpa [S.slope_T] using! (S.slope_on_T hs v i).neg

lemma dRic_zero (hs : S.Still) {v : X 4}
    (ht : HasDerivAt (fun z => RT S.side (S.G z) S.site S.τ v 0) 0 0)
    (he : ∀ (u : X 3) (i : Fin 4), S.τ i = 0 →
      HasDerivAt (fun z => RT S.side (S.G z) S.site (S.edgeAt u) v i) 0 0) :
    (dRic S.g S.h S.site).bil S.τ v = 0 := by
  have hx : S.site ≠ 0 := loc_ne _ _
  have r : HasDerivAt (fun z => (ric (S.G z) S.site).bil S.τ v)
      ((dRic S.g S.h S.site).bil S.τ v) 0 := by
    have h := ric_variation ((S.base.metric hx).lower (by decide))
      ((S.nice.reg _ hx).lower (by decide))
    unfold Mat.bil
    simp only [hasDerivAt_pi] at h
    exact HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => ((h i j).mul_const _).mul_const _
  apply r.unique
  have a (i : Fin 4) (hi : i = 2 ∨ i = 3) :
      HasDerivAt (fun z => RT S.side (S.G z) S.site (axis (X 4) i) v i) 0 0 := by
    obtain ⟨u, hu⟩ := edge_axis S.side hi
    rw [← hu]
    apply he
    rcases hi with rfl | rfl <;> simp [τ, site, T_pole, axis_apply]
  unfold τ site
  simp_rw [fun z => ric_pole S.base S.side (S.metric_at hs z) (S.G_at hs z)]
  simpa only [add_zero] using! (ht.fun_add (a 2 (.inl rfl))).fun_add (a 3 (.inr rfl))

lemma dRic_edge (hs : S.Still) (v : X 3) :
    (dRic S.g S.h S.site).bil S.τ (S.edgeAt v) = 0 :=
  S.dRic_zero hs (S.RT_T hs v _) fun u _ hi =>
    S.RT_stat hs (S.fixed_edge u) (S.fixed_edge v) (S.slope_on_edge hs u v hi)

lemma dRic_T (hs : S.Still) : (dRic S.g S.h S.site).bil S.τ S.τ = 0 := by
  apply S.dRic_zero hs
  · apply S.RT_stat hs S.fixed_T S.fixed_T
    simp only [sub_self]
    exact hasDerivAt_const ..
  · intro u i _
    apply S.RT_stat hs (S.fixed_edge u) S.fixed_T
    simpa [S.slope_T] using S.slope_on_T hs u i

end Study

/-- The horizon constraint in the form used for linear factorization. -/
theorem horizon (hg : Base g) (hh : Nice h) (hs : Silent g h)
    (hv : h (loc s pole) = 0) (ht : twist s h (loc s pole) = 0) (w : X 4) :
    (dRic g h (loc s pole)).bil (T s (loc s pole)) (sectionTarget s pole w) = 0 := by
  let S : Study := ⟨s, g, h, hg, hh, hs⟩
  have h0 : S.Still := ⟨hv, ht⟩
  change (dRic S.g S.h S.site).bil S.τ (w 0 • S.τ + S.edgeAt w.tail) = 0
  rw [Mat.bil_add_right, Mat.bil_smul_right, S.dRic_T h0, S.dRic_edge h0, smul_zero, add_zero]

/-! ## Angular ellipticity at a point

The second geometric input: the wave principal part for twist.
We extract leading terms at a point in differentiated dRic, when
lower-order terms vanish. -/

/-- Leading term at a point (all lower orders vanish). -/
structure Lead (x : X 4) (w : List (Fin 4)) (f : X 4 → E) (a : E) : Prop where
  reg : CAt w.length f x
  vanish : ∀ v : List (Fin 4), v.length < w.length → pds v f x = 0
  eq : pds w f x = a

namespace Lead

variable {w : List (Fin 4)}

section
variable {f f' : X 4 → E} {a a' : E}

lemma low (hf : Lead x w f a) {v : List (Fin 4)} (hv : v.length < w.length) :
    CAt v.length f x :=
  hf.reg.lower (by exact_mod_cast hv.le)

lemma lower (hf : Lead x w f a) (v : List (Fin 4)) (hv : v.length < w.length) :
    Lead x v f 0 :=
  ⟨hf.low hv, fun _ h => hf.vanish _ (lt_trans h hv), hf.vanish _ hv⟩

lemma add (hf : Lead x w f a) (hg : Lead x w f' a') :
    Lead x w (fun y => f y + f' y) (a+a') where
  reg := hf.reg.add hg.reg
  vanish v hv := by
    rw [pds_add v (hf.low hv) (hg.low hv), hf.vanish v hv, hg.vanish v hv, add_zero]
  eq := by rw [pds_add w hf.reg hg.reg, hf.eq, hg.eq]

lemma neg (hf : Lead x w f a) :
    Lead x w (fun y => -f y) (-a) where
  reg := hf.reg.neg
  vanish v hv := by rw [pds_neg, hf.vanish v hv, neg_zero]
  eq := by rw [pds_neg, hf.eq]

lemma sub (hf : Lead x w f a) (hg : Lead x w f' a') :
    Lead x w (fun y => f y - f' y) (a-a') := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {f : Fin 4 → X 4 → E} {a : Fin 4 → E} (hf : ∀ i, Lead x w (f i) (a i)) :
    Lead x w (fun y => ∑ i, f i y) (∑ i, a i) where
  reg := by est [fun i => (hf i).reg]
  vanish v hv := by
    rw [pds_sum v (fun i _ => (hf i).low hv)]
    exact Finset.sum_eq_zero (fun i _ => (hf i).vanish v hv)
  eq := by
    rw [pds_sum w (fun i _ => (hf i).reg)]
    simp only [fun i => (hf i).eq]

lemma D (i : Fin 4) (hf : Lead x (w++[i]) f a) : Lead x w (pd i f) a where
  reg := hf.reg.pd i (by simp)
  vanish v hv := by rw [← pds_snoc]; exact hf.vanish _ (by simpa)
  eq := by rw [← pds_snoc]; exact hf.eq

lemma get {f : X 4 → Fin 4 → E} {a} (hf : Lead x w f a) (i : Fin 4) :
    Lead x w (fun y => f y i) (a i) where
  reg := CAt.pi_iff.mp hf.reg i
  vanish v hv := by rw [pds_apply v (hf.low hv), hf.vanish v hv]; rfl
  eq := by rw [pds_apply w hf.reg, hf.eq]

lemma pi {f : X 4 → Fin 4 → E} {a : Fin 4 → E}
    (hf : ∀ i, Lead x w (fun y => f y i) (a i)) : Lead x w f a := by
  have h : CAt w.length f x := CAt.pi_iff.mpr fun i => (hf i).reg
  refine ⟨h, fun v hv => ?_, ?_⟩
  · funext i
    rw [← pds_apply v (h.lower (by exact_mod_cast hv.le))]
    exact (hf i).vanish v hv
  · funext i
    rw [← pds_apply w h]
    exact (hf i).eq

lemma val_eq (hf : Lead x w f a) (e : a = a') : Lead x w f a' := e ▸ hf

end

variable {a : ℝ} {f g : X 4 → ℝ}

lemma prod_coeff (hf : Lead x w f a) (hg : CAt w.length g x) :
    pds w (fun y => f y * g y) x = a * g x := by
  rw [pds_mul w hf.reg hg, splits_head, List.map_cons, List.sum_cons, hf.eq, pds_nil]
  rw [add_eq_left]
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  obtain ⟨e, h⟩ := splits_tail hp
  have he := e.length_eq
  rw [List.length_append] at he
  have hp : p.2.length ≠ 0 := by simpa using h
  rw [hf.vanish _ (by omega), zero_mul]

lemma mulR (hf : Lead x w f a) (hg : CAt w.length g x) :
    Lead x w (fun y => f y * g y) (a * g x) where
  reg := hf.reg.mul hg
  vanish v hv := by rw [(hf.lower v hv).prod_coeff (hg.lower (by exact_mod_cast hv.le)), zero_mul]
  eq := hf.prod_coeff hg

lemma mulL (hf : Lead x w f a) (hg : CAt w.length g x) :
    Lead x w (fun y => g y * f y) (g x * a) := by simpa [mul_comm] using hf.mulR hg

lemma half (hf : Lead x w f a) :
    Lead x w (fun y => f y / 2) (a / 2) := by
  simp only [div_eq_mul_inv]
  exact hf.mulR (.const _)

end Lead

/-! ### Principal terms -/

/-- Nice variation vanishing through order two. -/
structure Clean (h : Met) (x : X 4) : Prop extends Nice h where
  ne : x ≠ 0
  vanish : ∀ w : List (Fin 4), w.length ≤ 2 → pds w h x = 0

def third (h : Met) (x : X 4) (i j k : Fin 4) := pds [i, j, k] h x

namespace Clean

variable (hh : Clean h x)
include hh

lemma lead (i j k : Fin 4) : Lead x [i, j, k] h (third h x i j k) :=
  ⟨(hh.reg _ hh.ne).lower (show 3 ≤ (12 : ℕ∞) by decide),
    fun v hv => hh.vanish v (Nat.le_of_lt_succ hv), rfl⟩

lemma lead2 (i j : Fin 4) : Lead x [i, j] h 0 :=
  (hh.lead i j i).lower _ (by simp)

lemma leadD (i j k : Fin 4) : Lead x [i, j] (pd k h) (third h x i j k) :=
  Lead.D k (hh.lead i j k)

lemma third12 (i j k a b : Fin 4) :
    third h x i j k a b = third h x j i k a b := by
  rw [third, pds_perm (.swap ..) (hh.lead i j k).reg]
  rfl

lemma third23 (i j k a b : Fin 4) :
    third h x i j k a b = third h x i k j a b := by
  rw [third, pds_perm (.cons _ (.swap ..)) (hh.lead i j k).reg]
  rfl

lemma third45 (i j k : Fin 4) : (third h x i j k).Symm :=
  pd_symm (Eventually.of_forall fun _ =>
    pd_symm (Eventually.of_forall fun _ => pd_symm (hh.toNice.symm_ev _) k) j) i

lemma thirdT (s : Side) (i j a b : Fin 4) :
    ∑ k, T s x k * third h x i j k a b = 0 := by
  have h : Lead x [i, j] (fun y => ∑ k, T s y k * pd k h y a b)
      (∑ k, T s x k * third h x i j k a b) :=
    Lead.sum fun k => (((hh.leadD i j k).get a).get b).mulL
      (CAt.pi_iff.mp (T_reg s) k)
  rw [← h.eq, pds_congr _ (g := fun _ => 0), pds_zero]
  exact Eventually.of_forall fun y => hh.toNice.deriv_T s y a b

lemma lead_twist (s : Side) (i j : Fin 4) :
    Lead x [i, j] (twist s h)
      (fun a b => ∑ k, (third h x i j a b k - third h x i j b a k) * T s x k / 2) :=
  Lead.pi fun a => Lead.pi fun b => Lead.sum fun k =>
    let h₁ := ((hh.leadD i j a).get b).get k
    let h₂ := ((hh.leadD i j b).get a).get k
    ((h₁.sub h₂).mulR (CAt.pi_iff.mp (T_reg s) k)).half

variable (hg : Base g)
include hg

lemma lead_dInv (i j a b : Fin 4) :
    Lead x [i, j] (fun y => (g y).dInv (h y) a b) 0 := by
  have hi a b : CAt 2 (fun y => (g y).inv a b) x := by
    est [hg.reg _ hh.ne]
    exact (hg.metric hh.ne).det
  have H (k l : Fin 4) : Lead x [i, j] (fun y => h y k l) 0 :=
    ((hh.lead2 i j).get k).get l
  have := (Lead.sum (fun k => (Lead.sum (fun l => (H k l).mulR (hi l b))).mulL (hi a k))).neg
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, neg_zero] at this
  exact this

/-- Second derivative of linearized Γ in the clean case. -/
def C (g h : Met) (x : X 4) (i j : Fin 4) : Arr3 4 :=
  fun a b c => ∑ k, (g x).inv a k *
    (third h x i j b c k + third h x i j c b k - third h x i j k b c) / 2

lemma lead_dChrist (i j : Fin 4) :
    Lead x [i, j] (dChrist g h) (C g h x i j) := by
  refine Lead.pi fun a => Lead.pi fun b => Lead.pi fun c => Lead.sum fun k => ?_
  have hi : CAt 2 (fun y => (g y).inv a k) x := by
    est [hg.reg _ hh.ne]
    exact (hg.metric hh.ne).det
  have hr : CAt 2 (fun y => pd b g y c k + pd c g y b k - pd k g y b c) x := by
    est [hg.reg _ hh.ne]
  have H p q r := ((hh.leadD i j p).get q).get r
  have H₁ := ((hh.lead_dInv hg i j a k).mulR hr).half
  have H₂ := ((((H b c k).add (H c b k)).sub (H k b c)).mulL hi).half
  exact (H₁.add H₂).val_eq (by simp)

lemma lead_dRic (i : Fin 4) :
    Lead x [i] (dRic g h)
      (fun a b => ∑ k, (C g h x i k k b a - C g h x i b k k a)) := by
  have H₁ j a b c := (((Lead.D j (w := [i]) (hh.lead_dChrist hg i j)).get a).get b).get c
  have H₂ a b c : Lead x [i] (fun y => dChrist g h y a b c) 0 :=
    ((((hh.lead_dChrist hg i i).lower _ (by simp)).get a).get b).get c
  have H₃ a b c : CAt 1 (fun y => christ g y a b c) x := by
    est [christ_reg (k := 11) (hg.reg _ hh.ne) (hg.metric hh.ne).det]
  refine Lead.pi fun a => Lead.pi fun b => Lead.sum fun k => ?_
  have m d l c := ((H₂ c l a).mulL (H₃ k d c)).add ((H₂ k d c).mulR (H₃ c l a))
  have M := Lead.sum fun c => ((m k b c).sub ((H₂ c k a).mulL (H₃ k b c))).sub
    ((H₂ k b c).mulR (H₃ c k a))
  exact (((H₁ k k b a).sub (H₁ b k k a)).add M).val_eq (by simp)

/-- Ricci contracted with T is principally the divergence of twist. -/
lemma ric_twist (s : Side) (i b : Fin 4) :
    ∑ a, T s x a * pd i (dRic g h) x a b =
      ∑ j, ∑ k, (g x).inv j k * pds [i, j] (twist s h) x b k := by
  have h := (hh.lead_dRic hg i).eq
  rw [pds_cons, pds_nil] at h
  simp only [h, fun j => (hh.lead_twist s i j).eq, C]
  tens_ring [(hg.symm x).inv, hh.third12, hh.third23, hh.third45, hh.thirdT s]

lemma wave (s : Side) (hr : ∀ i, pd i (dRic g h) x = 0) (a b : Fin 4) :
    ∑ j, ∑ k, (g x).inv j k * pds [j, k] (twist s h) x a b = 0 := by
  let D i b := ∑ j, ∑ k, (g x).inv j k * pds [i, j] (twist s h) x b k
  have hz i b : D i b = 0 := by
    unfold D
    rw [← hh.ric_twist hg, hr]
    simp
  calc
    _ = D b a - D a b := by
      unfold D
      simp only [fun i j => (hh.lead_twist s i j).eq]
      tens_ring [hh.third12, hh.third23]
    _ = 0 := by rw [hz, hz, sub_zero]

omit hg in
lemma radial_slot (s : Side) (i a b : Fin 4) :
    ∑ j, T s x j * pds [i, j] (twist s h) x a b = 0 := by
  simp only [fun j => (hh.lead_twist s i j).eq]
  tens_ring [hh.third12, hh.third23, hh.thirdT s]

end Clean

/-! ### Trace at the pole -/

lemma isotropic (hg : Base g) (s : Side) :
    g (loc s pole) 2 2 = g (loc s pole) 3 3 ∧ g (loc s pole) 2 3 = 0 := by
  have : pole = stereoPole true := by funext i; fin_cases i <;> rfl
  rw [this]
  exact hg.pole_isotropic _ _

lemma isotropic_bil (hg : Base g) (s : Side) {v : X 4}
    (ht : (g (loc s pole)).bil (T s (loc s pole)) v = 0)
    {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    (g (loc s pole)).bil (axis (X 4) i) v = g (loc s pole) 2 2 * v i := by
  have e : v = v 0 • T s (loc s pole) + v 2 • axis (X 4) 2 + v 3 • axis (X 4) 3 := by
    rw [T_pole]
    funext k; fin_cases k <;> simp [axis_apply, hg.tangent s ht]
    ring
  have t : (g (loc s pole)).bil (axis (X 4) i) (T s (loc s pole)) = 0 := by
    obtain ⟨u, hu⟩ := edge_axis s hi
    rw [(hg.symm _).bil, ← hu, hg.across s pole_ne]
  nth_rw 1 [e]
  obtain ⟨e₁, e₂⟩ := isotropic hg s
  simp only [Mat.bil_add_right, Mat.bil_smul_right, t, Mat.bil_axis_axis, smul_eq_mul]
  rcases hi with rfl | rfl <;> simp [hg.symm _ 3 2, e₁, e₂, mul_comm]

lemma trace_pole (hg : Base g) (s : Side) (M : Mat 4)
    (hM : M.Symm) (ht : ∀ i, ∑ j, T s (loc s pole) j * M i j = 0)
    (hz : ∑ i, ∑ j, (g (loc s pole)).inv i j * M i j = 0) :
    M 2 2 + M 3 3 = 0 := by
  -- Raise the second index; trace on the screen equals full trace.
  let v i := (g (loc s pole)).inv.mv (M i)
  have d := (hg.metric (loc_ne s pole)).det
  have h i : (g (loc s pole)).bil (T s (loc s pole)) (v i) = 0 := by
    rw [Mat.bil_eq_dot]
    unfold v
    rw [Mat.mv_inv_mv d]
    exact ht i
  have e i (hi : i = 2 ∨ i = 3) : M i i = g (loc s pole) 2 2 * v i i := by
    rw [← isotropic_bil hg s (h i) hi, Mat.bil_axis_left]
    unfold v
    rw [Mat.mv_inv_mv d]
  have h₀ : ∑ i, T s (loc s pole) i * v i 0 = 0 := by
    unfold v Mat.mv
    tens_ring [hM, ht]
  have : v 0 0 + s.sign * 0.25 * v 1 0 = 0 := by
    simpa [T_pole, Fin.sum_univ_four, axis_apply] using h₀
  change ∑ i, v i i = 0 at hz
  rw [Fin.sum_univ_four, hg.tangent s (h 1), this, zero_add] at hz
  rw [e 2 (.inl rfl), e 3 (.inr rfl), ← mul_add, hz, mul_zero]

lemma Clean.pole_sum (hh : Clean h (loc s pole)) (hg : Base g)
    (hr : ∀ i, pd i (dRic g h) (loc s pole) = 0) :
    pds [2, 2] (twist s h) (loc s pole) + pds [3, 3] (twist s h) (loc s pole) = 0 := by
  funext a b
  refine trace_pole hg s (fun i j => pds [i, j] (twist s h) (loc s pole) a b) ?_
    (fun i => hh.radial_slot s i a b) (hh.wave hg s hr a b)
  intro i j
  dsimp only
  rw [pds_perm (.swap ..) (hh.lead_twist s i j).reg]

end Engine

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive
