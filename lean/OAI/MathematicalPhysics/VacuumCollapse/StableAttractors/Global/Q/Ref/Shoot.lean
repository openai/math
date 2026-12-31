module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero

/-!
# Double-null band from an edge

Shooting construction used in Q4.1 and Q4.2 of [V].

Given a null hypersurface parametrization, build a double-null chart with
that edge at u = -1. No injectivity required; chart means pullback
has rank and (if target Lorentzian) double-null form in a band along the edge.

* `Shoot.Seed`: input, including calling the edge parameters y and angle
  and specifying a covector lifting dy. ∂y is null and normal
  to the sections of the edge.
* `Shoot.Seed.first`: shoot affine null rays from each section in the
  complementary null direction, copying y and angle. Call the affine
  parameter u. In this chart ∂u = grad y.
* `Shoot.Seed.second`: shoot nulls from a fixed y, following the edge and
  nearby, copying u and angle from that y-section. This determines the
  final meaning of u and angle. Keep y from the first chart.
  Momentum conservation under variation gives the gauge identities
  and the rank.
* `Shoot.Seed.F` composes. API at end (`Ready`).

## Shooting null geodesics

Use the geodesic Hamiltonian system for the metric, times a
speed function, and optionally restrict its domain.
Given smoothly varying initial position and covector and desired time,
this gives smooth endpoint data. For null initial data, momentum
paired with the position variation is conserved.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref

set_option autoImplicit false
open scoped Accelerate
open ContinuousLinearMap renaming
  map_add → clm_add, map_smul → clm_smul, map_zero → clm_zero, map_sub → clm_sub
set_option synthInstance.maxSize 512

open scoped EO Est

open Set Filter Topology

open Ode Coord

abbrev Phase := X 4 × X 4

/-- Single shot specification with speed factor a. -/
structure Shot where
  g : X 4 → Mat 4
  a : Phase → ℝ
  dom : Phase → Prop := fun _ => True
  init : X 4 → Phase
  time : X 4 → ℝ

namespace Shot

variable (S : Shot)

def rhs (_ : ℝ) (z : Phase) := S.a z • fullRhs S.g z
def path (q : ℝ × Phase) := flow S.rhs 0 q.1 q.2
def out (x : X 4) := S.path (S.time x, S.init x)
def pos (x : X 4) := (S.out x).1

structure Nice (k : ℕ∞) (z : Phase) : Prop where
  metric : MetricAt (k+1) S.g z.1
  speed : CAt k S.a z
  here : S.dom z

def Good (k : ℕ∞) (z : Phase) := ∀ᶠ y in 𝓝 z, S.Nice k y

/-- Flow exists with regularity, inside the requested domain with some room. -/
structure Route (k : ℕ∞) (t : ℝ) (z : Phase) : Prop where
  flows : Flows S.rhs 0 t z
  along : ∀ r ∈ uIcc 0 t, S.Good k (S.path (r, z))

/-- Valid shot at x, including regularity in parameters. -/
structure Success (k : ℕ∞) (x : X 4) : Prop where
  two : 2 ≤ k
  fin : k ≠ ⊤
  init : CAt k S.init x
  time : CAt k S.time x
  route : S.Route k (S.time x) (S.init x)

variable {S} {k : ℕ∞} {t : ℝ} {z : Phase} {x : X 4}

lemma Good.nice (h : S.Good k z) : S.Nice k z := h.self_of_nhds

lemma Good.ev (h : S.Good k z) : ∀ᶠ y in 𝓝 z, S.Good k y := eventually_eventually_nhds.mpr h

lemma Nice.rhs (h : S.Nice k z) (t : ℝ) : CAt k (Function.uncurry S.rhs) (t, z) := by
  change CAt k (fun q : ℝ × Phase => S.a q.2 • fullRhs S.g q.2) _
  est [h.speed, fullRhs_reg h.metric]

lemma Good.regular (h : S.Good k z) (hk : 2 ≤ k) (t : ℝ) : Regular S.rhs t z :=
  regular_of_contDiffAt (h.nice.rhs t) (ne_of_gt (by norm_cast; enat_omega))

lemma Route.reg (h : S.Route k t z) : CAt k S.path (t, z) := by
  let f (q : ℝ × ℝ × Phase) := flow S.rhs q.1 q.2.1 q.2.2
  have hf : CAt k f (0, t, z) :=
    h.flows.contDiffAt (fun r hr => (h.along r hr).nice.rhs r)
  change CAt k (fun q => f (0, q)) _
  est

lemma Route.sub (h : S.Route k t z) {r : ℝ} (hr : r ∈ uIcc 0 t) : S.Route k r z :=
  ⟨h.flows.mono hr, fun u hu => h.along u (uIcc_subset_uIcc_left hr hu)⟩

lemma Route.ev (h : S.Route k t z) : ∀ᶠ q in 𝓝 (t, z), S.Route k q.1 q.2 := by
  have e : ∀ᶠ q in 𝓝 (t, z), ∀ r ∈ uIcc 0 q.1, S.Good k (S.path (r, q.2)) := by
    refine eventually_all_uIcc continuousAt_const continuousAt_fst fun r hr => ?_
    have c := near (fun p : (ℝ × Phase) × ℝ => S.path (p.2, p.1.2)) ((t, z), r)
      (by est [(h.sub hr).reg])
    exact c.eventually (h.along r hr).ev
  filter_upwards [e, (continuousAt_const.prodMk continuousAt_id).eventually h.flows.eventually]
    with q he hf using ⟨hf, he⟩

lemma Good.zero (h : S.Good k z) (hk : 2 ≤ k) : S.Route k 0 z :=
  ⟨(h.regular hk 0).flows, by simpa [path]⟩

lemma route_of_explicit (hk : 2 ≤ k) (p : ℝ → Phase) (hp : p 0 = z)
    (h : ∀ r ∈ uIcc 0 t, S.Good k (p r) ∧ HasDerivAt p (S.rhs r (p r)) r) :
    S.Route k t z ∧ S.path (t, z) = p t := by
  subst z
  have sol : Sol S.rhs p (uIcc 0 t) := fun r hr =>
    ⟨(h r hr).1.regular hk _, (h r hr).2.hasDerivWithinAt⟩
  refine ⟨⟨sol.flows, fun r hr => ?_⟩, sol.flow_eq⟩
  simpa only [path, (sol.mono (uIcc_subset_uIcc_left hr)).flow_eq] using (h r hr).1

lemma path_zero : S.path (0, z) = z := flow_self

def IsNull (S : Shot) (z : Phase) := (S.g z.1).inv.bil z.2 z.2 = 0

lemma Route.ham (h : S.Route k t z) {r : ℝ} (hr : r ∈ uIcc 0 t) :
    HamAt S.g (fun u => (S.path (u, z)).1) (fun u => (S.path (u, z)).2)
      (S.a (S.path (r, z))) (uIcc 0 t) r :=
  hamAt_iff.mpr (h.flows.sol r hr).2

lemma Route.null (h : S.Route k t z) (hz : S.IsNull z) :
    S.IsNull (S.path (t, z)) := by
  have e := inv_bil_const (a := fun r => S.a (S.path (r, z))) (fun _ => h.ham)
    (fun r hr => (h.along r hr).nice.metric.lower (by enat_omega))
    ordConnected_uIcc left_mem_uIcc right_mem_uIcc
  rw [path_zero] at e
  exact e.trans hz

namespace Success
variable (h : S.Success k x)
include h

lemma ev : ∀ᶠ y in 𝓝 x, S.Success k y := by
  filter_upwards [h.init.ev h.fin, h.time.ev h.fin,
    (h.time.continuousAt.prodMk h.init.continuousAt).eventually h.route.ev] with y hi ht hr
    using ⟨h.two, h.fin, hi, ht, hr⟩

lemma reg : CAt k S.out x := by unfold out; est [h.route.reg, h.init, h.time]
lemma reg_pos : CAt k S.pos x := by unfold pos; est [h.reg]
lemma endpt : S.Nice k (S.out x) := (h.route.along _ right_mem_uIcc).nice

private lemma fixed (v) :
    fderiv ℝ (fun y => (S.path (S.time x, S.init y)).1) x v =
      (fderiv ℝ S.path (S.time x, S.init x) (0, fderiv ℝ S.init x v)).1 := by
  have hk := h.two
  exact (variation _ x v (by est [h.route.reg, h.init])).velocity

/-- Variation of endpoint position: fixed end time + velocity times time variation. -/
lemma split (v : X 4) :
    fderiv ℝ S.pos x v =
      fderiv ℝ (fun y => (S.path (S.time x, S.init y)).1) x v +
      fderiv ℝ S.time x v • S.a (S.out x) • (S.g (S.pos x)).inv.mv (S.out x).2 := by
  have hk := h.two
  have e := (variation (fun t => S.path (t, S.init x)) (S.time x) 1
    (by est [h.route.reg])).to_deriv.unique h.route.flows.hasDerivAt
  have add (a : ℝ) (b : Phase) : (a, b) = (0, b) + a • ((1, 0) : ℝ × Phase) := by simp
  unfold pos out
  rw [(variation _ x v (by est [h.route.reg, h.init, h.time])).velocity,
    h.fixed, add (fderiv ℝ S.time x v), clm_add, clm_smul, e]
  rfl

lemma generator {v : X 4} (hi : fderiv ℝ S.init x v = 0)
    (ht : fderiv ℝ S.time x v = 1) :
    fderiv ℝ S.pos x v = S.a (S.out x) • (S.g (S.pos x)).inv.mv (S.out x).2 := by
  rw [h.split, ht, one_smul, h.fixed, hi, Prod.mk_zero_zero, clm_zero, Prod.fst_zero, zero_add]

/-- Conservation with variable end time. The endpoint-time term
drops out by nullity; for the fixed-time part see `Coord.momentum_const`. -/
lemma momentum (hn : ∀ᶠ y in 𝓝 x, S.IsNull (S.init y)) (v : X 4) :
    (S.out x).2 ⬝ᵥ fderiv ℝ S.pos x v = (S.init x).2 ⬝ᵥ
      fderiv ℝ (fun y => (S.init y).1) x v := by
  have hz : (S.g (S.pos x)).inv.bil (S.out x).2 (S.out x).2 = 0 :=
    h.route.null hn.self_of_nhds
  rw [h.split, dotProduct_add, dotProduct_smul, dotProduct_smul,
    ← Mat.bil_eq_dot, hz, smul_zero, smul_zero, add_zero]
  have hk := h.two
  have ev : ∀ᶠ y in 𝓝 x, S.Route k (S.time x) (S.init y) :=
    (continuousAt_const.prodMk h.init.continuousAt).eventually h.route.ev
  have c (r) (hr : r ∈ uIcc 0 (S.time x)) :=
    smooth 2 (fun p : X 4 × ℝ => S.path (p.2, S.init p.1)) (x, r)
      (by est [(h.route.sub hr).reg, h.init])
  have e := momentum_const
    (x := fun y r => (S.path (r, S.init y)).1)
    (p := fun y r => (S.path (r, S.init y)).2)
    (a := fun y r => S.a (S.path (r, S.init y)))
    (s := 0) (t := S.time x) (y := x) (G := S.g) ordConnected_uIcc
    (fun r hr => (h.route.along r hr).nice.metric.lower (by enat_omega))
    (fun r hr => (ev.and hn).mono fun y ⟨hy, hn⟩ => ⟨hy.ham hr, (hy.sub hr).null hn⟩)
    (fun r hr => (c r hr).fst)
    (fun r hr => ((c r hr).lower (by decide : (1 : ℕ∞) ≤ 2)).snd)
    (fun r hr => by
      unfold Function.uncurry; beta_reduce
      est [c r hr, (h.route.along r hr).nice.speed])
    left_mem_uIcc right_mem_uIcc v
  simpa only [path_zero, out] using e

end Success

lemma zero {S : Shot} (h : S.time x = 0) : S.out x = S.init x := by
  unfold out; rw [h, path_zero]

end Shot

/-! ## Optical coordinate calculus -/

open Opt

namespace Shoot
open scoped Price

variable {k : ℕ∞} {x : X 4} {b : ℝ}

/-- ∂y. Both shots use positive coordinate directions (so K is past for DN orientation). -/
def K (x : X 4) := -L x

-- In Shoot files we mostly work with ret < 0, rather than rad > 0.

@[scoped est 1100] lemma dir_C' (hx : ret x < 0) : CAt k dir x := contDiffAt_dir hx
@[scoped est] lemma dy_C (hx : ret x < 0) : CAt k dy x := contDiffAt_dy hx
@[scoped est] lemma du_C (hx : ret x < 0) : CAt k du x := contDiffAt_du hx
@[scoped est] lemma U_C (hx : ret x < 0) : CAt k U x := contDiffAt_U hx
@[scoped est] lemma L_C (hx : ret x < 0) : CAt k L x := contDiffAt_L hx
@[scoped est] lemma K_C (hx : ret x < 0) : CAt k K x := by unfold K; est

lemma du_K (hx : ret x < 0) : du x ⬝ᵥ K x = 0 := by simp [K, du_L hx]
lemma dy_K (hx : ret x < 0) : dy x ⬝ᵥ K x = 1 := by simp [K, dy_L hx]
lemma dir_K (hx : ret x < 0) : fderiv ℝ dir x (K x) = 0 := by simp [K, dir_L hx]

def edge (x : X 4) := projectBasic (-1) (uncY x) (dir x)
def setY (b : ℝ) (x : X 4) := projectBasic (ret x) b (dir x)

@[scoped est] lemma edge_C (hx : ret x < 0) : CAt k edge x := by unfold edge; est

@[scoped est] lemma setY_C (hx : ret x < 0) (b : ℝ) : CAt k (setY b) x := by unfold setY; est

lemma edge_ret (hx : ret x < 0) : ret (edge x) = -1 :=
  ret_projectBasic (by price) (len_dir hx)
lemma edge_y (hx : ret x < 0) : uncY (edge x) = uncY x :=
  uncY_projectBasic (by price) (len_dir hx)
lemma edge_eq (hx : ret x = -1) : edge x = x := by
  unfold edge; rw [← hx]; exact projectBasic_self (by price)

lemma setY_ret (hx : ret x < 0) : ret (setY b x) = ret x :=
  ret_projectBasic hx (len_dir hx)
lemma setY_y (hx : ret x < 0) : uncY (setY b x) = b :=
  uncY_projectBasic hx (len_dir hx)
lemma setY_dir (hx : ret x < 0) : dir (setY b x) = dir x :=
  dir_projectBasic hx (len_dir hx)
lemma setY_eq (hx : ret x < 0) (he : uncY x = b) : setY b x = x := by
  subst b; exact projectBasic_self hx

lemma edge_U (hx : ret x < 0) : fderiv ℝ edge x (U x) = 0 := by
  unfold edge
  rw [(variation (fun x => projectBasic (-1) (uncY x) (dir x)) x (U x)).velocity,
    dir_U hx, dy_U hx]
  simp

lemma edge_tangent (he : ret x = -1) {v : X 4} (hv : du x ⬝ᵥ v = 0) :
    fderiv ℝ edge x v = v := by
  have hx : ret x < 0 := by price
  have e : (fun z => projectBasic (ret z) (uncY z) (dir z)) =ᶠ[𝓝 x] (fun z => z) :=
    (ev_ret_neg hx).mono (fun _ => projectBasic_self)
  unfold edge
  rw [(variation (fun x => projectBasic (-1) (uncY x) (dir x)) x v).velocity]
  have h := variation_eq e v
  simpa only [he, hv] using h

lemma edge_dy (hx : ret x < 0) (v : X 4) :
    dy (edge x) ⬝ᵥ fderiv ℝ edge x v = dy x ⬝ᵥ v := by
  have : ret (edge x) < 0 := by rw [edge_ret hx]; price
  have e : (fun z => uncY (edge z)) =ᶠ[𝓝 x] uncY :=
    (ev_ret_neg hx).mono (fun _ => edge_y)
  exact variation_eq e v

lemma setY_K (hx : ret x < 0) : fderiv ℝ (setY b) x (K x) = 0 := by
  unfold setY
  rw [(variation (fun x => projectBasic (ret x) b (dir x)) x (K x)).velocity,
    dir_K hx, du_K hx]
  simp

lemma setY_U (hx : ret x < 0) (hy : uncY x = b) : fderiv ℝ (setY b) x (U x) = U x := by
  unfold setY
  rw [(variation (fun x => projectBasic (ret x) b (dir x)) x (U x)).velocity,
    dir_U hx, du_U hx]
  simp [U, hy]

lemma setY_d (hx : ret x < 0) (v : X 4) :
    dy (setY b x) ⬝ᵥ fderiv ℝ (setY b) x v = 0 ∧
    du (setY b x) ⬝ᵥ fderiv ℝ (setY b) x v = du x ⬝ᵥ v := by
  have : ret (setY b x) < 0 := (setY_ret hx).trans_lt hx
  have e : (fun z => uncY (setY b z)) =ᶠ[𝓝 x] (fun _ => b) :=
    (ev_ret_neg hx).mono (fun _ => setY_y)
  have e' : (fun z => ret (setY b z)) =ᶠ[𝓝 x] ret :=
    (ev_ret_neg hx).mono (fun _ => setY_ret)
  exact ⟨variation_eq e v, variation_eq e' v⟩

/-- Every edge point is approached from the y-interior with fixed u. -/
lemma frequently_y (hx : ret x < 0) {lo hi : ℝ} (hlt : lo < hi)
    (hy : uncY x ∈ Icc lo hi) :
    ∃ᶠ z in 𝓝 x, ret z = ret x ∧ uncY z ∈ Ioo lo hi := by
  rw [← closure_Ioo hlt.ne, mem_closure_iff_frequently] at hy
  have h := near (fun y => setY y x) (uncY x) (by unfold setY; est)
  rw [setY_eq hx rfl] at h
  refine Frequently.filter_mono ?_ h
  rw [frequently_map]
  exact hy.mono (fun _ hy => ⟨setY_ret hx, by rwa [setY_y hx]⟩)

/-- Agreement along edge implies agreement of edge derivatives,
even at the endpoints, by continuity. -/
lemma tangent_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X 4 → E} {lo hi : ℝ} (hlt : lo < hi)
    (he : ∀ z, ret z = -1 → uncY z ∈ Icc lo hi → f z = g z)
    (hu : ret x = -1) (hy : uncY x ∈ Icc lo hi)
    (hf : CAt 1 f x) (hg : CAt 1 g x) {v : X 4} (hv : du x ⬝ᵥ v = 0) :
    fderiv ℝ f x v = fderiv ℝ g x v := by
  have hx : ret x < 0 := by price
  have hf' : CAt 1 f (edge x) := by rwa [edge_eq hu]
  have hg' : CAt 1 g (edge x) := by rwa [edge_eq hu]
  have hf'' := smooth 1 (fun z => f (edge z)) x
  have hg'' := smooth 1 (fun z => g (edge z)) x
  have e : fderiv ℝ (fun z => f (edge z)) x = fderiv ℝ (fun z => g (edge z)) x := by
    apply tendsto_nhds_unique_of_frequently_eq (near _ x) (near _ x)
    refine (frequently_y hx hlt hy).mono (fun z ⟨hz, hy⟩ => EventuallyEq.fderiv_eq ?_)
    have hz' : ret z < 0 := hz.trans_lt hx
    filter_upwards [ev_ret_neg hz', (near uncY z).eventually (isOpen_Ioo.eventually_mem hy)]
      with p hp hp'
    apply he _ (edge_ret hp)
    rw [edge_y hp]
    exact Ioo_subset_Icc_self hp'
  have i := DFunLike.congr_fun e v
  rw [(variation (fun z => f (edge z)) x v).velocity,
    (variation (fun z => g (edge z)) x v).velocity, edge_eq hu, edge_tangent hu hv] at i
  exact i

/-! ### Sections on the edge -/

/-- Varying y on the edge. -/
def byY (n : X 3) (y : ℝ) := projectBasic (-1) y n

/-- Section metric as a function of y. -/
def sheet (h : X 4 → Mat 4) (n v w : X 3) (y : ℝ) :=
  sect (byY n y) (h (byY n y)) v w

section
variable {n : X 3} {y : ℝ} (hn : len n = 1)
include hn

lemma byY_u : ret (byY n y) = -1 := ret_projectBasic (by price) hn
lemma byY_y : uncY (byY n y) = y := uncY_projectBasic (by price) hn
lemma byY_dir : dir (byY n y) = n := dir_projectBasic (by price) hn

open scoped PathEst in
lemma dsheet {h : X 4 → Mat 4} (c : CAt 1 h (byY n y)) (v w) :
    HasDerivAt (sheet h n v w) (-dSect h (byY n y) v w) y := by
  have a (t) : A (byY n t) = A (byY n y) := by unfold A; rw [byY_u hn, byY_u hn]
  have e : sheet h n v w = fun s => (h (byY n s)).bil (A (byY n y) v) (A (byY n y) w) :=
    funext fun s => by unfold sheet sect; rw [a s]
  rw [e, dSect, sect]
  have d : Moves (byY n) y 1 (byY n y) (-L (byY n y)) := by
    rw [L, byY_u hn, ← X.cons_neg]; unfold byY; est <;> simp
  apply Moves.to_deriv
  est <;> simp

end

/-! ### Some algebra -/

section
variable {g : Mat 4} {p q v : X 4}

lemma flat_pair (hs : g.Symm) (v w : X 4) : g.mv v ⬝ᵥ w = g.bil v w := by
  rw [hs.bil, Mat.bil_eq_dot, dotProduct_comm]

lemma sharp (hg : g.IsMetric) (h : ∀ w, g.bil v w = p ⬝ᵥ w) :
    g.inv.mv p = v := by
  have : p = g.mv v := dotProduct_eq _ _ (fun w => by rw [flat_pair hg.symm, h])
  rw [this, Mat.inv_mv_mv hg.det]

/-- Add a multiple of a null covector q to p to make p null too. -/
def adjust (g : Mat 4) (p q : X 4) := p - (g.inv.bil p p / 2) • q

lemma adjust_pair (hq : q ⬝ᵥ v = 0) : adjust g p q ⬝ᵥ v = p ⬝ᵥ v := by
  rw [adjust, sub_dotProduct, smul_dotProduct, hq, smul_zero, sub_zero]

lemma adjust_self (hp : g.inv.bil p p = 0) : adjust g p q = p := by simp [adjust, hp]

lemma adjust_null (hg : g.IsMetric) (hv : g.inv.mv q = v) (hp : p ⬝ᵥ v = 1)
    (hq : q ⬝ᵥ v = 0) : g.inv.bil (adjust g p q) (adjust g p q) = 0 := by
  have e : g.inv.bil (adjust g p q) q = 1 := by rw [Mat.bil_eq_dot, hv, adjust_pair hq, hp]
  conv_lhs => arg 3; unfold adjust
  rw [Mat.bil_sub_right, Mat.bil_smul_right, e, adjust, Mat.bil_sub_left,
    Mat.bil_smul_left, hg.inv.symm.bil q p, Mat.bil_eq_dot _ p q, hv, hp]
  ring

end

lemma pull_bil (F : X 4 → X 4) (g : X 4 → Mat 4) (x v w : X 4) :
    (pullMetric F g x).bil v w = (g (F x)).bil (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  rw [pullMetric, Mat.pull_bil, jac_mv, jac_mv]

/-! ## Double null band: input -/

/-- Conditions on the seed on the edge. Lift and null equations written
for *all* input vectors; H can be extended constant in u. -/
structure EdgeData (k : ℕ∞) (g : X 4 → Mat 4) (H P : X 4 → X 4) (x : X 4) : Prop where
  pos : CAt (k+3) H x
  mom : CAt (k+3) P x
  metric : MetricAt (k+3) g (H x)
  lift (v : X 4) : P x ⬝ᵥ fderiv ℝ H x v = dy x ⬝ᵥ v
  null (v : X 4) : (g (H x)).bil (fderiv ℝ H x (K x)) (fderiv ℝ H x v) = 0
  rank {v : X 4} : du x ⬝ᵥ v = 0 → fderiv ℝ H x v = 0 → v = 0

/-- Seed with a null immersion H of the edge (u = -1), ∂y spanning the
null generators. Also specify a covector field P lifting dy.
See `EdgeData`. -/
structure Seed where
  k : ℕ∞
  two : 2 ≤ k
  fin : k ≠ ⊤
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  g : X 4 → Mat 4
  H : X 4 → X 4
  P : X 4 → X 4
  data {x : X 4} : ret x = -1 → uncY x ∈ Icc lo hi → EdgeData k g H P x

namespace Seed

variable (S : Seed)

abbrev strip (x : X 4) := uncY x ∈ Icc S.lo S.hi

structure Edge (x : X 4) : Prop where
  u : ret x = -1
  y : S.strip x

variable {S}

lemma Edge.neg (h : S.Edge x) : ret x < 0 := by rw [h.u]; price
lemma Edge.fixed (h : S.Edge x) : edge x = x := edge_eq h.u
lemma Edge.data (h : S.Edge x) : EdgeData S.k S.g S.H S.P x := S.data h.u h.y

lemma edge_mem (hx : ret x < 0) (hy : S.strip x) : S.Edge (edge x) :=
  ⟨edge_ret hx, by unfold strip; rwa [edge_y hx]⟩

/-! ### First shooting: incoming -/

variable (S)

/-- Initial momentum for first shot. Adjust along null normal to get a null lift of dy. -/
def p (x : X 4) :=
  adjust (S.g (S.H x)) (S.P x) ((S.g (S.H x)).mv (fderiv ℝ S.H x (K x)))

def start (x : X 4) := (S.H x, S.p x)

/-- Incoming shot. Time measured affinely. -/
def first : Shot where
  g := S.g
  a := fun _ => 1
  init := fun x => S.start (edge x)
  time := fun x => ret x + 1

/-- First pulled metric. This has grad y = ∂u. -/
def h := pullMetric S.first.pos S.g

variable {S}

namespace Edge
variable (e : S.Edge x)
include e

lemma start_reg : CAt (S.k+2) S.start x := by
  have hx : ret x < 0 := e.neg
  unfold start p adjust
  est [e.data.pos, e.data.mom, e.data.metric.reg]
  exact e.data.metric.det

lemma p_lift (v : X 4) : S.p x ⬝ᵥ fderiv ℝ S.H x v = dy x ⬝ᵥ v := by
  rw [p, adjust_pair, e.data.lift]
  rw [flat_pair e.data.metric.isMetric.symm, e.data.null]

lemma p_null : (S.g (S.H x)).inv.bil (S.p x) (S.p x) = 0 :=
  adjust_null e.data.metric.isMetric (Mat.inv_mv_mv e.data.metric.det _)
    ((e.data.lift _).trans (dy_K e.neg))
    (by rw [flat_pair e.data.metric.isMetric.symm, e.data.null])

lemma first_init : S.first.init x = S.start x := congrArg S.start e.fixed
lemma first_time : S.first.time x = 0 := show ret x + 1 = 0 by rw [e.u]; price

lemma first_out : S.first.out x = S.start x := (Shot.zero e.first_time).trans e.first_init
lemma first_pos : S.first.pos x = S.H x := congrArg Prod.fst e.first_out

lemma shoot₁ : S.first.Success (S.k+2) x := by
  have hx : ret x < 0 := e.neg
  have hk := S.fin
  have hk' : 2 ≤ S.k+2 := by enat_omega
  refine ⟨hk', by simp [hk], ?_, ?_, ?_⟩
  · change CAt _ (fun x => S.start (edge x)) _
    have : CAt (S.k+2) S.start (edge x) := e.fixed.symm ▸ e.start_reg
    est
  · change CAt _ (fun x => ret x + 1) _; est
  rw [e.first_time, e.first_init]
  refine Shot.Good.zero ?_ hk'
  have h : MetricAt (S.k+2+1) S.first.g (S.start x).1 :=
    e.data.metric.lower (by enat_omega)
  filter_upwards [continuousAt_fst.eventually (h.ev (by simp [hk]))] with z hz
  exact ⟨hz, show CAt _ (fun _ => 1) _ by est, trivial⟩

end Edge

lemma time₁ (hx : ret x < 0) (v : X 4) :
    fderiv ℝ S.first.time x v = du x ⬝ᵥ v := by
  exact (variation (fun x => ret x + 1) x v).velocity.trans (add_zero _)

lemma init₁_base (hx : ret x < 0) (hy : S.strip x) (v : X 4) :
    fderiv ℝ (fun x => (S.first.init x).1) x v =
      fderiv ℝ S.H (edge x) (fderiv ℝ edge x v) :=
  (variation (fun x => S.H (edge x)) x v (by est [(edge_mem hx hy).data.pos])).velocity

namespace Edge
variable (e : S.Edge x)
include e

lemma d_pos (v : X 4) :
    fderiv ℝ S.first.pos x v =
      fderiv ℝ S.H x (fderiv ℝ edge x v) +
      (du x ⬝ᵥ v) • (S.g (S.H x)).inv.mv (S.p x) := by
  rw [e.shoot₁.split, e.first_time, time₁ e.neg, e.first_out, e.first_pos]
  simp only [Shot.path_zero, init₁_base e.neg e.y, e.fixed]
  rw [show S.first.a (S.start x) = 1 from rfl, one_smul]; rfl

lemma d_tangent {v : X 4} (hv : du x ⬝ᵥ v = 0) :
    fderiv ℝ S.first.pos x v = fderiv ℝ S.H x v := by
  rw [e.d_pos, edge_tangent e.u hv, hv, zero_smul, add_zero]

/-- `du = h(K, ·)` on the edge, by seed properties and normalization. -/
lemma K_bil (v : X 4) : (S.h x).bil (K x) v = du x ⬝ᵥ v := by
  rw [h, pull_bil, e.first_pos, e.d_tangent (du_K e.neg), e.d_pos,
    Mat.bil_add_right, e.data.null, Mat.bil_smul_right, zero_add,
    e.data.metric.isMetric.bil_inv_mv_right, dotProduct_comm _ (S.p x),
    e.p_lift, dy_K e.neg]
  simp

lemma det₁ : (jac S.first.pos x).det ≠ 0 := by
  apply det_of_kernel
  intro v hv
  have hu : du x ⬝ᵥ v = 0 := by rw [← e.K_bil, h, pull_bil, hv, Mat.bil_zero_right]
  exact e.data.rank hu ((e.d_tangent hu).symm.trans hv)

end Edge

/-- First shot and rank OK. Open condition (needn't preserve y strip under perturbation). -/
structure InOK (S : Seed) (x : X 4) : Prop where
  neg : ret x < 0
  shoot : S.first.Success (S.k+2) x
  det : (jac S.first.pos x).det ≠ 0

lemma Edge.ingoing (e : S.Edge x) : S.InOK x :=
  ⟨e.neg, e.shoot₁, e.det₁⟩

namespace InOK
variable (i : S.InOK x)
include i

lemma target : MetricAt (S.k+2+1) S.g (S.first.pos x) := i.shoot.endpt.metric
lemma metric : MetricAt (S.k+1) S.h x := by
  unfold h
  apply MetricAt.pull (i.target.lower (by enat_omega)) (by est [i.shoot.reg_pos]) i.det

lemma ev : ∀ᶠ y in 𝓝 x, S.InOK y := by
  filter_upwards [ev_ret_neg i.neg, i.shoot.ev,
    ev_jac_det (i.shoot.reg_pos.lower (by enat_omega)) i.det]
    with y hn hs hd using ⟨hn, hs, hd⟩

lemma generator (hy : S.strip x) :
    fderiv ℝ S.first.pos x (U x) = (S.g (S.first.pos x)).inv.mv (S.first.out x).2 := by
  have hx : ret x < 0 := i.neg
  rw [i.shoot.generator _ ((time₁ hx _).trans (du_U hx))]
  · exact one_smul ℝ _
  · change fderiv ℝ (fun x => S.start (edge x)) x (U x) = 0
    rw [(variation _ x (U x) (by est [(edge_mem hx hy).start_reg])).velocity,
      edge_U hx, clm_zero]

lemma U_bil_int (hy : uncY x ∈ Ioo S.lo S.hi) (v : X 4) :
    (S.h x).bil (U x) v = dy x ⬝ᵥ v := by
  have hx : ret x < 0 := i.neg
  have hy' : S.strip x := Ioo_subset_Icc_self hy
  have hn : ∀ᶠ z in 𝓝 x, S.first.IsNull (S.first.init z) := by
    filter_upwards [ev_ret_neg hx, (near uncY x).eventually (isOpen_Ioo.eventually_mem hy)]
      with z hz hz' using (edge_mem hz (Ioo_subset_Icc_self hz')).p_null
  rw [h, pull_bil, i.generator hy', i.target.isMetric.bil_inv_mv_left, i.shoot.momentum hn,
    init₁_base hx hy']
  exact ((edge_mem hx hy').p_lift _).trans (edge_dy hx _)

/-- `dy = h(U, ·)` by momentum conservation (extend by continuity to y endpoints). -/
lemma U_bil (hy : S.strip x) (v : X 4) : (S.h x).bil (U x) v = dy x ⬝ᵥ v := by
  have hx : ret x < 0 := i.neg
  apply tendsto_nhds_unique_of_frequently_eq
    (near (fun z => (S.h z).bil (U z) v) x (by est [i.metric.reg]))
    (near (fun z => dy z ⬝ᵥ v) x)
  exact ((frequently_y hx S.lt hy).and_eventually i.ev).mono fun _ ⟨⟨_, hy⟩, j⟩ => j.U_bil_int hy v

lemma grad_y (hy : S.strip x) : (S.h x).inv.mv (dy x) = U x :=
  sharp i.metric.isMetric (i.U_bil hy)

end InOK

lemma Edge.grad_u (e : S.Edge x) : (S.h x).inv.mv (du x) = K x :=
  sharp e.ingoing.metric.isMetric e.K_bil

/-! ### Second shooting: outgoing -/

variable (S)

/-- Initial momentum for second shot. Will be used at pivot (`y = lo`). -/
def q (x : X 4) := adjust (S.h x) (du x) (dy x)
def den (z : Phase) := dy z.1 ⬝ᵥ (S.h z.1).inv.mv z.2
def pivot := setY S.lo

/-- Outgoing shot, starting on y=lo, with y-speed 1. -/
def second : Shot where
  g := S.h
  dom := fun z => S.InOK z.1 ∧ 0 < S.den z
  a := fun z => (S.den z)⁻¹
  init := fun x => (S.pivot x, S.q (S.pivot x))
  time := fun x => uncY x - S.lo

@[scoped est] lemma pivot_C (hx : ret x < 0) : CAt k S.pivot x := setY_C hx _

lemma pivot_strip (hx : ret x < 0) : S.strip (S.pivot x) := by
  unfold strip pivot; rw [setY_y hx]; exact left_mem_Icc.mpr S.lt.le

lemma time₂ (hx : ret x < 0) (v : X 4) :
    fderiv ℝ S.second.time x v = dy x ⬝ᵥ v :=
  (variation (fun z => uncY z - S.lo) x v).velocity.trans (sub_zero _)

variable {S}

lemma InOK.q_reg (i : S.InOK x) : CAt S.k S.q x := by
  have hx : ret x < 0 := i.neg
  unfold q adjust
  est [i.metric.reg]
  exact i.metric.det

lemma InOK.q_null (i : S.InOK x) (hy : S.strip x) :
    (S.h x).inv.bil (S.q x) (S.q x) = 0 :=
  adjust_null i.metric.isMetric (i.grad_y hy) (du_U i.neg) (dy_U i.neg)

lemma Edge.q_eq (e : S.Edge x) : S.q x = du x := by
  apply adjust_self
  rw [Mat.bil_eq_dot, e.grad_u, du_K e.neg]

lemma den_reg {z : Phase} (i : S.InOK z.1) : CAt S.k S.den z := by
  unfold den
  have hx : ret z.1 < 0 := i.neg
  est [i.metric.reg]
  exact i.metric.det

lemma good₂ {z : Phase} (i : S.InOK z.1) (hd : 0 < S.den z) : S.second.Good S.k z := by
  filter_upwards [continuousAt_fst.eventually i.ev,
    (den_reg i).continuousAt.eventually (lt_mem_nhds hd)] with w iw hw
  refine ⟨iw.metric, ?_, iw, hw⟩
  change CAt _ (fun z => (S.den z)⁻¹) _
  est [den_reg iw]
  exact hw.ne'

/-! #### The second trajectories on the edge

The Hamiltonian flow there has momentum λ du, where
`λ' = (∂u h₀₀/2)λ`. Indeed: grad u = K = ∂y there, h₀₀ = h(K,K)
vanishes so dh₀₀ is proportional to du; also du has components
constant along the generators. Now use the component equation for
momentum, recalling we have fixed the speed to give unit y-rate.
This gives a positive-λ solution from y = lo
(initial momentum du there), hence passage along the whole edge.
-/

variable (S)

def h00 (z : X 4) := S.h z 0 0
def rate (z : X 4) := fderiv ℝ S.h00 z (U z) / 2

variable {S}

namespace Edge

variable (e : S.Edge x)
include e

lemma K_eq : K x = -(axis (X 4) 0) := by
  rw [K, L, e.u, neg_neg]
  congr 1; funext i; fin_cases i <;> rfl

lemma bil_KK (A : Mat 4) : A.bil (K x) (K x) = A 0 0 := by simp [e.K_eq]

lemma h00_zero : S.h00 x = 0 := by
  rw [h00, ← e.bil_KK (S.h x), e.K_bil, du_K e.neg]

lemma h00_reg : CAt (S.k+1) S.h00 x := by
  unfold h00
  est [e.ingoing.metric.reg]

lemma rate_reg : CAt S.k S.rate x := by
  unfold rate
  have hx : ret x < 0 := e.neg
  est [e.h00_reg]

lemma dh (i : Fin 4) : pd i S.h x 0 0 / 2 = S.rate x * du x i := by
  let v := axis (X 4) i - du x i • U x
  have hv : du x ⬝ᵥ v = 0 := by simp [v, dotProduct_sub, du_U e.neg]
  have h := tangent_deriv (f := S.h00) (g := fun _ => 0) S.lt
    (fun _ hu hy => Edge.h00_zero ⟨hu, hy⟩) e.u e.y (by est [e.h00_reg]) (by est) hv
  have h0 : fderiv ℝ S.h00 x (axis (X 4) i) = pd i S.h x 0 0 :=
    (((Moves.of_diff (e.ingoing.metric.reg.diff (by enat_omega))).apply 0).apply 0).velocity
  unfold v at h
  rw [fderiv_const_apply, zero_apply, clm_sub, clm_smul, smul_eq_mul, h0, sub_eq_zero] at h
  rw [h, rate]; ring

lemma den_eq (m : ℝ) : S.den (x, m • du x) = m := by
  change dy x ⬝ᵥ (S.h x).inv.mv _ = _
  rw [Mat.mv_smul, e.grad_u, dotProduct_smul, dy_K e.neg]; simp

lemma edge_rhs {m : ℝ} (hm : 0 < m) (t : ℝ) :
    S.second.rhs t (x, m • du x) = (K x, (m * S.rate x) • du x) := by
  change (S.den (x, m • du x))⁻¹ • fullRhs S.h (x, m • du x) = _
  rw [e.den_eq]
  apply Prod.ext
  · change m⁻¹ • (S.h x).inv.mv _ = K x
    rw [Mat.mv_smul, e.grad_u, inv_smul_smul₀ hm.ne']
  · funext i
    change m⁻¹ * (fullRhs S.h (x, m • du x)).2 i = m * S.rate x * du x i
    rw [fullRhs_snd (e.ingoing.metric.lower (by enat_omega)), Mat.mv_smul, e.grad_u,
      Mat.bil_smul_left, Mat.bil_smul_right, e.bil_KK]
    rw [mul_assoc m (S.rate x), ← e.dh]
    simp only [smul_eq_mul]
    rw [mul_div_assoc, inv_mul_cancel_left₀ hm.ne', mul_div_assoc]

omit e in
private lemma multiplier (r : ℝ → ℝ) (t : ℝ) (h : ∀ u ∈ uIcc 0 t, CAt 0 r u) :
    ∃ m : ℝ → ℝ, m 0 = 1 ∧ ∀ u ∈ uIcc 0 t, 0 < m u ∧ HasDerivAt m (m u * r u) u := by
  refine ⟨fun u => Real.exp (∫ s in (0:ℝ)..u, r s), by simp, fun u hu => ⟨Real.exp_pos _, ?_⟩⟩
  exact (integral_hasDerivAt (fun _ hy => h _ (uIcc_subset_uIcc_left hu hy))).exp

lemma pivot_edge : S.Edge (S.pivot x) :=
  ⟨(setY_ret e.neg).trans e.u, S.pivot_strip e.neg⟩

lemma shot₂ : S.second.Success S.k x ∧ S.second.pos x = x := by
  let t := S.second.time x
  have hx : ret x < 0 := e.neg
  let Z u := setY (S.lo + u) x
  have Z0 : Z 0 = S.pivot x := by simp [Z, pivot]
  have Zt : Z t = x := setY_eq hx (by change _ = S.lo + (uncY x - S.lo); ring)
  have ze (u) (hu : u ∈ uIcc 0 t) : S.Edge (Z u) := by
    have hy : uncY x ∈ Icc S.lo S.hi := e.y
    refine ⟨(setY_ret hx).trans e.u, ?_⟩
    unfold strip Z
    rw [setY_y hx]
    change u ∈ uIcc 0 (uncY x - S.lo) at hu
    rw [uIcc_of_le (by price)] at hu
    price
  have zd (u) : HasDerivAt Z (K (Z u)) u := by
    rw [K, L, setY_ret hx, ← X.cons_neg]
    unfold Z setY; apply Moves.to_deriv
    est <;> simp
  have zu (u) : du (Z u) = du x := by
    refine dotProduct_eq _ _ fun v => ?_
    rw [du_dot (show ret (Z u) < 0 from (setY_ret hx).trans_lt hx), du_dot hx, setY_dir hx]
  obtain ⟨m, m0, hm⟩ := multiplier (fun u => S.rate (Z u)) t (by
    intro u hu
    have zc : CAt 0 Z u := by unfold Z setY; est
    est [(ze u hu).rate_reg])
  let P u := (Z u, m u • du (Z u))
  have p0 : P 0 = S.second.init x := by
    change (_, _) = (_, S.q _)
    rw [Z0, m0, one_smul, e.pivot_edge.q_eq]
  obtain ⟨r, out⟩ := Shot.route_of_explicit (S := S.second) (t := t) S.two P p0 (by
    intro u hu
    have en := ze u hu
    obtain ⟨pos, der⟩ := hm u hu
    refine ⟨good₂ en.ingoing (by rwa [en.den_eq]), ?_⟩
    rw [en.edge_rhs pos]
    simp only [P, zu]
    exact (zd u).prodMk (der.smul_const _))
  refine ⟨⟨S.two, S.fin, ?_, ?_, r⟩, (congrArg Prod.fst out).trans Zt⟩
  · change CAt _ (fun y => (S.pivot y, S.q (S.pivot y))) _
    est [e.pivot_edge.ingoing.q_reg]
  · change CAt _ (fun y => uncY y - S.lo) _
    est

end Edge

/-! #### Outgoing gauge identities -/

/-- Second shot OK (not yet checking rank). -/
structure OutOK (S : Seed) (x : X 4) : Prop where
  neg : ret x < 0
  shoot : S.second.Success S.k x

lemma Edge.outgoing (e : S.Edge x) : S.OutOK x := ⟨e.neg, e.shot₂.1⟩

namespace OutOK
variable (o : S.OutOK x)
include o

lemma ev : ∀ᶠ y in 𝓝 x, S.OutOK y := by
  filter_upwards [ev_ret_neg o.neg, o.shoot.ev] with y hy s using ⟨hy, s⟩

lemma here : S.InOK (S.second.pos x) := o.shoot.endpt.here.1

lemma speed : 0 < S.second.a (S.second.out x) := inv_pos.mpr o.shoot.endpt.here.2

lemma init : S.InOK (S.pivot x) := by
  have i := (o.shoot.route.along 0 left_mem_uIcc).nice.here
  rw [Shot.path_zero] at i
  exact i.1

lemma null : S.second.IsNull (S.second.init x) := o.init.q_null (S.pivot_strip o.neg)

lemma generator : fderiv ℝ S.second.pos x (K x) =
    S.second.a (S.second.out x) • (S.h (S.second.pos x)).inv.mv (S.second.out x).2 := by
  apply o.shoot.generator _ ((S.time₂ o.neg _).trans (dy_K o.neg))
  have hx : ret x < 0 := o.neg
  have hk := S.two
  change fderiv ℝ (fun y => (S.pivot y, S.q (S.pivot y))) x _ = _
  rw [(variation _ x (K x) (by est [o.init.q_reg])).velocity,
    show fderiv ℝ S.pivot x (K x) = 0 from setY_K o.neg, clm_zero]
  rfl

lemma K_bil (v : X 4) : (pullMetric S.second.pos S.h x).bil (K x) v =
    S.second.a (S.second.out x) * (du x ⬝ᵥ v) := by
  rw [pull_bil, o.generator, Mat.bil_smul_left, o.here.metric.isMetric.bil_inv_mv_left,
    o.shoot.momentum (o.ev.mono fun _ h => h.null), smul_eq_mul]
  congr 1
  change S.q (S.pivot x) ⬝ᵥ fderiv ℝ S.pivot x v = _
  rw [q, adjust_pair (show dy (S.pivot x) ⬝ᵥ fderiv ℝ S.pivot x v = 0 from (setY_d o.neg v).1)]
  exact (setY_d o.neg v).2

/-- Second shot preserves y, by choice of speed. -/
lemma y : uncY (S.second.pos x) = uncY x := by
  let Z t := S.second.path (t, S.second.init x)
  let Y t := uncY (Z t).1
  have d (t) (ht : t ∈ uIcc 0 (S.second.time x)) : HasDerivAt Y 1 t := by
    have dZ : HasDerivAt Z (S.second.rhs t (Z t)) t :=
      (o.shoot.route.flows.mono ht).hasDerivAt
    have hn : S.InOK (Z t).1 ∧ 0 < S.den (Z t) := (o.shoot.route.along t ht).nice.here
    refine ((Moves.of_deriv dZ).fst.trans ⟨differentiableAt_uncY hn.1.neg, rfl, ?_⟩).to_deriv
    rw [fderiv_uncY]
    change _ ⬝ᵥ (S.den (Z t))⁻¹ • (S.h (Z t).1).inv.mv (Z t).2 = _
    rw [dotProduct_smul]
    exact inv_mul_cancel₀ hn.2.ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (continuous_const.intervalIntegrable _ _)
  have y0 : Y 0 = S.lo := by
    unfold Y Z
    rw [Shot.path_zero]
    exact setY_y o.neg
  rw [intervalIntegral.integral_const, y0, smul_eq_mul, mul_one, sub_zero] at h
  exact (sub_left_inj.mp h.symm)

lemma y_deriv (v : X 4) : dy (S.second.pos x) ⬝ᵥ fderiv ℝ S.second.pos x v = dy x ⬝ᵥ v := by
  have hx : ret x < 0 := o.neg
  have hx' : ret (S.second.pos x) < 0 := o.here.neg
  have e : (fun z => uncY (S.second.pos z)) =ᶠ[𝓝 x] uncY := o.ev.mono (fun _ => y)
  have hk := S.two
  exact variation_eq e v (by est [o.shoot.reg_pos])

lemma at_pivot (hy : uncY x = S.lo) :
    S.second.pos x = x ∧ fderiv ℝ S.second.pos x (U x) = U x := by
  have ht : S.second.time x = 0 := sub_eq_zero.mpr hy
  refine ⟨(congrArg Prod.fst (Shot.zero ht)).trans (setY_eq o.neg hy), ?_⟩
  rw [o.shoot.split, ht, S.time₂ o.neg, dy_U o.neg, zero_smul, add_zero]
  simp only [Shot.path_zero]
  exact setY_U o.neg hy

end OutOK

/-- Second rank: on edge, momentum detects u component, tangential derivative is id. -/
lemma Edge.det₂ (e : S.Edge x) : (jac S.second.pos x).det ≠ 0 := by
  have o := e.outgoing
  apply det_of_kernel
  intro v hv
  have b := (o.K_bil v).symm
  rw [pull_bil, hv, Mat.bil_zero_right] at b
  have hu := (mul_eq_zero.mp b).resolve_left o.speed.ne'
  have hk := S.two
  have i := tangent_deriv (f := S.second.pos) (g := id) S.lt
    (fun z uz yz => (Edge.shot₂ (x := z) ⟨uz, yz⟩).2)
    e.u e.y (by est [o.shoot.reg_pos]) (by est) hu
  rw [hv, fderiv_id] at i
  exact i.symm

/-! ### Combined map -/

/-- Double-null chart. -/
def F (S : Seed) := S.first.pos ∘ S.second.pos

/-- Both shots and ranks OK. Open, around the edge. Form equations within y strip. -/
structure Ready (S : Seed) (x : X 4) : Prop extends S.OutOK x where
  nonsing : (jac S.second.pos x).det ≠ 0

lemma Edge.ready (e : S.Edge x) : S.Ready x := ⟨e.outgoing, e.det₂⟩

lemma Edge.agree (e : S.Edge x) : S.F x = S.H x := by
  rw [F, Function.comp_apply, e.shot₂.2, e.first_pos]

namespace Ready
variable (r : S.Ready x)
include r

lemma ev : ∀ᶠ y in 𝓝 x, S.Ready y := by
  have hk := S.two
  filter_upwards [r.toOutOK.ev, ev_jac_det (r.shoot.reg_pos.lower (by enat_omega)) r.nonsing]
    with y a b using ⟨a, b⟩

lemma reg : CAt S.k S.F x := by
  unfold F; est [r.shoot.reg_pos, r.here.shoot.reg_pos]

lemma jac_F :
    jac S.F x = (jac S.first.pos (S.second.pos x)).mm (jac S.second.pos x) := by
  have hk := S.two
  exact jac_comp (by est [r.here.shoot.reg_pos]) (by est [r.shoot.reg_pos])

lemma det : (jac S.F x).det ≠ 0 := by
  rw [r.jac_F, Mat.det_mm]
  exact mul_ne_zero r.here.det r.nonsing

lemma pull : pullMetric S.F S.g x = pullMetric S.second.pos S.h x := by
  rw [pullMetric, r.jac_F, Mat.pull_mm]; rfl

lemma grad (hy : S.strip x) {v : X 4}
    (hv : fderiv ℝ S.second.pos x v = U (S.second.pos x)) :
    N x (pullMetric S.F S.g x) = v := by
  have hy' : S.strip (S.second.pos x) := by unfold strip; rwa [r.y]
  refine sharp (r.here.target.isMetric.pull r.det) (fun w => ?_)
  rw [r.pull, pull_bil, hv, r.here.U_bil hy', r.y_deriv]

lemma form (hy : S.strip x) (hl : IsLorentz (S.g (S.F x))) :
    Form x (pullMetric S.F S.g x) := by
  let g := pullMetric S.F S.g x
  let a := S.second.a (S.second.out x)
  have b (v : X 4) : g.bil (L x) v = -a * (du x ⬝ᵥ v) := by
    unfold g
    rw [r.pull, show L x = -K x by simp [K], Mat.bil_neg_left, r.K_bil, neg_mul]
  have hf : f x g = a := by rw [f, b, du_U r.neg, mul_one, neg_neg]
  have lor : IsLorentz g := hl.pull r.det
  refine ⟨r.neg, lor, hf.symm ▸ r.speed, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := surj_of_det r.nonsing (U (S.second.pos x))
    rw [r.grad hy hv, ← r.y_deriv, hv, dy_U r.here.neg]
  · refine dotProduct_eq _ _ (fun v => ?_)
    rw [flat_pair lor.symm, smul_dotProduct, hf]
    exact b v

/-- At y = lo we get `N = U`, mapped to velocity of first shot. -/
lemma pivot_spec (hy : uncY x = S.lo) :
    N x (pullMetric S.F S.g x) = U x ∧ S.InOK x ∧
    S.F x = S.first.pos x ∧
    fderiv ℝ S.F x (U x) = (S.g (S.first.pos x)).inv.mv (S.first.out x).2 := by
  have hs : S.strip x := by unfold strip; rw [hy]; exact left_mem_Icc.mpr S.lt.le
  obtain ⟨he, hd⟩ := r.at_pivot hy
  have i : S.InOK x := he ▸ r.here
  refine ⟨r.grad hs (by rw [hd, he]), i, congrArg S.first.pos he, ?_⟩
  rw [← jac_mv, r.jac_F, Mat.mm_mv, jac_mv S.second.pos, hd, he, jac_mv, i.generator hs]

end Ready

lemma Edge.agree_d (e : S.Edge x) {v : X 4} (hv : du x ⬝ᵥ v = 0) :
    fderiv ℝ S.F x v = fderiv ℝ S.H x v := by
  have hk := S.two
  exact tangent_deriv S.lt (fun _ hu hy => Edge.agree ⟨hu, hy⟩)
    e.u e.y (by est [e.ready.reg]) (by est [e.data.pos]) hv

end Seed

/-! ### Compactness -/

lemma planar_guard {P : X 4 → Prop} {u y : ℝ} (hu : u < 0)
    (h : ∀ z, ret z = u → uncY z = y → ∀ᶠ x in 𝓝 z, P x) :
    ∀ᶠ q in 𝓝 (u, y), ∀ z, ret z = q.1 → uncY z = q.2 → P z := by
  have e := (isCompact_shell 3).eventually_forall_of_forall_eventually
    (P := fun (q : ℝ × ℝ) n => P (projectBasic q.1 q.2 n)) (x₀ := (u, y)) (by
      intro n hn
      exact (near (fun q : (ℝ × ℝ) × X 3 => projectBasic q.1.1 q.1.2 q.2) ((u, y), n)).eventually
        (h _ (ret_projectBasic hu hn) (uncY_projectBasic hu hn)))
  filter_upwards [e, continuousAt_fst.eventually (gt_mem_nhds hu)] with q hq hneg z hz hz'
  have hr : ret z < 0 := hz.trans_lt hneg
  simpa only [← hz, ← hz', projectBasic_self hr] using hq _ (len_dir hr)

end Shoot

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref
