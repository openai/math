module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Comparing incident jets

In solving through the layer, we'll control tag jets of fields in
boosted coordinates. For the incident solve we have two orders of
smallness:

* Comparing either the actual or background solution with a limiting
  model field. Typically error of order r₀ (up to `P`, polynomial
  losses in inverse h); sometimes enough to have qualitative o(1).
* Comparing the actual solution with the background. Errors of
  order ε (again up to `P`).

`Jump` packages the two estimates; preserved by smooth operations
(`Jump.post`) and differentiation (`Jump.fderiv`, or in Cartesian
coordinates `Jump.gradient`). For an operation vanishing to second
order on model data, even get O(ε r₀) comparison between actual
and background field when also using the O(r₀) convergence rate
(`Jump.contact`).

We also record some basic continuity of geometric quantities.

* `NearJet_weyl`: ordinary coordinate jets.
* `MetricJump.curvature` etc: stability of Jump estimates in boosted coordinates,
  for compact geometric quantities with flat metric model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction
open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix
open _root_.Matrix

/-! ## Curvature as function of metric, Γ and ∂Γ -/

namespace KC
open scoped SmoothAt

def riemUp (Γ : T3 4) (d : T4 4) : T4 4 :=
  fun i j k l => d k i l j - d l i k j +
    ∑ a, (Γ i k a * Γ a l j - Γ i l a * Γ a k j)

def ricci (r : T4 4) : Mat 4 4 := of fun j l => ∑ i, r i j i l

def lower (g : Mat 4 4) (r : T4 4) : T4 4 :=
  fun i j k l => ∑ a, g i a * r a j k l

def sch (g R : Mat 4 4) : Mat 4 4 :=
  (1 / 2 : ℝ) • (R - ((∑ i, ∑ j, g⁻¹ i j * R i j) / 6) • g)

def schouten (y : Mat 4 4 × T3 4 × T4 4) :=
  sch y.1 (ricci (riemUp y.2.1 y.2.2))

def weyl (y : Mat 4 4 × T3 4 × T4 4) :=
  lower y.1 (riemUp y.2.1 y.2.2) - kulkarni y.1 (schouten y)

lemma christ_eq (G : Rep) (y : V 4) :
    Coord.christ G y = Coord.christAlg (G y, grad G y) := rfl

lemma schouten_eq (G : Rep) (y : V 4) :
    Coord.schouten G y =
      schouten (G y, Coord.christ G y, grad (Coord.christ G) y) := rfl

lemma weyl_eq (G : Rep) (y : V 4) :
    Coord.weyl G y =
      weyl (G y, Coord.christ G y, grad (Coord.christ G) y) := rfl

variable {y : Mat 4 4 × T3 4 × T4 4} {n : ℕ∞ω}

private lemma cd_riem :
    ContDiffAt ℝ n (fun z => riemUp z.2.1 z.2.2) y := by
  unfold riemUp
  smooth_at

lemma cd_schouten (hd : y.1.det ≠ 0) : ContDiffAt ℝ n schouten y := by
  have h := cd_riem (n := n) (y := y)
  have hr : ContDiffAt ℝ n (fun z => ricci (riemUp z.2.1 z.2.2)) y := by
    unfold ricci
    smooth_at
  unfold schouten sch
  smooth_at
  exact hd

lemma cd_weyl (hd : y.1.det ≠ 0) : ContDiffAt ℝ n weyl y := by
  have h := cd_riem (n := n) (y := y)
  have hs := cd_schouten (n := n) hd
  unfold weyl lower kulkarni
  smooth_at

lemma christ_zero (g : Mat 4 4) : Coord.christAlg (g, 0) = 0 := by
  funext i j k
  simp [Coord.christAlg]

private lemma riemUp_zero : riemUp 0 0 = 0 := by
  funext i j k l
  simp [riemUp]

lemma schouten_zero (g : Mat 4 4) : schouten (g, 0, 0) = 0 := by
  have hr : ricci 0 = 0 := by ext; simp [ricci]
  simp [schouten, riemUp_zero, hr, sch]

lemma weyl_zero (g : Mat 4 4) : weyl (g, 0, 0) = 0 := by
  rw [weyl, schouten_zero]
  funext i j k l
  simp [riemUp_zero, lower, kulkarni]

end KC

variable {k j : ℕ}

lemma NearJet_christ {G : Hy Rep} {G₀ : Rep} {x : Hy (V 4)} {x₀ : V 4}
    (h : NearJet (k+1) G G₀ x x₀) (hd : (G₀ x₀).det ≠ 0) :
    NearJet k (Coord.christ G) (Coord.christ G₀) x x₀ := by
  refine ((h.of_le (Nat.le_succ _)).prodMk (h.grad le_rfl)).post (g := Coord.christAlg) ?_
  exact Coord.contDiffAt_christAlg hd

lemma NearJet_weyl {G : Hy Rep} {G₀ : Rep} {x : Hy (V 4)} {x₀ : V 4}
    (h : NearJet (k+2) G G₀ x x₀) (hd : (G₀ x₀).det ≠ 0) :
    NearJet k (Coord.weyl G) (Coord.weyl G₀) x x₀ := by
  have hc := NearJet_christ (k := k+1) h hd
  have hr := (hc.of_le (Nat.le_succ _)).prodMk (hc.grad le_rfl)
  refine ((h.of_le (Nat.le_add_right ..)).prodMk hr).post (g := KC.weyl) ?_
  exact KC.cd_weyl hd

variable [Request] [Design] [Scene]

attribute [local price_def] r0 eps

lemma eps_lt [Sparse] : eps ≺[P] 1 :=
  fun he => tiny_eps (he.mono (le_r0.trans le_M))

lemma sqrt_eps_le [Sparse] : √eps ≲[P] r0 := by price []

lemma eps_le [Sparse] : eps ≲[P] r0 := by price []

/-! ## Double estimate -/

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Both jets converge to a model jet. Left minus right is O(ε) up to polynomial losses.
If fast: rate of convergence O(r₀), again up to losses. -/
structure Jump (fast : Bool) (k : ℕ) (f g : Hy (E → F)) (model : E → F)
    (x : Hy E) (x₀ : E) : Prop where
  left : NearJet k f model x x₀
  right : NearJet k g model x x₀
  diff : JetAt P k eps (fun y => f y - g y) x
  rate (h : fast = true) : JetAt P k r0 (fun y => g y - model y) x

namespace Jump
open Ultra.NearJet.Extensions
variable {fast : Bool}
variable {f g : Hy (E → F)} {m₀ : E → F} {x : Hy E} {x₀ : E}

lemma pair (h : Jump fast k f g m₀ x x₀) : PairAt P k eps f g x x :=
  .mk_same (jet_of_near h.left) (jet_of_near h.right) h.diff

lemma convergence (h : Jump fast k f g m₀ x x₀) (hr : fast = true) :
    PairAt P k r0 g m₀ x x :=
  .mk_same (jet_of_near h.right) (jet_of_near (h.right.cd₀.nearJet h.right.point)) (h.rate hr)

lemma of_le (h : Jump fast k f g m₀ x x₀) (hj : j ≤ k) :
    Jump fast j f g m₀ x x₀ :=
  ⟨h.left.of_le hj, h.right.of_le hj, h.diff.of_le (.of_forall hj),
    fun hr => (h.rate hr).of_le (.of_forall hj)⟩

lemma congr (h : Jump fast k f g m₀ x x₀)
    {f' g' : Hy (E → F)} {m' : E → F}
    (hf : Ev (f =ᶠ[𝓝 x] f')) (hg : Ev (g =ᶠ[𝓝 x] g')) (hm : m₀ =ᶠ[𝓝 x₀] m') :
    Jump fast k f' g' m' x x₀ where
  left := h.left.congr hf hm
  right := h.right.congr hg hm
  diff := h.diff.congr ((hf.and hg).mono (fun hh => hh.1.symm.sub hh.2.symm))
  rate hr := (h.rate hr).congr ((hg.and (h.right.point.ev hm.eventuallyEq_nhds)).mono
    (fun hh => hh.1.symm.sub hh.2.symm))

lemma remodel (h : Jump fast k f g m₀ x x₀) {m' : E → F} (hm : m₀ =ᶠ[𝓝 x₀] m') :
    Jump fast k f g m' x x₀ :=
  h.congr (.of_forall .rfl) (.of_forall .rfl) hm

lemma of_right [Sparse]
    (hg : NearJet k g m₀ x x₀)
    (hd : JetAt P k eps (fun y => f y - g y) x) :
    Jump false k f g m₀ x x₀ :=
  ⟨near_of_diff hg hd eps_lt, hg, hd, by simp⟩

lemma of_rate [Sparse]
    (hx : Near (𝓝 x₀) x) (hm : ContDiffAt ℝ k m₀ x₀)
    (hr : JetAt P k r0 (fun y => g y - m₀ y) x)
    (hd : JetAt P k eps (fun y => f y - g y) x) :
    Jump fast k f g m₀ x x₀ := by
  have hg := near_of_diff (hm.nearJet hx) hr tiny_r0
  exact ⟨near_of_diff hg hd eps_lt, hg, hd, fun _ => hr⟩

lemma refl (h : NearJet k g m₀ x x₀) : Jump false k g g m₀ x x₀ :=
  ⟨h, h, by simp only [sub_self]; exact .zero, by simp⟩

lemma std (hm : ContDiffAt ℝ k m₀ x₀) (hx : Near (𝓝 x₀) x) :
    Jump fast k m₀ m₀ m₀ x x₀ where
  left := hm.nearJet hx
  right := hm.nearJet hx
  diff := by simp only [sub_self]; exact .zero
  rate _ := by simp only [sub_self]; exact .zero

protected lemma id (hx : Near (𝓝 x₀) x) :
    Jump fast k (fun y => y) (fun y => y) (fun y => y) x x₀ :=
  std contDiffAt_id hx

lemma fixed (c : F) (hx : Near (𝓝 x₀) x) :
    Jump fast k (fun _ => c) (fun _ => c) (fun _ => c) x x₀ :=
  std contDiffAt_const hx

lemma prodMk {f' g' : Hy (E → G)} {m' : E → G}
    (h : Jump fast k f g m₀ x x₀) (h' : Jump fast k f' g' m' x x₀) :
    Jump fast k (fun y => (f y, f' y)) (fun y => (g y, g' y))
      (fun y => (m₀ y, m' y)) x x₀ where
  left := h.left.prodMk h'.left
  right := h.right.prodMk h'.right
  diff := h.diff.prodMk h'.diff
  rate hr := (h.rate hr).prodMk (h'.rate hr)

lemma post (h : Jump fast k f g m₀ x x₀)
    {q : F → G} (hq : ContDiffAt ℝ (k+1) q (m₀ x₀)) :
    Jump fast k (fun y => q (f y)) (fun y => q (g y)) (fun y => q (m₀ y)) x x₀ where
  left := h.left.post (hq.of_le (self_le_add_right ..))
  right := h.right.post (hq.of_le (self_le_add_right ..))
  diff := (h.pair.comp_left (.of_near hq h.left.near h.right.near h.pair.val)).sub_jet
  rate hr := ((h.convergence hr).comp_left (.of_near hq h.right.near
    (h.right.cd₀.nearJet h.right.point).near (h.convergence hr).val)).sub_jet

lemma sub {f' g' : Hy (E → F)} {m' : E → F}
    (h : Jump fast k f g m₀ x x₀) (h' : Jump fast k f' g' m' x x₀) :
    Jump fast k (fun y => f y - f' y) (fun y => g y - g' y) (fun y => m₀ y - m' y) x x₀ :=
  (h.prodMk h').post (contDiffAt_fst.sub contDiffAt_snd)

protected lemma fderiv (h : Jump fast k f g m₀ x x₀) (hj : j+1 ≤ k) :
    Jump fast j (fderiv ℝ f) (fderiv ℝ g) (fderiv ℝ m₀) x x₀ where
  left := h.left.fderiv_right hj
  right := h.right.fderiv_right hj
  diff := (h.pair.of_le hj).fderiv.sub_jet
  rate hr := ((h.convergence hr).of_le hj).fderiv.sub_jet

lemma clm_comp {f g : Hy (E → G →L[ℝ] H)} {m₀ : E → G →L[ℝ] H}
    {f' g' : Hy (E → F →L[ℝ] G)} {m' : E → F →L[ℝ] G}
    (h : Jump fast k f g m₀ x x₀) (h' : Jump fast k f' g' m' x x₀) :
    Jump fast k (fun y => (f y).comp (f' y)) (fun y => (g y).comp (g' y))
      (fun y => (m₀ y).comp (m' y)) x x₀ :=
  (h.prodMk h').post (contDiffAt_fst.clm_comp contDiffAt_snd)

/-- If an operator has vanishing differential on the model, then
actual-minus-background is smaller still for the output. -/
lemma contact [Sparse] [FiniteDimensional ℝ F] [CompleteSpace G]
    (h : Jump true k f g m₀ x x₀) {q : F → G}
    (hq : ContDiffAt ℝ (k+2) q (m₀ x₀))
    (hv : ∀ᶠ y in 𝓝 x₀, fderiv ℝ q (m₀ y) = 0) :
    JetAt P k (r0 * eps) (fun y => q (f y) - q (g y)) x := by
  have hs (n : ℕ) : (n : ℕ∞ω) ≠ ∞ := by simp
  obtain ⟨d, hd, hdq⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hq.eventually (by simpa using hs (k+2)))
  obtain ⟨S, hs, he, he'⟩ := PDE.exists_secant (k+1)
    (isCompact_closedBall (m₀ x₀) d) (f := q) (fun z hz => by rw [Nat.cast_add, Nat.cast_one]; exact hdq hz)
  rw [Nat.cast_add, Nat.cast_one] at hs
  have hc := h.convergence rfl
  have hr := ((h.pair.mono eps_le).trans hc).prodMk hc
  have hm := h.right.cd₀.nearJet h.right.point
  have hs' := (hr.comp_left (.of_near hs.contDiffAt
    (h.left.prodMk h.right).near (hm.prodMk hm).near hr.val)).sub_jet
  refine (hs'.clm_apply h.diff (.const _)).congr ?_
  have hn : ∀ᶠ z in 𝓝 (m₀ x₀), ∀ᶠ w in 𝓝 z, w ∈ Metric.closedBall (m₀ x₀) d :=
    eventually_eventually_nhds.mpr (Metric.closedBall_mem_nhds (m₀ x₀) hd)
  filter_upwards [h.left.cd, h.right.cd, hm.cd,
    h.left.near.ev hn, h.right.near.ev hn, hm.near.ev hn, h.left.point.ev (hv.eventually_nhds)]
    with i hf hg hm hf' hg' hm' hv
  filter_upwards [hf.continuousAt.eventually hf', hg.continuousAt.eventually hg',
    hm.continuousAt.eventually hm', hv] with y hf hg hm hy
  rw [he _ hf _ hg, he' _ hm, hy, sub_zero]

end Jump

omit [Request] [Design] [Scene] in
/-- Differential vanishes if the map is constant on both slices.
Useful with `Jump.contact`. -/
lemma contact_of_slices {q : F × G → H} {a : F} {b : G}
    (hq : DifferentiableAt ℝ q (a,b))
    (h1 : ∀ a', q (a',b) = 0) (h2 : ∀ b', q (a,b') = 0) :
    fderiv ℝ q (a,b) = 0 := by
  have hi := hq.hasFDerivAt.comp (f := fun x => (x,b)) a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const ..))
  have hj := hq.hasFDerivAt.comp (f := fun x => (a,x)) b ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id b))
  have hi' := hi.unique ((hasFDerivAt_const (0:H) a).congr_of_eventuallyEq (Eventually.of_forall h1))
  have hj' := hj.unique ((hasFDerivAt_const (0:H) b).congr_of_eventuallyEq (Eventually.of_forall h2))
  apply ContinuousLinearMap.ext
  rintro ⟨s,t⟩
  have hs : fderiv ℝ q (a,b) (s, 0) = 0 := DFunLike.congr_fun hi' s
  have ht : fderiv ℝ q (a,b) (0, t) = 0 := DFunLike.congr_fun hj' t
  rw [show (s,t) = (s,0) + (0,t) by simp, map_add, hs, ht, zero_add]
  rfl

/-! ## Through incident boost -/

variable {kplan : ℕ} {L : Plan} {fast : Bool} {x : Hy (V 4)} {x₀ : V 4}

/-- Regime for comparing jets in the incident coordinates. -/
abbrev Home (L : Plan) (x : Hy (V 4)) (x₀ : V 4) :=
  L.first.Here √eps x x₀

variable [Sparse]

lemma home (ho : L.Ok kplan)
    (hx : Near (𝓝 x₀) x) (hp : 0 < radius x₀) :
    Home L x x₀ :=
  ⟨(zero_lt_one.trans ho.C).ne', near_sq_eps, .of_forall ho.reg_inc.ang, hx, hp⟩

lemma ExteriorTag.home (ht : ExteriorTag x x₀) (ho : L.Ok kplan) :
    Home L x x₀ :=
  Layer.home ho ht.near ht.pos₀

lemma jump_alpha (hx : Near (𝓝 x₀) x) :
    Jump fast k (fun _ => √eps) (fun _ => √eps) (fun _ => 0) x x₀ := by
  refine .of_rate hx contDiffAt_const ?_ ?_
  · simp only [sub_zero]
    exact .const (by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using sqrt_eps_le)
  · simp only [sub_self]
    exact .zero

lemma jump_push (hx : Home L x x₀) :
    Jump fast k (L.first.pushCLM √eps) (L.first.pushCLM √eps) (L.first.pushCLM 0) x x₀ :=
  ((jump_alpha hx.near).prodMk (.id hx.near)).post
    (L.first.cd_pushCLM hx.radius_pos _)

namespace Jump
variable {f g : Hy (V 4 → F)} {m₀ : V 4 → F}

lemma through_fderiv (h : Jump fast k (L.inc.atTag f) (L.inc.atTag g) m₀ x x₀)
    (hx : Home L x x₀) (hj : j+1 ≤ k) :
    Jump fast j (L.inc.atTag (fderiv ℝ f)) (L.inc.atTag (fderiv ℝ g))
      (L.first.edgeFDeriv m₀) x x₀ := by
  refine ((h.fderiv hj).clm_comp (jump_push hx)).congr ?_ ?_ .rfl
  · have hk : (1 : ℕ∞ω) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact (hx.derivative (f := f) (h.left.cd.mono (fun ha => ha.of_le hk))).mono
      (fun he => he.symm)
  · have hk : (1 : ℕ∞ω) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact (hx.derivative (f := g) (h.right.cd.mono (fun ha => ha.of_le hk))).mono
      (fun he => he.symm)

lemma gradient (h : Jump fast k (L.inc.atTag f) (L.inc.atTag g) m₀ x x₀)
    (hx : Home L x x₀) (hj : j+1 ≤ k) :
    Jump fast j (L.inc.atTag (grad f)) (L.inc.atTag (grad g))
      (L.first.edgeParts m₀) x x₀ := by
  refine (h.through_fderiv hx hj).post
    (q := fun A i => A (Pi.single i 1)) ?_
  exact contDiffAt_pi.mpr fun _ => contDiffAt_id.clm_apply contDiffAt_const

lemma gradient_fixed {u : F}
    (h : Jump fast k (L.inc.atTag f) (L.inc.atTag g) (fun _ => u) x x₀)
    (hx : Home L x x₀) (hj : j+1 ≤ k) :
    Jump fast j (L.inc.atTag (grad f)) (L.inc.atTag (grad g)) (fun _ => 0) x x₀ := by
  refine (h.gradient hx hj).remodel (Eventually.of_forall fun y => funext fun i => ?_)
  rw [Rig.edgeParts, Rig.edgeFDeriv_apply, fderiv_const_apply]; rfl

end Jump

/-- Comparing metrics in the incident boost. -/
abbrev MetricJump (L : Plan) (fast : Bool) (k : ℕ) (A B : Hy Rep) (x : Hy (V 4)) (x₀ : V 4) :=
  Jump fast k (L.inc.atTag A) (L.inc.atTag B) (fun _ => eta 4) x x₀

omit [Request] [Design] [Scene] [Sparse] in
lemma eta_det_ne : (eta 4).det ≠ 0 := (lorentz_eta 4).det_ne

omit [Sparse] in
lemma Jump.inv_eta {f g : Hy (E → Mat 4 4)} {x : Hy E} {x₀ : E}
    (h : Jump fast k f g (fun _ => eta 4) x x₀) :
    Jump fast k (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) (fun _ => eta 4) x x₀ :=
  (h.post (contDiffAt_id.matrix_inv eta_det_ne)).remodel
    (Eventually.of_forall (fun _ => SmoothBranching.inv_eta 4))

namespace MetricJump
variable {A B : Hy Rep}
variable (h : MetricJump L fast k A B x x₀) (hx : Home L x x₀)
include h hx

lemma christ (hj : j+1 ≤ k) :
    Jump fast j (L.inc.atTag (Coord.christ A)) (L.inc.atTag (Coord.christ B))
      (fun _ => 0) x x₀ := by
  refine (((h.of_le (show j ≤ k by omega)).prodMk (h.gradient_fixed hx hj)).post
    (q := Coord.christAlg) ?_).remodel ?_
  · exact Coord.contDiffAt_christAlg eta_det_ne
  · exact Eventually.of_forall (fun _ => KC.christ_zero _)

lemma curvature (hj : j+2 ≤ k) :
    Jump fast j (L.inc.atTag (Coord.schouten A)) (L.inc.atTag (Coord.schouten B))
      (fun _ => 0) x x₀ ∧
    Jump fast j (L.inc.atTag (Coord.weyl A)) (L.inc.atTag (Coord.weyl B))
      (fun _ => 0) x x₀ := by
  have hc := h.christ hx (j := j+1) hj
  have hr := (h.of_le (show j ≤ k by omega)).prodMk
    ((hc.of_le (Nat.le_succ j)).prodMk (hc.gradient_fixed hx le_rfl))
  constructor
  · refine (hr.post (q := KC.schouten) ?_).remodel ?_
    · exact KC.cd_schouten eta_det_ne
    · exact Eventually.of_forall (fun _ => KC.schouten_zero _)
  · refine (hr.post (q := KC.weyl) ?_).remodel ?_
    · exact KC.cd_weyl eta_det_ne
    · exact Eventually.of_forall (fun _ => KC.weyl_zero _)

end MetricJump

lemma Plan.IncEstimate.metricJump {B : Hy Rep} (hb : L.IncEstimate B)
    (ht : IncidentTag x x₀) {A : Hy Rep}
    (hd : JetAt P k eps (L.inc.atTag fun q => A q - B q) x) :
    MetricJump L fast k A B x x₀ :=
  Jump.of_rate ht.near contDiffAt_const (hb _ _ ht _) hd

lemma Plan.IncEstimate.weyl {B : Hy Rep} (hb : L.IncEstimate B)
    (ho : L.Ok kplan) (ht : IncidentTag x x₀) :
    AllJetAt P r0 (L.inc.atTag (Coord.weyl B)) x := by
  intro j
  have h : MetricJump L true (j+2) B B x x₀ :=
    hb.metricJump ht (by unfold Boost.atTag; simp only [sub_self]; exact .zero)
  simpa only [sub_zero] using (h.curvature (ht.home ho) (j := j) le_rfl).2.rate rfl

namespace Boost
section
omit [Request] [Design] [Scene] [Sparse]
variable {b : Boost} {t : V 4} {n : ℕ∞ω}

/-- Source tag for Cartesian coordinates in the boost. -/
def Site (b : Boost) (t : V 4) := b.rig.Source b.α t

namespace Site
variable (h : b.Site t)
include h

lemma source : b.rig.Source b.α t := h
lemma cd_omega : ContDiffAt ℝ n b.Ω (b.cast t) := b.rig.cd_D h.source.target.pos
lemma cd_cast : ContDiffAt ℝ n b.cast t := b.rig.cd_cast h.source.pos
lemma continuous : ContinuousAt b.cast t := (h.cd_cast (n := 0)).continuousAt
lemma omega : b.Ω (b.cast t) = depth t := h.source.D_cast

lemma eventually : ∀ᶠ y in 𝓝 t, b.Site y := h.source.eventually

lemma omega_germ : b.atTag b.Ω =ᶠ[𝓝 t] depth :=
  h.eventually.mono (fun _ hy => hy.omega)

lemma omega_pos (hd : 0 < depth t) : ∀ᶠ q in 𝓝 (b.cast t), 0 < b.Ω q :=
  (h.cd_omega (n := 0)).continuousAt.eventually (lt_mem_nhds (h.omega.symm ▸ hd))

lemma map_nhds : map b.cast (𝓝 t) = 𝓝 (b.cast t) := h.source.map_nhds

lemma cast_iff {p : V 4 → Prop} :
    (∀ᶠ q in 𝓝 (b.cast t), p q) ↔ (∀ᶠ y in 𝓝 t, p (b.cast y)) := by
  rw [← h.map_nhds, eventually_map]

end Site
end
end Boost

omit [Sparse] in
lemma Home.site (hx : Home L x x₀) : Ev (L.inc.Site x) := hx.source

omit [Sparse] in
lemma Home.jump_omega (hx : Home L x x₀) :
    Jump fast k (L.inc.atTag L.inc.Ω) (L.inc.atTag L.inc.Ω) depth x x₀ := by
  have he : Ev (depth =ᶠ[𝓝 x] (L.inc.atTag L.inc.Ω)) :=
    hx.site.mono (fun hs => hs.omega_germ.symm)
  exact (Jump.std (cd_depth hx.radius_pos) hx.near).congr he he .rfl

lemma Plan.Divides.eq {B : Hy Rep} {D : Hy (V 4 → T4 4)} (h : L.Divides B D)
    (ho : L.Ok kplan) (ht : IncidentTag x x₀) (hd : Ev (0 < depth x)) :
    Ev (D =ᶠ[𝓝 (L.inc.cast x)] (L.inc.divided B)) := by
  filter_upwards [h.divides _ _ ht, (ht.home ho).site, hd] with i h hs hd
  filter_upwards [h, hs.omega_pos hd] with y hy hp using hy.2 hp

lemma Plan.IncRef.divided {B : Hy Rep} (hb : L.IncRef B)
    (ho : L.Ok kplan) (ht : IncidentTag x x₀) (hd : Ev (0 < depth x)) :
    AllJetAt P r0 (L.inc.atTag (L.inc.divided B)) x := by
  obtain ⟨D, hD⟩ := hb.divisor
  intro j
  refine (hD.jets _ _ ht j).congr ?_
  filter_upwards [hD.eq ho ht hd, (ht.home ho).site] with i he hs
  exact he.symm.comp_tendsto hs.continuous

lemma Plan.Tracks.jump_divided {A B : Hy Rep} {s : Bool} (h : L.Tracks s k B A x)
    (hb : L.IncRef B) (ho : L.Ok kplan) (ht : IncidentTag x x₀) (hd : Ev (0 < depth x)) :
    Jump fast k (L.inc.atTag (L.inc.divided A)) (L.inc.atTag (L.inc.divided B))
      (fun _ => 0) x x₀ :=
  Jump.of_rate ht.near contDiffAt_const
    (by simpa only [sub_zero] using hb.divided ho ht hd k)
    (h.curvature hd)

/-- Away from zero limiting depth: get the divided estimate from the
metric estimate two orders higher. Used only on the leg side. -/
lemma MetricJump.divided {A B : Hy Rep}
    (h : MetricJump L fast k A B x x₀) (hx : Home L x x₀)
    (hj : j+2 ≤ k) (hd : depth x₀ ≠ 0) :
    Jump fast j (L.inc.atTag (L.inc.divided A)) (L.inc.atTag (L.inc.divided B))
      (fun _ => 0) x x₀ := by
  refine ((Home.jump_omega hx |>.prodMk (h.curvature hx hj).2).post
    (q := fun z => z.1⁻¹ • z.2) ((contDiffAt_fst.inv hd).smul contDiffAt_snd)).remodel ?_
  exact Eventually.of_forall (fun _ => smul_zero _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
