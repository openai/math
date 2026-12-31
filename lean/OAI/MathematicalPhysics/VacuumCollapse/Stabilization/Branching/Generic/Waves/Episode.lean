module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Model
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Suppress
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Rhythm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

open scoped Names

open_stabilization_methods

/-!
# Reduction to the leading-error episode

Cd3, Cf, Xp. Reduce the comparison API (`CompareAPI`) to
three tests on the leading discrepancy:

* wave equation has tiny residual,
* slot equation has tiny residual,
* high remainder alias, via playback.

See `Episode`, `Episode.capture`, `Resolution` and
`compareOfResolution`. In the ensuing tests we needn't
worry about echo, lower-order induction, suppression,
or lifetime; we can work with a single episode.

Parts:

1. Geometry, suppression regions, aliasing criterion.
2. Episodes and their jet scores.
3. The reduction.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar

/-!
# Geometry and the suppression regions

Cd3, Xp. We work over a fixed suitable station (`Grid`).
Use an outer mold cap (beyond the horizon, including the red
curve). The sensors are on oases within this region where
ordinary smooth calculations apply at the base.

Here we verify the region, lifetime and regularity conditions
for suppression. We can patch discrepancy fields off a slightly
smaller region. Also verify an aliasing criterion based on a
comparison simply in value.
-/

section
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Wedge SmoothBranching.Wedge
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open scoped WaveFast

variable {θ : Turf} {s : Show θ} {M : Mold}

structure Grid [Cusp.Engine] [Gear.Climate] [Tracks] (s : Show θ) (M : Mold) : Prop
    extends Vocal s s.toTake M where
  ready : s.Ready
  cable : ∀ x ∈ s.setup.locus, s.ref.h.gap x < 0
  spool : Page.Built θ s.tape

namespace Grid

variable [Cusp.Engine] [Gear.Climate] [Tracks]
variable (h : Grid s M)
include h

lemma clear : Life.Clear s.toTake :=
  ⟨h.base_on.toBasic, ev_const.mp h.off⟩

lemma pos : 0 < s.P := h.base_on.pos

lemma sensors : s.scene.sensors ⊆ s.setup.locus := by
  rw [h.base_on.shrink, Ha.Setup.shrink_sensors]
  exact s.setup.sensors_subset

lemma shape : Ha.Shape ⊤ s.scene := by
  rw [h.base_on.shrink]
  exact h.base_on.studio.setup.shape

lemma listens : Ha.Listens s.setup.span s.slab :=
  h.base_on.studio.periodic.listens

variable {k : ℝ} {x : V 4}

/-! ## Oases -/

lemma tip_cap (hk : -2 ≤ k) (t : ℝ) : s.tip.tip t ∈ M.cap k :=
  (Test.tip_inside h.built t).trans_le hk

lemma cable_cap (hk : -2 ≤ k) : s.setup.locus ⊆ M.cap k :=
  let ⟨_, p, e⟩ := h.built.margin
  fun x hx => (e x ((h.cable x hx).trans p).le).trans_le hk

lemma not_tip (hx : x ∈ s.setup.locus) : x ≠ s.tip.tip (x 0) := by
  intro e
  have b := (h.base_on.foot (x 0) trivial _ ⟨0,
    Metric.mem_closedBall_self h.base_on.reg.pos.le, rfl⟩).2.1
  exact b (show s.tip.tip (x 0) ∈ s.setup.locus by rwa [← e])

lemma bright (hx : x ∈ s.setup.locus) : Test.Bright s.toTake M x :=
  ⟨h.cable_cap (by norm_num) hx, h.not_tip hx⟩

lemma oasis (hx : x ∈ s.setup.locus) : x ∈ M.D s.view 2 2 := by
  have hd : s.ref.view.coord x ≠ 0 := by
    intro e
    have a := (h.built.ok.aligned.good (x 0)).ok.X_inv (sp x)
    change (s.ref.s _).X (s.ref.view.coord x) = sp x at a
    rw [e] at a
    exact h.not_tip hx (by change x = tx _ ((s.ref.s _).X 0); rw [a, tx_sp])
  exact M.D_subset h.built.core_valid.weights (by norm_num) (by norm_num)
    (h.built.covers x (h.cable x hx).le hd)

/-! ## Outer region -/

lemma ki (hx : M.f x ≤ 2) : sp x ∈ Ha.ki :=
  (h.built.inside x hx).le

lemma chamber (hx : M.f x ≤ 2) : x ∈ s.ref.chamber :=
  ⟨rad_nonneg _, h.ki hx⟩

lemma le (hx : x ∈ closure (M.cap k)) : M.f x ≤ k :=
  closure_minimal (fun _ hy => (show M.f _ < k from hy).le)
    (isClosed_le h.built.smooth.continuous continuous_const) hx

lemma compact {T : Set ℝ} (hc : IsCompact T) (hk : k ≤ 2) :
    IsCompact {x | M.f x ≤ k ∧ x 0 ∈ T} :=
  ((hc.prod (isCompact_rad_le (n := 3) s.ref.R)).image (txCLE 3).continuous).of_isClosed_subset
    ((isClosed_le h.built.smooth.continuous continuous_const).inter
      (hc.isClosed.preimage (continuous_apply (0 : Fin 4))))
    (fun x hx => ⟨(x 0, sp x), ⟨hx.2, h.ki (hx.1.trans hk)⟩, tx_sp _⟩)

lemma open_cap (k) : IsOpen (M.cap k) :=
  isOpen_lt h.built.smooth.continuous continuous_const

lemma periodic (n : ℤ) : Function.Periodic M.f (tx (n * s.P) 0) := by
  have e : tx (n*s.P) 0 = n • tx s.ref.P (0 : V 3) := by
    simpa only [smul_zero, Int.cast_smul_eq_zsmul] using! tx_smul s.P (0 : V 3) n
  exact e.symm ▸ h.built.periodic.zsmul n

lemma buffer {u} (hu : u ≤ 2) (hk : u < k) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, M.f x ≤ u → Metric.ball x d ⊆ M.cap k := by
  obtain ⟨d, p, e⟩ := (h.compact (T := s.slab) isCompact_Icc hu).exists_thickening_subset_open
    (h.open_cap k) (fun _ hx => hx.1.trans_lt hk)
  refine ⟨d, p, ?_⟩
  intro x hx y hy
  obtain ⟨n, t⟩ := (existsUnique_sub_zsmul_mem_Ico h.pos (x 0) 0).exists
  change M.f y < k
  rw [← (h.periodic n).sub_eq y]
  apply e
  refine Metric.mem_thickening_iff.mpr ⟨x - tx (n*s.P) 0,
    ⟨((h.periodic n).sub_eq x).trans_le hx,
     Ico_subset_Icc_self (by simpa [zsmul_eq_mul] using t)⟩, ?_⟩
  rw [dist_sub_right]; exact hy

lemma approx {x : Hy (V 4)} (hx : Ev (x ∈ s.ref.chamber)) :
    Approx s.ref s.I x := by
  refine ⟨little_one_iff.mp ?_, .of_forall (EAlg.Reduced.decode_sym _)⟩
  intro c p
  filter_upwards [hx] with i hx
  have e : s.ref.g x = s.I x := h.west hx.2
  rw [e, sub_self, norm_zero, abs_zero, abs_one, mul_one]
  exact p.le

lemma ward [MoldAPI] (hk : |k| ≤ 2) :
    ∃ ε, Life.Ward s.toTake ε (M.cap k) univ := by
  obtain ⟨ε, p, fit⟩ := h.built.fit
  have c {x} (hx : x ∈ closure (M.cap k)) : x ∈ s.ref.chamber :=
    h.chamber ((h.le hx).trans (abs_le.mp hk).2)
  exact ⟨ε, {
    pos := p
    roomy := fit.roomy_cap hk
    inside := fun _ hx _ => c hx
    step := fun _ hx _ => ev_const.mp (h.built.step_cap (.of_forall hk)
      (.of_forall hx) (fun _ => h.approx (.of_forall (c hx))))
    hears := fun _ hx _ =>
      subset_closure (h.cable_cap (abs_le.mp hk).1 (s.setup.sensors_subset hx))
    sees := fun _ _ => subset_closure (h.tip_cap (abs_le.mp hk).1 _)
  }⟩

lemma life [MoldAPI] (hk : -2 ≤ k) :
    ∃ n, 0 < n ∧ Life.Catch s.toTake (Life.shore (M.cap k) 0) n := by
  obtain ⟨δ, p, m⟩ := h.built.margin
  obtain ⟨T, _, _, e⟩ := h.built.ok.lifetime (U := s.ref.chamber) p (.of_forall fun a => a)
    (fun _ hx => h.approx hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (T / s.P) 0)
  refine ⟨n, by exact_mod_cast (max_lt_iff.mp hn).2, ?_⟩
  intro x y hx hy c
  rcases lt_or_ge (s.ref.h.gap x) δ with lo | hi
  · show tx 0 (sp x) ∈ closure (M.cap k)
    rw [← hx, tx_sp]
    exact subset_closure ((m x lo.le).trans_le hk)
  · have b := ((ev_const.mp e) x y hi c).2
    rw [hx, hy, sub_zero] at b
    exact (b.not_gt ((div_lt_iff₀ h.pos).mp (max_lt_iff.mp hn).1)).elim

lemma same (k) : Life.shore (M.cap k) 0 ⊆ Life.shore (M.cap k) s.P := by
  have f : MapsTo (· + tx s.P 0) (M.cap k) (M.cap k) := fun x hx =>
    (h.built.periodic x).trans_lt hx
  intro x hx
  simpa [Life.shore, ← tx_add] using f.closure (continuous_id.add continuous_const)
    (show tx 0 x ∈ closure _ from hx)

lemma good (hx : x ∈ s.scene.sensors) : EAlg.Reduced.Good (s.u.uncurry x) :=
  Test.good_here h.toVocal (h.cable_cap (by norm_num) (h.sensors hx))

lemma listen (T) : Ha.orthodox.ListenOK s.scene s.u (s.scene.region T) where
  one _ _ := (h.base_on.smooth.of_le (by unfold Turf.xt; upar at h.valid.tower)).at trivial
  cd x hx := by
    rw [Ground.uncurry_j1]
    exact EAlg.Reduced.C_cd contDiffAt_id (h.good hx.1)

lemma linF (v : Field) : s.linF true v = s.scene.dF s.u v := by
  simp [Take.linF, Take.dF, h.clear.off]

lemma add {u v : Field} (hu : u.Class 2 s.slab) (hv : v.Class 2 s.slab) :
    EqOn (s.linF true (u + v)) (s.linF true u + s.linF true v) s.slab := by
  simp only [h.linF]
  exact ((h.listen s.slab).feed (h.shape.of_le le_top).smooth).deval_add
    h.shape h.listens hu hv

lemma range [MoldAPI] (hk : |k| ≤ 2) : Suppress.Arena s.toTake (M.cap k) where
  clear := h.clear
  ready := h.ready
  ward := h.ward hk
  life := h.life (abs_le.mp hk).1
  same := h.same k
  inside t y hx := by
    have x := h.ki ((h.le (show tx t y ∈ closure (M.cap k) from hx)).trans (abs_le.mp hk).2)
    simpa using x
  add := h.add
  open_set := h.open_cap k
  again x hx n := ((h.periodic n).sub_eq x).trans_lt hx

lemma run [MoldAPI] : Suppress.Run s.toTake M where
  path hk := h.range (by rw [abs_of_pos hk.1]; exact hk.2.le.trans (by norm_num))
  buffer _ hk e :=
    let ⟨d, p, m⟩ := h.buffer (e.le.trans (hk.2.le.trans (by norm_num))) e
    ⟨d, p, fun x hx => m x (le_of_lt hx)⟩

end Grid

/-! ## Working at limited times -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x y : Hy E} {z : E}

lemma near_ev (h : Near (𝓝 z) x) (e : Ev (x = y)) :
    Near (𝓝 z) y :=
  Tendsto.congr' e h

lemma near_close (h : Near (𝓝 z) x) (e : Generic.Close y x) :
    Near (𝓝 z) y := by
  have hz : Near (𝓝 0) (y - x) := by
    simpa only [near_nhds_iff, dist_zero_right] using Budget.StrictBound.strict e
  have a : Near (𝓝 (0 + z)) (y - x + x) := Tendsto.add hz h
  simpa using a

lemma near_pair {u : Hy F} {w : F} (h : Near (𝓝 z) x) (g : Near (𝓝 w) u) :
    Near (𝓝 (z,w)) (x,u) :=
  Tendsto.prodMk_nhds h g

lemma near_const (z : E) : Near (𝓝 z) z := tendsto_const_nhds

lemma modest_near [NormedSpace ℝ E] (h : Near (𝓝 z) x) : Modest x :=
  ((JetAt.of_near (k := 0) contDiffAt_id h).val)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]
lemma room_near {f : E → F} {n : ℕ} (h : Near (𝓝 z) x) (hf : ContDiffAt ℝ n f z) :
    Rhythm.Room n f x :=
  fun _ q => JetAt.of_near hf (near_close h q)
end

def Now (P : ℝ) (t : Hy ℝ) : Prop :=
  ∃ u ∈ Ioo (-P) (2*P), Near (𝓝 u) t

namespace Now

variable {P : ℝ} {t z : Hy ℝ}

lemma interior (h : Now P t) : Ev (t ∈ Ioo (-P) (2*P)) :=
  let ⟨_, u, a⟩ := h
  a.ev (isOpen_Ioo.mem_nhds u)

lemma wide (h : Now P t) : Ev (t ∈ Stab.wide P) :=
  h.interior.mono fun e => Ioo_subset_Icc_self e

lemma limited (h : Now P t) : t ≲ 1 := by
  refine bound_one_iff.mpr ⟨max P (2*P), h.wide.mono ?_⟩
  intro i hi
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans hi.1, hi.2.trans (le_max_right ..)⟩

lemma of_slab (p : 0 < P) (h : Ev (t ∈ Icc 0 P)) : Now P t :=
  let ⟨u, e, a⟩ := near_of_isCompact isCompact_Icc h
  ⟨u, ⟨(neg_neg_of_pos p).trans_le e.1, e.2.trans_lt (by linarith only [p])⟩, a⟩

lemma close (h : Now P t) (e : Generic.Close z t) : Now P z :=
  let ⟨u, m, a⟩ := h
  ⟨u, m, near_close a e⟩

lemma close_spacetime {x y : Hy (V 4)} (h : Now P (x 0)) (e : Generic.Close y x) :
    Now P (y 0) := by
  let π : (V 4) →L[ℝ] ℝ := .proj 0
  have c := Close.app_right (.const π) e
  exact h.close c

end Now

variable [Cusp.Engine] [Gear.Climate] [Tracks]

lemma Grid.now (h : Grid s M) {t : Hy ℝ} (e : Ev (t ∈ s.slab)) :
    Now s.P t := .of_slab h.pos e

lemma Grid.anchor (h : Grid s M) {u} (hu : u ≤ 2)
    {x : Hy (V 4)} (ht : Now s.P (x 0)) (hx : Ev (x ∈ M.cap u)) :
    ∃ y : V 4, M.f y ≤ u ∧ y 0 ∈ Ioo (-s.P) (2*s.P) ∧ Near (𝓝 y) x := by
  obtain ⟨y, ⟨a, _⟩, b⟩ := near_of_isCompact (h.compact isCompact_Icc hu) (x := x)
    ((hx.and ht.wide).mono fun h => ⟨le_of_lt h.1, h.2⟩)
  obtain ⟨t, p, q⟩ := ht
  have e : y 0 = t := tendsto_nhds_unique (b.map (continuous_apply 0).continuousAt) q
  exact ⟨y, a, e.symm ▸ p, b⟩

/-! ## Trimming

Fix a suppression level and thus a slightly smaller region than the
cap. Make global test fields which agree on a slightly larger region.
Use an intermediate region (`Lit`) for local comparisons.
-/

structure Trim (s : Show θ) (M : Mold) extends Grid s M where
  k : ℝ
  level : Suppress.Levels k

namespace Trim

variable (g : Trim s M)

abbrev region := M.cap g.k

def l := (1 + g.k) / 2

def outer := (1 + g.l) / 2

def ink (x : V 4) := Real.smoothTransition ((g.outer - M.f x)/(g.outer - g.l))

lemma KL : g.k < g.l := by unfold l; linarith only [g.level.2]
lemma L : g.l < 1 := by unfold l; linarith only [g.level.2]

lemma gap : 0 < g.outer - g.l := by unfold outer; linarith only [g.L]
lemma margin : g.outer < 1 := by unfold outer; linarith only [g.L]
lemma floor : -2 ≤ g.l :=
  (show (-2:ℝ) ≤ 0 by norm_num).trans (g.level.1.trans g.KL).le

lemma ink_one (x) (hx : x ∈ M.cap g.l) : g.ink x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div g.gap).mpr
    (sub_le_sub_left (le_of_lt hx) _))

lemma ink_zero (x) (hx : g.outer ≤ M.f x) : g.ink x = 0 :=
  Real.smoothTransition.zero_iff_nonpos.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) g.gap.le)

lemma ink_cd : ContDiff ℝ ∞ g.ink :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub g.built.smooth).div_const _)

lemma ink_periodic : Function.Periodic g.ink (tx s.P 0) := by
  intro x
  unfold ink
  rw [show s.P = s.ref.P from rfl, g.built.periodic x]

structure Lit (x : Hy (V 4)) : Prop where
  now : Now s.P (x 0)
  inner : Ev (x ∈ M.cap g.l)

lemma lit {x : Hy (V 4)} (ht : Now s.P (x 0))
    (hx : Ev (x ∈ closure g.region)) : g.Lit x :=
  ⟨ht, hx.mono fun e => (g.le e).trans_lt g.KL⟩

lemma sensor {x : Hy (V 4)} (ht : Now s.P (x 0))
    (hx : Ev (x ∈ s.scene.sensors)) : g.Lit x :=
  ⟨ht, hx.mono fun e => g.cable_cap g.floor (g.sensors e)⟩

lemma red {t : Hy ℝ} (ht : Now s.P t) : g.Lit (s.tip.tip t) :=
  ⟨ht, .of_forall (g.tip_cap g.floor _)⟩

variable {x : Hy (V 4)}

lemma Lit.inside {g : Trim s M} (h : g.Lit x) : Inside M x :=
  ⟨g.l, ⟨(show (-1:ℝ) < 0 by norm_num).trans (g.level.1.trans g.KL), g.L⟩, h.inner⟩

lemma Lit.here {g : Trim s M} (h : g.Lit x) : Test.Here M x :=
  ⟨h.inner.mono (fun e => lt_trans e g.L), h.now.limited⟩

lemma Lit.anchor {g : Trim s M} (h : g.Lit x) :
    ∃ y ∈ M.cap 1, Near (𝓝 y) x :=
  let ⟨y, p, _, a⟩ := g.anchor (g.L.le.trans (by norm_num)) h.now h.inner
  ⟨y, p.trans_lt g.L, a⟩

def cut : Field →ₗ[ℝ] Field where
  toFun u t y := g.ink (tx t y) • u t y
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' c _ := funext fun _ => funext fun _ => smul_comm _ c _

def patch : Body θ →ₗ[ℝ] Body θ where
  toFun v := Body.mk (g.cut v.u) v.slots
  map_add' _ _ := Body.ext (map_add g.cut _ _) rfl
  map_smul' _ _ := Body.ext (map_smul g.cut _ _) rfl

lemma cut_apply (u : Field) (y : V 4) :
    (g.cut u).uncurry y = g.ink y • u.uncurry y :=
  congrArg (fun z => g.ink z • u.uncurry y) (tx_sp y)

lemma cut_eq (u : Field) :
    EqOn (g.cut u).uncurry u.uncurry (M.cap g.l) :=
  fun y hy => by rw [cut_apply, g.ink_one y hy, one_smul]

lemma agree (v : Hy (Body θ)) : Suppress.Agree g.region (g.patch v) v :=
  ⟨.of_forall (fun hx => g.cut_eq v.u (lt_trans hx g.KL)), .of_forall rfl⟩

lemma cut_germ (u : Hy Field) (hx : g.Lit x) :
    Ev ((g.cut u).uncurry =ᶠ[𝓝 x] u.uncurry) :=
  hx.inner.mono fun h => (g.cut_eq u).eventuallyEq_of_mem ((g.open_cap _).mem_nhds h)

lemma cut_jet {u : Hy Field} {m : ℕ} (ht : Now s.P (x 0))
    (h : Test.Here M x → JetAt poly m 1 u.uncurry x) :
    JetAt poly m 1 (g.cut u).uncurry x := by
  by_cases hx : Ev (x ∈ M.cap 1)
  · obtain ⟨y, _, _, a⟩ := g.anchor (by norm_num) ht hx
    have j : JetAt poly m 1 g.ink x :=
      JetAt.of_near ((g.ink_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) a
    exact ((j.smul (h ⟨hx, ht.limited⟩) (.const _)).mono
      (.of_ev_eq (.of_forall (one_mul _)))).congr
        (.of_forall (.of_forall (fun y => g.cut_apply u y)))
  · refine (JetAt.zero).congr ((ev_not.mpr hx).mono ?_)
    intro i hi
    have b := g.margin.trans_le (not_lt.mp hi)
    filter_upwards [g.built.smooth.continuous.continuousAt (le_mem_nhds b)] with y hy
    rw [cut_apply, g.ink_zero _ hy, zero_smul]

lemma patch_shift (v : Body θ) :
    Body.shift s.P 1 (g.patch v) = g.patch (Body.shift s.P 1 v) := by
  refine Body.ext ?_ rfl
  funext t y
  simp only [Body.u_shift, Int.cast_one, one_mul]
  show g.ink (tx (t + s.P) y) • v.u _ _ = g.ink (tx t y) • v.u (t + (↑(1:ℤ))*s.P) y
  rw [show tx (t + s.P) y = tx t y + tx s.P 0 by rw [← tx_add, add_zero], g.ink_periodic,
    Int.cast_one, one_mul]

lemma cut_echo {u v : Field}
    (e : ∀ x ∈ M.cap 1, u.uncurry (x + tx s.P 0) = v.uncurry x) (t y) :
    g.cut u (t+s.P) y = g.cut v t y := by
  rw [← Ground.uncurry_tx (g.cut u), ← Ground.uncurry_tx (g.cut v), cut_apply, cut_apply]
  rw [show tx (t + s.P) y = tx t y + tx s.P 0 by rw [← tx_add, add_zero], g.ink_periodic]
  by_cases hx : tx t y ∈ M.cap 1
  · rw [e _ hx]
  · simp only [g.ink_zero _ (g.margin.le.trans (not_lt.mp hx)), zero_smul]

end Trim

/-! ## Alias certificate

We know high phase regularity at time zero for actual remainders.
Model remainders are silky (there is a nearby, high-regularity
field on the cap). Hence a linearized song whose remainder accounts
for their difference acquires a high phase alias.

We only need similarity in *value*. Use one interpolation to
recover similarity of velocities, and spatial extension to make
an alias in the genuine global state space.
-/

end

section
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open Set Filter SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Ground SmoothBranching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped WaveFast

variable {θ : Turf} {s : Show θ} {M : Wedge.Mold}

def Height (θ : Turf) (u : Hy Field) :=
  Ground.trace 0 u ≲g[poly, Phase.gauge (Suppress.high θ)] 1

def Soft (τ : Take θ) (u : Hy Field) :=
  ∀ x : Hy (V 4), Now τ.P (x 0) → JetAt poly 2 1 u.uncurry x

structure Borrow [Cusp.Engine] [Gear.Climate] [Tracks] (g : Trim s M)
    (d : Hy (Song θ)) (u v : Hy Field) : Prop where
  actual : Height θ u
  soft : Soft s.toTake u
  silk : Test.Silk θ M v
  remainder : Soft s.toTake (s.drem d)
  coset (x : Hy (V 4)) : g.Lit x →
    Close ((s.drem d).uncurry x) (u.uncurry x - v.uncurry x)

namespace Borrow

variable {τ : Take θ} {u v : Hy Field}

lemma tall [RegAPI] (p : 0 < τ.P)
    (per : Ev (u.Per τ.slab))
    (jet : ∀ x : Hy (V 4), Now τ.P (x 0) → JetAt poly (θ.S + 1000) 1 u.uncurry x) :
    Height θ u := by
  have z : 0 ∈ τ.slab := ⟨le_rfl, p.le⟩
  obtain ⟨C, b, c, h⟩ := jetAt_uniform poly (fun x => x 0 ∈ τ.slab)
    (fun _ => θ.S + 400 + 1) (fun _ => 1) (fun _ => u.uncurry) id
    (fun x hx => (jet x (.of_slab p hx)).of_le (.of_forall (by intro; omega)))
  simp only [id_eq, abs_one, mul_one] at h
  obtain ⟨A, _, f⟩ := Iso_tri (E := EAlg.Ten ℝ) (θ.S + 400)
  refine ⟨_, ?_, Suppress.coef_bound A b⟩
  filter_upwards [per, h, c] with i per h c
  have cl : u.Class (θ.S + 400 + 1) τ.slab := fun t ht x => (h (tx t x) (by simpa)).1
  have tri := f ((Iso_jnorm_iff (.Icc p) cl).mpr ⟨c.le, fun x hx => (h x hx).2⟩) per
  rw [show Suppress.high θ = (↑(θ.S + 400 : ℕ) : ℝ) by unfold Suppress.high; simp]
  rw [(cl.of_le (by omega : 1 ≤ _)).trace_eq z]
  exact ⟨WS_apply (Tri_ws_zero tri) z, WS_apply
    (Tri_ws_zero (Tri_dt tri (cl.of_le (by omega)) (.Icc p))) z⟩

open SmoothBranching.PDE in
private lemma per_jet (p : ℝ) {f : V 4 → V 4}
    (per : PerOn univ f) (cd : ContDiff ℝ ∞ f) {x : Hy (V 4)} (ht : Now p (x 0)) (m : ℕ) :
    JetAt poly m 1 f x := by
  have j : JetAt poly m 1 f (reduce4 x) :=
    .of_compact (isCompact_slabReps (I := wide p) isCompact_Icc)
      (fun _ _ => (cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
      (ht.wide.mono fun h => reduce4_mem_slabReps h)
  obtain ⟨n, e⟩ := ev_exists.mp (.of_forall (exists_reduce4 x))
  exact (JetAt.comp_add_left (latt4 n) (j.congr_point
    (e.mono fun h => h.trans (add_comm ..)))).congr
      (.of_forall (.of_forall fun y => by beta_reduce; rw [add_comm, per.add_latt4 (by trivial)]))

open SmoothBranching.PDE in
private lemma wrap :
    ∃ f : V 4 → V 4, PerOn univ f ∧ ContDiff ℝ ∞ f ∧ (∀ x, f x 0 = x 0) ∧
      ∀ x, sp x ∈ Ha.ki → f x = x := by
  obtain ⟨f, p, d, _, e⟩ := exists_contDiff_periodic_local_id_ball (x := 0)
    (by norm_num : (0.2 : ℝ) < _) one_pos (by norm_num)
  refine ⟨fun x => tx (x 0) (f (sp x)), ?_, ?_, fun _ => by simp, ?_⟩
  · intro t _ x n
    simp only [slice, sp_tx, tx_zero]
    rw [p]
  · exact (txCLE 3).contDiff.comp ((txCLE 3).symm.contDiff.fst.prodMk
      (d.comp (txCLE 3).symm.contDiff.snd))

  · intro x hx
    beta_reduce
    rw [e (show sp x ∈ _ from mem_closedBall_zero_iff.mpr
      ((norm_le_rad _).trans ((show rad (sp x) ≤ 0.133 from hx).trans (by norm_num))))]
    exact tx_sp x

variable [Cusp.Engine] [Gear.Climate] [Tracks]
variable (g : Trim s M)

lemma loan [RegAPI] (h : Test.Silk θ M v) :
    ∃ f : Hy Field, Height θ f ∧ Soft s.toTake f ∧
      ∀ x : Hy (V 4), g.Lit x → Close (v.uncurry x) (f.uncurry x) := by
  obtain ⟨w, h⟩ := h
  obtain ⟨r, p, d, t, b⟩ := wrap
  let f : Hy Field := Ground.curry ((g.cut w).uncurry ∘ r)
  have eq : Ev (f.uncurry = (g.cut w).uncurry ∘ r) :=
    .of_forall (uncurry_curry _)
  have j (x : Hy (V 4)) (ht : Now s.P (x 0)) :
      JetAt poly (θ.S + 1000) 1 f.uncurry x := by
    refine ((per_jet _ p d ht _).comp_left
      (g.cut_jet (by simpa only [t]) (fun e => (h (r x) e).1)) (.const _)).congr
        (eq.mono fun e => e.eventuallyEq)
  refine ⟨f, tall g.pos ?_ j,
    fun x ht => (j x ht).of_le (.of_forall (by intro; omega)), ?_⟩
  · exact .of_forall fun a _ y n => congrArg (g.cut w).uncurry (p a trivial y n)
  · intro x hx
    refine (h x hx.here).2.trans (.of_ev ?_)
    filter_upwards [hx.inner, hx.here.1, eq] with i hi hh e
    rw [e, Function.comp_apply, b x (g.ki (le_trans (le_of_lt hh) (by norm_num)))]
    exact (g.cut_eq _ hi).symm

end Borrow

namespace Soft

variable {τ : Take θ} {u v : Hy Field}

lemma sub (h : Soft τ u) (k : Soft τ v) : Soft τ (u - v) :=
  fun x e => (h x e).sub (k x e)

lemma reg (h : Soft τ u) (p : 0 < τ.P) :
    Ev (u.Class 1 τ.slab) := by
  unfold Ground.Class
  rw [ev_forall]
  intro t
  rw [ev_imp]
  intro ht
  rw [ev_forall]
  intro y
  exact ((h (tx t y) (.of_slab p (by simpa))).of_le (.of_forall (by intro; exact (by decide : 1 ≤ 2)))).cd

private lemma trace_dt {f : Field} {T : Set ℝ} {t : ℝ} (h : f.Class 1 T) (ht : t ∈ T)
    (x : V 3) : ‖(Ground.trace t f).2 x‖ ≤ jnorm 1 f.uncurry (tx t x) := by
  rw [h.trace_eq ht, snd_pair, ← uncurry_tx f.dt,
    dt_eq_fderiv ((h t ht x).differentiableAt (by decide))]
  refine ((fderiv ℝ f.uncurry (tx t x)).le_opNorm _).trans ?_
  rw [norm_tx, norm_one, norm_zero, max_eq_left (by norm_num), mul_one]
  exact fderiv_le_jnorm le_rfl

variable [Cusp.Engine] [Gear.Climate] [Tracks]

lemma jump (g : Trim s M) (x : Hy (V 3)) (hx : Ev (tx 0 x ∈ closure g.region)) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : Hy (V 4), Ev (y ∈ Metric.ball (tx 0 x) r) → g.Lit y := by
  obtain ⟨d, p, e⟩ := g.buffer (g.level.2.le.trans (by norm_num)) g.KL
  have one := g.base_on.one
  refine ⟨min d 0.5, lt_min p (by norm_num), ?_⟩
  intro y hy
  have b : Ev (y 0 ∈ Icc (-0.5) 0.5) := by
    filter_upwards [hy] with i hi
    have a := (norm_le_pi_norm (y - tx 0 x) 0).trans
      ((mem_ball_iff_norm.mp hi).trans_le (min_le_right ..)).le
    simpa [Real.norm_eq_abs, abs_le] using a

  obtain ⟨t, ht, a⟩ := near_of_isCompact isCompact_Icc b
  exact ⟨⟨t, ⟨by linarith only [one, ht.1], by linarith only [one, ht.2]⟩, a⟩,
    (hx.and hy).mono fun b => e _ (g.le b.1) (Metric.ball_subset_ball (min_le_left ..) b.2)⟩

lemma tiny_trace (h : Soft s.toTake u) (g : Trim s M)
    (q : ∀ x : Hy (V 4), g.Lit x → Close (u.uncurry x) 0) :
    Life.TinyPair poly g.region 0 (Ground.trace 0 u) := by
  intro x hx
  obtain ⟨r, p, e⟩ := jump g x hx
  have self : Ev (tx 0 x ∈ Metric.ball (tx 0 x) r) := .of_forall (Metric.mem_ball_self p)
  have l : jnorm 1 u.uncurry (tx 0 x) ≺[poly] 1 := by
    apply Suppress.strict
    apply ((InterpCone.of_ball self).scale _).jnorm_little (f := u.uncurry) (A := 1) (.const 2)
      (fun y hy => .inr (close_zero.mp (q y (e y hy)))) (fun y hy => h y (e y hy).now)
    · exact .of_forall (by intro; decide)
    · exact poly.of_bound (.of_at r⁻¹ (.of_forall
        (by intro; rw [abs_one, abs_of_pos p, inv_mul_cancel₀ p.ne'])))
  constructor
  · simpa only [uncurry_tx, fst_trace] using! close_zero.mp (q _ (e _ self))
  · refine Life.Negligible.of_le (.of_forall (norm_nonneg ((Ground.trace 0 u).2 x))) ?_ l
    have z : 0 ∈ s.slab := ⟨le_rfl, g.pos.le⟩
    exact (h.reg g.pos).mono fun hi => trace_dt hi z x

end Soft

namespace Borrow

open Branching.Ha SmoothBranching.Ha
open Suppress (high)

private lemma high_le : 20 ≤ high θ := by
  unfold high; linarith only [Nat.cast_nonneg (α := ℝ) θ.S]

private lemma cut_ok [PanelAPI] {x : Phase (EAlg.Ten ℝ)}
    (h : (Phase.gauge (high θ)).mem x) {y} (hy : y ∈ ki) :
    (shopI.cutPair x).1 y = x.1 y ∧ (shopI.cutPair x).2 y = x.2 y :=
  let ⟨A, h⟩ := Phase.gauge_mem_of_le h high_le
  ⟨PanelAPI.projectsI.agree ⟨A, Micro.TorBall.wmono h.1 (Phase.sob_mono (by norm_num))⟩ hy,
   PanelAPI.projectsI.agree ⟨A, Micro.TorBall.wmono h.2 (Phase.sob_mono (by norm_num))⟩ hy⟩

variable [PanelAPI] [Ha.StateAPI]

private lemma cut_cost {x : Hy (Phase (EAlg.Ten ℝ))}
    (h : x ≲g[poly, Phase.gauge (high θ)] 1) :
    shopI.cutPair x ≲g[poly, shopI.state (high θ) 0] 1 := by
  obtain ⟨_, h, m⟩ := h
  obtain ⟨C, _, b⟩ := Ha.StateAPI.cut_bound EAlg.SymIx shopI.st (high θ)
  refine ⟨_, ?_, Suppress.coef_bound C m⟩
  filter_upwards [h] with i h
  obtain ⟨_, p⟩ := Ha.StateAPI.cut_mem (t := 0) PanelAPI.goodI high_le
    ⟨_, h⟩ (fun _ z => z.elim) (fun _ z => z.elim)

  exact ⟨p.1, b PanelAPI.goodI rfl ⟨_, Phase.gauge_of_le h high_le⟩ h⟩

variable [Cusp.Engine] [Tracks] [LawAPI]

private lemma charged {x : Hy (Phase (EAlg.Ten ℝ))} {α : Hy (Cusp.Slots θ)}
    (h : x ≲g[poly, Phase.gauge (high θ)] 1) (a : Modest α) :
    ((shopI.cutPair x, α) : Hy (State θ)) ≲g[poly, stGauge θ (high θ)] 1 := by
  obtain ⟨_, h, m⟩ := cut_cost h
  refine ⟨_, ?_, m.add a⟩
  filter_upwards [h] with i h
  exact LawAPI.st_iff.mpr ⟨Shop.state_valid.mono h (le_add_of_nonneg_right (norm_nonneg _)),
    le_add_of_nonneg_left (Shop.state_valid.nonneg h)⟩

variable [Gear.Climate] [RegAPI] {g : Trim s M}

lemma aliased {d : Hy (Song θ)} {u v : Hy Field} (b : Borrow g d u v)
    (a : Modest (d.slots 0)) :
    ∃ x : Hy (State θ), Suppress.Alias s.toTake g.region d x := by
  obtain ⟨f, tall, soft, sim⟩ := loan g b.silk
  have q := (b.remainder.sub (b.soft.sub soft)).tiny_trace g (fun x hx => by
    have h := (b.coset x hx).trans ((Close.refl _).sub (sim x hx))
    simpa only [sub_self] using! h.sub (Close.refl (u.uncurry x - f.uncurry x)))
  simp only [map_sub] at q
  let z : Hy (Phase (EAlg.Ten ℝ)) := Ground.trace 0 u - Ground.trace 0 f
  have h : z ≲g[poly, Phase.gauge (high θ)] 1 :=
    Phase.gauge_valid.evValid.sub b.actual tall
  refine ⟨_, charged h a, Life.Negligible.zero (.of_forall ?_), ?_⟩
  · intro i
    erw [map_sub, LawAPI.slice_slots]
    exact norm_eq_zero.mpr (sub_self _)
  intro y hy
  have t := q y hy
  have zt : 0 ∈ s.slab := ⟨le_rfl, g.pos.le⟩
  have e := (b.remainder.reg g.pos).mono (fun h =>
    (LawAPI.slice_pair h zt).trans (h.trace_eq zt).symm)
  have ok := (h.mem.and hy).mono fun m => cut_ok m.1 (show y ∈ ki by
    simpa using g.ki ((g.le m.2).trans (g.level.2.le.trans (by norm_num))))
  constructor
  · refine Life.Negligible.congr ?_ t.1
    filter_upwards [e, ok] with i e ok
    erw [map_sub, e]
    exact congrArg (fun a => ‖(Ground.trace 0 (s.drem d)).1 y - a‖) ok.1
  · refine Life.Negligible.congr ?_ t.2
    filter_upwards [e, ok] with i e ok
    erw [map_sub, e]
    exact congrArg (fun a => ‖(Ground.trace 0 (s.drem d)).2 y - a‖) ok.2

end Borrow
end

/-!
# Leading discrepancies

Cd3, Cf, Xp. We are going to manufacture the suppression capsules
of the actual-vs-model discrepancy.

An episode specifies a face of the wave cube, where everything below
the top has matched. In a voice episode, the discrepancy is in
the tag responses; we have a match to the full base model. In
a base episode we set the voice to zero throughout.

Here we extract the putative discrepancy song, and show that
actual jets have cube coefficients given (mod tiny errors) by
the model plus this discrepancy at the top.
-/

section
namespace Rhythm
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Scores through jets

Jets of field cube coefficients are assumed to instantiate a score.
Track this invariant through differentiation and linear operators.
-/

variable {r : Rhythm} {m n : ℕ}
  {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

structure JScore (r : Rhythm) (x : Hy E) (m : ℕ)
    (f : HC (E → F)) (o : Hy (E → F)) (p : Hy (Model (E → F)))
    (e : Hy (E → F)) : Prop where
  regular : JRegular r.axes m f x
  root : Ev (vertex ∅ f = o)
  tame : JAt False m e x
  hits (t) : r.Part t → JSmall m (coef t f - p t - (if t = r.axes then e else 0)) x

variable {x : Hy E} {f f' : HC (E → F)} {o o' e e' : Hy (E → F)}
  {p p' : Hy (Model (E → F))}
  {g : HC (E → G)} {u d : Hy (E → G)} {q : Hy (Model (E → G))}

namespace JScore

lemma of_le (s : r.JScore x n f o p e) (h : m ≤ n) : r.JScore x m f o p e where
  regular := s.regular.of_le h
  root := s.root
  tame := s.tame.of_le h
  hits _ ht := (s.hits _ ht).of_le h

lemma value (s : r.JScore x m f o p e) :
    r.Score (f x) (o x) (fun t => p t x) (e x) := by
  refine .make s.regular.val (s.root.mono fun h => congrFun h x) s.tame.value.1 ?_
  intro t ht
  unfold Close
  by_cases h : t = r.axes
  · simpa only [Pi.sub_apply, coef_apply, accent, ite_eq_left h, sub_add_eq_sub_sub]
      using (s.hits t ht).value.2 trivial
  · simpa only [Pi.sub_apply, coef_apply, accent, ite_eq_right h, sub_add_eq_sub_sub, Pi.zero_apply]
      using (s.hits t ht).value.2 trivial

lemma exactModel (s : JRegular r.axes m f x) :
    r.JScore x m f (vertex ∅ f) (fun t => coef t f) 0 :=
  ⟨s, .of_forall rfl, .zero, fun _ _ => by
    simp only [sub_self, ite_self]; exact .zero⟩

lemma const (s : JetAt poly m 1 o x) :
    r.JScore x m o o 0 0 :=
  ⟨.of_JAt (.of_jet s), .of_forall rfl, .zero, fun t ht => by
    simp only [coef_const, ht.nonempty, Pi.zero_apply, sub_self, ite_self]
    exact .zero⟩

lemma erase (s : r.JScore x m f o p e) (h : ∀ t, r.Part t → JSmall m (p t) x) :
    r.JScore x m f o 0 e :=
  { s with
    hits := fun t ht => by
      have E (a b c : E → F) : a - b - c + b = a - c := by rw [sub_right_comm, sub_add_cancel]
      simpa only [E, Pi.zero_apply, sub_zero]
        using (s.hits t ht).add (h t ht) }

lemma zero : r.JScore x m (0 : HC (E → F)) 0 0 0 :=
  const .zero

lemma add (s : r.JScore x m f o p e) (s' : r.JScore x m f' o' p' e') :
    r.JScore x m (f + f') (o + o') (p + p') (e + e') where
  regular := s.regular.add s'.regular
  root := (s.root.and s'.root).mono fun h => congrArg₂ (· + ·) h.1 h.2
  tame := s.tame.add s'.tame
  hits t ht := by
    by_cases h : t = r.axes
    · simpa only [coef_add, Pi.add_apply, ite_eq_left h, add_sub_add_comm] using
        (s.hits t ht).add (s'.hits t ht)
    · simpa only [coef_add, Pi.add_apply, ite_eq_right h, add_sub_add_comm, sub_zero] using
        (s.hits t ht).add (s'.hits t ht)

lemma map (s : r.JScore x m f o p e) (L : F →L[ℝ] G) :
    r.JScore x m (L ∘ f) (L ∘ o) (fun t => L ∘ p t) (L ∘ e) where
  regular := s.regular.map L
  root := s.root.mono fun h => congrArg (L ∘ ·) h
  tame := s.tame.map L
  hits t ht := by
    refine ((s.hits t ht).map L).congr (.of_forall (.of_forall ?_))
    intro y
    split <;>
      simp only [Function.comp_apply, Pi.sub_apply, coef_apply, map_sub, Pi.zero_apply, map_zero] <;>
      rw [coef_map]

lemma transport (s : r.JScore x m f o p e)
    (hf : Ev (OnCube r.axes (f' = f))) (ho : Ev (o' = o))
    (hp : Ev (p' = p)) (he : Ev (e' = e)) :
    r.JScore x m f' o' p' e' where
  regular := s.regular.congr (hf.mono fun h _ ht => (h ht).eventuallyEq)
  root := by
    filter_upwards [hf, s.root, ho] with i a h b
    exact (a.vertex (Finset.empty_subset _)).trans (h.trans b.symm)
  tame := s.tame.congr (he.mono fun h => h.eventuallyEq)
  hits t ht := (s.hits t ht).congr (by
    filter_upwards [hf, hp, he] with i a b c
    rw [coef_congr (a.subset ht.subset), b, c])

lemma pair (s : r.JScore x m f o p e) (s' : r.JScore x m g u q d) :
    r.JScore x m (fun y => (f y, g y)) (fun y => (o y, u y))
      (fun t y => (p t y, q t y)) (fun y => (e y, d y)) := by
  let L := ContinuousLinearMap.inl ℝ F G
  let R := ContinuousLinearMap.inr ℝ F G
  have h (a b) : (a, b) = L a + R b := by simp [L, R]
  exact ((s.map L).add (s'.map R)).transport
    (.of_forall fun _ => funext fun _ => h _ _)
    (.of_forall <| funext fun _ => h _ _)
    (.of_forall <| funext fun _ => funext fun _ => h _ _)
    (.of_forall <| funext fun _ => h _ _)

lemma deriv (s : r.JScore x (m+1) f o p e) :
    r.JScore x m (fderiv ℝ f) (fderiv ℝ o)
      (fun t => fderiv ℝ (p t)) (fderiv ℝ e) where
  regular := s.regular.deriv
  root := s.root.mono fun h => congrArg (fderiv ℝ) h
  tame := s.tame.deriv
  hits t ht := (s.hits t ht).deriv.congr (by
    have low : 1 ≤ m+1 := by omega
    filter_upwards [((s.hits t ht).of_le low).cd, (s.tame.of_le low).cd,
      (s.regular.of_le low).cd] with i h he hc
    simp only [Nat.cast_one] at h he hc
    let c := coef t f
    let b := if t = r.axes then e else (0 : E → F)
    have hv : ContDiffAt ℝ 1 b x := by
      unfold b; split; exact he; exact contDiffAt_const
    have ha : ContDiffAt ℝ 1 c x := by
      simpa [c] using coef_cd (m := 1) (s := t) (f := f) (x := x) (by simpa using hc.subset ht.subset)
    have hp : ContDiffAt ℝ 1 (p t) x := by
      change ContDiffAt _ _ (c - p t - b) _ at h
      simpa only [Pi.sub_apply, sub_add_cancel, sub_sub_cancel] using ha.sub (h.add hv)
    filter_upwards [fderiv_coef_germ (hc.subset ht.subset), ha.eventually (by decide),
      hv.eventually (by decide), hp.eventually (by decide)] with y hy a v w
    have d : DifferentiableAt ℝ (c - p t) y := (a.sub w).differentiableAt one_ne_zero
    rw [Pi.sub_apply, Pi.sub_apply, ← hy,
      fderiv_sub d (v.differentiableAt one_ne_zero),
      fderiv_sub (a.differentiableAt one_ne_zero) (w.differentiableAt one_ne_zero)]
    unfold b
    split; rfl; simp [c])

end JScore

/-- Operators of a given order compatible with our score calculus. -/
structure Op (k : ℕ) (D : (E → F) → (E → G)) : Prop where
  zero : D 0 = 0
  score {r : Rhythm} {x : Hy E} {m n : ℕ}
    {f : HC (E → F)} {o : Hy (E → F)} {p : Hy (Model (E → F))} {e : Hy (E → F)} :
    r.JScore x n f o p e → m + k ≤ n →
    r.JScore x m (D f) (D o) (fun t => D (p t)) (D e)

namespace Op

variable {k l : ℕ} {D D' : (E → F) → (E → G)}

lemma regular (h : Op k D) (r : Rhythm) (hf : JRegular r.axes n f x)
    (le : m+k ≤ n) : JRegular r.axes m (D f) x :=
  (h.score (.exactModel (r := r) hf) le).regular

lemma higher (h : Op k D) (le : k ≤ l) : Op l D :=
  ⟨h.zero, fun s low => h.score s (le_trans (Nat.add_le_add_left le _) low)⟩

lemma ident : Op 0 (id : (E → F) → _) :=
  ⟨rfl, fun s low => s.of_le low⟩

lemma zero_op : Op k (0 : (E → F) → (E → G)) :=
  ⟨rfl, fun _ _ => JScore.zero⟩

lemma add (h : Op k D) (h' : Op k D') : Op k (D + D') :=
  ⟨by rw [Pi.add_apply, h.zero, h'.zero, add_zero],
   fun s low => (h.score s low).add (h'.score s low)⟩

lemma pair {A : (E → F) → (E → H)} (h : Op k D) (a : Op k A) :
    Op k (fun f y => (D f y, A f y)) :=
  ⟨by rw [h.zero, a.zero]; rfl, fun s low => (h.score s low).pair (a.score s low)⟩

lemma map (h : Op k D) (L : G →L[ℝ] H) : Op k (fun f => L ∘ D f) :=
  ⟨by rw [h.zero]; exact funext fun _ => map_zero L,
   fun s low => (h.score s low).map L⟩

lemma deriv (h : Op k D) : Op (k+1) (fun f => fderiv ℝ (D f)) :=
  ⟨by rw [h.zero]; simp, fun s low => (h.score s (by omega)).deriv⟩

lemma pi {ι : Type} [Fintype ι] (A : ι → (E → F) → (E → G)) (h : ∀ i, Op k (A i)) :
    Op k (fun f y i => A i f y) := by
  classical
  let B (i : ι) := fun f => (ContinuousLinearMap.single ℝ (fun _ => G) i) ∘ (A i f)
  have e : (fun f y i => A i f y) = ∑ i, B i := by
    funext f y i
    simp [B, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Finset.sum_induction B (Op k) (fun _ _ => add) zero_op (fun i _ => (h i).map _)

lemma pds (I : List (Fin 4)) : Op I.length (SmoothBranching.pds I : (V 4 → F) → _) := by
  induction I with
  | nil => exact ident
  | cons i I ih =>
    exact ih.deriv.map ((ContinuousLinearMap.apply ℝ F) (Pi.single i 1 : V 4))

lemma j1 : Op 1 (WJ.j1 : (V 4 → F) → _) :=
  (ident.higher (by decide : 0 ≤ 1)).pair (pi _ fun i => pds [i])

lemma j2 : Op 2 (WJ.j2 : (V 4 → F) → _) :=
  (j1.higher (by decide : 1 ≤ 2)).pair (pi _ fun i => pi _ fun j => pds [i, j])

lemma time : Op 1 (_root_.deriv : (ℝ → F) → _) :=
  ident.deriv.map ((ContinuousLinearMap.apply ℝ F) (1 : ℝ))

end Op

/-- Scores for field and first variation, with error in just one. -/
structure JStrikes (r : Rhythm) (x : Hy E) (m : ℕ)
    (f f' : HC (E → F)) (o o' : Hy (E → F)) (p p' : Hy (Model (E → F)))
    (e : Hy (E → F)) : Prop where
  val : r.JScore x m f o p (r.main e)
  dot : r.JScore x m f' o' p' (r.echo e)
  dummy : r.voice = false → Ev (o' = 0)

namespace JStrikes

lemma value (s : r.JStrikes x m f f' o o' p p' e) :
    r.Strikes (f x, f' x) (o x, o' x) (fun t => (p t x, p' t x)) (e x) where
  val := by cases h : r.voice <;> simpa [main, h] using s.val.value
  dot := by cases h : r.voice <;> simpa [echo, h] using s.dot.value
  dummy h := (s.dummy h).mono fun a => congrFun a x

lemma erase (s : r.JStrikes x m f f' o o' p p' e)
    (h : ∀ t, r.Part t → JSmall m (p t) x) (h' : ∀ t, r.Part t → JSmall m (p' t) x) :
    r.JStrikes x m f f' o o' 0 0 e :=
  ⟨s.val.erase h, s.dot.erase h', s.dummy⟩

lemma fixed (r : Rhythm) (h : JetAt poly m 1 o x) :
    r.JStrikes x m o 0 o 0 0 0 0 where
  val := by simp only [main, ite_self]; exact .const h
  dot := by simp only [echo, ite_self]; exact .zero
  dummy _ := .of_forall rfl

lemma apply {k : ℕ} {D : (E → F) → (E → G)}
    (s : r.JStrikes x n f f' o o' p p' e) (h : Op k D) (le : m+k ≤ n) :
    r.JStrikes x m (D f) (D f') (D o) (D o') (fun t => D (p t)) (fun t => D (p' t)) (D e) where
  val := by cases b : r.voice <;> simpa [main, b, h.zero] using h.score s.val le
  dot := by cases b : r.voice <;> simpa [echo, b, h.zero] using h.score s.dot le
  dummy b := (s.dummy b).mono fun a => (congrArg D a).trans h.zero

lemma op {k : ℕ} {D : (E → F) → (E → G)}
    (s : r.JStrikes x n f f' o o' 0 0 e) (h : Op k D) (le : m+k ≤ n) :
    r.JStrikes x m (D f) (D f') (D o) (D o') 0 0 (D e) := by
  simpa only [Pi.zero_apply, h.zero] using! s.apply h le

lemma pair {g' : HC (E → G)} {u' : Hy (E → G)}
    (s : r.JStrikes x m f f' o o' 0 0 e) (t : r.JStrikes x m g g' u u' 0 0 d) :
    r.JStrikes x m (fun y => (f y, g y)) (fun y => (f' y, g' y))
      (fun y => (o y, u y)) (fun y => (o' y, u' y)) 0 0 (fun y => (e y, d y)) where
  val := by cases b : r.voice <;> simpa [main, b] using! s.val.pair t.val
  dot := by cases b : r.voice <;> simpa [echo, b] using! s.dot.pair t.dot
  dummy b := by
    filter_upwards [s.dummy b, t.dummy b] with i h h'
    rw [h, h']; rfl

end JStrikes
end Rhythm
end

section
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Wedge SmoothBranching.Wedge
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open scoped WaveFast
variable {θ : Turf} {s : Show θ} {M : Mold}

/-! ## Episode -/

structure Episode [Cusp.Engine] [Gear.Climate] [Tracks] (s : Show θ) (M : Mold) where
  g : Trim s M
  r : Rhythm
  a : Hy Single
  b : Hy Single
  f : Hy Field
  pair : Test.Pair s M a b f
  n : ℕ
  cols : Fin n → Page
  σ : HC (Take θ)
  d : HC (V n)
  cast : Cast s.toTake a b cols σ d
  y : Hy (V n)
  near : Generic.Close (coef r.axes d) y
  off : r.voice = true → Ev (y = 0)
  low (t) : r.Part t → (t ≠ r.axes ∨ r.voice = true) →
    Suppress.NearQuiet M (diff s.toTake a b f σ t)
  v : Voice
  wind : WindCube s.toTake v σ
  da : Hy (Cx Field)
  db : Hy (Cx Field)
  df : Hy (Cx Field)
  tag : Test.Tagging s.toTake M a b f v da db df
  w : ℂ
  dummy : r.voice = false → w = 0
  tangent (t) : r.Part t → (t ≠ r.axes ∨ r.voice = false) →
    Suppress.NearQuiet M (Suppress.modeDiff s.toTake v da db df σ t w)

/-! ## Model coefficients -/

def stem {E : Type} (a b f : E) : Rhythm.Model E :=
  fun t => if t = {0} then a else if t = {1} then b else f

section
variable {r : Rhythm} {t : Finset ℕ} [UIdx]

lemma blend_coef {E : Type} [AddCommGroup E] [Module ℝ E]
    (h : r.Part t) (e a b f : E) :
    coef t (blend e a b f) = stem a b f t := by
  rw [coef_eq]
  rcases h.cases with rfl|rfl|rfl
  · change _ = a
    rw [cdif_singleton]
    simp [blend, vertex, mark, CIdx.bits, inv_smul_smul₀ step_pos.ne']
  · change _ = b
    rw [cdif_singleton]
    simp [blend, vertex, mark, CIdx.bits, inv_smul_smul₀ step_pos.ne']
  · change _ = f
    rw [show two.card = 2 from rfl, pow_two, two, cdif_insert (by decide),
      cdif_singleton, cdif_singleton, vertex_cshift, vertex_cshift]
    simp [blend, vertex, mark, CIdx.bits]

    rw [← sub_add_eq_sub_sub, add_sub_cancel_left, ← mul_inv,
      inv_smul_smul₀ (mul_ne_zero step_pos.ne' step_pos.ne')]

lemma pages_coef (h : r.Part t) (a b : Single) :
    coef t (pages a b) = stem a.1 b.1 0 t := blend_coef h ..

lemma model_coef (h : r.Part t) (τ : Take θ) (a b : Single) (f : Field) :
    coef t (model τ a b f) = Body.mk (stem a.2 b.2 f t) 0 := by
  apply Body.ext
  · rw [← coef_map]; exact blend_coef h ..
  · rw [← coef_map]; exact coef_const h.nonempty _

lemma modeModel_coef [Tracks] (h : r.Part t) (τ : Take θ) (v : Voice) (w : ℂ)
    (a b f : Cx Field) :
    coef t (modeModel τ v w a b f) = Body.mk (stem (a w) (b w) (f w) t) 0 := by
  apply Body.ext
  · rw [← coef_map]; exact blend_coef h ..
  · rw [← coef_map]; exact coef_const h.nonempty _

end

namespace Episode

variable [Cusp.Engine] [Gear.Climate] [Tracks] (c : Episode s M)

/-! ## Notations -/

abbrev song : HC (Song θ) := c.v.song c.σ c.w
abbrev cue : Song θ := c.v.song s.toTake c.w

def wave : Hy (Rhythm.Model Field) := stem c.a.2 c.b.2 c.f
def echo : Hy (Rhythm.Model Field) := stem (c.da c.w) (c.db c.w) (c.df c.w)
def page : Hy (Rhythm.Model Page) := stem c.a.1 c.b.1 0

abbrev base (t : Finset ℕ) : Hy (Body θ) :=
  diff s.toTake c.a c.b c.f c.σ t
abbrev dot (t : Finset ℕ) : Hy (Body θ) :=
  Suppress.modeDiff s.toTake c.v c.da c.db c.df c.σ t c.w

def column : Hy Page := Pure.wind c.cols c.y

def raw : Hy (Body θ) :=
  if c.r.voice then c.dot c.r.axes else c.base c.r.axes

/-- The discrepancy song, patched outside the suppression region. -/
def error : Hy (Song θ) :=
  Song.mk (Drive.loop c.column) (c.g.patch c.raw)

lemma agrees : Suppress.Agree c.g.region c.error.body c.raw := c.g.agree c.raw

lemma wave_energy (t) : Test.Energy s.toTake M (c.wave t) := by
  by_cases h : t = {0}
  · simpa only [wave, stem, ite_eq_left h] using c.pair.left.energy
  by_cases k : t = {1}
  · simpa only [wave, stem, ite_eq_right h, ite_eq_left k] using c.pair.right.energy
  · simpa only [wave, stem, ite_eq_right h, ite_eq_right k] using c.pair.both.energy

lemma echo_energy (t) : Test.Energy s.toTake M (c.echo t) := by
  by_cases h : t = {0}
  · simpa only [echo, stem, ite_eq_left h] using c.tag.left.energy c.w
  by_cases k : t = {1}
  · simpa only [echo, stem, ite_eq_right h, ite_eq_left k] using c.tag.right.energy c.w
  · simpa only [echo, stem, ite_eq_right h, ite_eq_right k] using c.tag.both.energy c.w

lemma modest : Modest c.y :=
  c.near.symm.modest (c.cast.regular _ c.r.subset)

lemma rows : Ev (OnCube c.r.axes (Row s.toTake c.σ)) :=
  c.cast.rows.mono fun h => h.subset c.r.subset

lemma root : Ev (vertex ∅ c.σ = s.toTake) := c.cast.root

lemma root_song : Ev (vertex ∅ c.song = c.cue) :=
  c.root.mono fun h => congrArg (fun t => c.v.song t c.w) h

lemma cue_zero (h : c.r.voice = false) : c.cue = 0 := by rw [cue, c.dummy h, map_zero]

lemma drive [UIdx] : c.error.drive = Drive.loop c.column := rfl

end Episode

/-! ## The actual variations -/

structure Note [Cusp.Engine] [Tracks] (τ σ : Take θ) (v : Voice) (w : ℂ) (o : Song θ) :
    Prop extends Row τ σ where
  plays : σ.Plays o
  drive : o.drive = v.drive σ w

namespace Episode

variable [Cusp.Engine] [Gear.Climate] [Tracks] (c : Episode s M)

lemma notes : Ev (OnCube c.r.axes (Note s.toTake c.σ c.v c.w c.song)) := by
  filter_upwards [c.rows, c.wind.plays] with i a b
  intro j hj
  have e := b (hj.trans c.r.subset)
  exact ⟨a hj, e.2.2 _, DFunLike.congr_fun e.1 _⟩

lemma note : Note s.toTake s.toTake c.v c.w c.cue := by
  apply ev_const.mp
  filter_upwards [c.notes, c.root, c.root_song] with i h a b
  have e : Note s.toTake (vertex ∅ c.σ) c.v c.w (vertex ∅ c.song) :=
    h.vertex (Finset.empty_subset _)
  rwa [a, b] at e

end Episode

/-! ## From gauge to jets -/

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} {x : HC E}
    {s t : Finset ℕ}

lemma unbox_coef (h : x ≲g[poly, p.box (box s)] 1) (ht : t ⊆ s) :
    coef t x ≲g[poly, p] 1 :=
  let ⟨_, b, m⟩ := h
  ⟨_, b.mono (fun h => Gauge.box_coeff (b := box s) h ht), m⟩

lemma unbox_vertex (h : x ≲g[poly, p.box (box s)] 1) (ht : t ⊆ s) :
    (vertex t x) ≲g[poly, p] 1 :=
  let ⟨_, b, m⟩ := h
  ⟨_, b.mono (fun h => Gauge.box_vertex h ht), m⟩

lemma unbox_J {G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ} {y : Hy F}
    (L : E →ₗ[ℝ] F → G) (h : x ≲g[poly, p.box (box s)] 1) (ht : t ⊆ s)
    (b : ∀ u : Hy E, u ≲g[poly, p] 1 → JetAt poly m 1 (L u) y) :
    JRegular t m (L x) y where
  cd := ev_cube.mpr fun a ha => (b _ (unbox_vertex h (ha.trans ht))).cd
  cost a ha := by
    simp only [coef_map]
    exact JAt.of_jet (b _ (unbox_coef h (ha.trans ht)))

def wall [AddCommGroup F] [Module ℝ F] : Ground F →ₗ[ℝ] (V 4 → F) :=
  ⟨⟨Ground.uncurry, by intros; rfl⟩, by intros; rfl⟩

end

/-! ## A single channel (field and slots) -/

variable [Cusp.Engine] [Gear.Climate] [Tracks]

structure Rod (g : Trim s M) (r : Rhythm)
    (b : HC (Body θ)) (o : Body θ) (p : Hy (Rhythm.Model Field)) (active : Bool) :
    Prop where
  root : Ev (vertex ∅ b = o)
  volume : b ≲g[poly, (Body.volume θ (wide s.P)).box (box two)] 1
  energy (t) : Test.Energy s.toTake M (p t)
  lower {t} : r.Part t → (t ≠ r.axes ∨ active = false) →
    Suppress.NearQuiet M (coef t b - Body.mk (p t) 0)

namespace Rod

variable {g : Trim s M} {r : Rhythm}
  {b : HC (Body θ)} {o : Body θ} {p : Hy (Rhythm.Model Field)} {a : Bool}
  (h : Rod g r b o p a)
  {x : Hy (V 4)} {z : Hy ℝ}
include h

lemma field (ht : Now s.P (x 0)) :
    JRegular r.axes (precision θ + 1) b.u.uncurry x := by
  refine unbox_J (wall.comp Body.u) h.volume r.subset ?_
  rintro v ⟨_, e, m⟩
  have lo : precision θ + 1 + 1 ≤ θ.S * 97 / 100 := by unfold precision; upar at g.valid.tower
  exact JetAt.of_bound m <| (e.and ht.interior).mono fun h =>
    let i := Ground.Iso_mono (Ground.Iso_of_le h.1.1 lo) Ioo_subset_Icc_self
    ⟨(Ground.Iso_class i isOpen_Ioo).at h.2, Ground.Iso_jnorm i isOpen_Ioo h.2⟩

lemma slots (ht : Now s.P z) :
    JRegular r.axes (precision θ + 1) b.slots z := by
  refine unbox_J Body.slots h.volume r.subset ?_
  rintro v ⟨_, e, m⟩
  have lo : precision θ + 1 + 1 ≤ θ.S * 96 / 100 := by unfold precision; upar at g.valid.tower
  exact JetAt.of_bound m <| (e.and ht.interior).mono fun h =>
    let i := Gauge.cube_mono (Gauge.cube_of_le h.1.2 lo) Ioo_subset_Icc_self
    ⟨(Ground.cube_contDiffOn i isOpen_Ioo).contDiffAt (isOpen_Ioo.mem_nhds h.2),
      Ground.cube_jnorm i isOpen_Ioo h.2⟩

/-- Leading patched error, zero in the matched channel. -/
def fault (_ : Rod g r b o p a) : Hy (Body θ) :=
  if a then g.patch (coef r.axes b - Body.mk (p r.axes) 0) else 0

lemma fault_field (ht : Now s.P (x 0)) :
    JetAt poly (precision θ+1) 1 h.fault.u.uncurry x := by
  cases a
  · exact (JetAt.zero (F := EAlg.Ten ℝ))
  · refine g.cut_jet ht ?_
    intro here
    have hi := (h.field ht).coeff _ (Finset.Subset.refl _)
    change JetAt _ _ _ (coef r.axes ((wall.comp Body.u) b)) x at hi
    simp only [coef_map] at hi
    have lo : precision θ + 1 ≤ θ.S * 98 / 100 := by unfold precision; upar at g.valid.tower
    exact hi.sub (((h.energy _).jet here).of_le (.of_forall lo))

lemma fault_slots (ht : Now s.P z) :
    JetAt poly (precision θ+1) 1 h.fault.slots z := by
  cases a
  · exact (JetAt.zero (F := Cusp.Slots θ))
  · have hi := (h.slots ht).coeff _ (Finset.Subset.refl _)
    simp only [coef_map] at hi
    exact hi.sub JetAt.zero

lemma score (hx : g.Lit x) :
    r.JScore x (precision θ) b.u.uncurry o.u.uncurry (fun t => (p t).uncurry)
      h.fault.u.uncurry where
  regular := (h.field hx.now).of_le (Nat.le_succ _)
  root := h.root.mono fun e => congrArg (fun b => b.u.uncurry) e
  tame := (JAt.of_jet (h.fault_field hx.now)).of_le (Nat.le_succ _)
  hits t ht := by
    change JSmall _ (coef t ((wall.comp Body.u) b) - (p t).uncurry - _) x
    simp only [coef_map]
    by_cases he : t ≠ r.axes ∨ a = false
    · have e : Ev ((if t = r.axes then h.fault.u.uncurry else 0) = 0) := by
        rcases he with h|rfl
        · exact .of_forall (ite_eq_right h)
        · exact .of_forall <| by intro; split <;> rfl
      let ⟨cd, tiny⟩ := (h.lower ht he).field hx.inside hx.now.limited
      exact (JAt.of_small cd tiny).congr (e.mono (by intro i e; rw [e, sub_zero]; exact .rfl))
    · simp at he
      rcases he with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      have e := g.cut_germ (Body.u (coef r.axes b - Body.mk (p r.axes) 0)) hx
      exact JAt.zero.congr (e.mono (fun m => m.mono fun _ e => sub_eq_zero.mpr e.symm))

lemma score_slots (hx : Now s.P z) :
    r.JScore z (precision θ) b.slots o.slots 0 h.fault.slots where
  regular := (h.slots hx).of_le (Nat.le_succ _)
  root := h.root.mono fun e => congrArg Body.slots e
  tame := (JAt.of_jet (h.fault_slots hx)).of_le (Nat.le_succ _)
  hits t ht := by
    simp only [coef_map, Pi.zero_apply]
    by_cases he : t ≠ r.axes ∨ a = false
    · have e : Ev ((if t = r.axes then h.fault.slots else 0) = 0) := by
        rcases he with h|rfl
        · exact .of_forall (ite_eq_right h)
        · exact .of_forall <| by intro; split <;> rfl
      let ⟨cd, tiny⟩ := (h.lower ht he).slots hx.limited
      exact (JAt.of_small cd tiny).congr (e.mono (by intro i e; rw [e, sub_zero (_ - _)]; exact .rfl))
    · simp at he
      rcases he with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      exact JAt.zero.congr (.of_forall (sub_eq_zero.mpr rfl).eventuallyEq)

end Rod

/-! ## Episode scores -/

namespace Episode

variable (c : Episode s M)

lemma base_formula {t} (ht : c.r.Part t) [UIdx] :
    c.base t = coef t c.σ.body - Body.mk (c.wave t) 0 := by
  rw [base, diff, coef_sub, model_coef ht]; rfl

lemma dot_formula {t} (ht : c.r.Part t) [UIdx] :
    c.dot t = coef t c.song.body - Body.mk (c.echo t) 0 := by
  rw [dot, Suppress.modeDiff, coef_sub, modeModel_coef ht]; rfl

lemma first :
    Rod c.g c.r c.σ.body s.body c.wave (!c.r.voice) where
  root := c.root.mono fun h => congrArg Take.body h
  volume := by
    obtain ⟨_, e, m⟩ := c.cast.table
    let L : Take.Image θ →ₗ[ℝ] Body θ :=
      ⟨⟨fun z => Body.mk z.1 z.2.1, by intros; rfl⟩, by intros; rfl⟩
    refine ⟨_, e.mono ?_, m⟩
    intro i h
    exact Gauge.box_map h L (fun _ z =>
      ⟨Ground.Iso_mono (Ground.Iso_of_le z.1 (by upar at c.g.valid.tower)) (subset_univ _),
        Gauge.cube_mono (Gauge.cube_of_le z.2.1 (by
          unfold Turf.pitch Turf.sound Turf.cash; upar at c.g.valid.tower)) (subset_univ _)⟩)
  energy := c.wave_energy
  lower ht h := by
    simp only [← base_formula, ht]
    exact c.low _ ht (by simpa using h)

lemma second :
    Rod c.g c.r c.song.body c.cue.body c.echo c.r.voice where
  root := c.root_song.mono fun h => congrArg Song.body h
  volume := c.wind.low c.w
  energy := c.echo_energy
  lower ht h := by
    simp only [← dot_formula, ht]
    exact c.tangent _ ht h

lemma fault_1 [UIdx] : c.first.fault = c.r.main c.error.body := by
  simp only [Rod.fault, ← c.base_formula c.r.top, error, Song.body_mk, raw, Rhythm.main]
  cases c.r.voice <;> rfl

lemma fault_2 [UIdx] : c.second.fault = c.r.echo c.error.body := by
  simp only [Rod.fault, ← c.dot_formula c.r.top, error, Song.body_mk, raw, Rhythm.echo]
  have e (v : Bool) (u w : Body θ) :
      (if v then c.g.patch u else 0) =
      (if v then c.g.patch (if v then u else w) else 0) := by cases v <;> rfl
  exact e ..

variable {x : Hy (V 4)} {t : Hy ℝ}

lemma field (ht : Now s.P (x 0)) :
    JetAt poly (precision θ + 1) 1 c.error.u.uncurry x := by
  cases h : c.r.voice
  · simpa only [↓fault_1, Rhythm.main, h] using! c.first.fault_field ht
  · simpa only [↓fault_2, Rhythm.echo, h] using! c.second.fault_field ht

lemma slots (ht : Now s.P t) :
    JetAt poly (precision θ + 1) 1 c.error.slots t := by
  cases h : c.r.voice
  · simpa only [↓fault_1, Rhythm.main, h] using! c.first.fault_slots ht
  · simpa only [↓fault_2, Rhythm.echo, h] using! c.second.fault_slots ht

lemma power : Suppress.Power s.toTake c.error.body :=
  ⟨fun _ ht => c.field (c.g.now ht), fun _ ht => c.slots (c.g.now ht)⟩

lemma score (hx : c.g.Lit x) :
    c.r.JStrikes x (precision θ)
      c.σ.u.uncurry c.song.u.uncurry s.u.uncurry c.cue.u.uncurry
      (fun t => (c.wave t).uncurry) (fun t => (c.echo t).uncurry)
      c.error.u.uncurry where
  val := by
    cases h : c.r.voice <;>
      simpa only [↓fault_1, Rhythm.main, h] using! c.first.score hx
  dot := by
    cases h : c.r.voice <;>
      simpa only [↓fault_2, Rhythm.echo, h] using! c.second.score hx
  dummy h := by rw [c.cue_zero h]; exact .of_forall rfl

lemma score_slots (ht : Now s.P t) :
    c.r.JStrikes t (precision θ)
      c.σ.slots c.song.slots s.slots c.cue.slots 0 0 c.error.slots where
  val := by
    cases h : c.r.voice <;>
      simpa only [↓fault_1, Rhythm.main, h] using! c.first.score_slots ht
  dot := by
    cases h : c.r.voice <;>
      simpa only [↓fault_2, Rhythm.echo, h] using! c.second.score_slots ht
  dummy h := by rw [c.cue_zero h]; exact .of_forall rfl

include c in
lemma small {f : Hy Field} (ht : Now s.P t) (h : Test.Energy s.toTake M f) :
    JSmall (precision θ) f.uncurry (s.tip.tip t) :=
  let lo : precision θ ≤ θ.S * 98 / 100 := by unfold precision; upar at c.g.valid.tower
  ⟨((h.jet (c.g.red ht).here).of_le (.of_forall lo)).cd,
    AtMost.zero.mono (.of_ev_eq (h.red ht.limited))⟩

lemma red_score (ht : Now s.P t) :
    c.r.JStrikes (s.tip.tip t) (precision θ)
      c.σ.u.uncurry c.song.u.uncurry s.u.uncurry c.cue.u.uncurry
      0 0 c.error.u.uncurry :=
  (c.score (c.g.red ht)).erase (fun _ _ => c.small ht (c.wave_energy _))
    (fun _ _ => c.small ht (c.echo_energy _))

include c in
lemma middle : Suppress.level θ ≤ precision θ := by
  unfold Suppress.level Turf.xt precision
  upar at c.g.valid.tower

include c in
lemma high : Cusp.buffer θ + 100 ≤ precision θ := by
  unfold Cusp.buffer Cusp.N precision
  upar at c.g.valid.tower

lemma field_m {m} (hm : m ≤ precision θ) (ht : Now s.P (x 0)) :
    JetAt poly m 1 c.error.u.uncurry x :=
  (c.field ht).of_le (.of_forall (hm.trans (Nat.le_succ _)))

lemma slots_m {m} (hm : m ≤ precision θ) (ht : Now s.P t) :
    JetAt poly m 1 c.error.slots t :=
  (c.slots ht).of_le (.of_forall (hm.trans (Nat.le_succ _)))

lemma soft : Soft s.toTake c.error.u :=
  fun _ => c.field_m (by have := c.high; omega)

lemma class_error {m} (hm : m ≤ precision θ) :
    Ev (c.error.u.Class m s.slab) := by
  unfold Ground.Class
  rw [ev_forall]
  intro t
  rw [ev_imp]
  intro ht
  rw [ev_forall]
  intro y
  exact (c.field_m hm (x := tx t y) (by simpa only [tx_zero] using c.g.now ht)).cd

lemma qclass {m} (hm : m ≤ precision θ) :
    Ev (c.error.tip.QClass m s.slab) := by
  unfold Cusp.Input.QClass
  rw [ev_forall]
  intro t
  rw [ev_imp]
  intro ht
  exact (c.slots_m hm (c.g.now ht)).cd

/-! ## Criteria for capture -/

structure Captured : Prop where
  approx : Suppress.Approx s.toTake c.g.region c.error
  soft : Soft s.toTake (s.drem c.error)
  alias' : ∃ x, Suppress.Alias s.toTake c.g.region c.error x

def Wave : Prop :=
  ∀ x : Hy (V 4), c.g.Lit x → Ev (x 0 ∈ s.slab) →
    Generic.Close ((s.linF true c.error.u).uncurry x) 0

def Slots : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ s.slab) →
    Generic.Close (deriv c.error.slots t) (s.tip.dfield c.error.tip t)

def Playback : Prop := ∃ u v, Borrow c.g c.error u v

lemma capture [LawAPI] [Ground.RegAPI] [Ha.PanelAPI] [Ha.StateAPI]
    (f : c.Wave) (q : c.Slots) (p : c.Playback) :
    c.Captured := by
  obtain ⟨_, _, b⟩ := p
  have z : Now s.P 0 := c.g.now (.of_forall ⟨le_rfl, c.g.pos.le⟩)
  exact {
    approx := {
      wave := {
        smooth := c.class_error c.middle
        bound := fun _ _ ht => (c.field_m c.middle (c.g.now ht)).bound
        resid := fun x hx ht => close_zero.mp (f x (c.g.lit (c.g.now ht) hx) ht) }
      slots := c.qclass (by have := c.high; omega)
      law := q }
    soft := b.remainder
    alias' := b.aliased (c.slots z).val }

end Episode
end

/-!
# Reduction of comparison to capture of episodes

Cd3, Cf, Xp. Here we supply the exact echo checked on aliases,
including the voice (twisted echo). Reduce the suppression offers,
and hence the comparison API, to the single target that every episode
is captured.

All the remaining analysis can be done with a single episode,
with no inductions over cube axes and no echo arguments.
-/

open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves
open Set Filter SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open scoped WaveFast

variable {θ : Turf} {s : Show θ} {M : Mold}

def Resolution [Cusp.Engine] [Gear.Climate] [Tracks] : Prop :=
  ∀ {θ : Turf} {s : Show θ} {M : Mold} (c : Episode s M), c.Captured

lemma kappa [Tracks] {τ : Take θ} (g : τ.Ready) : 0 < τ.rates.κ :=
  pos_of_mul_pos_right g.gamma (show 0 ≤ θ.α ^ 9 by unfold Turf.α; positivity)

/-! ## Empty echo for base episodes -/

namespace Hushed

open Test

def mute : Voice := ⟨1, 0, 0, 0⟩

lemma ok {τ : Take θ} (h : θ.Valid) : mute.OK τ 0 where
  rate := by simp [mute]
  lower := neg_nonpos.mpr (by unfold Turf.α; positivity)
  upper := by show 0 ≤ _; positivity
  depth := by simp [mute]; upar at h.tower
  nonneg := by simp [mute, Weyl.Mono.order]
  order := by simp [mute, Weyl.Mono.order]

lemma tag (p : Page) : mute.tag θ p = 0 := by
  have : mute.word = 0 := map_zero _
  rw [Voice.tag, this, map_zero]

lemma song [Tracks] (τ : Take θ) : mute.song τ = 0 := by
  rw [Voice.song, Voice.drive, tag, map_zero, map_zero]

lemma wind [Tracks] [StateAPI] {τ : Take θ} (σ : HC (Take θ)) (h : θ.Valid) :
    WindCube τ mute σ where
  ok := ⟨_, ok h⟩
  plays := by
    simp only [tag, song]
    exact .of_forall fun _ => ⟨(map_zero _).trans (map_zero _).symm,
      (map_zero _).trans (smul_zero _).symm, fun _ => .zero⟩
  low w := by
    simp only [song]
    exact ⟨0, .of_forall (Body.volume_valid.box _).zero, .const _⟩
  high w := by
    simp only [song, Cx.zero_apply, map_zero]
    exact ⟨0, .of_forall (StateAPI.st_valid.box _).zero, .const _⟩

variable {τ : Take θ}

lemma input [Tracks] [StateAPI] (g : τ.Ready) (lo : ℝ) :
    WInput .base τ lo 0 1 := by
  have z : tsupport ((0 : Song θ).tape 0) = ∅ := tsupport_zero
  exact .of_periodic_play (kappa g).le .zero (map_zero _) rfl zero_lt_one
    (by rw [z]; exact empty_subset _) (by intro y hy; rw [z] at hy; exact hy.elim)

lemma state (τ : Take θ) (x) : dstate τ 0 x = 0 := by
  apply Prod.ext
  · change (Ha.orthodox.denv τ.scene τ.u 0).uncurry x = _
    rw [Ha.orthodox.denv_zero]; rfl
  · exact congrFun Rhythm.Op.j2.zero x

lemma cost (τ : Take θ) (f : Field) (x) : dresidual τ 0 f 0 x = 0 := by
  have R : residual τ 0 x = 0 := by
    simpa only [zero_smul] using residual_smul (p := (0 : Field)) (x := x) (τ := τ) 0
  rw [dresidual, R, zero_add, dl, state, map_zero]
  simp [WJ.LC.resid, WJ.boxJet, WJ.LC.lower, WJ.LC.a, WJ.LC.b, WJ.LC.c]

lemma cost_two (τ : Take θ) (g h : Field) (x) :
    dbill τ 0 g h 0 0 x = 0 := by
  have E : WJ.j2 (0 : Field).uncurry x = 0 := congrFun Rhythm.Op.j2.zero x
  rw [dbill, state, map_zero, bill, bill, E, map_zero, map_zero]
  simp

lemma energy : Energy τ M 0 :=
  ⟨fun _ => JetAt.zero, fun _ => .of_forall jnorm_zero_fun, fun _ => Fades.zero _⟩

lemma cross (u : Hy Field) : CrossWeak τ M 0 u := by
  intro b x hx
  have E : WJ.j1 (0 : Field).uncurry = 0 := Rhythm.Op.j1.zero
  simp only [E, Pi.zero_apply, map_zero, zero_apply]
  exact Fades.zero _

lemma silk : Silk θ M 0 := ⟨0, fun _ _ => ⟨JetAt.zero, .rfl⟩⟩

variable [Cusp.Engine] [Tracks]

lemma playback (τ : Take θ) w p : dplay τ mute w p = 0 := by
  rw [dplay, song, Cx.zero_apply, LinearMap.map_zero, tag, map_zero, Cx.zero_apply, Cusp.Input.dplay, map_zero]
  change 0 + τ.tip.play _ _ 0 = 0
  rw [map_zero, add_zero]

lemma shade (a : Hy Single) : Shade τ M a mute 0 where
  energy _ := energy
  twist := .of_forall fun _ _ _ => rfl
  silk w := by simp only [playback, sub_zero]; exact silk
  tiny w _ := by simp only [Cx.zero_apply, song, cost]; exact fun _ => .rfl

lemma tagging [StateAPI] (g : τ.Ready) (a b : Hy Single) (f : Hy Field) :
    Tagging τ M a b f mute 0 0 0 where
  song w := by
    rw [song, Cx.zero_apply]
    simpa [mute] using! input g M.lo
  left := shade _
  right := shade _
  both := {
    energy := fun _ => energy
    twist := .of_forall fun _ _ _ => rfl
    silk := fun _ => silk
    left := fun _ => cross _
    right := fun _ => (cross _).swap
    tiny := fun _ _ => by simp only [song, Cx.zero_apply, cost, cost_two, add_zero]; exact fun _ => .rfl }

omit [Cusp.Engine] in
lemma quiet (t : Finset ℕ) (σ : HC (Take θ)) :
    Suppress.NearQuiet M (Suppress.modeDiff τ mute 0 0 0 σ t 0) := by
  have z (τ : Take θ) [UIdx] [CIdx] : modeModel τ mute 0 0 0 0 = 0 := by
    simp only [modeModel, song, blend, Song.u, map_zero, smul_zero, add_zero]
    rfl
  simp only [Suppress.modeDiff, z, song, map_zero, sub_self, coef_zero]
  exact ⟨fun _ _ => ⟨(JAt.zero (p := True)).cd, JAt.zero.small⟩,
    fun _ => ⟨(JAt.zero (p := True)).cd, JAt.zero.small⟩⟩

end Hushed

variable [Cusp.Engine]

/-! ## Echo on slicing -/

section
variable {τ : Take θ} (h : τ.Basic)
include h

lemma shift_tip : τ.tip.shift ((1 : ℤ)*τ.P) = τ.tip := by
  rw [Int.cast_one, one_mul]
  exact Prod.ext rfl (Prod.ext (funext h.periodic.s) (Prod.ext
    (funext h.periodic.u) (funext h.periodic.q)))

variable [Cusp.EmitAPI]

lemma shift_dcusp {o : Song θ} (b : Cusp.Fed θ τ.P o.tape) (t) :
    τ.dcusp (Song.shift τ.P 1 o) t = τ.dcusp o (t + (1 : ℤ)*τ.P) := by
  obtain ⟨_, p, a⟩ := h.tape
  have e := Cusp.EmitAPI.dshift h.valid h.pos (Cusp.fed_const p a) b 1
    (v := o.tip) (t := t) (h.reg.view trivial)
  rw [shift_tip h] at e
  exact e

lemma shift_field {o : Song θ} (b : Cusp.Fed θ τ.P o.tape) :
    τ.drem (Song.shift τ.P 1 o) = fun t => τ.drem o (t + τ.P) := by
  funext t
  rw [Take.drem_apply, Take.drem_apply, Pi.sub_apply, Pi.sub_apply, shift_dcusp h b]
  rw [show t + τ.P = t + (1 : ℤ)*τ.P by simp]
  rfl

lemma slice_echo [Tracks] [LawAPI] {o p : Song θ}
    (b : Cusp.Fed θ τ.P o.tape) (shift : Song.shift τ.P 1 o = p)
    (a : (τ.drem o).Class 1 τ.slab) (z : (τ.drem p).Class 1 τ.slab) :
    τ.slice τ.P o = τ.slice 0 p := by
  subst p
  apply State.ext
  · rw [LawAPI.slice_pair a ⟨h.pos.le, le_rfl⟩, LawAPI.slice_pair z ⟨le_rfl, h.pos.le⟩,
      shift_field h b]
    apply Prod.ext
    · simp
    · funext x
      simp only [Ground.snd_pair, Ground.dt]
      rw [deriv_comp_add_const (fun t => τ.drem o t x), zero_add]
  · rw [LawAPI.slice_slots, LawAPI.slice_slots]
    change _ = o.slots (0 + (1 : ℤ)*τ.P)
    rw [Int.cast_one, one_mul, zero_add]

end

variable [Gear.Climate] [Tracks]

lemma Trim.shift_wave (g : Trim s M) (u v : Field)
    (e : ∀ x ∈ M.cap 1, u.uncurry (x + tx s.P 0) = v.uncurry x) :
    Body.shift s.P 1 (g.patch (Body.mk u 0)) = g.patch (Body.mk v 0) := by
  refine Body.ext ?_ rfl
  funext t y
  show g.cut u (t+(1 : ℤ)*s.P) y = _
  rw [Int.cast_one, one_mul]
  exact g.cut_echo e t y

namespace Episode

variable (c : Episode s M)

/-- Slicing respects shift between error songs. -/
lemma seam [Cusp.EmitAPI] [LawAPI] (c' : Episode s M)
    (c₁ : c.Captured) (c₂ : c'.Captured)
    (shift : Ev (Song.shift s.P 1 c.error = c'.error)) :
    Ev (s.slice s.P c.error = s.slice 0 c'.error) := by
  filter_upwards [c₁.soft.reg c.g.pos, c₂.soft.reg c.g.pos, shift] with i h h' e
  obtain ⟨_, p, b⟩ := Suppress.cast_wrap c.cast c.y
  exact slice_echo c.g.base_on.toBasic (show Cusp.Fed θ s.P (fun _ => c.column) from
    Cusp.fed_const p b) e h h'

lemma echo_period (t) : Test.Echo s.toTake M (c.wave t) := by
  by_cases h : t = {0}
  · simpa only [wave, stem, ite_eq_left h] using c.pair.left.echo
  by_cases k : t = {1}
  · simpa only [wave, stem, ite_eq_right h, ite_eq_left k] using c.pair.right.echo
  · simpa only [wave, stem, ite_eq_right h, ite_eq_right k] using c.pair.both.echo

lemma shift_base (b : c.r.voice = false) :
    Ev (Song.shift s.P 1 c.error = c.error) := by
  filter_upwards [c.rows, c.echo_period c.r.axes] with i rows echo
  refine Song.ext rfl ?_
  change Body.shift s.P 1 (c.g.patch c.raw) = c.g.patch c.raw
  rw [raw, ite_eq_right (by simp [b]), c.base_formula c.r.top, map_sub, map_sub,
    c.g.shift_wave _ _ echo, c.g.patch_shift, ← coef_map]
  rw [coef_congr (y := c.σ.body)]
  intro j hj
  have h := rows hj
  apply Body.ext
  · funext t
    rw [Body.u_shift, Int.cast_one, one_mul, ← h.P]
    exact h.on.periodic.u _
  · funext t
    rw [Body.slots_shift, Int.cast_one, one_mul, ← h.P]
    exact h.on.periodic.q _

lemma capsule [Cusp.EmitAPI] [LawAPI] (h : c.Captured) (b : c.r.voice = false) :
    Suppress.Capsule s.toTake c.g.region (c.base c.r.axes) (Drive.loop c.column) := by
  have a := c.agrees
  simp only [raw, b, Bool.false_eq_true, ite_false] at a
  exact ⟨_, a, ⟨h.approx, c.seam c h h (c.shift_base b), h.alias'⟩, c.power,
    .of_forall rfl, c.shift_base b⟩

end Episode

/-! ## Offers -/

open Test

variable {a b : Hy Single} {f : Hy Field} {n : ℕ} {cols : Fin n → Page}
  {σ : HC (Take θ)} {d : HC (V n)}

omit [Cusp.Engine] [Gear.Climate] [Tracks] in
private lemma near_of_quiet {u : Hy (Body θ)} (h : Quiet M u) :
    Suppress.NearQuiet M u :=
  ⟨fun hx _ => h.field hx trivial, fun _ => h.slots trivial⟩

variable [Cusp.EmitAPI] [LawAPI]

lemma Resolution.offer [StateAPI]
    (resolve : Resolution) (grid : Grid s M) (pair : Pair s M a b f)
    (cast : Cast s.toTake a b cols σ d) :
    Suppress.Offer s.toTake M a b f cols σ d := by
  intro t ht ne ih k hk y near
  let c : Episode s M := {
    g := ⟨grid, k, hk⟩
    r := ⟨t, ht, ne, false⟩
    pair := pair
    cast := cast
    y := y
    near := near
    off := by intro h; cases h
    low := fun u hu h =>
      near_of_quiet ((ih u (Finset.ssubset_iff_subset_ne.mpr
        ⟨hu.subset, h.resolve_right Bool.false_ne_true⟩)).2 u (Finset.Subset.refl _))
    tag := Hushed.tagging grid.ready _ _ _
    wind := Hushed.wind _ grid.valid
    w := 0
    dummy := fun _ => rfl
    tangent := fun _ _ _ => Hushed.quiet _ _
    .. }
  exact c.capsule (resolve c) rfl

variable {v : Voice} {da db df : Hy (Cx Field)}

section
omit [Cusp.EmitAPI] [LawAPI]

omit [Gear.Climate] in
private lemma stem_twist (tag : Tagging s.toTake M a b f v da db df) (t) :
    Twist s.toTake M v.z (stem da db df t) := by
  by_cases h : t = {0}
  · simpa only [stem, ite_eq_left h] using tag.left.twist
  by_cases k : t = {1}
  · simpa only [stem, ite_eq_right h, ite_eq_left k] using tag.right.twist
  · simpa only [stem, ite_eq_right h, ite_eq_right k] using tag.both.twist

omit [Cusp.Engine] [Gear.Climate] in
private lemma line [UIdx] (r : Rhythm) (w : ℂ) :
    Suppress.modeDiff s.toTake v da db df σ r.axes w =
      coef r.axes (v.song σ w).body - Body.mk ((stem da db df r.axes) w) 0 := by
  rw [Suppress.modeDiff, coef_sub, modeModel_coef r.top]
  unfold stem
  split
  · rfl
  · split <;> rfl

/- Package the error family linearly over complex amplitudes. -/

def coil (g : Trim s M) (cols : Fin n → Page)
    (σ : HC (Take θ)) (v : Voice) (da db df : Hy (Cx Field))
    (r : Rhythm) : Hy (Cx (Song θ)) where
  toFun w := Song.mk (Drive.loop (Pure.wind cols 0))
    (g.patch (Suppress.modeDiff s.toTake v da db df σ r.axes w))
  map_add' x y := by
    simp only [line, map_add, coef_add, map_zero]
    apply Song.ext
    · exact (add_zero _).symm
    · rw [show ∀ a b : Field, (Body.mk (a+b) 0 : Body θ) =
        Body.mk a 0 + Body.mk b 0 from fun _ _ => Body.ext rfl (add_zero _).symm]
      rw [add_sub_add_comm, map_add]; rfl
  map_smul' u w := by
    simp only [line, map_smul, coef_smul, map_zero, RingHom.id_apply]
    apply Song.ext
    · exact (smul_zero _).symm
    · rw [show ∀ a : Field, (Body.mk (u • a) 0 : Body θ) =
        u • Body.mk a 0 from fun _ => Body.ext rfl (smul_zero _).symm,
        ← smul_sub, map_smul]
      rfl

private lemma coil_apply [UIdx] (g : Trim s M) (r : Rhythm) (w : ℂ) :
    (coil g cols σ v da db df r) w = Song.mk (Drive.loop (Pure.wind cols 0))
      (g.patch (Suppress.modeDiff s.toTake v da db df σ r.axes w)) := rfl

private lemma coil_shift (cast : Cast s.toTake a b cols σ d)
    (tag : Tagging s.toTake M a b f v da db df)
    (wind : WindCube s.toTake v σ)
    (g : Trim s M) (r : Rhythm) :
    Ev (Cx.map (Song.shift s.P 1) (coil g cols σ v da db df r) =
      v.z • coil g cols σ v da db df r) := by
  filter_upwards [cast.rows, wind.plays, stem_twist tag r.axes] with i rows plays twist
  apply Cx.ext
  intro w
  rw [Cx.map_apply, Cx.smul_apply, coil_apply, coil_apply]
  refine Song.ext rfl ?_
  let F (x) := Suppress.modeDiff s.toTake v da db df σ r.axes x
  change Body.shift s.P 1 (g.patch (F w)) = g.patch (F (w*v.z))
  unfold F
  rw [line, line, map_sub, map_sub, map_sub,
    g.shift_wave _ _ (fun x hx => twist x hx w),
    g.patch_shift, ← coef_map]
  rw [coef_congr (y := (v.song σ (w*v.z)).body)]
  intro j hj
  rw [← (rows (hj.trans r.subset)).P]
  exact congrArg Song.body (DFunLike.congr_fun (plays (hj.trans r.subset)).2.1 w)

end

lemma Resolution.mode_offer (resolve : Resolution)
    (grid : Grid s M) (pair : Pair s M a b f) (cast : Cast s.toTake a b cols σ d)
    (tag : Tagging s.toTake M a b f v da db df)
    (wind : WindCube s.toTake v σ)
    (mate : Mated s.toTake M a b f σ d two) :
    Suppress.ModeOffer s.toTake M v da db df σ := by
  intro t ht ne ih k hk
  let g : Trim s M := ⟨grid, k, hk⟩
  let r : Rhythm := ⟨t, ht, ne, true⟩
  have z := mate.1 t ht
  simp only [coef_zero] at z
  let c (w : ℂ) : Episode s M := {
    g := g
    r := r
    pair := pair
    cast := cast
    y := 0
    near := z
    off := fun _ => .of_forall rfl
    low := fun _ hu _ => near_of_quiet (mate.2 _ (hu.subset.trans ht))
    tag := tag
    wind := wind
    w := w
    dummy := by intro h; cases h
    tangent := fun u hu h => ih u (Finset.ssubset_iff_subset_ne.mpr
      ⟨hu.subset, h.resolve_right (by decide : true ≠ false)⟩) w
    .. }
  have H w := resolve (c w)
  have shift := coil_shift cast tag wind g r
  have eqn [UIdx] (w : ℂ) : (coil g cols σ v da db df r) w = (c w).error := by
    rw [coil_apply]
    rfl
  refine ⟨_, shift, ?_⟩
  simp only [eqn]
  intro w
  have shift' : Ev (Song.shift s.P 1 (c w).error = (c (w*v.z)).error) := by
    filter_upwards [shift] with i h
    rw [← eqn, ← eqn, ← Cx.map_apply, h, Cx.smul_apply]
  refine ⟨(c w).agrees, (H w).approx, (c w).power, ?_,
    (c w).seam _ (H w) (H (w*v.z)) shift',
    (H w).alias'⟩
  change Ev (Drive.loop (Pure.wind cols 0) = 0)
  simp only [map_zero]
  exact .of_forall trivial

/-! ## Comparison -/

omit [Cusp.EmitAPI] [LawAPI] [Gear.Climate] [Cusp.Engine] in
lemma WindCube.rate {τ : Take θ}
    (h : WindCube τ v σ) (g : τ.Ready) :
    Real.exp (-τ.γ * τ.P) ≤ ‖v.z‖ := by
  obtain ⟨_, ok⟩ := h.ok
  rw [ok.rate]
  apply Real.exp_le_exp.mpr
  unfold Take.γ
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ok.lower (kappa g).le) g.pos.le

attribute [local instance] makeCut

variable [Cal.SiteCore] [Cal.SiteData] [Stage] [StoryAPI] [LatchAPI] [PaletteAPI]

omit [Cusp.EmitAPI] [LawAPI] in
lemma toGrid {e : Cal.Env} {laser : Bool} {s : Show e.θ}
    (h : Rendered e laser s) (p : Joined s M a b f) :
    Grid s M :=
  ⟨Pair.vocal p, h.bare.ready, h.bare.hem.laid.inside, h.built⟩

variable [StateAPI] [PinAPI] [Life.LifeAPI] [Green.Fast] [Green.Cold] [Green.Dichotomy] [MoldAPI]

theorem compareOfResolution (resolve : Resolution) : @CompareAPI _ _ _ makeCut where
  pbh hs := by
    obtain ⟨N, k⟩ := Suppress.pins hs.bare.ready
    refine ⟨N, fun M _ => ?_⟩
    obtain ⟨ps, pin⟩ := k (M.cap 1)
    exact ⟨ps, fun p c =>
      let g := toGrid hs p
      (resolve.offer g p c).pbh g.run pin c⟩
  compare hs st _ p c :=
    let g := toGrid hs p
    (resolve.offer g p c).stable g.run st c
  mode hs st _ p c t w m :=
    let g := toGrid hs p
    (resolve.mode_offer g p c t w m).stable g.run st (w.rate g.ready) c.root

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
