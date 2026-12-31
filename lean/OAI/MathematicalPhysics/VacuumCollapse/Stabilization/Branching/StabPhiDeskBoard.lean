module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Cabin
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Pure
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopBoxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# The pure tape local solver

Central argument, leading to `PureAPI`. Here we construct the solver
at a fixed square system, assuming also the columns (`rod`) for detuning.
Deducing such columns, packaging and the final secant result come later.

Parts:
* Block inversion and the kernel test on genuine solutions.
* Stage and inputs; `Line` for controlled cubes.
* The testing map `score`, edge calibration and actual solving.
  `Ready` for scenario, `Lights` for illuminated cubes.
  Invertibility from the compact echo term and the kernel test,
  then rootability on the halo.
  See `Ready.invert`, `Board.deck`, `Rolling`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

/-!
# Tools for a pure-tape chart

Includes index-zero inversion and bounds for probes.
-/

section
open SmoothBranching

open Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology SmoothBranching.FastInstances

/-! ## Inverting an index-zero block -/

namespace Stab.Pure.Block
open SmoothBranching.Stab

open ContinuousLinearMap

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem index_zero (A : X →L[ℝ] X)
    (cp : IsCompactOperator (1 - A : X →L[ℝ] X))
    (inj : ∀ x, A x = 0 → x = 0) : Function.Bijective A := by
  rcases cp.hasEigenvalue_or_mem_resolventSet one_ne_zero with e | r
  · obtain ⟨x,h⟩ := e.exists_hasEigenvector
    have sub := h.apply_eq_smul
    rw [one_smul] at sub
    exact False.elim (h.2 (inj x (sub_eq_self.mp sub)))
  · change IsUnit (algebraMap ℝ (X →L[ℝ] X) 1 - (1 - A)) at r
    rwa [map_one, sub_sub_cancel, isUnit_iff_bijective] at r

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem invert (A : X × E →L[ℝ] X × F)
    (rank : Module.finrank ℝ E = Module.finrank ℝ F)
    (inj : ∀ x, A x = 0 → x = 0)
    {p : Gauge X} (v : p.Valid) (cp : ∀ r, IsCompact {x | p x r})
    (bd : ∀ x : Hy (X × E), Ev (‖x‖ ≤ 1) → (A x).1 - x.1 ≲g[p] 1) :
    A.IsInvertible := by
  obtain ⟨C,_,_,h⟩ :=
    v.evValid.uniform_const (fun x => ‖x‖ ≤ 1) (fun x => (A x).1 - x.1) 1 bd
  obtain ⟨_,h⟩ := h.exists_point
  obtain ⟨iso⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq rank.symm
  let g := (ContinuousLinearEquiv.refl ℝ X).prodCongr iso.toContinuousLinearEquiv
  let D : X × E →L[ℝ] X × E := g.toContinuousLinearMap.comp A
  have comp : IsCompactOperator (1-D : X × E →L[ℝ] X × E) := by
    have e : Continuous (fun x => ((1-D : X × E →L[ℝ] X × E) x).2) :=
      (1-D).continuous.snd
    refine ⟨_, (cp C).prod (isCompact_closedBall ((1-D : X × E →L[ℝ] X × E) 0).2 1), ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds 0 zero_lt_one,
      (e.tendsto 0).eventually (Metric.closedBall_mem_nhds _ zero_lt_one)]
      with x hx hx'
    have r := v.neg (h x (by simpa using hx))
    rw [neg_sub] at r
    exact ⟨r,hx'⟩
  have bi := index_zero D comp (fun x h => inj x (g.injective (h.trans (map_zero g).symm)))
  have bj : Function.Bijective A := (Function.Bijective.of_comp_iff' g.bijective A).mp bi
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr bj.1)
    (LinearMap.range_eq_top.mpr bj.2), rfl⟩

end Stab.Pure.Block

/-! ## Probes -/

namespace Stab.Pure.Desk
open SmoothBranching.Stab

open Phi Phi.Cabin Branching.EAlg SmoothBranching.EAlg Branching.Gear SmoothBranching.Gear Branching.Ground SmoothBranching.Ground
open scoped FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

variable {θ : Turf} {n m : ℕ} (p : Fin m → Probe θ n)

theorem near_pins {a : V n} {b : Body θ} {x : Hy (V n)} {y : Hy (Body θ)}
    (ha : Near (𝓝 a) x) (hu : Near (𝓝 b.u) y.u) (hs : Near (𝓝 b.slots) y.slots) :
    Near (𝓝 (pins p (a,b))) (pins p (x,y)) := by
  refine near_pi.mpr fun i => ?_
  simp only [pins_apply]
  cases p i with
  | coeff j => exact near_pi.mp ha j
  | field t z g =>
    exact (g.continuous_of_finiteDimensional.tendsto _).comp (near_pi.mp (near_pi.mp hu t) z)
  | slot t g =>
    exact (g.continuous_of_finiteDimensional.tendsto _).comp (near_pi.mp hs t)

theorem bounded_near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {x : Hy F} :
    x ≲g[Gauge.ofNorm] 1 ↔ ∃ a, Near (𝓝 a) x := by
  rw [Gauge.ofNorm_valid.evValid.bound_one]
  constructor
  · rintro ⟨_,_,b⟩; exact exists_near_of_norm_le b
  · rintro ⟨_,n⟩
    obtain ⟨_,p,b⟩ := n.bounded
    exact ⟨_,p,b.mono fun h => h.le⟩

variable [RegAPI]

theorem bounded_pins {x : Hy (V n)} {y : Hy (Body θ)}
    (ok : θ.Valid) (ha : x ≲g[Gauge.ofNorm] 1)
    (hu : y.u ≲g[low θ] 1)
    (hs : y.slots ≲g[grain θ 2] 1) :
    pins p (x,y) ≲g[Gauge.ofNorm] 1 := by
  have i : y.u ≲g[Iso 0 univ] 1 := hu.fit_iso (by turf_pay ok)
  obtain ⟨a,h⟩ := bounded_near.mp ha
  obtain ⟨u,n,_⟩ := i.relay_field
  obtain ⟨s,g,_⟩ := hs.relay_limit
  exact bounded_near.mpr ⟨_,near_pins p (b := .mk u s) h n g⟩

theorem box_pins {B : Hy Box} {x : HC (V n)} {y : HC (Body θ)}
    (ok : θ.Valid) (ha : x ≲g[Gauge.ofNorm.box B] 1)
    (hu : y.u ≲g[(low θ).box B] 1)
    (hs : y.slots ≲g[(grain θ 2).box B] 1) :
    pins p (x,y) ≲g[Gauge.ofNorm.box B] 1 := by
  let w : Gauge (Body θ) := (low θ).prod (grain θ 2)
  have v : EvValid w :=
    (WS_valid.prod (Gauge.ofNorm_valid.cube _ _)).evValid
  have a : (x,y) ≲g[(Gauge.ofNorm.prod w).box B] 1 :=
    (normOK.box_prod_iff v).mpr ⟨ha,
      (WS_evValid.box_prod_iff (normOK.cube _ _)).mpr ⟨hu,hs⟩⟩
  apply a.box_map normOK (pins p)
  intro f h
  obtain ⟨h₁,h₂⟩ := (normOK.prod_iff v).mp h
  obtain ⟨g,u⟩ := (WS_evValid.prod_iff (normOK.cube _ _)).mp h₂
  exact bounded_pins p ok h₁ g u

/-! ## Probe derivatives -/

variable [Cusp.Engine]

theorem slopes {x y : Hy (Take θ)} {δ : Hy ℝ} {t : Take θ} {q : Page} {s : Song θ}
    (c : Capture t x y δ q s)
    {u v : Hy (V n)} {a : V n} (h : Near (𝓝 a) (δ⁻¹ • (v - u))) :
    Near (𝓝 (pins p (a,s.body)))
      (δ⁻¹ • (pins p (v,y.body) - pins p (u,x.body))) :=
  (near_pins p (y := δ⁻¹ • (y.body - x.body)) (b := s.body)
    h c.near_body (near_grain c.ds)).congr
      (.of_forall (by intro; rw [← map_sub, ← map_smul]; rfl))

variable [Codec.Radio] [Tracks] [LawAPI] [QuotientAPI] [Cusp.SecantAPI]

/-- Kernel comparison at square data. -/
theorem kernel {r : Rack} {K : Setup θ r}
    {w : Props} {z : ℝ → Ticket K} {v : Direction r}
    {δ : Hy ℝ} {s : Song θ} {cs : Fin n → Page} {a : V n}
    (square : Square (z 0).play r cs p)
    (record : Recording w z v δ s)
    (echo : K.key.write (K.key.read (v.stream - v.x)) = v.stream - v.x)
    (page : v.page = wind cs a)
    (near : Near (𝓝[>] 0) δ)
    (tst : HasDerivAt (fun t : ℝ => pins p (t • a,(z t).play.body)) 0 0)
    (stream : v.stream = 0) (y : v.y = 0) (rates : v.rates = 0) :
    v.x = 0 ∧ v.norm = 0 ∧ a = 0 := by
  have lift : (z 0).play.Loop (wind cs a) s := by
    rw [← page]
    have b := record.toHeard
    rw [stream,map_zero] at b
    apply b.loop _ (record.traffic.trans rates)
    rw [record.equation,stream,map_zero,map_zero]
  have out : pins p (a,s.body) = 0 := by
    symm
    apply (right_near near tst).unique
    have d : HasDerivAt (fun t : ℝ => t • a) a 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a
    have lim := right_near near d
    exact slopes p (u := (0:ℝ) • a) (v := δ • a) record.toCapture lim
  obtain ⟨zero,s0⟩ := square.inj _ _ lift record.dial out
  have field : K.key.read v.x = 0 := by
    have u := record.field
    rw [Setup.vector,y,map_zero,add_zero,s0] at u
    exact u.symm
  rw [stream,zero_sub,map_neg,field,neg_zero,map_zero] at echo
  have tag := record.reg
  rw [s0,map_zero] at tag
  exact ⟨neg_eq_zero.mp echo.symm,tag.symm,zero⟩

end Stab.Pure.Desk
end

/-!
# The inputs of the pure solver

Control on cubes of settings, also allowing the transition to detuning.
Tapes, their support and estimates under variation of the columns.
-/

section
namespace Stab.Pure.Desk
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg Phi Phi.Cabin Branching.Ground SmoothBranching.Ground Branching.Gear SmoothBranching.Gear Filter
open scoped Topology SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

structure Stage (θ : Turf) (r : Rack) (n m : ℕ) where
  take : Take θ
  columns : Fin n → Page
  probe : Fin m → Probe θ n

variable {θ : Turf} {r : Rack} {n m : ℕ}

abbrev Stage.center (D : Stage θ r n m) : Input r n m :=
  Pure.center D.take r D.columns D.probe

abbrev Stage.near (D : Stage θ r n m) (x : Hy (Input r n m)) :=
  Halo D.take D.columns D.probe x

structure Base [Cusp.Engine] (D : Stage θ r n m) : Prop where
  on : D.take.On
  off : D.take.k = 0
  tune : D.take.tune r = 0
  ad (i) : Ad (D.columns i)
  wires : (Ha.Setup.iso (2 * θ.S)).mem D.take.setup.wires
  licensed : MR.Licensed r D.take.u

abbrev tape (x : Input r n m) (a : V n) :=
  x.tape + wind x.col a

abbrev goal (x : Input r n m) : Dial r :=
  fun i => -(x.gap i ^ 2)

abbrev fee (θ : Turf) := Page.gauge (Page.cost θ)

def Spread (x : Hy Page) : Prop :=
  ∀ᶠ R in atTop, Ev (Page.In R x)

theorem fee_ok : EvValid (fee θ) := (Page.gauge_valid _).evValid

theorem fee_const (p : Page) : p ≲g[fee θ] 1 :=
  (Page.gauge_valid _).bound_const ⟨_,le_rfl⟩

def Fleck (θ : Turf) (x : Hy Page) : Prop :=
  ∃ R : ℝ, 0 < R ∧ x ≺₀g[Page.ink (Page.cost θ) R] 1

section
variable {x y : Hy Page}

theorem Spread.add (a : Spread x) (b : Spread y) : Spread (x+y) :=
  (a.and b).mono fun _ h => (h.1.and h.2).mono fun g => g.1.add g.2

theorem Spread.sub (a : Spread x) (b : Spread y) : Spread (x-y) :=
  (a.and b).mono fun _ h => (h.1.and h.2).mono fun g => g.1.sub g.2

theorem Spread.smul (a : Spread x) (c : Hy ℝ) : Spread (c • x) :=
  a.mono fun _ h => h.mono fun g => g.smul c

theorem spread {p : Page} (h : Ad p) : Spread p :=
  h.wide.mono fun _ g => ev_const.mpr g

theorem ad_spread {p : Page} (h : Spread p) : Ad p :=
  let ⟨_,a,b⟩ := ((eventually_gt_atTop 0).and h).exists
  ⟨_,a,ev_const.mp b⟩

theorem Fleck.size (h : Fleck θ x) : x ≺₀g[fee θ] 1 :=
  let ⟨_,_,g⟩ := h; g.map (.of_forall fun _ h => h.2)

theorem Fleck.spread (h : Fleck θ x) : Spread x :=
  let ⟨_,a,g⟩ := h
  eventually_atTop.mpr ⟨_, fun _ le => g.mem.mono fun m =>
    (Page.ink_mem.mp m).mono a le⟩

theorem Spread.fleck (h : Spread x) (g : x ≺₀g[fee θ] 1) : Fleck θ x :=
  let ⟨_,a,b⟩ := ((eventually_gt_atTop 0).and h).exists
  ⟨_,a,g.map (b.mono fun b _ g => ⟨b,g⟩)⟩

end

theorem spread_wind {c : Hy (Fin n → Page)} (h : ∀ i, Spread (c i)) (a : Hy (V n)) :
    Spread (wind c a) := by
  filter_upwards [eventually_all.mpr h] with _ g
  exact (eventually_all.mpr g).mono fun _ j => by
    rw [wind_apply]
    exact Page.in_sum fun i _ => (j i).smul _

theorem worst_page (B : Box) (p : Cu Page) :
    ∃ s ⊆ B.axes, ∀ R : ℝ, 0 < R → Page.In R (vertex s p) → B.At (Page.In R p) := by
  by_contra! h
  choose R pos ok no using h
  let S := {s : Finset ℕ // s ∈ B.axes.powerset}
  let w (i : S) := R i (Finset.mem_powerset.mp i.2)
  let : Nonempty S := ⟨⟨_,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩
  obtain ⟨i,h⟩ := Finite.exists_max w
  apply no i (Finset.mem_powerset.mp i.2)
  rintro ⟨s⟩ g
  exact (ok s g).mono (pos s g) (h ⟨s,Finset.mem_powerset.mpr g⟩)

theorem tape_radius {B : Hy Box} {p : HC Page}
    (ok : θ.Valid)
    (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Spread (vertex s p))
    (g : p ≲g[(fee θ).box B] 1) :
    ∃ R : ℝ, 0 < R ∧ p ≲g[(Page.ink (θ.S ^ 4) R).box B] 1 := by
  obtain ⟨s,hs⟩ := ev_exists.mp (.of_forall (worst_page B p))
  obtain ⟨R,pos,k⟩ := ((eventually_gt_atTop 0).and (h s (hs.mono fun g => g.1))).exists
  refine ⟨R,pos,g.map ?_⟩
  filter_upwards [hs,k] with _ hs k r g f hf
  refine ⟨?_, (Weyl.size_mono (show _ ≤ Page.cost θ by unfold Page.cost; turf_pay ok) _).trans
    (g f hf)⟩
  exact B.coeff_closed (Page.In R) (Page.in_zero _) (fun i j => i.add j)
    (fun _ _ i => i.smul _) (fun _ _ => hf.pull (hs.2 R pos k))

section
variable {D : Stage θ r n m}

theorem center_near [Cusp.Engine] (a : Base D) :
    D.near D.center where
  right := .of_forall a.on.studio.setup
  setup := .refl
  freq := by change D.take.k⁻¹ ≺₀ 1; rw [a.off, inv_zero]; exact .zero
  rates := by simp only [Stage.center,center,sub_self,norm_zero]; exact .zero
  legal := .of_forall (.inl ⟨a.off,rfl⟩)
  baffle g := False.elim ((ev_const.mp g) a.off)
  tape := by
    simp only [Stage.center,center,sub_self]
    exact ⟨1,zero_lt_one,inkOK.zero⟩
  col i := by
    simp only [Stage.center,center,sub_self]
    exact ⟨1,zero_lt_one,inkOK.zero⟩
  gap := by simp only [Stage.center,center,norm_zero]; exact .zero
  test := by simp only [Stage.center,center,sub_self,norm_zero]; exact .zero

structure Line (D : Stage θ r n m) (B : Hy Box) (x : HC (Input r n m)) : Prop where
  dim : Ev (B.dim ≤ 8)
  halo (s : Hy (Finset ℕ)) : Ev (s ⊆ B.axes) → D.near (vertex s x)
  two : Ev (∃ a b : ℝ, B.At (x.k = a ∨ x.k = b))
  wires : x.setup.wires ≲g[(Ha.Setup.iso (2 * θ.S)).box B] 1
  freq : x.k⁻¹ ≲g[Gauge.ofNorm.box B] 1
  rates : x.rates ≲g[Gauge.ofNorm.box B] 1
  tape : x.tape ≲g[(fee θ).box B] 1
  col (i : Fin n) : x.col i ≲g[(fee θ).box B] 1
  gap : x.gap ≲g[Gauge.ofNorm.box B] 1
  test : x.test ≲g[Gauge.ofNorm.box B] 1

variable {x : Hy (Input r n m)}

theorem freq_gap [Cusp.Engine] (b : Base D) (h : D.near x) :
    x.k⁻¹ - D.take.k⁻¹ ≺₀ 1 := by
  simpa only [b.off,inv_zero,sub_zero] using h.freq

theorem near_goal (h : D.near x) : Near (𝓝 0) (goal x) := by
  have t : Near (𝓝 0) x.gap :=
    near_small.mpr (by simpa only [sub_zero] using h.gap)
  refine near_pi.mpr fun i => ?_
  have g := ((near_pi.mp t i).tendsto.pow 2).neg
  simp only [Pi.zero_apply, zero_pow two_ne_zero, neg_zero] at g
  exact g

theorem shifted {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    (v : p.Valid) {z : Hy E} {w : E} (h : z - w ≺₀g[p] 1) (m : p.mem w) :
    z ≲g[p] 1 := by
  simpa only [sub_add_cancel] using v.evValid.add h.bound (v.bound_const m)

theorem col_size (h : D.near x) (i) : x.col i ≲g[fee θ] 1 :=
  shifted (Page.gauge_valid _) (Fleck.size (h.col i)) ⟨_,le_rfl⟩

variable [Cusp.Engine]

theorem col_spread (b : Base D) (h : D.near x) (i) : Spread (x.col i) := by
  simpa only [sub_add_cancel] using (Fleck.spread (h.col i)).add (spread (b.ad i))

theorem spread_tape (b : Base D) (h : D.near x) (a : Hy (V n)) : Spread (tape x a) := by
  refine Spread.add ?_ (spread_wind (col_spread b h) a)
  simpa only [sub_add_cancel] using (Fleck.spread h.tape).add (spread b.on.tape)

theorem line_point (b : Base D) (h : D.near x) {B : Hy Box} (d : Ev (B.dim ≤ 8)) :
    Line D B x where
  dim := d
  halo _ _ := h
  two := .of_forall ⟨_,0,fun _ _ => .inl rfl⟩
  wires := (shifted (Gauge.pi_valid fun _ => Iso_valid) h.setup.wires b.wires).const_box wiresOK B
  freq := (gbound_ofNorm_iff.mpr (GRel.abs (Budget.base.of_bound h.freq.bound))).const_box normOK B
  rates := (shifted Gauge.ofNorm_valid
    (gbound_ofNorm_iff.mpr (Budget.little_base.mpr h.rates)) ⟨_,le_rfl⟩).const_box normOK B
  tape := (shifted (Page.gauge_valid _) (Fleck.size h.tape) ⟨_,le_rfl⟩).const_box fee_ok B
  col i := (col_size h i).const_box fee_ok B
  gap := (gbound_ofNorm_iff.mpr (Budget.base.of_bound h.gap.bound)).const_box normOK B
  test := (shifted Gauge.ofNorm_valid
    (gbound_ofNorm_iff.mpr (Budget.little_base.mpr h.test)) ⟨_,le_rfl⟩).const_box normOK B

theorem line_box (b : Base D) {B : Hy Box} {x : HC (Input r n m)}
    (h : Boxed D.take D.columns D.probe B x) : Line D B x := by
  refine ⟨h.dim,h.halo,h.two,?_,h.freq,h.rates,h.tape,h.col,h.gap,h.test⟩
  apply (line_point b (h.halo ∅ (.of_forall fun [_] => Finset.empty_subset _)) h.dim).wires.box_congr
  filter_upwards [h.setup] with _ ⟨_,g⟩ v hv
  exact congrArg Ha.Setup.wires
    ((show (vertex ∅ x).setup = _ from @g ⟨∅⟩ (Finset.empty_subset _)).trans (g hv).symm)

omit [Cusp.Engine] in
theorem near_congr (h : D.near @x) {y : Hy (Input r n m)} (e : Ev (y = x)) :
    D.near @y where
  right := filter_all _i => (¡e).symm ▸ ¡(h.right)
  setup := {
    keys := filter_all _i => (¡e).symm ▸ ¡(h.setup.keys)
    wires := h.setup.wires.congr (e.mono fun e => by rw [e])
    upper := fun _ hy => filter_all _i => (¡e).symm ▸ ¡(h.setup.upper _ hy) }
  legal := filter_all _i => (¡e).symm ▸ ¡(h.legal)
  baffle g := h.baffle (filter_all _i => (¡e) ▸ ¡g)
  tape := let ⟨_,a,b⟩ := h.tape; ⟨_,a,b.congr (e.mono fun e => by rw [e])⟩
  col i := let ⟨_,a,b⟩ := h.col i; ⟨_,a,b.congr (e.mono fun e => by rw [e])⟩
  freq := Bound.trans_little (.of_ev_eq (e.mono fun e => by rw [e])) h.freq
  rates := Bound.trans_little (.of_ev_eq (e.mono fun e => by rw [e])) h.rates
  gap := Bound.trans_little (.of_ev_eq (e.mono fun e => by rw [e])) h.gap
  test := Bound.trans_little (.of_ev_eq (e.mono fun e => by rw [e])) h.test

theorem line_edge {y : Hy (Input r n m)} {B : Hy Box}
    (b : Base D) (ax : Ev (B.axes = {0})) (g : D.near x) (h : D.near y)
    (wires : y.setup.wires - x.setup.wires ≲g[Ha.Setup.iso (2 * θ.S)] B.len 0)
    (freq : y.k⁻¹ - x.k⁻¹ ≲g[Gauge.ofNorm] B.len 0)
    (rates : y.rates - x.rates ≲g[Gauge.ofNorm] B.len 0)
    (tape : y.tape - x.tape ≲g[fee θ] B.len 0)
    (col : ∀ i, y.col i - x.col i ≲g[fee θ] B.len 0)
    (gap : y.gap - x.gap ≲g[Gauge.ofNorm] B.len 0)
    (test : y.test - x.test ≲g[Gauge.ofNorm] B.len 0) :
    Line D B (daisy x y) := by
  have d : Ev (B.dim ≤ 8) := ax.mono fun a => by rw [Box.dim,a,Finset.card_singleton]; decide
  have l := line_point b g d
  have status : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → D.near (vertex s (daisy x y)) := by
    intro s hs
    have z : Ev (s = ∅ ∨ s = {0}) :=
      filter_all _i => Finset.subset_singleton_iff.mp ((¡ax) ▸ ¡hs)
    rcases ev_or.mp z with a|a
    · exact near_congr g (a.mono fun e => by rw [e]; rfl)
    · exact near_congr h (a.mono fun e => by rw [e]; rfl)
  exact {
    dim := d
    halo := status
    two := ax.mono fun a => ⟨_,_,(Box.at_singleton a).mpr ⟨.inl rfl,.inr rfl⟩⟩
    wires := (wiresOK.box_singleton_iff ax).mpr
      ⟨l.wires.of_const_box, by simp only [one_mul]; exact wires⟩
    freq := (normOK.box_singleton_iff ax).mpr
      ⟨l.freq.of_const_box, by simp only [one_mul]; exact freq⟩
    rates := (normOK.box_singleton_iff ax).mpr
      ⟨l.rates.of_const_box, by simp only [one_mul]; exact rates⟩
    tape := (fee_ok.box_singleton_iff ax).mpr
      ⟨l.tape.of_const_box, by simp only [one_mul]; exact tape⟩
    col i := (fee_ok.box_singleton_iff ax).mpr
      ⟨(l.col i).of_const_box, by simp only [one_mul]; exact col i⟩
    gap := (normOK.box_singleton_iff ax).mpr
      ⟨l.gap.of_const_box, by simp only [one_mul]; exact gap⟩
    test := (normOK.box_singleton_iff ax).mpr
      ⟨l.test.of_const_box, by simp only [one_mul]; exact test⟩ }

omit [Cusp.Engine] in
theorem wide {E : Type*} {p : Gauge E} {u : Hy E} (h : u ≺₀g[p] 1) :
    ∀ᶠ B in buds .base, u ≲g[p] B.len 0 := by
  simpa only [one_mul] using h.buds

theorem line_buds (b : Base D) (h : D.near x) :
    ∀ᶠ B in buds .base, Line D B (daisy D.center x) := by
  have freq : x.k⁻¹ - D.take.k⁻¹ ≺₀g[Gauge.ofNorm] 1 :=
    gbound_ofNorm_iff.mpr (GRel.abs (Budget.little_base.mpr (freq_gap b h)))
  have gap : x.gap - D.center.gap ≺₀g[Gauge.ofNorm] 1 := by
    simp only [Stage.center, center, sub_zero]
    exact gbound_ofNorm_iff.mpr (Budget.little_base.mpr h.gap)
  filter_upwards [eventually_bud _, wide h.setup.wires, wide freq,
    wide (gbound_ofNorm_iff.mpr (Budget.little_base.mpr h.rates)),
    wide (Fleck.size h.tape), eventually_all.mpr (fun i => wide (Fleck.size (h.col i))),
    wide gap, wide (gbound_ofNorm_iff.mpr (Budget.little_base.mpr h.test))]
    with B d w f r t c g j
  exact line_edge b d.axes (center_near b) h w f r t c g j

end

/-! ## Playing the columns -/

section

variable {D : Stage θ r n m} {x : Hy (Input r n m)}

/-- Variation of a single finite combination of columns. -/
theorem near_wind [Cusp.Engine] (b : Base D) (h : D.near x)
    {v : Hy (V n)} {a : V n} (g : Near (𝓝 a) v) :
    Fleck θ (wind x.col v - wind D.columns a) := by
  apply ((spread_wind (col_spread b h) v).sub
    (spread_wind (c := D.columns) (fun i => spread (b.ad i)) a)).fleck
  simp only [wind_apply,← Finset.sum_sub_distrib]
  refine fee_ok.sum fun i _ => ?_
  have d := near_small.mp (near_pi.mp g i)
  simp only [Real.norm_eq_abs] at d
  have m : v i - a i ≺₀[Budget.base] 1 := by ugrow [d]
  have e := fee_ok.add (fee_ok.smul_left m (col_size h i))
    (fee_ok.smul (Budget.base.of_bound (.const (a i))) (Fleck.size (h.col i)))
  simpa only [one_mul,sub_smul,smul_sub,sub_add_sub_cancel] using e

theorem near_tape [Cusp.Engine] (b : Base D) (h : D.near x)
    {v : Hy (V n)} (g : Near (𝓝 0) v) :
    Fleck θ (tape x v - D.take.tape) := by
  apply ((spread_tape b h v).sub (spread b.on.tape)).fleck
  have f := (near_wind b h g).size
  rw [map_zero] at f
  exact (fee_ok.add (Fleck.size h.tape) f).congr
    (.of_forall fun [_] => by rw [sub_zero, sub_add_eq_add_sub])

end

section

variable {D : Stage θ r n m} {x : HC (Input r n m)} {B : Hy Box}
    (h : Line D B x)
include h

theorem Line.pow : Budget.base.PowClosed B.dim :=
  (Budget.PowClosed.const 8).of_le h.dim

theorem Line.goal : goal x ≲g[Gauge.ofNorm.box B] 1 := by
  unfold Desk.goal
  simp only [sq]
  change - (x.gap * x.gap) ≲g[Gauge.ofNorm.box B] 1
  apply (normOK.box B).neg
  apply gbound_box_of_N
  have d := h.gap.box_N h.pow
  have r := d.mul d
  simp only [one_mul] at r
  exact .trans (.of_le (.of_forall (Box.N_nonneg ..))
    (.of_forall (Box.N_mul_le ..))) r

theorem Line.tape_fee {v : HC (V n)} (g : v ≲g[Gauge.ofNorm.box B] 1) :
    Desk.tape x v ≲g[(fee θ).box B] 1 := by
  let z (i : Fin n) : HC Page := v i • x.col i
  have i (i) : z i ≲g[(fee θ).box B] 1 := by
    have a : v i ≲g[Gauge.ofNorm.box B] 1 :=
      g.box_from_small Gauge.ofNorm_valid (LinearMap.proj i) (fun _ => ⟨_,le_rfl⟩)
    simpa only [one_mul] using fee_ok.box_smul_right h.pow a (h.col i)
  have r := (fee_ok.box B).sum (t := Finset.univ) (z := fun [_] i => z i)
    fun j _ => i j
  have b : wind x.col v ≲g[(fee θ).box B] 1 := by
    apply r.box_congr
    exact .of_forall fun [_] [_] _ => by dsimp only; rw [wind_apply,Finset.sum_apply]
  exact ((fee_ok.box B).add h.tape b :)

end

/-! ## Input secants -/

theorem edge_bound {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    (v : p.Valid) {x : Hy E} {d : Hy ℝ} (pos : Ev (0 < d))
    (h : d⁻¹ • x ≲g[p] 1) :
    x ≲g[p] d := by
  have i := v.evValid.smul (a := d) .rfl h
  simp only [mul_one] at i
  exact i.congr (pos.mono fun g => smul_inv_smul₀ g.ne' _)

section

variable [Tracks] [Cusp.Engine] {D : Stage θ r n m} {x y : Hy (Input r n m)}
  {δ : Hy ℝ} {u : Page} {a : V n} {s : Song θ}
  (q : Secant D.take D.columns D.probe x y δ u a s)
include q

theorem secant_line (b : Base D) :
    ∃ B : Hy Box, Ev (B.axes = {0}) ∧ Ev (B.len 0 = δ) ∧
      Line D B (daisy x y) := by
  have boxes : Ev (∃ B : Box, B.axes = {0} ∧ B.len 0 = δ) :=
    q.step.mono fun h => ⟨⟨{0},fun _ => δ,fun _ => h.1,fun _ => h.2⟩,rfl,rfl⟩
  obtain ⟨B,h⟩ := ev_exists.mp boxes
  obtain ⟨axes,len⟩ := ev_and.mp h
  have e : δ ≲[Budget.base] B.len 0 := .of_ev_eq (len.mono Eq.symm)
  have pos := q.step.mono fun g => g.1
  exact ⟨B,axes,len,line_edge b axes q.left q.right
    (wiresOK.zero.congr (q.setup.mono fun e => by rw [e,sub_self]))
    (normOK.zero.congr (q.freq.mono fun e => by rw [e,sub_self]))
    (normOK.zero.congr (q.rates.mono fun e => by rw [e,sub_self]))
    ((edge_bound (Page.gauge_valid _) pos
      (shifted (Page.gauge_valid _) q.tape ⟨_,le_rfl⟩)).trans e)
    (fun _ => fee_ok.zero.congr (q.col.mono fun e => by rw [e,sub_self]))
    ((edge_bound Gauge.ofNorm_valid pos (gbound_ofNorm_iff.mpr (Budget.base.of_bound q.gap))).trans e)
    ((edge_bound Gauge.ofNorm_valid pos (shifted Gauge.ofNorm_valid
      (gbound_ofNorm_iff.mpr (Budget.little_base.mpr q.test)) ⟨_,le_rfl⟩)).trans e)⟩

theorem ad_correction (b : Base D) (v : V n) : Ad (u + wind D.columns v) :=
  ad_spread ((spread q.adm).add (spread_wind (c := D.columns) (fun i => spread (b.ad i)) v))

theorem secant_tape (b : Base D) (v : V n) (l r : Hy (V n)) (g : Near (𝓝 v) (δ⁻¹ • (r-l))) :
    Fleck θ (δ⁻¹ • (tape y r - tape x l) - (u + wind D.columns v)) := by
  apply ((((spread_tape b q.right _).sub (spread_tape b q.left _)).smul _).sub
    (spread (ad_correction q b v))).fleck
  have e := fee_ok.add q.tape (near_wind b q.left g).size
  apply e.congr
  filter_upwards [q.col] with _ h
  unfold tape
  rw [map_smul,map_sub,h,add_sub_add_comm,smul_add,add_sub_add_comm]

omit [Cusp.Engine] in
theorem secant_goal :
    Near (𝓝 0) (δ⁻¹ • (goal y - goal x)) := by
  have gl : Near (𝓝 0) x.gap := near_small.mpr (by simpa only [sub_zero] using q.left.gap)
  have gr : Near (𝓝 0) y.gap := near_small.mpr (by simpa only [sub_zero] using q.right.gap)
  obtain ⟨_,g⟩ := bounded_near.mp (gbound_ofNorm_iff.mpr (Budget.base.of_bound q.gap))
  have i := ((gr.tendsto.add gl.tendsto).mul g.tendsto).neg
  rw [add_zero, zero_mul,neg_zero] at i
  refine i.congr' (.of_forall fun _ => ?_)
  funext j
  simp only [goal,Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

end

end Stab.Pure.Desk
end

/-!
# Pure solver testing map

Playing the game (`Phi.Cabin`): recalibration and certification at the
center, through system changes including detuning, and bounds on the map.
-/

section
namespace Stab.Pure.Desk
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg Phi Phi.Cabin Branching.Ground SmoothBranching.Ground Branching.Gear SmoothBranching.Gear Filter
open scoped Topology SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

abbrev Move (n : ℕ) := Codec.X × Frame.Rates × V n
abbrev Score (r : Rack) (m : ℕ) := Codec.X × Dial r × Frame.Rates × V m

variable {θ : Turf} {r : Rack} {n m : ℕ}

structure Board (θ : Turf) (r : Rack) (n m : ℕ) extends Stage θ r n m where
  rod : Rod r
  props : Props

namespace Board

variable [Codec.Radio] [Cusp.Engine]
variable (D : Board θ r n m) (x : Input r n m) (w : Move n)

abbrev cfg : Setup θ r := ⟨D.take.P,D.rod⟩

def ticket : Ticket D.cfg where
  stamp := { D.take with
    scene := x.setup.shrink
    k := x.k
    tape := tape x w.2.2 }
  source := 0
  goal := goal x
  seed := D.take.red
  x := D.cfg.key.write D.take.u + w.1
  norm := D.take.norms + w.2.1

def score : Score r m :=
  let z := D.ticket x w
  (z.stream D.props,z.y,z.play.rates - x.rates,
    pins D.probe (w.2.2,z.play.body) - x.test)

end Board

variable [Codec.Radio] [Cusp.Engine] {D : Board θ r n m}

structure Ready (D : Board θ r n m) (C : ℝ) : Prop extends Base D.toStage where
  geared : Geared D.cfg D.take.u
  loader : D.take.Loaded r D.props C
  trial : Trial D.props D.take

namespace Ready

variable {C : ℝ} (b : Ready D C)

include b

theorem marks : Centers (D.ticket D.center 0) D.take where
  period := rfl
  playing := b.on
  stamp := by
    apply Take.ext <;> try rfl
    · exact b.on.shrink.symm
    · exact (congrArg (D.take.tape + ·) (map_zero (wind D.columns))).trans (add_zero _)
  norm := add_zero _
  seed := rfl
  x := add_zero _
  tune := b.tune.trans (funext fun _ => by change 0 = -(0^2 : ℝ); simp)

theorem legal (x : Input r n m) (w : Move n)
    (h : Legal D.take x.k x.gap)
    (g : (D.ticket x w).play.tune r = goal x) :
    r.Admit θ D.take.P x.k (D.ticket x w).play.I := by
  have tune i (hi : i ∈ r.nodes) : |r.detune (D.ticket x w).play.I i| ≤ ‖x.gap‖^2 := by
    let j := (⟨i,hi⟩ : r.nodes)
    rw [show r.detune _ i = -(x.gap j ^2) from congrFun g j, abs_neg, ← sq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x.gap j) _
  rcases h with h|h
  · refine ⟨_,norm_nonneg _,?_,fun _ => by rw [h.2,norm_zero],tune⟩
    rw [h.2,norm_zero,zero_mul]
    have l : 0 ≤ θ.Λ := by turf_pay b.on.valid
    have p := b.on.pos
    positivity
  · exact ⟨_,norm_nonneg _,h.2,fun g => ((zero_lt_one.trans_le h.1).ne' g).elim,tune⟩

section

variable [RegAPI] {x : Hy (Input r n m)} (h : D.near x)
  {w : Hy (Move n)} (v : Near (𝓝 0) w)
include h v

theorem dock :
    NearDock .base D.take.u D.take 0 (D.ticket x w) where
  period := .of_forall rfl
  play := .of_forall ⟨_,b.on⟩
  calibrated := .of_forall b.tune
  low := WS_valid.bound_const (iso_ws b.on.sound b.on.per (by turf_pay b.on.valid))
  approach := b.licensed.clean.approach
  x := by
    refine near_nano.mp ?_
    have i := (tendsto_const_nhds (x := D.cfg.key.write D.take.u)).add v.fst.tendsto
    rw [Prod.fst_zero,add_zero] at i
    exact i
  goal := Budget.little_base.mpr (near_small.mp (near_goal h))

variable [MR.IsoAPI] [MR.RackBox]

theorem ordinary :
    Take.Retake.Ordinary D.take (D.ticket x w).temp (D.ticket x w).norm where
  period := .of_forall rfl
  damp := .of_forall rfl
  cut := .of_forall rfl
  shrink := .of_forall rfl
  per := .of_forall (b.geared.field_periodic _)
  canon := .of_forall (b.geared.field_canon _)
  setup := h.setup.of_le (by turf_pay b.on.valid)
  right := h.right
  freq := h.legal.mono fun g => g.imp And.left And.left
  u := (b.dock h v).field b.geared
  norms := near_small.mp (by
    have i := (tendsto_const_nhds (x := D.take.norms)).add v.snd.fst.tendsto
    simp only [Prod.snd_zero,Prod.fst_zero,add_zero] at i
    exact i)

variable [RetakeAPI]

theorem placed :
    Take.Retake.OkOrd D.take (D.ticket x w).norm (D.ticket x w).play :=
  RetakeAPI.ordinary b.on.toLive le_top (b.ordinary h v)

theorem neighbor : Neighbor D.take (D.ticket x w).play where
  basic := by
    obtain ⟨_,pos,sp⟩ := ((eventually_gt_atTop 0).and (spread_tape b.toBase h w.2.2)).exists
    exact (sp.and (b.placed h v).live).mono fun ⟨s,l⟩ => ⟨l,_,pos,s⟩
  fixed := .of_forall ⟨rfl,rfl,rfl⟩
  keys := h.setup.keys
  wires := h.setup.wires
  low := (b.ordinary h v).u
  slots := (b.placed h v).slots.map (.of_forall fun _ g =>
    Gauge.cube_of_le g (by turf_pay b.on.valid))
  rates := (b.placed h v).rates

theorem home : D.take.Home (D.ticket x w).play where
  period := .of_forall rfl
  damp := .of_forall rfl
  keys := h.setup.keys
  wires := (h.setup.of_le (by turf_pay b.on.valid)).wires
  field := (b.neighbor h v).low.fit_iso (by turf_pay b.on.valid)
  ref := b.on.toLive.of_le le_top
  actual := (b.placed h v).live.mono fun g => g.of_le le_top

theorem check : Ev (CheckB D.props (D.ticket x w).play C) := by
  apply b.loader.check (b.home h v)
  · filter_upwards [h.legal,(b.dock h v).reaches b.geared] with _ l t
    exact b.legal x w l t.tune
  · by_cases s : Ev (x.k = 0)
    · exact .inl s
    · exact .inr (h.baffle (ev_not.mpr s))

end

end Ready

structure Lights (D : Board θ r n m) (B : Hy Box) (x : HC (Input r n m)) (w : HC (Move n)) :
    Prop extends Line D.toStage B x where
  near (s : Hy (Finset ℕ)) : Ev (s ⊆ B.axes) → Near (𝓝 0) (vertex s w)
  cost : w ≲g[Gauge.ofNorm.box B] 1

variable {C : ℝ}
namespace Lights

variable {B : Hy Box} {x : HC (Input r n m)} {w : HC (Move n)}
  (b : Ready D C) (h : Lights D B x w)
include h

omit [Codec.Radio] [Cusp.Engine] in
theorem coeff : w.2.2 ≲g[Gauge.ofNorm.box B] 1 :=
  (boxNorm_prod.mp (boxNorm_prod.mp h.cost).2).2

omit [Cusp.Engine] in
theorem norm : (D.ticket x w).norm ≲g[Gauge.ofNorm.box B] 1 :=
  ((normOK.box B).add (boxNorm_const D.take.norms)
    (boxNorm_prod.mp (boxNorm_prod.mp h.cost).2).1 :)

variable [RegAPI] [MR.IsoAPI] [MR.RackBox]
include b

omit [MR.RackBox] in
theorem gray : Gray .base B D.take.u (D.ticket x w) where
  dim := h.dim.mono fun e => e.trans (by decide)
  want s t := (b.dock (h.halo s t) (h.near s t)).want b.geared
  x := ((normOK.box B).add (boxNorm_const (D.cfg.key.write D.take.u))
    (boxNorm_prod.mp h.cost).1 :)
  goal := h.toLine.goal

variable [RetakeAPI]

theorem slot : (D.ticket x w).play.slots ≲g[(grain θ 3).box B] 1 ∧
    (D.ticket x w).play.rates ≲g[Gauge.ofNorm.box B] 1 := by
  have u := RetakeAPI.ordinary_cube (σ := (D.ticket x w).temp) (c := (D.ticket x w).norm) b.on.toLive le_top
    (h.dim.mono fun e => e.trans (by decide))
    (fun s t => b.ordinary (h.halo s t) (h.near s t))
    ((h.gray b).field b.geared)
    (h.wires.map (.of_forall fun _ g f hf => Ha.Setup.iso_of_le (g f hf)
      (by turf_pay b.on.valid)))
    (Budget.bound_base.mp (h.norm.box_N h.toLine.pow))
  exact ⟨u.slots.map (.of_forall fun _ g f hf => Gauge.cube_of_le (g f hf)
    (by turf_pay b.on.valid)),
    gbound_box_of_N u.rates⟩

variable [StackAPI]

theorem stack : Stack .base B D.props (D.ticket x w).play := by
  obtain ⟨R,pos,r⟩ := tape_radius (B := B) (p := Desk.tape x w.2.2) b.on.valid
    (fun s t => spread_tape b.toBase (h.halo s t) (vertex s w).2.2) (h.toLine.tape_fee h.coeff)
  obtain ⟨s,q⟩ := h.slot b
  exact StackAPI.build b.trial b.on.toBasic
    (h.dim.mono fun e => e.trans (by turf_pay b.on.valid)) pos
    (fun i t => b.neighbor (h.halo i t) (h.near i t))
    (ev_at.mpr fun i t => b.check (h.halo i t) (h.near i t))
    h.two h.freq h.wires ((h.gray b).field b.geared)
    (s.map (.of_forall fun _ g f hf => Gauge.cube_of_le (g f hf) (by decide)))
    q r

theorem green : Green .base B D.props (D.ticket x w) where
  stack := h.stack b
  charged := Charged.none
  period := .of_forall fun _ => rfl
  norms := ev_at.mpr fun i t => (b.placed (h.halo i t) (h.near i t)).norms
  reaches := (h.gray b).reaches b.geared
  x := (h.gray b).x
  y := (h.gray b).y b.geared
  detail := (h.slot b).1

theorem score [PhiAPI] : D.score x w ≲g[Gauge.ofNorm.box B] 1 :=
  let g := h.green b
  boxNorm_prod.mpr
    ⟨g.stream b.geared.toSound,
     boxNorm_prod.mpr
       ⟨g.y,
        boxNorm_prod.mpr
          ⟨(normOK.box B).sub g.rates h.rates,
            (normOK.box B).sub (box_pins _ b.on.valid h.coeff g.stack.low g.slots) h.test⟩⟩⟩

theorem bright [PhiAPI] (root : Ev (B.At (D.score x w = 0))) :
    (D.ticket x w).play.image ≲g[(Take.brightness θ).box B] 1 :=
  (h.green b).bright b.geared.toSound
    (h.dim.mono fun e => e.trans (by decide))
    (root.mono fun g _ i => congrArg Prod.fst (g i))

end Lights

variable [RegAPI] [MR.IsoAPI] [MR.RackBox] [RetakeAPI] [StackAPI]

namespace Ready

variable (b : Ready D C)
include b

theorem point {x : Hy (Input r n m)} (hx : D.near x)
    {w : Hy (Move n)} (hw : Near (𝓝 0) w) :
    Ev (Good D.props (D.ticket x w)) := by
  have h : Lights D (Box.unit ∅) x w :=
    ⟨line_point b.toBase hx (.of_forall (Nat.zero_le _)),fun _ _ => hw,
      (show w ≲g[Gauge.ofNorm] 1 by
        simpa only [sub_zero] using (near_nano.mp hw).bound).const_box normOK _⟩
  exact (h.green b).good.mono fun g => @g ⟨∅⟩ (Finset.empty_subset _)

theorem center_good : Good D.props (D.ticket D.center 0) :=
  ev_const.mp (b.point (center_near b.toBase) (.const 0))

omit [MR.IsoAPI] [MR.RackBox] [StackAPI] in
theorem center_play : (D.ticket D.center 0).play = D.take :=
  b.marks.play b.geared.toSound

variable [PhiAPI]

theorem center_stream : (D.ticket D.center 0).stream D.props = 0 :=
  b.marks.stream b.geared.toSound b.center_good

theorem center_score : D.score D.center 0 = 0 := by
  have e := b.marks.y b.geared.toSound
  simp only [Board.score,b.center_stream,e,b.center_play]
  simp only [Stage.center,center,Prod.snd_zero,sub_self]
  rfl

theorem cube {B : Hy Box} {x : HC (Input r n m)} (h : Line D.toStage B x) :
    CubeBound .base B (D.score x) := by
  intro w g q
  have i : Lights D B x w :=
    ⟨h, fun s t => near_small.mpr (by
      simp only [sub_zero]; exact (g s t).strict.little), gbound_box_of_N q⟩
  exact (i.score b).box_N h.pow

theorem smooth {x : Hy (Input r n m)} (h : D.near x) :
    C11 .base (D.score x) :=
  fun _ d _ => b.cube (line_point b.toBase h (d.mono fun e => e.trans (by decide)))

theorem differentiable : DifferentiableAt ℝ (D.score D.center) 0 :=
  ev_const.mp ((b.smooth (center_near b.toBase)).diff (by vgrow []))

end Ready

/-! ## The test on genuine solutions justifies square inversion -/

namespace Board

variable (D : Board θ r n m)

def block := fderiv ℝ (D.score D.center) 0

abbrev path (w : Move n) (s : ℝ) :=
  D.ticket D.center (s • w)

def direction (w : Move n) : Direction r where
  x := w.1
  norm := w.2.1
  page := wind D.columns w.2.2
  stream := (D.block w).1
  y := (D.block w).2.1
  rates := (D.block w).2.2.1

end Board

namespace Ready

variable [PhiAPI] (b : Ready D C)
include b

theorem deriv (w : Move n) :
    HasDerivAt (fun s : ℝ => D.score D.center (s • w)) (D.block w) 0 := by
  have h := b.differentiable.hasFDerivAt.hasLineDerivAt w
  unfold HasLineDerivAt at h
  simp only [zero_add] at h
  exact h

theorem ray (w : Move n) :
    Ray D.props (D.path w) (D.direction w) where
  start := by rw [Board.path,zero_smul]; exact b.center_good
  silence := by rw [Board.path,zero_smul]; exact b.center_stream
  source _ := rfl
  setup _ := rfl
  freq _ := rfl
  cut _ := rfl
  damp _ := rfl
  goal _ := rfl
  ad := ad_spread (spread_wind (c := D.columns) (fun i => spread (b.ad i)) _)
  tape s := by
    change (D.take.tape + wind D.columns (s • w.2.2)) -
      (D.take.tape + wind D.columns ((0:ℝ) • w.2.2)) = _
    rw [zero_smul,map_zero,add_zero,add_sub_cancel_left,map_smul]
    rfl
  dx := by
    have d := ((hasDerivAt_id' (0 : ℝ)).smul_const w.1).const_add (D.cfg.key.write D.take.u)
    rw [one_smul] at d
    exact d
  dn := by
    have d := ((hasDerivAt_id' (0 : ℝ)).smul_const w.2.1).const_add D.take.norms
    rw [one_smul] at d
    exact d
  stream := (b.deriv w).fst
  dy := (b.deriv w).snd.fst
  dr := by
    have h := (b.deriv w).snd.snd.fst.add_const D.center.rates
    simp only [Board.score,sub_add_cancel] at h
    exact h

omit [PhiAPI] in
theorem edges {w : Hy (Move n)} (h : w ≲g[Gauge.ofNorm] 1) :
    Edges .base D.props (D.path w) where
  green {B} d := by
    obtain ⟨g,k⟩ := line_bud h d
    have i : Lights D B D.center (step B • w) :=
      ⟨line_point b.toBase (center_near b.toBase)
        (d.axes.mono fun a => by rw [Box.dim,a,Finset.card_singleton]; decide),
       fun t v => near_small.mpr (by simp only [sub_zero]; exact (g t v).strict.little), k⟩
    exact i.green b

variable [MessageAPI]

theorem compact {w : Hy (Move n)} (h : Ev (‖w‖ ≤ 1)) :
    (D.block w).1 - w.1 ≲g[D.cfg.key.window] 1 := by
  obtain ⟨_,k,g⟩ := (b.edges (GBound.of_ball h)).receipt b.geared.toSound
  exact ⟨_, g.mono fun i => (b.ray _).window b.geared.toSound i,k⟩

variable [Tracks] [LawAPI] [QuotientAPI] [Cusp.SecantAPI]

theorem injective (sq : Square D.take r D.columns D.probe)
    (w : Move n) (h : D.block w = 0) : w = 0 := by
  obtain ⟨_,bill⟩ := (b.edges (Gauge.ofNorm_valid.bound_const (x := w)
    ⟨_,le_rfl⟩)).receipt_const b.geared.toSound
  obtain ⟨_,near,s,rec⟩ := (b.ray w).record b.geared.toSound bill
  have e := ((b.ray w).window b.geared.toSound bill).2
  have eq : (D.path w 0).play = D.take := by rw [Board.path,zero_smul,b.center_play]
  have g := (b.deriv w).snd.snd.snd.add_const D.center.test
  simp only [Board.score,sub_add_cancel,h] at g
  obtain ⟨f,l,r⟩ := kernel D.probe (eq.symm ▸ sq) rec e rfl near g
    (congrArg Prod.fst h) (congrArg (·.2.1) h) (congrArg (·.2.2.1) h)
  exact Prod.ext f (Prod.ext l r)

theorem invert (sq : Square D.take r D.columns D.probe) :
    D.block.IsInvertible := by
  refine Block.invert D.block ?_ (b.injective sq)
    b.geared.key.valid b.geared.key.compact (fun _ => b.compact)
  simp only [Module.finrank_prod]
  simp [Dial,V]
  have h := sq.count
  omega

end Ready

end Stab.Pure.Desk
end

/-! ## Neighborhood solving -/

section
namespace Ultra
open SmoothBranching SmoothBranching.Ultra

open scoped SmoothBranching.FastInstances

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Comparing the Jacobians with a single error scale in values. -/
theorem C11.compare {b : Budget} {f g : Hy (E → F)}
    (hf : C11 b f) (hg : C11 b g)
    {δ : Hy ℝ} (pos : Ev (0 < δ)) (sm : δ ≺[b] 1)
    (h : ∀ x : Hy E, ‖x‖ ≺[b] 1 → ‖f x - g x‖ ≲[b] δ) :
    ‖fderiv ℝ f 0 - fderiv ℝ g 0‖ ≺[b] 1 := by
  let A : Hy (E →L[ℝ] F) := fderiv ℝ f 0 - fderiv ℝ g 0
  let t : Hy ℝ := Real.sqrt δ
  have tz : t ≺[b] 1 := by unfold t; ugrow [sm]
  have ze : ‖(0:E)‖ ≺[b] 1 := by vgrow []
  have fee (x : Hy E) (u : Ev (‖x‖ = 1)) : A x ≲g[b,Gauge.ofNorm] t := by
    let y : Hy E := t • x
    have n : Ev (‖y‖ = t) :=
      u.mono fun g => by rw [show y = t • x from rfl, norm_smul, g, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have tiny : ‖y‖ ≺[b] 1 := by ugrow [n,tz]
    have sq := pos.mono fun g => Real.sq_sqrt g.le
    have cost (j : Hy (E → F)) (k : C11 b j) :
        j y - j 0 - fderiv ℝ j 0 y ≲g[b,Gauge.ofNorm] δ := by
      have e := k.taylor ze tiny
      simp only [sub_zero] at e
      exact gbound_ofNorm_iff.mpr (e.trans (.of_ev_eq
        (filter_all _i => (congrArg (· ^ 2) (¡n)).trans ¡sq)))
    have v := (Gauge.ofNorm_valid (E := F)).evValid
    have i : A y ≲g[b,Gauge.ofNorm] δ :=
      (v.sub (v.sub (gbound_ofNorm_iff.mpr (h y tiny)) (gbound_ofNorm_iff.mpr (h 0 ze)))
        (v.sub (cost f hf) (cost g hg))).congr (.of_forall fun [_] => by
          rw [sub_sub_sub_comm (f y) (g y), sub_sub_sub_comm (f y - f 0) (fderiv ℝ f 0 y),
            sub_sub_cancel]; rfl)
    have s := gbound_ofNorm_iff.mp i
    simp only [y,map_smul,norm_smul,Real.norm_eq_abs] at s
    apply gbound_ofNorm_iff.mpr
    have sq' : Ev (t ^ 2 = δ) := sq
    ugrow [sq',pos,s]
  obtain ⟨_,k,p,m⟩ := Gauge.ofNorm_valid.evValid.uniform_const
    (fun x => ‖x‖ = 1) (fun x => A x) t fee
  have e : ‖A‖ ≲[b] t :=
    .trans (.of_le (.of_forall (norm_nonneg _))
      (filter_all _i => ContinuousLinearMap.opNorm_le_of_unit_norm ¡p ¡m)) k
  change ‖A‖ ≺[b] 1
  ugrow [tz,e]

end Ultra
end

namespace Stab.Pure.Desk
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg Phi Phi.Cabin Branching.Ground SmoothBranching.Ground Branching.Gear SmoothBranching.Gear Filter
open scoped Topology SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

variable {θ : Turf} {r : Rack} {n m : ℕ} [Codec.Radio] [Cusp.Engine]

namespace Board

variable (D : Board θ r n m) (x : Input r n m)

def move : Move n := nearestRoot (D.score x)

abbrev station := (D.ticket x (D.move x)).play

def deck := ((D.move x).2.2,D.station x)

end Board

variable {D : Board θ r n m}

structure Rolling (D : Board θ r n m) (C : ℝ) : Prop extends Ready D C where
  invert : D.block.IsInvertible

namespace Rolling

variable [RegAPI] [MR.IsoAPI] [MR.RackBox] [RetakeAPI] [StackAPI] [PhiAPI]
    {C : ℝ} (a : Rolling D C)
include a

theorem rootable {x : Hy (Input r n m)} (h : D.near x) :
    Rootable .base (D.score x) := by
  obtain ⟨B,d,l⟩ := ((eventually_bud _).and (line_buds a.toBase h)).exists
  let p := Budget.base
  have fee (w : Hy (Move n)) (t : ‖w‖ ≺[p] 1) :
      ‖D.score x w - D.score D.center w‖ ≲[p] B.len 0 := by
    have n : Near (𝓝 0) w := near_small.mpr (by simp only [sub_zero]; exact t.strict.little)
    have i : Lights D B (daisy D.center x) w :=
      ⟨l,fun _ _ => n,(gbound_ofNorm_iff.mpr t.bound).const_box normOK B⟩
    have y := ((normOK.box_singleton_iff d.axes).mp (i.score a.toReady)).2
    simp only [one_mul] at y
    exact gbound_ofNorm_iff.mp y
  have v := (a.smooth h).compare (a.smooth (center_near a.toBase))
    (.of_forall (B.pos _)) d.tiny fee
  let unit : UnitOn .base D.block := ⟨.of_forall a.invert, .const _⟩
  have j := fee 0 (by vgrow [])
  simp only [a.center_score,sub_zero] at j
  exact ⟨a.smooth h, unit.perturb v, fun g => d.tiny (g.trans j)⟩

theorem near_move {x : Hy (Input r n m)} (h : D.near x) :
    Near (𝓝 0) (D.move x) :=
  near_small.mpr (by simp only [sub_zero]; exact (a.rootable h).tiny.strict.little)

theorem center_move : D.move D.center = 0 :=
  nearestRoot_eq_zero a.center_score

theorem center_station : D.station D.center = D.take := by
  rw [Board.station,a.center_move,a.center_play]

theorem moving {B : Hy Box} {x : HC (Input r n m)} (h : Line D.toStage B x) :
    Lights D B x (D.move x) :=
  ⟨h,fun s t => a.near_move (h.halo s t),
    gbound_box_of_N (cube_roots h.dim (fun s t => a.rootable (h.halo s t)) (a.cube h))⟩

theorem glow {B : Hy Box} {x : HC (Input r n m)} (h : Line D.toStage B x) :
    (D.station x).image ≲g[(Take.brightness θ).box B] 1 :=
  (a.moving h).bright a.toReady (ev_at.mpr fun s t => (a.rootable (h.halo s t)).zero)

theorem solution {x : Hy (Input r n m)} (h : D.near x) :
    Ev (Solution D.take D.probe x (D.move x).2.2 (D.station x)) := by
  have z : Ev (D.score x (D.move x) = 0) := (a.rootable h).zero
  filter_upwards [a.point h (a.near_move h),z] with _ g r
  exact ⟨rfl,rfl,rfl,rfl,rfl,sub_eq_zero.mp (congrArg (·.2.2.1) r),rfl,g.reaches.tune,
    sub_eq_zero.mp (congrArg (·.2.2.2) r), g.silence a.geared.toSound (congrArg Prod.fst r)⟩

theorem close {x : Hy (Input r n m)} (h : D.near x) :
    D.take.Near (D.station x) where
  period := .of_forall rfl
  damp := .of_forall rfl
  cut := .of_forall rfl
  setup := h.setup
  freq := freq_gap a.toBase h
  rates := (a.neighbor h (a.near_move h)).rates
  tape := near_tape a.toBase h (a.near_move h).snd.snd
  image := by
    obtain ⟨_,d,l⟩ := ((eventually_bud _).and (line_buds a.toBase h)).exists
    rw [← a.center_station]
    exact (a.glow l).sub_bud (Take.brightness_valid _).evValid d

end Rolling

end Stab.Pure.Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
