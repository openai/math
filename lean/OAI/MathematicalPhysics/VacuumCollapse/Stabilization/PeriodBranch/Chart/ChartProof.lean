module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.Chart.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.IVSquareCyclicCompact
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Ignition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVBorderPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.Chart

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# The periodic bordered nonlinear solve

Use the exact secant machine from Ha's extension problem. When its trial
field belongs to a small high tower ball, this machine is similar to the
reference machine with enough regularity to use the linear border solver
at full spatial pitch; then the machine's additional time regularity
gives the full tower ball back. We exploit this twice: to map a compact
convex set into itself and to compare nonlinear solutions quantitatively
with only small loss.
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Stabilization.Branching.FastGround

attribute [local irreducible] Nat.sub

section
open Filter Topology

/-!
## Schauder step for the nonlinear chart

We reuse the compact ball and chords of Reactor.Ignition,
taking the slice of periodic fields and including knobs and readings
in the graph.
-/

variable {γ d k : ℕ} {P R : ℝ}
  {x : Cell} {B : Machine.Border SymIx d}

structure Graph (γ : ℕ) (x : Cell) (B : Machine.Border SymIx d)
    (a : V d) (v w : U) (b : V d) : Prop where
  test : Test γ x (B.emit b) v w
  read : B.read w = a

def ball (P : ℝ) (x : Cell) (k : ℕ) (R : ℝ) :=
  arena x.shop (pitch k) (order k) R ∩ {w | Function.Periodic w P}

theorem fixed {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {K : Set E} (ne : K.Nonempty) (conv : Convex ℝ K) (cp : IsCompact K)
    {f : E → E} (maps : MapsTo f K K) (closed : IsClosed {z : K × K | (z.2 : E) = f z.1}) :
    ∃ x ∈ K, f x = x := by
  refine schauder ne conv cp ?_ maps
  have := isCompact_iff_compactSpace.mp cp
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro C hc
  convert (((closed.inter
    (hc.preimage (continuous_subtype_val.comp continuous_snd))).isCompact.image
    continuous_fst).isClosed)
  ext z
  refine ⟨fun hz => ⟨(z, ⟨f z, maps z.2⟩), ⟨rfl,hz⟩, rfl⟩, ?_⟩
  rintro ⟨⟨z,w⟩, ⟨e : ↑w = f z, hw⟩, rfl⟩
  exact show f z ∈ C from e ▸ hw

variable [RegAPI]

theorem cyclic (hk : 500100 ≤ k) (R : ℝ) :
    ∃ A : ℝ, ∀ w ∈ ball P x k R, Cyclic P (k-100) w A := by
  obtain ⟨C,_,hc⟩ := Tri_iso (E := Ten ℝ) (order k)
  refine ⟨C * R, fun w hw => ⟨⟨Tri_per hw.1.1, hw.2⟩, Iso_of_le
    (hc (Tri_of_le hw.1.1 (depth hk).gap le_rfl)) (by unfold order; omega)⟩⟩

theorem read_ct (hk : 500100 ≤ k) (hp : 0 < P)
    (hB : B.Regular x.shop P 32) : Continuous fun w : ball P x k R => B.read w := by
  obtain ⟨A,ha⟩ := cyclic (P := P) (x := x) hk R
  obtain ⟨C,hC,h⟩ := Iso_wave (E := Ten ℝ) (by decide : 2 ≤ 21)
  obtain ⟨D,hd⟩ := hB.read_mem le_rfl
  refine continuous_iff_continuousAt.mpr fun w => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,e⟩ : ∃ δ > (0 : ℝ), D * (C * δ) < ε :=
    (Filter.Eventually.and (eventually_mem_nhdsWithin (a := 0) (s := Ioi 0))
      (((continuous_const.mul (continuous_const.mul continuous_id)).continuousWithinAt
        (s := Ioi 0)).eventually (gt_mem_nhds (by simpa)))).exists
  filter_upwards [tendsto_cyclic hp (.of_forall fun z => ha _ z.2)
    (continuous_subtype_val.tendsto w) (by omega : 21+2 ≤ k-100) δ hδ] with z hz
  rw [dist_eq_norm, ← map_sub]
  apply lt_of_le_of_lt _ e
  apply hd.2
  exact Wave_of_le (h hz.2 .univ hz.1.1
    (Iso_class (Iso_of_le hz.2 (by decide)) isOpen_univ)) (by norm_num)

variable [ClipAPI]

theorem closed
    (hk : 500100 ≤ k) (hp : 0 < P) (hs : Shape k x.scene)
    (hu : (Iso k univ).mem x.u) (hB : B.Regular x.shop P 32) (a : V d)
    {S : Type} [TopologicalSpace S]
    {v w : S → U} (hv : Continuous v) (hw : Continuous w)
    (bv : ∀ i, v i ∈ ball P x k R) (bw : ∀ i, w i ∈ ball P x k R)
    {b : S → V d} (hb : Continuous b) :
    IsClosed {i | Graph γ x B a (v i) (w i) (b i)} := by
  have e (i) : Graph γ x B a (v i) (w i) (b i) ↔
      Test γ x (B.emit (b i)) (v i) (w i) ∧ B.read (w i) = a :=
    ⟨fun h => ⟨h.test,h.read⟩,fun h => ⟨h.1,h.2⟩⟩
  simp only [e, Test, ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_eq ((read_ct hk hp hB).comp
    (hw.subtype_mk bw)) continuous_const)
  obtain ⟨_,hu⟩ := iso_mem hu (by omega : 4 ≤ k)
  obtain ⟨_,bd⟩ := (depth hk).iso R
  refine isClosed_iInter fun t => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (continuous_iff_continuousAt.mpr fun p => ?_)
      ((continuous_apply y).comp ((continuous_apply t).comp
        (B.emit.continuous_of_finiteDimensional.comp hb)))
  have st := Stream.const (l := 𝓝 p) hs (base_ct hs (by omega))
  exact st.limit_chord γ st
    (flow_j2 (.of_forall fun _ => hu) tendsto_const_nhds)
    (flow_j2 (.of_forall fun i => Iso_valid.add hu (bd _ (bv i).1.1))
      (tendsto_const_nhds.add (hv.tendsto p))).fst
    ((depth hk).flow (.of_forall fun i => (bw i).1.1) (hw.tendsto p))
    tendsto_const_nhds t y

theorem schauder_step [ParaExtraAPI]
    (hk : 500100 ≤ k) (hp : 0 < P) (hs : Shape k x.scene)
    (hu : (Iso k univ).mem x.u) (ho : IsOpen x.shop.out)
    (hB : B.Regular x.shop P 32) (hR : 0 ≤ R)
    (a : V d) {f : U → U × V d}
    (hf : ∀ v ∈ ball P x k R, (f v).1 ∈ ball P x k R ∧ ‖(f v).2‖ ≤ R ∧
      Graph γ x B a v (f v).1 (f v).2 ∧
      ∀ w ∈ ball P x k R, ∀ b, Graph γ x B a v w b → (w,b) = f v) :
    ∃ w b, w ∈ ball P x k R ∧ Graph γ x B a w w b := by
  let K := ball P x k R ×ˢ Metric.closedBall (0 : V d) R
  have ne : K.Nonempty := ⟨(0,0), ⟨⟨Tri_valid.zero_of_nonneg hR, (fitting _).zero_mem.2⟩,
    fun _ => rfl⟩, Metric.mem_closedBall_self hR⟩
  have cv : Convex ℝ K := by
    refine Convex.prod ((depth hk).arena_convex.inter ?_) (convex_closedBall ..)
    exact fun v hv w hw a b _ _ _ t =>
      congrArg₂ (fun v w => a • v + b • w) (hv t) (hw t)
  have cp : IsCompact K :=
    ((depth hk).arena_compact ho |>.inter_right closed_periodic).prod (isCompact_closedBall ..)
  let F (z : U × V d) := f z.1
  have maps : MapsTo F K K := fun _ hz =>
    ⟨(hf _ hz.1).1, mem_closedBall_zero_iff.mpr (hf _ hz.1).2.1⟩
  have e (z : K × K) : (z.2 : U × V d) = F z.1 ↔
      Graph γ x B a z.1.val.1 z.2.val.1 z.2.val.2 :=
    ⟨fun e => e.symm ▸ (hf _ z.1.2.1).2.2.1, (hf _ z.1.2.1).2.2.2 _ z.2.2.1 _⟩
  obtain ⟨z,hz,eq⟩ := fixed ne cv cp maps (by
    simp only [e]
    exact closed hk hp hs hu hB a
      (continuous_subtype_val.comp continuous_fst).fst
      (continuous_subtype_val.comp continuous_snd).fst
      (fun z => z.1.2.1) (fun z => z.2.2.1)
      (continuous_subtype_val.comp continuous_snd).snd)
  exact ⟨z.1,z.2,hz.1,(e (⟨z,hz⟩,⟨z,hz⟩)).mp eq.symm⟩

end

/-! ## Estimates and fixed point -/

variable {γ k d : ℕ} {P : ℝ}

theorem periodic_sec {x : Cell} {v : U}
    (h : Period P x) (p : Function.Periodic v P) :
    (sec γ x v).Periodic P := by
  have frame_period : Function.Periodic (Reactor.frame γ x v) P := by
    intro t
    unfold Reactor.frame
    rw [h.scene.envBase t, h.scene.state _ h.u t, h.scene.env _ (h.u.add p) t]
    rw [j1_shift, funext (h.u.add p)]
  have pf : Function.Periodic (duty γ x v).feed P :=
    fun t => funext fun y => congrArg (Frame.feed γ) (congrFun (frame_period t) y)
  have pr : Function.Periodic (duty γ x v).recv P :=
    fun t => funext fun y => congrArg (Frame.recv γ) (congrFun (frame_period t) y)
  exact {
    lc := fun t => funext fun y => congrArg (Frame.lc γ) (congrFun (frame_period t) y)
    pulse := fun _ => rfl
    delay := ⟨fun _ => ⟨x.scene.setup.reps P, by push_cast; exact h.scene.setup.reps.symm⟩,
      fun _ _ => Duty.delay_sensor_periodic _ h.scene pf _,
      fun _ _ => Duty.delay_sender_periodic _ h.scene pr _⟩ }

/-- The trial field conditions. -/
structure Trial (P : ℝ) (x : Hy Cell) (k : ℕ) (v : Hy U) : Prop where
  tiny : v ≺₀g[Tower k univ] 1
  periodic : Ev (Function.Periodic v P)
  fits : Ev (x.shop.FitsOn univ v)

variable {B : Machine.Border SymIx d} {h : Cell} {x : Hy Cell}
  {v w : Hy U} {a b : Hy (V d)}

namespace Fit
open scoped SmoothBranching.FilterAll

variable (g : Fit γ P h k x B)
include g

theorem top : Reactor.Top k := g.near.level

theorem pilot (t : Trial P x k v) : Pilot γ P h k x v :=
  ⟨g.top,g.near.hub,g.near.lit.calm,t.tiny⟩

theorem base_mem : Ev ((Iso k univ).mem x.u) := by
  filter_upwards [g.near.lit.calm.u.mem] with _ m
  exact sub_add_cancel x.u h.u ▸ Iso_valid.add_mem m g.near.hub.iso

theorem tor : Ev x.shop.Torus := g.near.shop.mono fun e => e.symm ▸ g.torus

variable [RegAPI]

theorem regular : B.Regular h.shop P (pitch k) := {
  g.reg with
  force := fun b => (g.emit b).force (by have := g.top; omega)
    (by exact_mod_cast Nat.sub_le k 40) }

theorem trial_sol [ParaPhysAPI] (s : TinySol γ P x B k a w b) :
    Trial P x k w where
  tiny := tower g.top s.tiny (s.eqn.mono fun e => e.tube.per)
  periodic := s.eqn.mono fun e => e.tube.periodic
  fits := by
    filter_upwards [s.eqn,g.tor] with _ e tor
    have hk := g.top
    exact tor.fits .univ (e.tube.wave (by omega)
      (by exact_mod_cast show 20+1 ≤ k by omega)) (fun t _ => e.tube.safe t)

theorem shift [ParaPhysAPI] (s : TinySol γ P x B k a w b) :
    Fit γ P h k (offset x w) B := {
  g with near := {
    g.near with
    period := by
      filter_upwards [g.near.period,s.eqn] with _ p e using
        ⟨p.shop,p.scene,p.u.add e.tube.periodic⟩
    lit := {
      calm := g.near.lit.calm.offset_input (s.eqn.mono fun e => e.tube.per) s.tiny
      equipped := by
        filter_upwards [g.near.lit.equipped,s.eqn,(g.trial_sol s).fits] with _ eq e f
        exact ⟨eq.good, eq.inner_offset (e.tube.cd (by have := g.top; omega)) f, eq.quiet⟩ } } }

variable [LabelAPI] [ClipAPI] [Wiring.API] [MoserAPI]

theorem uniform [Machine.Border.API] (t : Trial P x k v) :
    Machine.Border.Uniform B (sec γ x v) x.shop P (pitch k) := by
  have lo := (show (32:ℝ) ≤ 500000 by norm_num).trans g.top.high
  have p := g.pilot t
  have fit := p.fit g.near.lit.equipped t.fits
  obtain ⟨C,hC⟩ := (g.noKernel.mono lo).persist g.regular
    (g.near.hub.established g.top) (g.near.hub.fit g.top) g.near.hub.period.shop
    lo (reaches k) g.cold p.similar
    (filter_all _i => ¡(g.near.shop) ▸ ¡fit)
    (filter_all _i => periodic_sec ¡(g.near.period) ¡(t.periodic))
  refine ⟨C,?_⟩
  filter_upwards [g.near.shop,hC] with _ e hc
  rwa [e]

variable [RunAPI]

theorem lift (t : Trial P x k v) :
    Ev (∀ a w b, (Tower k univ).mem w →
      ((Function.Periodic w P ∧ x.shop.FitsOn univ w ∧ Graph γ x B a v w b) ↔
        B.Solution (sec γ x v) x.shop P (pitch k) 0 a w b)) := by
  filter_upwards [(g.pilot t).ready] with _ hr a w b m
  constructor
  · rintro ⟨per,f,test,read⟩
    exact ⟨per, by rw [zero_add]; exact ((answer_iff g.top hr _ _).mp ⟨m,f,test⟩).1, read⟩
  · rintro ⟨per,sol,read⟩
    rw [zero_add] at sol
    exact ⟨per, sol.fits, ((answer_iff g.top hr _ _).mpr ⟨sol,m⟩).test, read⟩

omit [LabelAPI] [Wiring.API] [MoserAPI] [RunAPI] in
theorem diag :
    Ev (∀ w f, (Tower k univ).mem w → (Test γ x f w w ↔
      (clip γ).eval x.scene (x.u+w) - (clip γ).eval x.scene x.u = f)) := by
  filter_upwards [g.base_mem,g.near.lit.calm.shape,g.tor] with _ hu sh tor w f m
  have hk := g.top
  rw [test_iff sh (by omega) (iso_cd hu (by omega))
    ((depth g.top).cd m.choose_spec),tor.out]
  exact ⟨fun h => funext fun t => funext fun y => h t (mem_univ y), by rintro rfl _ _ _; rfl⟩

variable [Machine.Border.API] [ParaPhysAPI] [TorBoxAPI] [BoxAPI]

omit [RunAPI] in
theorem cost (t : Trial P x k v)
    (s : Ev (B.Solution (sec γ x v) x.shop P (pitch k) 0 a w b)) :
    w ≲g[Tower k univ] ‖a‖ ∧ ‖b‖ ≲ ‖a‖ := by
  obtain ⟨hw,hb⟩ := (g.uniform t).cost s
    (EvValid.zero (Ev.of_forall Shop.force_valid)) (Budget.Bound.refl _)
  refine ⟨?_, Budget.bound_base.mp hb⟩
  have sol : Ev ((sec γ x v).Sol x.shop.erase (pitch k) univ (B.emit b) w) := by
    simpa only [zero_add] using s.mono fun s => s.sol.erase
  have hf := (gbound_ofNorm_iff.mpr hb).of_op_mem
    (Iso_valid.on_Rpi (fun b => (g.emit b).iso))
  rw [Tower, ← g.top.time]
  exact (g.pilot t).warm.boot sol hw ((top_tri g.top hf (.of_forall (g.emit _).per)).tri_of_le
    (by linarith only) le_rfl)

theorem single (s : TinySol γ P x B k a w b) :
    w ≲g[Iso (k-100) univ] ‖a‖ ∧ ‖b‖ ≲ ‖a‖ ∧
      (Ev (a = 0) → Ev (w = 0 ∧ b = 0)) := by
  have t := g.trial_sol s
  have sol : Ev (B.Solution (sec γ x w) x.shop P (pitch k) 0 a w b) := by
    filter_upwards [s.eqn,t.tiny.mem,t.fits,g.diag,g.lift t] with _ e m f diag lift
    exact (lift _ _ _ m).mp ⟨e.tube.periodic,f,(diag _ _ m).mpr e.eval,e.read⟩
  obtain ⟨hw,hb⟩ := g.cost t sol
  obtain ⟨_,uni⟩ := g.uniform t
  refine ⟨spend g.top hw,hb,fun z => ?_⟩
  filter_upwards [uni,z,sol] with _ uni z sol
  rw [z] at sol
  exact uni.noKernel sol

theorem difference {c d' : Hy (V d)}
    (s : TinySol γ P x B k a w b) (s' : TinySol γ P x B k c v d') :
    w - v ≲g[Iso (k-100) univ] ‖a - c‖ ∧ ‖b - d'‖ ≲ ‖a - c‖ ∧
      (Ev (a = c) → Ev (w = v ∧ b = d')) := by
  have delta : TinySol γ P (offset x v) B k (a-c) (w-v) (b-d') := by
    refine ⟨?_, Iso_valid.evValid.sub s.tiny s'.tiny⟩
    filter_upwards [s.eqn,s'.eqn] with _ e e'
    refine ⟨e.tube.sub e'.tube, ?_, by rw [map_sub,e.read,e'.read]⟩
    change (clip γ).eval x.scene (x.u + v + (w - v)) - (clip γ).eval x.scene (x.u + v) = _
    rw [add_assoc, add_sub_cancel, map_sub, ← e.eval, ← e'.eval, sub_sub_sub_cancel_right]
  simpa only [sub_eq_zero] using (g.shift s').single delta

local notation "sol(" v ")" => B.solve (sec γ x v) x.shop P (0,a)

theorem maps {R : Hy ℝ}
    (hn : Ev (0 ≤ R)) (ht : R ≺₀[Budget.base] 1) (ha : ‖a‖ ≺₀[Budget.base] R) :
    Ev (∀ v ∈ ball P x k R, sol(v).1 ∈ ball P x k R ∧ ‖sol(v).2‖ ≤ R ∧
      Graph γ x B a v sol(v).1 sol(v).2 ∧
      ∀ w ∈ ball P x k R, ∀ b, Graph γ x B a v w b → (w,b) = sol(v)) := by
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  have t : Trial P x k v :=
    ⟨⟨R,hv.mono fun h => h.1.1,ht⟩,hv.mono fun h => h.2,hv.mono fun h => h.1.2⟩
  have sp := (g.uniform t).spec (f := 0) (.of_forall Shop.force_valid.zero_mem)
    (.of_forall fun _ => rfl) a
  obtain ⟨hw,hb⟩ := g.cost t sp
  obtain ⟨_,uni⟩ := g.uniform t
  have wsmall := Tri_valid.evValid.little_iff.mp (hw.trans_rel ha) 1 zero_lt_one
  have bsmall := Gauge.ofNorm_valid.evValid.little_iff.mp
    ((gbound_ofNorm_iff.mpr (Budget.bound_base.mpr hb)).trans_rel ha) 1 zero_lt_one
  filter_upwards [wsmall,bsmall,sp,uni,g.lift t,hn] with _ ws bs sp uni lift hn
  rw [one_mul, abs_of_nonneg hn] at ws bs
  obtain ⟨per,f,gr⟩ := (lift _ _ _ ⟨_,ws⟩).mpr sp
  refine ⟨⟨⟨ws,f⟩,per⟩,bs,gr,fun z hz e g' => ?_⟩
  exact (uni.noKernel.solve_eq ((lift _ _ _ ⟨_,hz.1.1⟩).mp ⟨hz.2,hz.1.2,g'⟩)).symm

theorem solve_nonlinear [ParaExtraAPI] (ha : ‖a‖ ≺₀ 1) :
    ∃ (w : Hy U) (b : Hy (V d)),
      TinySol γ P x B (k-100) a w b ∧ w ≲g[Iso (k-100) univ] ‖a‖ := by
  obtain ⟨R,hn,ht,aR⟩ := tiny_split (Budget.little_base.mpr ha)
  have ex : Ev (∃ w b, w ∈ ball P x k R ∧ Graph γ x B a w w b) := by
    filter_upwards [g.maps hn ht aR,g.near.lit.calm.shape,g.base_mem,g.near.shop,hn]
      with _ maps sh m e hn
    exact schauder_step g.near.level (zero_lt_one.trans_le g.near.hub.one) sh m
      (by rw [e,g.torus.out]; exact isOpen_univ) (by rw [e]; exact g.reg) hn _ maps
  obtain ⟨w,h⟩ := ev_exists.mp ex
  obtain ⟨b,h⟩ := ev_exists.mp h
  have t : Trial P x k w :=
    ⟨⟨R,h.mono fun h => h.1.1.1,ht⟩,h.mono fun h => h.1.2,h.mono fun h => h.1.1.2⟩
  have s : Ev (B.Solution (sec γ x w) x.shop P (pitch k) 0 a w b) := by
    filter_upwards [h,g.lift t] with _ h lift using
      (lift _ _ _ ⟨_,h.1.1.1⟩).mp ⟨h.1.2,h.1.1.2,h.2⟩
  refine ⟨w,b,⟨?_,spend g.top t.tiny⟩,spend g.top (g.cost t s).1⟩
  filter_upwards [h,g.diag,(spend g.top t.tiny).mem] with _ h diag iso
  rcases h with ⟨⟨⟨hw,f⟩,per⟩,gr⟩
  exact ⟨⟨Tri_per hw,fun t => (f t (mem_univ _)).1.2,per,iso⟩,
    (diag _ _ ⟨_,hw⟩).mp gr.test,gr.read⟩

end Fit

public theorem provide [RegAPI] [ClipAPI] [RunAPI] [LabelAPI] [Wiring.API] [MoserAPI]
    [Machine.Border.API] [ParaExtraAPI] [ParaPhysAPI] [TorBoxAPI] [BoxAPI] : API where
  solve g _ ha := g.solve_nonlinear ha
  diff g _ _ _ _ _ _ s s' := g.difference s s'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.PeriodBranch.Chart.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.Chart
