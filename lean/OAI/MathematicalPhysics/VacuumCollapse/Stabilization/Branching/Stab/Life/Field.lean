module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life.SeamLife
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Phi.Stack
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateCausal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.StencilOuter
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life

open scoped Names

open_stabilization_methods

/-!
# Field localization

Field part of the Life interface, in particular
for finite propagation as in Ho6. After setting up budgets and using
ordinary finite propagation (no feedback), we deal with the two issues
of feedback and of approximate solutions on patches. Here we work
directly with field data. Life.Song will handle remainder data.

## Budget for localization

The cost conditions used for Life. We will be able to work at a vertex of a
Stack or at a fixed take. There is no need for uniformity under time
translations here. In particular we keep machines and slot estimates
separate, and indeed the price input from Workshop is only used on the
instantaneous machine.

* `Scope`: cost hypotheses. Instances in `scope_vertex` and `Ticket.scope`.
* `Ticket.compare`, `Clear.predecessor`: apply finite propagation on
  causal predecessors (here and in the sequel, always on compact
  portions of a slab).
* `Clear.toggle`, `Scope.reduce`: reduce the patch wave estimates
  with feedback to the instantaneous estimates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open _root_.Set Branching.EAlg SmoothBranching.EAlg Branching.Ha SmoothBranching.Ha Branching.Ultra SmoothBranching.Ultra
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

variable [Cusp.Engine] {θ : Turf}

/-- The machine matches the undetuned take on the chamber.
Machine regularity at a baseline level follows already from these
qualitative hypotheses. -/
structure Ticket (τ : Take θ) (p : Props) : Prop extends Clear τ where
  ready : Ha.Ready p.γ Ha.ki τ.u

/-- Order needed for cusp/slot arguments (with some slack).
Much larger than the WP orders actually used here: for propagation
of negligibility we need only WP at very modest order. The larger
WP order range used in `Patch.estimate` is for direct estimates such
as in the later window application. -/
def orders (θ : Turf) := Cusp.buffer θ + 100

/-- Coefficient bounds need only hold at bounded points. -/
def FinitePt (x : Hy (V 4)) : Prop :=
  ∃ K : Set (V 4), IsCompact K ∧ Ev (x ∈ K)

/-- Budget for both phases (field and slot) of the localization
argument. -/
structure Scope (b : Budget) (σ : Hy (Take θ)) (p : Hy Props) : Prop where
  ticket : Ev (Ticket σ p)
  keys : ∃ s : Setup, Ev (s.Keys σ.setup)
  lc {x : Hy (V 4)} : FinitePt x → JetAt b (orders θ) 1 (σ.real p).lc.uncurry x
  channels (i : ℕ) {x : Hy (V 4)} :
    FinitePt x → Ev (i < (σ.real p).delay.count) →
      ‖((σ.real p).delay.sensor i).uncurry x‖ ≲[b] 1 ∧
      ‖((σ.real p).delay.sender i).uncurry x‖ ≲[b] 1
  plan {a z : ℝ} : a < z →
    ∃ r : ℝ, 1000000200 ≤ r ∧ Machine.Plan b (σ.real p).free shopI r a z
  lens : ∃ c : ℝ, Ev (σ.cut = c) ∧
    ∃ K : Set (Cusp.Lens θ (Cusp.focus θ)), IsCompact K ∧
      (∀ a ∈ K, a.view.Well c) ∧ Ev (∀ t, σ.tip.lens (Cusp.focus θ) t ∈ K)
  period : ∃ P : ℝ, 1 ≤ P ∧ Ev (σ.P = P)
  tape : ∃ R : ℝ, 0 < R ∧ σ.tape ≲g[b, Page.ink (θ.S ^ 4) R] 1

variable {b : Budget} {σ : Hy (Take θ)}

section Ticket

variable [CabinetAPI] {τ : Take θ} {p : Props}

lemma Clear.exists_ticket (h : Clear τ) : ∃ p, Ticket τ p := by
  obtain ⟨γ, hγ⟩ := (CabinetAPI.ready_eventually h.toBasic.toLive).exists
  exact ⟨⟨γ, 0, 0, 0⟩, h, hγ⟩

lemma Ticket.operational (h : Ticket τ p) : Almanac.Operational τ p :=
  CabinetAPI.operational (h.of_le le_top) h.ready

lemma Ticket.real (h : Ticket τ p) : (τ.real p).Ready shopI 200000 univ :=
  h.operational.real

lemma Ticket.matchesClip (h : Ticket τ p) : Almanac.Matches τ p :=
  CabinetAPI.match_clip h.studio h.ready

lemma Ticket.lc_smooth (h : Ticket τ p) : (τ.real p).lc.Class (θ.xt / 100) univ :=
  (CabinetAPI.machine_classes h.toBasic p).1

end Ticket

/-! ## Orders in use -/

open Branching.Ground SmoothBranching.Ground
section
omit [Cusp.Engine]

lemma high (h : θ.Valid) : 1000000200 ≤ Cusp.buffer θ := by
  unfold Cusp.buffer Cusp.N
  upar at h.tower

lemma headroom (h : θ.Valid) : orders θ + 10 ≤ θ.xt / 100 := by
  unfold orders Cusp.buffer Cusp.N Turf.xt
  upar at h.tower

lemma essential (h : θ.Valid) : orders θ + 20 ≤ θ.xlo := by
  unfold orders Cusp.buffer Cusp.N Turf.xlo
  upar at h.tower

lemma orders_min (h : θ.Valid) : 1000000300 ≤ orders θ :=
  Nat.add_le_add_right (high h) 100

/-! ## Scope at stack vertices -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma jet_low [RegAPI] {f : Hy (Ground E)} (hθ : θ.Valid)
    (hf : f ≲g[b, WS (θ.xlo - 2) (θ.xt - 1) univ] 1)
    (x : Hy (V 4)) :
    JetAt b (orders θ) 1 f.uncurry x := by
  have hx : ((orders θ + 1 : ℕ) : ℝ) + 2 ≤ θ.xlo - 2 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast show orders θ + 1 + 2 + 2 ≤ θ.xlo from
      (Nat.add_le_add_left (by decide : 5 ≤ 20) _).trans (essential hθ)
  have ht : orders θ + 1 ≤ θ.xt - 1 := by have := headroom hθ; omega
  obtain ⟨C, hf, hC⟩ := (hf.ws_of_le hx ht).ws_rg.rg_iso
  refine ⟨?_, Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) hC⟩
  · exact hf.mono fun h => (Iso_class h isOpen_univ).at (mem_univ _)
  · exact hf.mono fun h => Iso_jnorm h isOpen_univ (mem_univ _)

end

def inputs (s : Setup) := s.nx + (s.nc + (s.na + 1))

lemma delay_keys (τ : Take θ) (p : Props) (s : Setup) (h : s.Keys τ.setup) :
    (τ.real p).delay.span = s.span ∧ (τ.real p).delay.count = inputs s := by
  unfold inputs
  rw [h.span, h.nx, h.nc, h.na]
  exact ⟨rfl, rfl⟩

end

lemma scope_vertex [CabinetAPI] [RegAPI] {B : Hy Box} {p : Hy Props}
    {τ : HC (Take θ)} {s : Hy (Finset ℕ)}
    (h : Phi.Stack b B p τ) (hs : Ev (s ⊆ B.axes)) (off : Ev ((vertex s τ).k = 0)) :
    Scope b (vertex s τ) p where
  ticket := by
    filter_upwards [ev_at.mp h.basic s hs, off, ev_at.mp h.ready s hs] with _ ha hb hc
    exact ⟨⟨ha, hb⟩, hc⟩
  keys := by obtain ⟨_, hh⟩ := h.keys; exact ⟨_, ev_at.mp hh s hs⟩
  lc {x} _ := jet_low h.valid (h.cabinet.low.lc.vertex hs) x
  channels i {x} _ hi := by
    obtain ⟨u, hu⟩ := h.keys
    have count : Ev (B.At ((τ.real p).delay.count = inputs u)) :=
      hu.mono fun hk _ hj => (delay_keys _ _ _ (hk hj)).2
    have bound : i < inputs u :=
      ev_const.mp (((ev_at.mp count s hs).and hi).mono fun hk => hk.1 ▸ hk.2)
    have all : Ev (B.At (i < (τ.real p).delay.count)) := by
      filter_upwards [count] with _ he _ hj
      exact lt_of_lt_of_eq bound (he hj).symm
    exact ⟨(jet_low h.valid ((h.cabinet.low.sensor i all).vertex hs) x).val,
      (jet_low h.valid ((h.cabinet.low.sender i all).vertex hs) x).val⟩
  plan {a z} haz := by
    have high : 1000000200 ≤ (θ.xlo : ℝ) - 2 := by
      unfold Turf.xlo; upar at h.valid.tower
    exact ⟨_, high, h.planned_free
      (h.cabinet.low.real ((by norm_num [Machine.threshold] : Machine.threshold ≤
        (1000000200 : ℝ)).trans high)) (.of_forall haz) (.const _) s hs⟩
  lens := by
    obtain ⟨c, hc, K, hK, hw, hh⟩ := h.seat.sleeve
    exact ⟨c, ev_at.mp hc s hs, K, hK, hw, (ev_at.mp hh s hs).mono fun h t => h t (mem_univ _)⟩
  period := by
    obtain ⟨P, hp, hP⟩ := h.period
    exact ⟨P, hp, ev_at.mp hP s hs⟩
  tape := by obtain ⟨R, hr, hR⟩ := h.tape; exact ⟨R, hr, hR.vertex hs⟩

/-! ## Fixed takes -/

open Branching.Micro SmoothBranching.Micro

section

variable {I : Type} [Fintype I]

def complexL : WJ.LC I ℝ →L[ℝ] WJ.LC I ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := WJ.LC.toComplex
    map_add' x y := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
      · exact Matrix.ext fun _ _ => Complex.ofReal_add ..
      · exact Matrix.ext fun _ _ => Complex.ofReal_add ..
    map_smul' a x := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
      · exact Matrix.ext fun _ _ => Complex.ofReal_mul ..
      · exact Matrix.ext fun _ _ => Complex.ofReal_mul .. }

omit [Cusp.Engine] in
lemma ready_high [RegAPI] {l : Machine I} {k : ℕ} {r P : ℝ}
    (h : l.Ready shopI r univ) (high : Machine.threshold ≤ k)
    (lc : l.lc.Class (k+1) univ)
    (pos : 0 < P) (period : Function.Periodic l.lc P) :
    l.free.Ready shopI k univ := by
  obtain ⟨C, h⟩ := h
  let w : Ground (WJ.LC I ℂ) := l.w
  have prof : Profile (k+1 : ℕ) w := by
    refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, fun t =>
      (h.path.tor t (mem_univ _)).per⟩
    exact complexL.contDiff.comp_contDiffAt _ (lc.at (mem_univ _))
  have periodW : Function.Periodic w P := by
    intro t
    unfold w Machine.w
    rw [period t]
  obtain ⟨M, hM⟩ := prof.iso periodW pos
  obtain ⟨D, _, hD⟩ := Iso_tri (E := WJ.LC I ℂ) k
  have tri := hD hM (fun t _ => prof.per t)
  let C' := max C (D * M)
  have h' := (h.inc (C' := C') (le_max_left ..)).free
  refine ⟨C', { h' with
      reg := high
      path := { h'.path with tor := fun _ ht =>
        (Tri_apply tri ht).mono (le_max_right ..) }
      delay := ?_ }⟩
  exact Delay.regular_off h'.nonneg

end

omit [Cusp.Engine] in
lemma FinitePt.jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy (V 4)} (hx : FinitePt x)
    (b : Budget) {k : ℕ} {f : Ground E} (hf : f.Class k univ) :
    JetAt b k 1 f.uncurry x := by
  obtain ⟨_, hK, hx⟩ := hx
  obtain ⟨_, _, near⟩ := hK.exists_near hx
  exact JetAt.of_near (hf.at (mem_univ _)) near

lemma Ticket.scope [RunAPI] [RegAPI] [CabinetAPI] {τ : Take θ} {p : Props}
    (h : Ticket τ p) (b : Budget) : Scope b τ p where
  ticket := .of_forall h
  keys := ⟨τ.setup, .of_forall ⟨rfl, rfl, rfl, rfl⟩⟩
  lc hx := hx.jet b (h.lc_smooth.of_le (by have := headroom h.valid; omega))
  channels i {_} hx hi := by
    obtain ⟨hs, hd⟩ := (CabinetAPI.machine_classes h.toBasic p).2 i (ev_const.mp hi)
    exact ⟨(hx.jet b hs).val, (hx.jet b hd).val⟩
  plan {a z} haz := by
    have hi : (1000000300 : ℝ) ≤ orders θ := by exact_mod_cast orders_min h.valid
    obtain ⟨_, hr⟩ := ready_high h.real
      ((by norm_num [Machine.threshold] : Machine.threshold ≤ (1000000300 : ℝ)).trans hi)
      (h.lc_smooth.of_le (by have := headroom h.valid; omega)) h.pos h.operational.period_real.lc
    refine ⟨_, le_trans (by norm_num) hi,
      Machine.plan_basic b (.of_forall (hr.mono (subset_univ _))) (.of_forall haz)
        (.of_forall Machine.free_aligned) (.const _)
        ⟨_, .of_forall rfl⟩ ⟨_, .of_forall rfl⟩ ⟨_, .of_forall rfl⟩
        ⟨1, zero_lt_one, .of_forall (fun hd => (hd rfl).elim)⟩⟩
  lens := by
    obtain ⟨K, hK, hw, hh⟩ := h.reg.sleeve_univ (h.slots.of_le (Nat.zero_le _))
      h.pos h.periodic (Box.unit ∅)
    exact ⟨_, .of_forall rfl, K, hK, hw,
      (ev_at.mp hh ∅ (.of_forall (by simp))).mono fun h t => h t (mem_univ _)⟩
  period := ⟨_, h.one, .of_forall rfl⟩
  tape := by
    obtain ⟨R, hr, hh⟩ := h.tape
    exact ⟨R, hr, _, .of_forall ⟨hh, le_rfl⟩, .const _⟩

/-! ## Geometry used for localization -/

open _root_.Filter Topology Branching.WJ SmoothBranching.WJ

section

omit [Cusp.Engine]

lemma chamber_iff {x : V 4} : x ∈ chamber ↔ sp x ∈ ki :=
  ⟨And.right, fun h => ⟨rad_nonneg _, h⟩⟩

lemma chamber_closed : IsClosed chamber :=
  isClosed_Icc.preimage (continuous_rad.comp continuous_sp)

lemma chamber_compact {a z : ℝ} :
    IsCompact (chamber ∩ {x | x 0 ∈ Icc a z}) :=
  ((isCompact_Icc (a := a) (b := z)).prod isCompact_ki |>.image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset
      (chamber_closed.inter (isClosed_Icc.preimage (continuous_apply _)))
      (fun x h => ⟨(x 0, sp x), ⟨h.2, h.1.2⟩, tx_sp _⟩)

lemma FinitePt.chamber {a z : ℝ} {x : Hy (V 4)}
    (hx : Ev (x ∈ chamber)) (ht : Ev (x 0 ∈ Icc a z)) :
    FinitePt x :=
  ⟨_, chamber_compact, hx.and ht⟩

lemma closure_out {x : V 3} : x ∈ closure shopI.out ↔ torRad x ≤ 0.133 :=
  Ha.mem_closure_ball (by norm_num) (by norm_num)

lemma out_of_ki : ki ⊆ closure shopI.out :=
  fun _ h => closure_out.mpr ((torRad_le _).trans h)

lemma transfer_depends {g f : V 4 → Mat 4 4} {K B : Set (V 4)} (h : PDE.Depends g K B)
    (cones : ∀ x ∈ K, ∀ v, bil (f x) v v < 0 ↔ bil (g x) v v < 0) :
    PDE.Depends f K B := by
  intro p hp
  obtain ⟨k, hk, hp, sub, a, step⟩ := h p hp
  refine ⟨k, hk, hp, sub, a, fun x hx => (step x hx).imp_left ?_⟩
  have e := cones x (sub hx)
  exact Or.imp (And.imp_right fun s v ht hv => s v ht ((e v).mp hv))
    (And.imp_right fun s v ht hv => s v ht ((e v).mp hv))

end

section

variable {τ : Take θ} {p : Props} {x : V 4}

lemma Clear.good (h : Clear τ) (hx : x ∈ chamber) :
    Reduced.Good (τ.u.uncurry x) :=
  h.studio.good _ _ hx.2

lemma Clear.sliced (h : Clear τ) (hx : x ∈ chamber) : Sliced (τ.I x) :=
  (Reduced.sliced_decode _).mpr (h.good hx)

lemma Clear.cont_τ (h : Clear τ) : Continuous τ.I :=
  continuous_iff_continuousAt.mpr fun _ =>
    (Reduced.decode_cd (h.smooth.at (mem_univ _))).continuousAt

variable [CabinetAPI]

namespace Ticket

lemma principal (h : Ticket τ p) (hx : x ∈ chamber) :
    ((τ.real p).lc.uncurry x).a = Reduced.psym (τ.u.uncurry x) := by
  rw [uncurry_apply, h.matchesClip.lc _ hx.2]
  rfl

lemma good_lc (h : Ticket τ p) (hx : x ∈ chamber) :
    ((τ.real p).lc.uncurry x).good := by
  unfold LC.good
  rw [h.principal hx]
  exact (h.good hx).goodA

lemma cones (h : Ticket τ p) (hx : x ∈ chamber) (v : V 4) :
    bil ((τ.real p).g x) v v < 0 ↔ bil (τ.I x) v v < 0 := by
  have hs := h.sliced hx
  rw [Machine.g, h.principal hx, Reduced.psym_decode]
  change bil ((- (τ.I x)⁻¹ 0 0)⁻¹ • (τ.I x)⁻¹)⁻¹ v v < 0 ↔ _
  rw [mat_inv_real_smul, inv_inv, Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr hs.det_ne)]
  unfold bil
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mul_zero (-(τ.I x)⁻¹ 0 0), mul_lt_mul_iff_right₀ (neg_pos.mpr hs.inv_neg), mul_zero]

lemma g_cd (h : Ticket τ p) (hx : x ∈ chamber) :
    ContDiffAt ℝ 1 (τ.real p).g x := by
  have : 1 ≤ θ.xt / 100 := by have := headroom h.valid; omega
  exact ((h.lc_smooth.at (mem_univ _)).of_le (Nat.one_le_cast.mpr this)).fst.matrix_inv
    (h.good_lc hx).1.det_ne

lemma normalized (h : Ticket τ p) (x : V 4) :
    ((τ.real p).lc.uncurry x).a 0 0 = -1 := by
  obtain ⟨_, r⟩ := h.real
  exact (r.path.hyp (x 0) (mem_univ _)).time (sp x)

lemma chamber_step (h : Ticket τ p) (hx : x ∈ chamber) : PDE.PastStep τ.I chamber x := by
  obtain ⟨_, r⟩ := h.real
  intro v ht hv
  have lin : Filter.Tendsto (fun s : ℝ => sp (x - s • v)) (𝓝[>] 0) (𝓝 (sp x)) :=
    continuous_sp.continuousAt.tendsto.comp (by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using! (continuous_const.sub (continuous_id.smul continuous_const) :
        Continuous (fun s : ℝ => x - s • v)).tendsto 0)
  have hsp : rad (sp x) < 1/2 := hx.2.trans_lt (by norm_num)
  filter_upwards [r.out.step x (out_of_ki hx.2) (mem_univ _) v ht ((h.cones hx v).mpr hv),
    lin.eventually (eventuallyEq_torRad hsp)] with s hs he
  refine ⟨rad_nonneg _, ?_⟩
  rw [← he]
  exact closure_out.mp hs

end Ticket

/-- Local residual, with smooth coefficients on all of space. -/
def localOp (τ : Take θ) (p : Props) (u : Field) : V 4 → Ten ℝ :=
  fun x => ((τ.real p).lc.uncurry x).resid (WJ.j2 u.uncurry x)

namespace Ticket

lemma raw (h : Ticket τ p) (u : Field) (x : V 4) :
    ((τ.real p).free.raw u).uncurry x = localOp τ p u x := by
  rw [τ.free_raw, Take.clinF, h.off, He.Damp.op_off, add_zero, localOp, ← Ground.uncurry_j2]
  rfl

lemma local_eq (h : Ticket τ p) (u : Field) (hx : x ∈ chamber) :
    (τ.linF false u).uncurry x = localOp τ p u x := by
  rw [← h.raw, τ.free_raw]
  exact (h.matchesClip.clinF false u _ hx.2).symm

lemma feedback_eq (h : Ticket τ p) (u : Field) (hx : x ∈ chamber) :
    (τ.linF true u).uncurry x = localOp τ p u x + ((τ.real p).delay.act u).uncurry x := by
  have e : (τ.real p).raw u = (τ.real p).free.raw u + (τ.real p).delay.act u := by
    rw [Machine.raw, Machine.raw]
    have off : (τ.real p).free.delay.act u = 0 := by
      funext t y
      rw [Delay.act, push, show (τ.real p).free.delay.count = 0 from rfl,
        Finset.range_zero, Finset.sum_empty]
      rfl
    rw [off, add_zero]
    rfl
  rw [← h.raw]
  change _ = ((τ.real p).free.raw u + (τ.real p).delay.act u).uncurry x
  rw [← e, τ.real_raw]
  exact (h.matchesClip.clinF true u _ hx.2).symm

variable [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

/-- Apply ordinary finite propagation on the causal past in the compact
portion of the closed set in the slab. -/
lemma compare {K : Set (V 4)} {a z : ℝ} {u v : Field} {y : V 4}
    (h : Ticket τ p)
    (closed : IsClosed K)
    (inside : ∀ x ∈ K, x 0 ∈ Icc a z → x ∈ chamber)
    (step : ∀ x ∈ K, x 0 ∈ Ioc a z → PDE.PastStep τ.I K x)
    (hu : u.Class 2 (Icc a z))
    (hv : v.Class 2 (Icc a z))
    (hy : y ∈ K)
    (ht : y 0 ∈ Icc a z)
    (data : ∀ x ∈ K, x 0 ∈ Icc a z →
      (Lor.ofSlice τ.I).Causal {w | w ∈ K ∧ w 0 ∈ Icc a z} x y →
      localOp τ p u x = localOp τ p v x ∧
      (x 0 = a → u.j1.uncurry x = v.j1.uncurry x)) :
    u.j1.uncurry y = v.j1.uncurry y := by
  let D := K ∩ {x | x 0 ∈ Icc a z}
  have inD : D ⊆ chamber := fun x hx => inside x hx.1 hx.2
  have hi : IsCompact D := chamber_compact.of_isClosed_subset
    (closed.inter (isClosed_Icc.preimage (continuous_apply _)))
    (fun _ hx => ⟨inD hx, hx.2⟩)
  let R := {x | (Lor.ofSlice τ.I).Causal D x y}
  have inR : R ⊆ D := fun _ hx => Lor.Causal.left_mem hx
  have dep : PDE.Depends τ.I R {x | x 0 = a} := by
    apply PDE.Depends.causal hi h.cont_τ.continuousOn (fun _ hx => h.sliced (inD hx))
    intro x hx
    obtain ⟨hxk, hx₁, hx₂⟩ := inR hx
    rcases hx₁.eq_or_lt with eq|lt
    · exact .inr eq.symm
    refine .inl ((step x hxk ⟨lt, hx₂⟩).inter ?_)
    intro w hw _
    have htend : Tendsto (fun t : ℝ => x 0 - t * w 0) (𝓝[>] 0) (𝓝 (x 0)) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa using! (continuous_const.sub (continuous_id.mul continuous_const) :
        Continuous (fun t : ℝ => x 0 - t * w 0)).tendsto 0
    filter_upwards [htend.eventually (le_mem_nhds lt), self_mem_nhdsWithin] with t hj hpos
    exact ⟨hj, (sub_le_self _ (mul_nonneg (le_of_lt hpos) hw.le)).trans hx₂⟩
  have past : PDE.Depends (τ.real p).g R {x | x 0 = a} :=
    transfer_depends dep (fun _ hx => h.cones (inD (inR hx)))
  rw [uncurry_j1, uncurry_j1]
  refine lc_unique past
    (fun _ hx => h.good_lc (inD (inR hx)))
    (fun _ _ => (h.lc_smooth.at (mem_univ _)).continuousAt.continuousWithinAt)
    (fun _ hx => h.g_cd (inD (inR hx)))
    (fun _ hx => hu.at (inR hx).2) (fun _ hx => hv.at (inR hx).2)
    (fun _ hx => (data _ (inR hx).1 (inR hx).2 hx).1) ?_ (Lor.Causal.refl ⟨hy, ht⟩)
  rintro x ⟨hx, he⟩
  rw [← uncurry_j1, ← uncurry_j1]
  exact (data _ (inR hx).1 (inR hx).2 hx).2 he

end Ticket

lemma Clear.chamber_step (h : Clear τ) (x : V 4) (hx : x ∈ chamber) :
    PDE.PastStep τ.I chamber x :=
  let ⟨_, h⟩ := h.exists_ticket
  h.chamber_step hx

lemma Clear.predecessor [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]
    {K : Set (V 4)} {a z : ℝ} {u : Field} {y : V 4}
    (h : Clear τ)
    (closed : IsClosed K)
    (inside : ∀ x ∈ K, x 0 ∈ Icc a z → x ∈ chamber)
    (step : ∀ x ∈ K, x 0 ∈ Ioc a z → PDE.PastStep τ.I K x)
    (smooth : u.Class 2 (Icc a z))
    (hy : y ∈ K)
    (ht : y 0 ∈ Icc a z)
    (nonzero : u.j1.uncurry y ≠ 0) :
    ∃ x ∈ K, x 0 ∈ Icc a z ∧
      (Lor.ofSlice τ.I).Causal {w | w ∈ K ∧ w 0 ∈ Icc a z} x y ∧
      ((τ.linF false u).uncurry x ≠ 0 ∨ (x 0 = a ∧ u.j1.uncurry x ≠ 0)) := by
  by_contra! fall
  obtain ⟨p, h⟩ := h.exists_ticket
  have ev (x : V 4) : (0 : Field).j1.uncurry x = 0 := by
    rw [uncurry_j1]; exact Laser.j1_zero
  apply nonzero
  rw [← ev y]
  refine h.compare closed inside step smooth .zero hy ht ?_
  intro x hx hx' rel
  obtain ⟨resid, zero⟩ := fall x hx hx' rel
  rw [ev, ← h.local_eq u (inside _ hx hx'), resid]
  refine ⟨?_, zero⟩
  unfold localOp
  rw [show (0 : Field).uncurry = 0 from rfl, Laser.j2_zero, ← LC.residL_apply, map_zero]

end

/-! ## The causal induction for feedback

Within a short period of the feedback schedule, sensors read in the
first half and senders write in the second half. This fixed lag structure
also works in families: we don't need the dead time between the two
phases to be bounded below uniformly.
-/

abbrev delay (τ : Take θ) (p : Props) := (τ.real p).delay

variable {a z : ℝ} {fb : Bool}

section
variable {τ : Take θ} {p : Props} {x : V 4}

/-- A sending time. -/
def sends (r t : ℝ) : Prop :=
  r/2 < t - slabNo r t * r

namespace Ticket

lemma sensed (h : Ticket τ p) (i : ℕ) :
    footprint ((delay τ p).sensor i) ⊆ τ.setup.sensors := by
  have e : τ.scene.sensors = τ.setup.sensors := by
    rw [h.shrink, Setup.shrink_sensors]
  rw [← e]
  exact Duty.delay_sensor_subset ((clip p.γ).duty τ.scene τ.u) τ.scene i

variable [CabinetAPI]

lemma schedule (h : Ticket τ p) :
    0 < τ.setup.span ∧ ∃ pad > 0, (delay τ p).Timed pad := by
  obtain ⟨_, r⟩ := h.real
  exact r.delay.schedule (by change inputs τ.setup ≠ 0; unfold inputs; omega)

lemma listens (h : Ticket τ p) (start : τ.Start true a) :
    Listens (delay τ p).span (Icc a z) := by
  obtain ⟨m, rfl⟩ := start rfl
  exact Listens.Icc h.schedule.1 m z

lemma sends_of_sender (h : Ticket τ p) (i : ℕ)
    (hne : ((delay τ p).sender i).uncurry x ≠ 0) :
    sends τ.setup.span (x 0) :=
  let ⟨_, hp, pad⟩ := h.schedule.2
  (pad.sender i).lt hp hne

lemma act_zero (h : Ticket τ p) (u : Field) (hno : ¬sends τ.setup.span (x 0)) :
    ((delay τ p).act u).uncurry x = 0 := by
  rw [uncurry_apply, Delay.act, push]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← uncurry_apply ((delay τ p).sender i), not_ne_iff.mp (mt (h.sends_of_sender i) hno),
    smul_zero]

lemma lead (h : Ticket τ p) (u : Field) (start : τ.Start fb a)
    (hx : x ∈ chamber) (ht : x 0 ∈ Icc a (a + τ.setup.span / 2)) :
    (τ.linF fb u).uncurry x = (τ.linF false u).uncurry x := by
  cases fb
  · rfl
  rw [h.feedback_eq u hx, h.local_eq u hx, h.act_zero u, add_zero]
  obtain ⟨m, rfl⟩ := start rfl
  unfold sends
  rw [slabNo_first h.schedule.1 ht, not_lt, sub_le_iff_le_add']
  exact ht.2

lemma eq_of_quiet (h : Ticket τ p) (start : τ.Start true a) {u : Field}
    (quiet : ∀ y ∈ τ.setup.sensors, y 0 ∈ Icc a z → u.j1.uncurry y = 0)
    (fb : Bool) (hx : x ∈ chamber) (ht : x 0 ∈ Icc a z) :
    (τ.linF fb u).uncurry x = localOp τ p u x := by
  cases fb
  · exact h.local_eq u hx
  rw [h.feedback_eq u hx, add_eq_left]
  rw [uncurry_apply, Delay.act, push]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases send : (delay τ p).sender i (x 0) (sp x) = 0
  · rw [send, smul_zero]
  rw [Delay.readings, ← zero_smul ℝ ((delay τ p).sender i (x 0) (sp x))]
  congr 1
  rw [← sample_zero (span := (delay τ p).span) (n := slabNo _ (x 0))]
  apply sample_congr
  intro s hs y hy
  by_cases sensor : (delay τ p).sensor i s y = 0
  · simp [sensor, Delay.dot]
  rw [← uncurry_tx u.j1, quiet _ (h.sensed i (tx_mem_footprint hy sensor))]
  · simp [Delay.dot]
  · exact h.listens start _ ht (h.sends_of_sender i send) hs

end Ticket

lemma Clear.toggle [CabinetAPI] [Tracks] [LawAPI] {s : Song θ}
    (h : Clear τ)
    (start : τ.Start true a)
    (flow : τ.FlowOn fb (Icc a z) s)
    (quiet : ∀ x ∈ τ.setup.sensors, x 0 ∈ Icc a z → s.u.j1.uncurry x = 0) (fb' : Bool) :
    τ.FlowOn fb' (Icc a z) s := by
  have st (f) : τ.StageOn f (Icc a z) := (show τ.Start f a from fun _ => start rfl).stage
  obtain ⟨_, ticket⟩ := h.exists_ticket
  have tune := flow.tune h.toBasic (st fb)
  apply (LawAPI.flow_iff h.toBasic (st fb')).mpr
  refine { tune with eqn := fun t ht x hx => ?_ }
  have hx' : tx t x ∈ chamber := chamber_iff.mpr (by rwa [sp_tx])
  rw [← tune.eqn t ht hx, ← uncurry_tx (τ.linF fb' s.u), ← uncurry_tx (τ.linF fb s.u),
    ticket.eq_of_quiet start quiet fb' hx' ht, ticket.eq_of_quiet start quiet fb hx' ht]

end

/-! ### Tiny readings -/

section
omit [Cusp.Engine]

def dotL {I : Type} [Fintype I] :
    Jet1 (I → ℝ) →L[ℝ] Jet1 (I → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap.comp <|
  LinearMap.mk₂ ℝ Delay.dot
    (by intros; simp [Delay.dot, add_dotProduct, Finset.sum_add_distrib, add_add_add_comm])
    (by intros; simp [Delay.dot, smul_dotProduct, ← Finset.mul_sum, mul_add])
    (by intros; simp [Delay.dot, dotProduct_add, Finset.sum_add_distrib, add_add_add_comm])
    (by intros; simp [Delay.dot, dotProduct_smul, ← Finset.mul_sum, mul_add])

lemma tiny_dot {I : Type} [Fintype I] {p q : Hy (Jet1 (I → ℝ))}
    (hp : ‖p‖ ≲[b] 1)
    (hq : Ev (p ≠ 0) → ‖q‖ ≺[b] 1) :
    ‖Delay.dot p q‖ ≺[b] 1 := by
  change ‖dotL p q‖ ≺[b] 1
  by_cases h : Ev (p = 0)
  · exact Negligible.zero (h.mono fun e => by simp [e])
  vgrow [hp, hq (ev_not.mpr h)]

lemma tiny_sample {r : Hy ℝ} {n : Hy ℤ} {f : Hy (Ground ℝ)}
    (pos : Ev (0 < r)) (cost : r ≲[b] 1)
    (h : ∀ x : Hy (V 4), Ev (x 0 ∈ first r n) → Ev (sp x ∈ cube) →
      ‖f.uncurry x‖ ≺[b] 1) :
    sample r n f ≺[b] 1 := by
  obtain ⟨C, hc, _, bound⟩ := b.uniform_little
    (fun x : V 4 => x 0 ∈ first r n ∧ sp x ∈ cube)
    (fun x => ‖f.uncurry x‖) (fun _ => 1)
    (fun x hx => (h x hx.left hx.right).little)
  simp only [abs_norm, abs_one, mul_one] at bound
  have le : Ev (‖sample r n f‖ ≤ C * (r/2)) := by
    filter_upwards [pos, bound] with _ hr hb
    apply sample_bound hr
    intro t ht x hx
    rw [← uncurry_tx f]
    exact hb _ ⟨ht, by rwa [sp_tx]⟩
  ugrow [le, hc, cost]

lemma tiny_sum {E : Type*} [SeminormedAddCommGroup E] {f : Hy (ℕ → E)} {s : Finset ℕ}
    (h : ∀ i ∈ s, ‖f i‖ ≺[b] 1) :
    ‖∑ i ∈ s, f i‖ ≺[b] 1 := by
  induction s using Finset.induction_on with
  | empty => exact Negligible.zero (.of_forall (by simp))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Negligible.norm_add (h i (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma finite_cube {y : Hy (V 4)} (hy : Ev (sp y ∈ cube)) (ht : Ev (y 0 ∈ Icc a z)) :
    FinitePt y :=
  ⟨_, (isCompact_Icc.prod isCompact_cube).image (continuous_fst.tx continuous_snd),
    (ht.and hy).mono fun h => ⟨(y 0, sp y), h, tx_sp _⟩⟩

end

variable {p : Hy Props} {k : ℕ} {U : Hy (Set (V 4))} {u : Hy Field}

namespace Scope

lemma clear (scope : Scope b σ p) : Ev (Clear σ) :=
  scope.ticket.mono fun h => h.toClear

lemma valid (scope : Scope b σ p) : θ.Valid :=
  ev_const.mp (scope.clear.mono fun h => h.valid)

variable [CabinetAPI]

lemma span (scope : Scope b σ p) : ∃ r : ℝ, 0 < r ∧ Ev (σ.setup.span = r) := by
  obtain ⟨s, hs⟩ := scope.keys
  exact ⟨_, ev_const.mp ((scope.ticket.and hs).mono fun h => h.2.span.symm ▸ h.1.schedule.1),
    hs.mono fun h => h.span.symm⟩

lemma tiny_act (scope : Scope b σ p) {x : Hy (V 4)} (hx : FinitePt x)
    (past : Ev (first σ.setup.span (slabNo σ.setup.span (x 0)) ⊆ Icc a z))
    (quiet : ∀ y : Hy (V 4), Ev (y ∈ σ.setup.sensors) → Ev (y 0 ∈ Icc a z) →
      ‖u.j1.uncurry y‖ ≺[b] 1) :
    ‖((delay σ p).act u).uncurry x‖ ≺[b] 1 := by
  obtain ⟨s, hs⟩ := scope.keys
  have count : Ev ((delay σ p).count = inputs s) :=
    hs.mono fun e => (delay_keys σ p s e).2
  let f : Hy (ℕ → Ten ℝ) := fun i =>
    (delay σ p).readings u (slabNo σ.setup.span (x 0)) i •
      ((delay σ p).sender i).uncurry x
  change ‖∑ i ∈ Finset.range (delay σ p).count, f i‖ ≺[b] 1
  apply Negligible.congr (y := ‖∑ i ∈ Finset.range (inputs s), f i‖)
    (count.mono fun e => by rw [e])
  apply tiny_sum
  intro i hi
  have idx : Ev (i < (delay σ p).count) := count.mono fun e => e.symm ▸ Finset.mem_range.mp hi
  have read : (delay σ p).readings u (slabNo σ.setup.span (x 0)) i ≺[b] 1 := by
    refine tiny_sample (scope.ticket.mono fun h => h.schedule.1) ?_ ?_
    · obtain ⟨r, _, hr⟩ := scope.span
      exact .trans (.of_abs_le (hr.mono fun e => (congrArg abs e).le)) (.const _)
    intro y win cube
    have ht := (past.and win).mono fun h => h.1 h.2
    refine tiny_dot (q := u.j1.uncurry y) (scope.channels i (finite_cube cube ht) idx).1 fun nz =>
      quiet y ?_ ht
    filter_upwards [scope.ticket, cube, nz] with _ h hy hn
    exact h.sensed i (mem_footprint hy hn)
  unfold f
  vgrow [read, (scope.channels i hx idx).2]

end Scope

/-! ### March to the end of each listening phase -/

section
omit [Cusp.Engine]

lemma Local.mono {T T' : Set ℝ} (h : Local b σ fb U T k u) (sub : T' ⊆ T) :
    Local b σ fb U T' k u where
  smooth := h.smooth.mono fun c => c.mono sub
  bound x hx ht := h.bound x hx (ht.mono fun e => sub e)
  resid x hx ht := h.resid x hx (ht.mono fun e => sub e)

lemma TinyWave.first {T : Set ℝ} (h : TinyWave b U T k u)
    (hk : 1 ≤ k) {x : Hy (V 4)} (cd : Ev (ContDiffAt ℝ 1 u.uncurry x))
    (hx : Ev (x ∈ closure U)) (ht : Ev (x 0 ∈ T)) :
    ‖u.j1.uncurry x‖ ≺[b] 1 := by
  have low : JetAt b 1 (jnorm k u.uncurry x) u.uncurry x :=
    ⟨cd, .of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (jnorm_mono hk))⟩
  simp only [uncurry_j1]
  exact Negligible.down (jet_j1 (m := 0) low).val (h x hx ht)

def mid (a r : ℝ) (n : ℕ) : ℝ := a + r/2 + n*r

lemma mid_later {r : ℝ} (hr : 0 < r) (n : ℕ) : a < mid a r n :=
  (lt_add_of_pos_right a (half_pos hr)).trans_le (le_add_of_nonneg_right (by positivity))

lemma mid_final {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, z ≤ mid a r n := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((z - (a+r/2))/r)
  exact ⟨n, sub_le_iff_le_add'.mp ((div_le_iff₀ hr).mp hn)⟩

lemma mid_past {τ : Take θ} (start : τ.Start true a) {r t : ℝ} (span : τ.setup.span = r)
    (hr : 0 < r) {n : ℕ} (send : sends r t) (ht : t ∈ Icc a (min z (mid a r (n+1)))) :
    first r (slabNo r t) ⊆ Icc a (min z (mid a r n)) := by
  obtain ⟨m, hm⟩ := start rfl
  rw [span] at hm
  subst a
  have hlt : (slabNo r t : ℝ) < m + (n : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_right _ hr.le
    have ub := le_trans ht.2 (min_le_right ..)
    rw [mid, Nat.cast_succ] at ub
    unfold sends at send
    linarith only [send, ub]
  have bound : slabNo r t ≤ m + n := Int.lt_add_one_iff.mp (by exact_mod_cast hlt)
  have bound' := mul_le_mul_of_nonneg_right
    (show (slabNo r t : ℝ) ≤ m + n by exact_mod_cast bound) hr.le
  intro s hs
  obtain ⟨ha, hb⟩ := Listens.Icc hr m _ t ht send hs
  refine ⟨ha, le_min (hb.trans (min_le_left ..)) (hs.2.trans ?_)⟩
  unfold mid
  linarith only [bound']

end

namespace Scope

variable [CabinetAPI] {ε : ℝ}

/-- Free evolution through the first half slab, if started at a legal time. -/
lemma free_lead (scope : Scope b σ p)
    (start : Ev (σ.Start fb a)) (yard : Ev (Yard σ ε U (Icc a z)))
    (approx : Local b σ fb U (Icc a z) k u)
    {r : ℝ} (span : Ev (σ.setup.span = r)) :
    Local b σ false U (Icc a (min z (mid a r 0))) k u := by
  have loc := approx.mono (Icc_subset_Icc_right (min_le_left z (mid a r 0)))
  refine { loc with resid := fun x hx ht => ?_ }
  refine Negligible.congr ?_ (loc.resid x hx ht)
  filter_upwards [scope.ticket, span, start, yard, hx, ht] with _ h hr s y hx ht
  obtain ⟨ha, hz, ht⟩ := And.imp_right le_min_iff.mp ht
  simp only [mid, Nat.cast_zero, zero_mul, add_zero, ← hr] at ht
  rw [h.lead u s (y.inside x hx ⟨ha, hz⟩) ⟨ha, ht⟩]

/-- Reduction to the free wave argument on subslabs. -/
lemma reduce (scope : Scope b σ p)
    (az : a < z) (start : Ev (σ.Start true a)) (yard : Ev (Yard σ ε U (Icc a z)))
    (hears : Ev (Hears σ U (Icc a z))) (hk : 2 ≤ k)
    (approx : Local b σ true U (Icc a z) k u)
    (free : ∀ z' ∈ Ioc a z, Local b σ false U (Icc a z') k u →
      TinyWave b U (Icc a z') (k - 1) u) :
    TinyWave b U (Icc a z) (k - 1) u := by
  obtain ⟨r, hr, span⟩ := scope.span
  suffices ∀ n, TinyWave b U (Icc a (min z (mid a r n))) (k - 1) u by
    obtain ⟨n, hn⟩ := mid_final (a := a) (z := z) hr
    simpa only [min_eq_left hn] using this n
  intro n
  induction n with
  | zero =>
    exact free _ ⟨lt_min az (mid_later hr 0), min_le_left ..⟩
      (scope.free_lead start yard approx span)
  | succ n ih =>
    apply free _ ⟨lt_min az (mid_later hr _), min_le_left ..⟩
    have loc := approx.mono (Icc_subset_Icc_right (min_le_left z (mid a r (n+1))))
    refine { loc with resid := fun x hx ht => ?_ }
    have ht' : Ev (x 0 ∈ Icc a z) :=
      ht.mono fun e => Icc_subset_Icc_right (min_le_left ..) e
    have ch : Ev (x ∈ chamber) := by
      filter_upwards [yard, hx, ht'] with _ h hx ht using h.inside _ hx ht
    suffices act : ‖((delay σ p).act u).uncurry x‖ ≺[b] 1 by
      refine Negligible.congr ?_ (Negligible.norm_sub (loc.resid x hx ht) act)
      filter_upwards [scope.ticket, ch] with _ h hc
      rw [h.feedback_eq u hc, h.local_eq u hc]
      rw [delay, add_sub_cancel_right]
    by_cases send : Ev (sends σ.setup.span (x 0))
    · have past : Ev (first σ.setup.span (slabNo σ.setup.span (x 0)) ⊆
          Icc a (min z (mid a r n))) := by
        filter_upwards [start, span, send, ht] with _ s e w ht
        rw [e] at w ⊢
        exact mid_past s e hr w ht
      refine scope.tiny_act (.chamber ch ht') past ?_
      intro y hy ty
      have ty' : Ev (y 0 ∈ Icc a z) :=
        ty.mono fun e => Icc_subset_Icc_right (min_le_left ..) e
      apply ih.first (by omega) _ _ ty
      · filter_upwards [approx.smooth, ty'] with _ h ht
        exact (h.at ht).of_le (Nat.one_le_cast.mpr (by omega))
      · filter_upwards [hears, hy, ty'] with _ h hy ht using h _ hy ht
    · apply Negligible.zero
      filter_upwards [scope.ticket, ev_not.mpr send] with _ h no
      rw [h.act_zero u no, norm_zero]

end Scope

end

/-!
## The local wave argument

We use cone interpolation on the closure of a patch (including its
bottom and top). Even if this set has rough edges, pointwise smallness
and one more derivative bounded give jet smallness right up to its
boundary, using two-sided jets throughout.

To get a wave estimate on a patch, we

* prepare a small model force agreeing with the local force (using
  the Wedge extension results),
* likewise prepare data if needed,
* solve in the ordinary way and estimate this wave in the whole
  chamber (Workshop),
* compare by exact finite propagation. No accumulation of errors
  along chains of neighborhoods.

The main estimate step (`Patch.estimate`) handles ordinary budgeted jet
bounds and has a condition on initial data which can accommodate
querying only in a later time window.

Specialize to negligible effects with the help of interpolation. We
also use the reduction from Scope to include feedback here.

-/

open SmoothBranching SmoothBranching.Stab
open Branching.Ultra SmoothBranching.Ultra _root_.Set _root_.Filter
section
open Metric
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {δ r : ℝ} {S : Set E} {x : E}

/-- A uniform (small) cone available in every direction in a cap.
We apply this both in spacetime and space. No boundedness needed. -/
structure Thick (δ : ℝ) (S : Set E) : Prop where
  pos : 0 < δ
  cone {x : E} : x ∈ S → ∃ v, ‖v‖ ≤ 2 ∧
    ∀ w : E, ‖w - v‖ ≤ δ → ∀ t ∈ Ioc 0 δ, x + t • w ∈ S

namespace Thick

lemma inside (h : Thick δ S) (hx : x ∈ S) (hr : 0 < r) (hl : r ≤ δ*δ) :
    ∃ y, ball y r ⊆ S ∧ segment ℝ y x ⊆ S ∧ ‖x - y‖ ≤ 2 / δ * r := by
  obtain ⟨v, hv, hc⟩ := h.cone hx
  let d := r/δ
  have hd : d ∈ Ioc 0 δ := ⟨div_pos hr h.pos, (div_le_iff₀ h.pos).mpr hl⟩
  let y := x + d • v
  refine ⟨y, ?_, ?_, ?_⟩
  · intro z hz
    let w := d⁻¹ • (z - y) + v
    have hn : ‖w-v‖ ≤ δ := by
      rw [show w-v = d⁻¹ • (z-y) from add_sub_cancel_right _ _, norm_smul, Real.norm_of_nonneg
        (inv_pos.mpr hd.1).le, inv_mul_le_iff₀ hd.1, ← dist_eq_norm, div_mul_cancel₀ _ h.pos.ne']
      exact (mem_ball.mp hz).le
    have he : x + d • w = z := by
      unfold w
      rw [smul_add, smul_inv_smul₀ hd.1.ne']
      unfold y
      abel
    exact he ▸ hc w hn _ hd
  · rw [segment_symm, segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl|ht0
    · simpa using hx
    change x + t • (y-x) ∈ S
    rw [show y-x = d • v from add_sub_cancel_left _ _, smul_smul]
    exact hc v (by simpa using h.pos.le) _ ⟨mul_pos ht0 hd.1,
      (mul_le_of_le_one_left hd.1.le ht.2).trans hd.2⟩
  · rw [norm_sub_rev, show y-x = d • v from add_sub_cancel_left _ _,
      norm_smul, Real.norm_of_nonneg hd.1.le]
    exact (mul_le_mul_of_nonneg_left hv hd.1.le).trans (by unfold d; exact le_of_eq (by ring))

lemma dense (h : Thick δ S) : S ⊆ closure (interior S) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε he
  have ha : 0 < 2 / δ := div_pos (by norm_num) h.pos
  obtain ⟨r, hr, hl⟩ := exists_between (lt_min (mul_pos h.pos h.pos) (div_pos he ha))
  obtain ⟨y, hy, -, hle⟩ := h.inside hx hr (hl.trans_le (min_le_left ..)).le
  refine ⟨y, interior_maximal hy isOpen_ball (mem_ball_self hr), ?_⟩
  rw [dist_eq_norm]
  exact hle.trans_lt ((lt_div_iff₀' ha).mp (hl.trans_le (min_le_right ..)))

private lemma estimate (h : Thick δ S) (hx : x ∈ S) (hr : 0 < r) (hl : r ≤ δ*δ) (hr' : r ≤ 1)
    {k n : ℕ} (hk : k < n) {f : E → F} {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ z ∈ S, ContDiffAt ℝ n f z)
    (hC : ∀ z ∈ S, jnorm n f z ≤ C)
    (ha : ∀ z ∈ S, ‖f z‖ ≤ r^n) :
    jnorm k f x ≤ (1 + 2 / δ)^n * ((interpC n + C) * r) := by
  rw [jnorm_le_iff]
  intro i hi
  obtain ⟨y, hb, hs, hy⟩ := h.inside hx hr hl
  have hn (z) (hz : z ∈ S) := jnorm_le_iff.mp (hC z hz) n le_rfl
  have hp := h.pos
  refine (norm_iteratedFDeriv_one_sided hr (fun _ hz => ha _ (hb hz)) (fun _ hz => hn _ (hb hz))
    (fun _ hz => (hd _ (hb hz)).contDiffWithinAt) (by positivity) hy
    (fun _ hz => ⟨hd _ (hs hz), hn _ (hs hz)⟩) (hi.trans hk.le)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (pow_pos hr _), ← add_mul, mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' (hi.trans_lt hk))
    (add_nonneg (interpC_pos n).le hc)

theorem interp {b : Budget} {S : Hy (Set E)} (h : Ev (Thick δ S))
    {k n : ℕ} (hk : k < n) {f : Hy (E → F)}
    (hd : ∀ z : Hy E, Ev (z ∈ S) → Ev (ContDiffAt ℝ n f z))
    (hC : ∀ z : Hy E, Ev (z ∈ S) → jnorm n f z ≲[b] 1)
    (ha : ∀ z : Hy E, Ev (z ∈ S) → ‖f z‖ ≺[b] 1)
    (x : Hy E) (hx : Ev (x ∈ S)) : jnorm k f x ≺[b] 1 := by
  obtain ⟨C, hC, hcp, hcb⟩ := b.uniform (· ∈ S) (jnorm n f) (fun _ => 1) hC
  obtain ⟨A, hA, hap, hab⟩ := b.uniform_little (· ∈ S) (fun z => ‖f z‖) (fun _ => 1)
    fun z hz => (ha z hz).little
  simp only [abs_one, mul_one, abs_norm] at hab hcb
  have hd : Ev (∀ z ∈ S, ContDiffAt ℝ n f z) :=
    ev_forall.mpr fun z => ev_imp.mpr (hd z)
  let r : Hy ℝ := A ^ ((n : ℝ)⁻¹)
  have hr : Ev (r^n = A) := hap.mono fun h => Real.rpow_inv_natCast_pow h.le (by omega)
  have ht : r ≺[b] 1 := by
    intro hg
    refine hA ((Budget.Bound.of_ev_eq (.of_forall (one_pow n).symm)).trans ?_)
    exact (hg.pow n).trans (.of_ev_eq hr)
  have hp : 0 < δ := by
    obtain ⟨_, h⟩ := h.exists_point
    exact h.pos
  have hl := ht.strict.lt_mul (lt_min zero_lt_one (mul_pos hp hp))
  have he : Ev (jnorm k f x ≤ (1+2/δ)^n * ((interpC n + C)*r)) := by
    filter_upwards [h, hx, hap, hr, hl, hcp, hd, hcb, hab] with i h hx hp hr hl hcp hd hc ha
    rw [abs_one, mul_one, abs_lt, lt_min_iff] at hl
    exact estimate h hx (Real.rpow_pos_of_pos hp _) hl.2.2.le hl.2.1.le hk hcp.le hd
      (fun z hz => le_of_abs_le (hc z hz)) (by rwa [hr])
  refine Negligible.of_le (.of_forall (jnorm_nonneg ..)) he (Negligible.down ?_ ht)
  exact .mul_left (.const _) (.mul_left (.add (.const _) (b.bound_one.mpr hC)) .rfl)

end Thick
end

/-- Points queried. -/
def plot (U : Set (V 4)) (T : Set ℝ) : Set (V 4) :=
  {x | x ∈ closure U ∧ x 0 ∈ T}

variable {ε a z : ℝ} {U : Set (V 4)}

theorem thick_shore (h : Wedge.Roomy ε U) (he : 0 < ε) (s : ℝ) :
    Thick ε (shore U s) := by
  refine ⟨he, fun {x} hx => ⟨-x, ?_, ?_⟩⟩
  · have hs := h.small hx
    rw [sp_tx] at hs
    rw [norm_neg]
    exact (norm_le_rad _).trans (hs.trans (by norm_num))
  · intro w hw t ht
    have hc := h.cone hx (v := tx 0 w) (by
      rw [sp_tx, ← tx_add, norm_tx]
      simpa [he.le] using hw) ht
    rw [← tx_smul, ← tx_add, mul_zero, add_zero] at hc
    exact subset_closure hc

def bufferSize (ε a z : ℝ) := min 0.5 (min (ε/2) ((z-a)/2))

private lemma tilt {t δ : ℝ} (ht : t ∈ Icc a z) (hp : 0 < δ)
    (hd : δ ≤ 0.5) (hl : δ ≤ (z-a)/2) :
    ∃ v, |v| ≤ δ ∧ ∀ w : ℝ, |w - v| ≤ δ → ∀ s ∈ Ioc 0 δ, t + s*w ∈ Icc a z := by
  rcases le_total t ((a+z)/2) with h|h
  · refine ⟨δ, (abs_of_pos hp).le, ?_⟩
    intro w hw s hs
    have hw := abs_le.mp hw
    have h0 : 0 ≤ w := by linarith only [hw.1]
    have h1 : w ≤ 1 := by linarith only [hw.2, hd]
    exact ⟨ht.1.trans (le_add_of_nonneg_right (mul_nonneg hs.1.le h0)),
      by linarith only [mul_le_of_le_one_right hs.1.le h1, hs.2, h, hl]⟩
  · refine ⟨-δ, by rw [abs_neg, abs_of_pos hp], ?_⟩
    intro w hw s hs
    have hw := abs_le.mp hw
    have h0 : w ≤ 0 := by linarith only [hw.2]
    have h1 : -1 ≤ w := by linarith only [hw.1, hd]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h1 hs.1.le, hs.2, h, hl],
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.1.le h0) |>.trans ht.2⟩

theorem thick_plot (h : Wedge.Roomy ε U) (he : 0 < ε) (az : a < z) :
    Thick (bufferSize ε a z) (plot U (Icc a z)) := by
  let δ := bufferSize ε a z
  have hp : 0 < δ := lt_min (by norm_num) (lt_min (half_pos he) (half_pos (sub_pos.mpr az)))
  have hd : δ ≤ 0.5 := min_le_left ..
  have he' : δ ≤ ε/2 := (min_le_right ..).trans (min_le_left ..)
  refine ⟨hp, ?_⟩
  rintro x ⟨hx, ht⟩
  obtain ⟨v, hv, ht⟩ := tilt ht hp hd ((min_le_right ..).trans (min_le_right ..))
  let p := tx v (-sp x)
  refine ⟨p, ?_, ?_⟩
  · rw [norm_tx, Real.norm_eq_abs, norm_neg]
    exact max_le (hv.trans (hd.trans (by norm_num)))
      ((norm_le_rad _).trans ((h.small hx).trans (by norm_num)))
  · intro w hw s hs
    refine ⟨subset_closure (h.cone hx ?_ ⟨hs.1, hs.2.trans (he'.trans (half_le_self he.le))⟩),
      ht _ ?_ s hs⟩
    · rw [← sub_add_cancel w p, add_assoc]
      refine (norm_add_le ..).trans ((add_le_add hw (show ‖p + tx 0 (sp x)‖ ≤ δ by
        rw [← tx_add, add_zero, neg_add_cancel, norm_tx, Real.norm_eq_abs, norm_zero]
        exact max_le hv hp.le)).trans ?_)
      change δ + δ ≤ ε
      linarith only [he']
    · simpa [p] using (norm_le_pi_norm (w-p) 0).trans hw

lemma interior_plot (h : Wedge.Roomy ε U) (he : 0 < ε) :
    interior (plot U (Icc a z)) = Wedge.roomSlab U a z := by
  change interior (closure U ∩ Function.eval 0 ⁻¹' Icc a z) = _
  rw [interior_inter, h.interior_closure he,
    ← (isOpenMap_eval _).preimage_interior_eq_interior_preimage (continuous_apply _),
    interior_Icc]
  rfl

end

/-! ## Spacetime and spatial bounds on a thick set -/

open scoped Topology SmoothBranching.FastInstances
variable {b : Budget} {A B : Hy ℝ} {k m : ℕ}

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ℝ}

namespace Thick

variable {S : Set E} {f g : E → F} {x : E}

lemma freq (h : Thick δ S) (hx : x ∈ S) :
    ∃ᶠ y in 𝓝 x, y ∈ interior S :=
  mem_closure_iff_frequently.mp (h.dense hx)

omit [NormedSpace ℝ F] in
lemma eq (h : Thick δ S) (hx : x ∈ S)
    (cf : ContinuousAt f x) (cg : ContinuousAt g x) (e : EqOn f g (interior S)) :
    f x = g x :=
  tendsto_nhds_unique_of_frequently_eq cf cg ((h.freq hx).mono fun _ hy => e hy)

omit [NormedAddCommGroup F] in
lemma eq_germs (h : Thick δ S) (hx : x ∈ S)
    (e : ∀ᶠ y in 𝓝 x, y ∈ S → f y = g y) :
    ∃ᶠ y in 𝓝 x, f =ᶠ[𝓝 y] g :=
  ((h.freq hx).and_eventually (eventually_eventually_nhds.mpr e)).mono fun _ hy =>
    Filter.Eventually.mp (mem_interior_iff_mem_nhds.mp hy.1) hy.2

lemma eq_jnorm (h : Thick δ S) (hx : x ∈ S)
    (cf : ContDiffAt ℝ k f x) (cg : ContDiffAt ℝ k g x)
    (e : ∀ᶠ y in 𝓝 x, y ∈ S → f y = g y) :
    jnorm k f x = jnorm k g x :=
  tendsto_nhds_unique_of_frequently_eq cf.continuousAt_jnorm cg.continuousAt_jnorm
    ((h.eq_germs hx e).mono fun _ => jnorm_congr)

lemma eq_fderiv (h : Thick δ S) (hx : x ∈ S)
    (cf : ContDiffAt ℝ 1 f x) (cg : ContDiffAt ℝ 1 g x)
    (e : EqOn f g S) :
    fderiv ℝ f x = fderiv ℝ g x :=
  tendsto_nhds_unique_of_frequently_eq (cf.continuousAt_fderiv one_ne_zero)
    (cg.continuousAt_fderiv one_ne_zero)
    ((h.eq_germs hx (.of_forall fun _ hy => e hy)).mono fun _ hg => hg.fderiv_eq)

end Thick

def Pack (b : Budget) (k : ℕ) (A : Hy ℝ) (S : Hy (Set E)) (f : Hy (E → F)) : Prop :=
  ∀ x : Hy E, Ev (x ∈ S) → JetAt b k A f x

variable {S : Hy (Set E)} {f : Hy (E → F)}

namespace Pack

lemma mono (h : Pack b k A S f) (cost : A ≲[b] B) : Pack b k B S f :=
  fun _ hx => (h _ hx).mono cost

lemma of_le (h : Pack b k A S f) (le : m ≤ k) : Pack b m A S f :=
  fun _ hx => (h _ hx).of_le (.of_forall le)

lemma tiny (h : Pack b k 1 S f)
    (thick : Ev (Thick δ S)) (lt : m < k)
    (val : ∀ x : Hy E, Ev (x ∈ S) → ‖f x‖ ≺[b] 1) :
    ∃ A : Hy ℝ, A ≺[b] 1 ∧ Pack b m A S f := by
  have hi := Thick.interp thick lt (fun _ hx => (h _ hx).cd) (fun _ hx => (h _ hx).bound) val
  obtain ⟨A, cost, hp, hb⟩ := b.uniform_little (· ∈ S) (jnorm m f) (fun _ => 1)
    fun _ hx => (hi _ hx).little
  simp only [abs_one, mul_one] at hb
  refine ⟨_, cost, fun x hx => ⟨(h.of_le lt.le _ hx).cd, .of_abs_le ?_⟩⟩
  filter_upwards [hb, hx] with _ hb hx using (hb _ hx).trans (le_abs_self _)

end Pack
end

/-! ## Making a global field from patch bounds -/

open Branching.Wedge SmoothBranching.Wedge Branching.Ground SmoothBranching.Ground Branching.EAlg SmoothBranching.EAlg Branching.Ha SmoothBranching.Ha Branching.Micro SmoothBranching.Micro
open scoped SmoothBranching.Weyl.Fast

local notation "G" => Ten ℝ
local notation "Pair" => Ground.Phase (Ten ℝ)
variable {U : Hy (Set (V 4))} {ε a z : ℝ}

/-- Region for estimates on varying patches, with standard cone size. -/
structure Room (ε : ℝ) (U : Hy (Set (V 4))) : Prop where
  pos : 0 < ε
  ev : Ev (Roomy ε U)

lemma Room.shore (r : Room ε U) (t : Hy ℝ) : Ev (Thick ε (shore U t)) :=
  r.ev.mono fun h => thick_shore h r.pos t

lemma Room.plot (r : Room ε U) (az : a < z) :
    Ev (Thick (bufferSize ε a z) (plot U (Icc a z))) :=
  r.ev.mono fun h => thick_plot h r.pos az

section
variable {f : Hy (V 4 → G)}

lemma to_ws [RegAPI] {v : Hy (Ground G)}
    (jet : ∀ x : Hy (V 4), JetAt b (m+1) A v.uncurry x) (per : Ev (v.Per univ)) :
    Ev (v.Class (m+1) univ) ∧ v ≲g[b, WS m 0 univ] A := by
  obtain ⟨C, cost, hp, hb⟩ := jetAt_uniform b (fun _ => True) (fun _ => m+1) (fun _ => A)
    (fun _ => v.uncurry) id (fun x _ => jet x)
  have cd : Ev (v.Class (m+1) univ) := hb.mono fun h => fun _ _ _ => (h _ trivial).1
  have iso : v ≲g[b, Iso (m+1) univ] A := by
    refine ⟨C*|A|, ?_, .mul_left cost (.of_abs_le (.of_forall (abs_abs _).le))⟩
    filter_upwards [hb, cd, hp] with _ hb cd hp
    exact (Iso_jnorm_iff .univ cd).mpr ⟨by positivity, fun _ _ => (hb _ trivial).2⟩
  exact ⟨cd, (iso.iso_tri per).tri_ws_zero⟩

variable [StencilOuterAPI] [RegAPI]

/-- From patch jet bounds to a global field at `WS` cost,
using spacetime extension; loss OK here. -/
lemma Pack.extend (r : Room ε U) (az : a < z)
    (h : Pack b (m+9) A (plot U (Icc a z)) f) :
    ∃ v : Hy (Ground G), v ≲g[b, WS m 0 univ] A ∧ Ev (v.Class (m+1) univ) ∧
      Ev (EqOn v.uncurry f (plot U (Icc a z))) := by
  let δ := min ε (z - a)
  have pos : 0 < δ := lt_min r.pos (sub_pos.mpr az)
  have gap : a + δ ≤ z := (le_sub_iff_add_le').mp (min_le_right ..)
  have room : Ev (Roomy δ U) := r.ev.mono fun e => e.mono (min_le_left ..)
  let v : Hy (Ground G) := Ground.curry (dressSlab δ U a z f)
  have jet (x : Hy (V 4)) : JetAt b (m+1) A v.uncurry x := by
    simp only [v, uncurry_curry]
    apply jet_dressSlab pos (.of_forall gap) room
    exact fun _ hy => h _ (hy.mono fun e => ⟨subset_closure e.1.1, Ioo_subset_Icc_self e.1.2⟩)
  have stats := room.mono fun e => e.dressSlab_stats (E := G) pos gap
  obtain ⟨cd, cost⟩ := to_ws jet (stats.mono fun s t _ => s.per f t)
  refine ⟨v, cost, cd, ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_⟩
  filter_upwards [hx, (h _ hx).cd, (jet x).cd, stats, room] with _ hx cf cv s hu
  refine (thick_plot hu pos az).eq hx cv.continuousAt cf.continuousAt ?_
  unfold v
  rw [interior_plot hu pos, uncurry_curry]
  exact s.eqOn f

end

/-! ### Extension on slices -/

def barrel (U : Set (V 4)) (a : ℝ) : Set (V 4) :=
  {x | tx a (sp x) ∈ U}

section
variable {U : Set (V 4)} {x : V 4}

lemma barrel_closure (hx : x ∈ closure (barrel U a)) : sp x ∈ shore U a :=
  MapsTo.closure (s := barrel U a) (f := fun x => tx a (sp x)) (t := U)
    (fun _ h => h) (continuous_const.tx continuous_sp) hx

lemma barrel_room (h : Roomy ε U) (a : ℝ) : Roomy ε (barrel U a) where
  isOpen := h.isOpen.preimage (continuous_const.tx continuous_sp)
  small hx := by simpa using h.small (barrel_closure hx)
  cone {x} hx {v} hv {t} ht := by
    have hb : ‖tx 0 (sp v) + tx 0 (sp (tx a (sp x)))‖ ≤ ε := by
      have hh := (norm_sp_le _).trans hv
      rw [sp_add, sp_tx] at hh
      rw [sp_tx, ← tx_add, add_zero, norm_tx, norm_zero]
      exact max_le ((norm_nonneg _).trans hv) hh
    simpa [barrel, sp_add, sp_smul, ← tx_smul, ← tx_add] using h.cone (barrel_closure hx) hb ht

lemma closure_barrel (h : Roomy ε U) (pos : 0 < ε) {y : V 3}
    (hy : y ∈ shore U a) :
    tx 0 y ∈ closure (barrel U a) := by
  have path : Tendsto (fun t : ℝ => tx 0 (y + t • -y)) (𝓝[>] 0) (𝓝 (tx 0 y)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using (continuous_const.tx (continuous_const.add (continuous_id.smul continuous_const)) :
      Continuous (fun t : ℝ => tx 0 (y + t • -y))).tendsto 0
  apply mem_closure_of_tendsto path
  filter_upwards [Ioc_mem_nhdsGT pos] with t ht
  simpa [barrel, ← tx_smul, ← tx_add] using
    h.cone hy (v := tx 0 (-y)) (by simpa [← tx_add] using pos.le) ht

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma center (x : Hy E) : JetAt b k 1 (· - x) x := by
  simp only [sub_eq_neg_add]
  refine JetAt.comp_add_left (-x) (JetAt.id ?_)
  simp only [neg_add_cancel, norm_zero]
  exact .const _

lemma space {f : Hy (V 4 → E)} {t : Hy ℝ} {x : Hy (V 3)}
    (h : JetAt b k A f (tx t x)) : JetAt b k A (f ∘ tx t) x := by
  refine h.comp_centered (f := tx t) ?_ (.const _)
  simp only [← tx_sub, sub_self]
  exact (JetAt.zero.prodMk (center x)).map (txCLE 3).toContinuousLinearMap

lemma static {f : Hy (V 3 → E)} {x : Hy (V 4)}
    (h : JetAt b k A f (sp x)) : JetAt b k A (f ∘ sp) x := by
  refine h.comp_centered (f := sp) ?_ (.const _)
  simp only [← sp_sub]
  exact (center x).map (spCLM _)

end

section

variable [StencilOuterAPI] [RegAPI] {t : Hy ℝ}

lemma Pack.extendSlice {f : Hy (V 3 → G)} (r : Room ε U)
    (h : Pack b (m+9) A (shore U t) f) :
    ∃ v : Hy (V 3 → G), v ≲g[b, torGauge (sob m)] A ∧ Ev (EqOn v f (shore U t)) := by
  obtain ⟨v, ws, -, he⟩ := Pack.extend (m := m) (f := f ∘ sp)
    (show Room ε (barrel U t) from ⟨r.pos, r.ev.mono fun e => barrel_room e t⟩)
    zero_lt_one (fun _ hx => static (h _ (hx.mono fun e => barrel_closure e.1)))
  refine ⟨v 0, ws.map (.of_forall fun _ h => WS_apply h (mem_univ _)), ?_⟩
  filter_upwards [he, r.ev] with _ e room y hy
  simpa using e (show tx 0 y ∈ plot _ _ from
    ⟨closure_barrel room r.pos hy, left_mem_Icc.mpr zero_le_one⟩)

end

/-- Agreement of phase data. -/
def same (S : Set (V 3)) (p q : Pair) : Prop :=
  EqOn p.1 q.1 S ∧ EqOn p.2 q.2 S

section

variable [Ha.StateAPI]

lemma cut_same (good : shopI.Good) {p : Pair} (hp : (Phase.gauge 20).mem p) :
    same ki (shopI.cutPair p) p := by
  have h := good.cutPair_mem le_rfl hp 0
  have h' := (Shop.state_mem.mp h).2
  obtain ⟨e, e'⟩ := (Ha.StateAPI.cut_congr good h' hp).mp (Shop.cutPair_of_state h)
  obtain ⟨_, hp⟩ := hp
  obtain ⟨_, h'⟩ := h'
  exact ⟨(e.closure (TorBall.continuous h'.1) (TorBall.continuous hp.1)).mono out_of_ki,
    (e'.closure (TorBall.continuous h'.2) (TorBall.continuous hp.2)).mono out_of_ki⟩

variable {t : Hy ℝ}

lemma cut_cost (good : shopI.Good) {R : Hy ℝ → Hy ℝ → Prop} [GRel R b]
    {s : ℝ} {p : Hy Pair} (hs : 20 ≤ s)
    (hp : GBound R (Phase.gauge s) p A) :
    GBound R (shopI.state s t) (shopI.cutPair p) A := by
  obtain ⟨C, _, hC⟩ := Ha.StateAPI.cut_bound SymIx shopI.st s
  refine hp.map_constant C (.of_forall fun [_] {r} hr =>
    ⟨(Shop.state_mem.mp (good.cutPair_mem hs ⟨_, hr⟩ t)).1, hC good rfl
      ⟨r, Phase.gauge_of_le hr hs⟩ hr⟩)

variable [StencilOuterAPI] [RegAPI]

lemma extend_pair (good : shopI.Good) (r : Room ε U) (low : 20 ≤ (m : ℝ))
    (inside : Ev (shore U t ⊆ ki)) {p : Hy Pair}
    (h : Pack b (m+9) A (shore U t) p.1)
    (h' : Pack b (m+9) A (shore U t) p.2) :
    ∃ q : Hy Pair, q ≲g[b, shopI.state m t] A ∧ Ev (same (shore U t) q p) := by
  obtain ⟨v, hv, ev⟩ := h.extendSlice r
  obtain ⟨w, hw, ew⟩ := h'.extendSlice r
  have bound : (v, w) ≲g[b, Phase.gauge m] A :=
    hv.map_pair hw (Ev.of_forall (torGauge_valid _)) (Ev.of_forall (torGauge_valid _))
      (.of_forall fun _ a b => ⟨a, TorBall.wmono b (sob_mono (sub_le_self _ zero_le_one))⟩)
  refine ⟨_, cut_cost good low bound, ?_⟩
  filter_upwards [bound.mem, inside, ev, ew] with _ hb hi ev ew
  obtain ⟨e, e'⟩ := cut_same good (Phase.gauge_mem_of_le hb low)
  exact ⟨(e.mono hi).trans ev, (e'.mono hi).trans ew⟩

end

/-! ## Solving on the whole chamber -/

local notation "Field" => Ground G
variable {θ : Turf} {σ : Hy (Take θ)} {p : Hy Props} {u : Hy Field}

lemma force_cost {v : Hy Field} {s : ℝ} (T : Set ℝ)
    (ws : v ≲g[b, WS s 0 univ] A)
    (cd : Ev (v.Class k univ)) :
    v ≲g[b, shopI.force s T] A := by
  refine ((ws.ws_of_le (sub_le_self _ zero_le_one) le_rfl).ws_mono
    (show Ev (T ⊆ univ) from ev_const.mpr (subset_univ T))).map ?_
  filter_upwards [cd] with _ c _ h
  refine ⟨fun _ _ _ h => h.elim, continuousOn_pi' fun x t _ => ?_, h⟩
  simpa only [Function.comp_def, uncurry_tx] using
    ((c _ (mem_univ t) x).continuousAt.comp
      (f := fun y => tx y x) (continuousAt_id.tx continuousAt_const)).continuousWithinAt
      (s := T)

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

section

variable [Cusp.Engine] [CabinetAPI] {τ : Take θ} {p : Props} {u : Field}

lemma Ticket.local_cd (h : Ticket τ p) (hk : k ≤ θ.xt / 100)
    {x : V 4} (cd : ContDiffAt ℝ (k+2 : ℕ) u.uncurry x) :
    ContDiffAt ℝ k (localOp τ p u) x :=
  Laser.wc_cd ((h.lc_smooth.of_le hk).at (mem_univ _)) cd (by rw [Nat.cast_add, Nat.cast_ofNat])

lemma Ticket.solved [RunAPI] (h : Ticket τ p)
    {f : Field} {T : Set ℝ}
    (hf : f.Class k univ) (sol : (τ.real p).free.Sol shopI 20 T f u)
    {x : V 4} (hx : x ∈ chamber) (ht : x 0 ∈ T) :
    localOp τ p u x = f.uncurry x := by
  have op := (h.real.free.mono (subset_univ T)).op_eq (Machine.NoDelay.window rfl) sol.smooth ht
  have e : EqOn (localOp τ p u ∘ tx (x 0)) (f (x 0)) shopI.out := by
    intro y hy
    rw [Function.comp_apply, ← h.raw, uncurry_tx, ← op]
    exact sol.eqn _ ht hy
  have cd : Continuous (localOp τ p u ∘ tx (x 0)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (h.local_cd (Nat.zero_le _) (sol.smooth _ ht _)).continuousAt.comp
        (continuousAt_const.tx continuousAt_id)
  simpa only [Function.comp_apply, tx_sp, uncurry_apply] using
    e.closure cd (hf.space (mem_univ _)).continuous (out_of_ki hx.2)

end

/-- Context for localization. -/
structure Patch [Cusp.Engine] (b : Budget) (σ : Hy (Take θ)) (p : Hy Props)
    (a z ε : ℝ) (U : Hy (Set (V 4))) : Prop extends Scope b σ p where
  az : a < z
  yard : Ev (Yard σ ε U (Icc a z))

section

variable [Cusp.Engine]

namespace Patch

lemma restrict (P : Patch b σ p a z ε U) {w : ℝ} (hw : w ∈ Ioc a z) :
    Patch b σ p a w ε U :=
  ⟨P.toScope, hw.1, P.yard.mono fun y => y.mono (Icc_subset_Icc_right hw.2)⟩

lemma room (P : Patch b σ p a z ε U) : Room ε U :=
  ⟨ev_const.mp (P.yard.mono fun e => e.pos), P.yard.mono fun e => e.roomy⟩

lemma finite (P : Patch b σ p a z ε U)
    {x : Hy (V 4)} (hx : Ev (x ∈ plot U (Icc a z))) : FinitePt x :=
  .chamber ((P.yard.and hx).mono fun e => e.1.inside _ e.2.1 e.2.2) hx.right

lemma coeff (P : Patch b σ p a z ε U) (hk : k ≤ orders θ)
    {x : Hy (V 4)} (hx : Ev (x ∈ plot U (Icc a z))) :
    JetAt b k 1 (σ.real p).lc.uncurry x :=
  (P.lc (P.finite hx)).of_le (.of_forall hk)

variable [CabinetAPI] [RunAPI] [StencilOuterAPI] [RegAPI]

/-- Make a model with the right residual, controlling its wave size. -/
lemma model (P : Patch b σ p a z ε U)
    (lo : 20 ≤ (m : ℝ)) (hi : (m : ℝ) ≤ 1000000200)
    (res : Pack b (m+9) A (plot U (Icc a z)) (localOp σ p u))
    {q : Hy Pair} (ic : q ≲g[b, shopI.state m a] A) :
    ∃ v : Hy Field, v ≲g[b, Wave m (Icc a z)] A ∧ Ev (
      v.Class 2 (Icc a z) ∧ v.pair a = q ∧
      EqOn (localOp σ p u) (localOp σ p v) (plot U (Icc a z))) := by
  obtain ⟨f, ws, cd, eqn⟩ := res.extend P.room P.az
  have cost := force_cost (Icc a z) ws cd
  obtain ⟨r, hr, plan⟩ := P.plan P.az
  refine ⟨_, plan.solve lo (.of_forall (.inl
    ((hi.trans hr).trans (le_add_of_nonneg_right zero_le_one)))) ic cost, ?_⟩
  filter_upwards [ic.mem, cost.mem, cd, eqn, plan.ready, plan.aligned, P.ticket, P.yard] with
    _ hx hf hc he ready ha h y
  obtain ⟨sol, initial⟩ := ready.solve P.az ha (Shop.state_mem_of_le hx lo)
    (Shop.force_mem_of_le hf lo)
  refine ⟨sol.smooth, initial, ?_⟩
  intro x hx
  rw [h.solved hc sol (y.inside _ hx.1 hx.2) hx.2, he hx]

end Patch
end

/-! ### First jets and data -/

def phaseJet (p : Pair) (x : V 3) : WJ.Jet1 G :=
  (p.1 x, Fin.cons (p.2 x) (fun i => pd i p.1 x))

lemma phaseJet_zero (x : V 3) : phaseJet 0 x = 0 := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [phaseJet, Fin.cons_succ]
    change pd i (0 : V 3 → G) x = 0
    simp [pd]

section

variable {p q : Pair} {x : V 3}

lemma same.phaseJet {S : Set (V 3)} (e : same S p q) (h : Thick ε S)
    (cp : ContDiff ℝ 1 p.1) (cq : ContDiff ℝ 1 q.1)
    (hx : x ∈ S) :
    phaseJet p x = phaseJet q x := by
  simp only [Life.phaseJet, e.1 hx, e.2 hx, pd,
    h.eq_fderiv hx cp.contDiffAt cq.contDiffAt e.1]

lemma same_of_phaseJet {S : Set (V 3)} (e : EqOn (phaseJet p) (phaseJet q) S) :
    same S p q :=
  ⟨fun _ hx => congrArg Prod.fst (e hx), fun _ hx => congrArg (fun v => v.2 0) (e hx)⟩

variable {u : Field} {T : Set ℝ} {t : ℝ}

lemma j1_eq (c : u.Class 1 T) {y : V 4} (ht : y 0 ∈ T) :
    u.j1.uncurry y = phaseJet (u.pair (y 0)) (sp y) := by
  rw [uncurry_apply, phaseJet]
  refine Prod.ext rfl (funext fun i => ?_)
  rw [c.grad ht]
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [derivSlice_succ, Fin.cons_succ]
    rfl

lemma pair_1 (u : Field) (t : ℝ) : u.uncurry ∘ tx t = (u.pair t).1 :=
  funext fun _ => uncurry_tx ..

lemma pair_2 (c : u.Class 1 T) (ht : t ∈ T) :
    pd 0 u.uncurry ∘ tx t = (u.pair t).2 :=
  funext fun x => c.grad ht x 0

end

/-! ### Spatial jets from the wave gauge -/

section

variable [RegAPI]

lemma tor_jet {f : Hy (V 3 → G)} {s : ℝ}
    (h : f ≲g[b, torGauge (sob s)] A)
    (hi : ((k+1 : ℕ) : ℝ) + 2 ≤ s) (x : Hy (V 3)) :
    JetAt b k A f x := by
  let v : Hy Field := fun _ => f
  have ws : v ≲g[b, WS (↑(k+1 : ℕ)+2) (k+1) univ] A :=
    h.map (.of_forall fun _ h => (torGauge_valid _).cube_const (TorBall.wmono h (sob_mono hi)))
  obtain ⟨C, hv, cost⟩ := ws.ws_rg.rg_iso
  have j : JetAt b k A v.uncurry (tx 0 x) :=
    JetAt.of_bound cost (hv.mono fun h => ⟨(Iso_class h isOpen_univ).at (mem_univ _),
      Iso_jnorm h isOpen_univ (mem_univ _)⟩)
  simpa only [pair_1] using! space j

/-- Slice jet cost by Sobolev embedding. -/
lemma phase_cost {q : Hy Pair} {s : ℝ}
    (h : q ≲g[b, Phase.gauge s] A) (hi : k + 4 ≤ s)
    (x : Hy (V 3)) :
    JetAt b (k+1) A q.1 x ∧ JetAt b k A q.2 x :=
  ⟨tor_jet (s := s) (h.map (.of_forall fun _ g => g.1)) (by push_cast; linarith only [hi]) _,
    tor_jet (s := s-1) (h.map (.of_forall fun _ g => g.2)) (by push_cast; linarith only [hi]) _⟩

lemma phase_smooth {q : Pair} {s : ℝ}
    (h : (Phase.gauge s).mem q) (hi : 4 ≤ s) : ContDiff ℝ 1 q.1 := by
  obtain ⟨r, h⟩ := h
  have cost : q ≲g[.base, Phase.gauge s] 1 := ⟨r, .of_forall h, .const _⟩
  exact contDiff_iff_contDiffAt.mpr fun x =>
    ev_const.mp (phase_cost (k := 0) cost (by simpa) x).1.cd

end

/-! ## Controlled on a sub-plot -/

/-- Model initial data correct for the causal past of the query region. -/
def First (τ : Take θ) (U : Set (V 4)) (a : ℝ) (T : Set ℝ) (u : Field) (q : Pair) : Prop :=
  ∀ y ∈ plot U T, ∀ x ∈ closure U, x 0 = a →
    (Lor.ofSlice τ.I).Causal chamber x y →
    u.j1.uncurry x = phaseJet q (sp x)

section

variable {T : Set ℝ} [Cusp.Engine] [CabinetAPI] [PDE.FinitePropagation]
  [Lor.LimitAPI] [Lor.PathCalc]

lemma Ticket.correct {τ : Take θ} {p : Props} {U : Set (V 4)} {u v : Field}
    (h : Ticket τ p) (yard : Yard τ ε U (Icc a z)) (sub : T ⊆ Icc a z)
    (cu : u.Class 2 (Icc a z)) (cv : v.Class 2 (Icc a z))
    (eqn : EqOn (localOp τ p u) (localOp τ p v) (plot U (Icc a z)))
    (match_ic : First τ U a T u (v.pair a)) {t : ℝ} (ht : t ∈ T) :
    same (shore U t) (u.pair t) (v.pair t) := by
  apply same_of_phaseJet
  intro x hx
  have c₁ := cu.of_le (by decide : 1 ≤ 2)
  have c₂ := cv.of_le (by decide : 1 ≤ 2)
  have hy : tx t x ∈ plot U T := ⟨hx, ht⟩
  have : u.j1.uncurry (tx t x) = v.j1.uncurry (tx t x) := by
    refine h.compare isClosed_closure yard.inside
      (fun _ hx ht => yard.step _ hx ⟨ht.1.le, ht.2⟩) cu cv hx (sub ht) ?_
    intro w hw hw' rel
    refine ⟨eqn ⟨hw, hw'⟩, fun ht => ?_⟩
    rw [j1_eq c₂ hw', ht]
    exact match_ic _ hy w hw ht (rel.mono fun _ hz => yard.inside _ hz.1 hz.2)
  rw [j1_eq c₁ (sub hy.2), j1_eq c₂ (sub hy.2), sp_tx] at this
  exact this

variable [RunAPI] [RegAPI] [StencilOuterAPI]

/-- Local estimate up to the edge, on any set of query times.

This uses spatial jets of the model solution. We recover spacetime
jets even at the edge by pointwise jet recursion (`lc_jet`) for
the original field; useful even if the model solution doesn't have
known high spacetime regularity.
-/
theorem Patch.estimate (P : Patch b σ p a z ε U)
    (lo : 20 ≤ k) (hi : k ≤ 1000000000)
    (cu : Ev (u.Class (k+2) (Icc a z))) (sub : T ⊆ Icc a z)
    (res : Pack b (k+14) A (plot U (Icc a z)) (localOp σ p u))
    {q : Hy Pair} (ic : q ≲g[b, shopI.state ↑(k+5 : ℕ) a] A)
    (match_ic : Ev (First σ U a T u q)) :
    Pack b (k+2) A (plot U T) u.uncurry := by
  have lo' : 20 ≤ ((k+5 : ℕ) : ℝ) := by exact_mod_cast show 20 ≤ k+5 by omega
  have hi' : ((k+5 : ℕ) : ℝ) ≤ 1000000200 := by exact_mod_cast show k+5 ≤ 1000000200 by omega
  obtain ⟨v, hv, solved⟩ := P.model lo' hi' res ic
  suffices ∀ (t : Hy ℝ), Ev (t ∈ T) → ∀ x : Hy (V 3), Ev (x ∈ shore U t) →
      JetAt b (k+2) A u.uncurry (tx t x) by
    intro y hy
    simpa only [tx_sp] using this (y 0) hy.right (sp y)
      (hy.left.mono fun e => show tx (y 0) (sp y) ∈ closure U by rwa [tx_sp])
  intro t ht x hx
  have ht' := ht.mono fun h => sub h
  have correct : Ev (same (shore U t) (u.pair t) (v.pair t)) := by
    filter_upwards [P.ticket, P.yard, cu, solved, match_ic, ht] with _ h y c s m ht
    exact h.correct y sub (c.of_le (by omega)) s.1 s.2.2 (by rwa [s.2.1]) ht
  have wave : v.pair t ≲g[b, Phase.gauge ↑(k+5 : ℕ)] A :=
    hv.map (ht'.mono fun h _ hv => (waveBall hv).pair t h)
  obtain ⟨val, dt⟩ := phase_cost (k := k+1) wave (by push_cast; linarith only) x
  have hy : Ev (tx t x ∈ plot U (Icc a z)) := hx.and ht'
  refine lc_jet (P.coeff (hi.trans (by have := orders_min P.valid; omega)) hy)
    (P.ticket.mono fun h => .of_forall h.normalized)
    ((cu.and ht').mono fun h => h.1 _ h.2 _) ?_ ?_
    ((res.of_le (by omega : k ≤ k+14)) _ hy)
  · apply JetAt.of_bound val.bound
    filter_upwards [P.room.shore t, correct, hx, cu, ht', val.cd] with _ thick e hx c ht d
    rw [pair_1]
    have cd := (c.space ht).contDiffAt (x := x)
    exact ⟨cd, (thick.eq_jnorm hx cd d (.of_forall fun _ hy => e.1 hy)).le⟩
  · apply JetAt.of_bound dt.bound
    filter_upwards [P.room.shore t, correct, hx, cu, ht', dt.cd] with _ thick e hx c ht d
    rw [pair_2 (c.of_le (by omega)) ht]
    have cd := (c.dt.space ht).contDiffAt (x := x)
    exact ⟨cd, (thick.eq_jnorm hx cd d (.of_forall fun _ hy => e.2 hy)).le⟩

end

/-! ## Free wave with negligible errors -/

lemma common (a : A ≺[b] 1) (d : B ≺[b] 1) :
    ∃ C : Hy ℝ, C ≺[b] 1 ∧ A ≲[b] C ∧ B ≲[b] C :=
  (b.total A B).elim (fun h => ⟨_, d, h, .rfl⟩) (fun h => ⟨_, a, .rfl, h⟩)

section

variable {fb : Bool} {T : Set ℝ} {t : Hy ℝ}

lemma Local.pack (h : Local b σ fb U T k u) :
    Pack b k 1 (plot U T) u.uncurry :=
  fun _ hx => ⟨(h.smooth.and hx.right).mono (fun e => e.1.at e.2), h.bound _ hx.left hx.right⟩

lemma Pack.spatial (h : Pack b (m+1) A (plot U T) u.uncurry)
    (ht : Ev (t ∈ T)) :
    Pack b (m+1) A (shore U t) (u.pair t).1 ∧ Pack b m A (shore U t) (u.pair t).2 := by
  constructor
  · intro x hx
    simpa only [pair_1] using space (h (tx t x) (hx.and ht))
  · intro x hx
    have j := h (tx t x) (hx.and ht)
    refine (space (j.pd 0)).congr (j.cd.mono fun c => ?_)
    have e := uncurry_derivSlice_eventuallyEq (c.of_le (Nat.one_le_cast.mpr (Nat.succ_pos m))) 0
    filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually e] with y hy
    exact (uncurry_tx u.dt t y).symm.trans hy

end

namespace Patch

variable [Cusp.Engine] [CabinetAPI]

lemma residual (P : Patch b σ p a z ε U)
    (h : Local b σ false U (Icc a z) k u)
    (gap : m+3 ≤ k) (low : m < orders θ) :
    ∃ A : Hy ℝ, A ≺[b] 1 ∧ Pack b m A (plot U (Icc a z)) (localOp σ p u) := by
  apply Pack.tiny _ (P.room.plot P.az) (Nat.lt_succ_self m)
  · intro x hx
    refine Negligible.congr ?_ (h.resid x hx.left hx.right)
    filter_upwards [hx, P.ticket, P.yard] with _ hx t y
    rw [t.local_eq u (y.inside _ hx.1 hx.2)]
  · exact fun _ hx => jet_resid (P.coeff low hx) (jet_j2 (h.pack.of_le gap _ hx))

lemma shop (P : Patch b σ p a z ε U) : shopI.Good := by
  obtain ⟨_, t⟩ := P.ticket.exists_point
  obtain ⟨_, ht⟩ := t.real
  exact ht.shop

variable [Ha.StateAPI] [RegAPI] [StencilOuterAPI]

lemma data (P : Patch b σ p a z ε U)
    (high : 1000 ≤ k)
    (h : Local b σ false U (Icc a z) k u)
    (small : TinyPair b U a (u.pair a)) :
    ∃ (B : Hy ℝ) (q : Hy Pair), B ≺[b] 1 ∧ q ≲g[b, shopI.state ↑(25 : ℕ) a] B ∧
      Ev (First σ U a (Icc a z) u q) := by
  have bot := left_mem_Icc.mpr P.az.le
  have thick := P.room.shore a
  obtain ⟨val, dt⟩ := (h.pack.of_le (by omega : 35+1 ≤ k)).spatial (.of_forall bot)
  obtain ⟨_, ca, va⟩ := val.tiny thick (by decide : 34 < 36) (fun _ hx => (small _ hx).1)
  obtain ⟨_, cb, vb⟩ := dt.tiny thick (by decide : 34 < 35) (fun _ hx => (small _ hx).2)
  obtain ⟨_, cost, a₁, a₂⟩ := common ca cb
  have inside : Ev (shore U a ⊆ ki) := by
    filter_upwards [P.yard] with _ y x hx
    simpa only [sp_tx] using chamber_iff.mp (y.inside _ hx bot)
  obtain ⟨q, hq, eq⟩ := extend_pair (m := 25) P.shop P.room (by norm_num)
    inside (p := u.pair a) (va.mono a₁) (vb.mono a₂)
  refine ⟨_, q, cost, hq, ?_⟩
  filter_upwards [hq.mem, eq, thick, h.smooth] with _ mem e th c _ _ x hx ht _
  have c₁ := c.of_le (by omega : 1 ≤ k)
  rw [j1_eq c₁ (show x 0 ∈ Icc a z by rwa [ht]), ht]
  exact (e.phaseJet th (phase_smooth (Shop.state_mem.mp mem).2 (by norm_num))
    (c₁.space bot) (show tx a (sp x) ∈ closure U by rwa [← ht, tx_sp])).symm

variable [RunAPI] [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

lemma free (P : Patch b σ p a z ε U)
    (high : 1000 ≤ k) (h : Local b σ false U (Icc a z) k u)
    (ic : TinyPair b U a (u.pair a)) :
    TinyWave b U (Icc a z) (k-1) u := by
  obtain ⟨_, _, cost, data, match_ic⟩ := P.data high h ic
  obtain ⟨_, cost', res⟩ := P.residual (m := 34) h (by omega)
    (by have := orders_min P.valid; omega)
  obtain ⟨_, tiny, hx, hr⟩ := common cost cost'
  have low := P.estimate (k := 20) le_rfl (by decide)
    (h.smooth.mono fun c => c.of_le (by omega)) (Subset.refl _) (res.mono hr)
    (data.trans hx) match_ic
  obtain ⟨_, cost, jet⟩ := h.pack.tiny (P.room.plot P.az) (by omega : k-1 < k)
    (fun _ hx => Negligible.down (low _ hx).val tiny)
  exact fun x hx ht => Negligible.down (jet x (hx.and ht)).bound cost

theorem wave (P : Patch b σ p a z ε U)
    {fb : Bool} (start : Ev (σ.Start fb a))
    (hears : fb = true → Ev (Hears σ U (Icc a z)))
    (high : 1000 ≤ k) (h : Local b σ fb U (Icc a z) k u)
    (ic : TinyPair b U a (u.pair a)) :
    TinyWave b U (Icc a z) (k-1) u := by
  cases fb
  · exact P.free high h ic
  apply P.reduce P.az start P.yard (hears rfl) (by omega) h
  exact fun _ hz h => (P.restrict hz).free high h ic

end Patch

/-! ## Exact window estimate -/

def bowl : Set (V 4) := {x | rad (sp x) < 0.133}

lemma closure_bowl : closure bowl = chamber := by
  apply Subset.antisymm (closure_minimal
    (fun _ (h : rad _ < _) => chamber_iff.mpr h.le) chamber_closed)
  intro x hx
  have hy : sp x ∈ closure {y | rad y < 0.133} := by
    rw [closure_rad_lt (by norm_num)]
    exact hx.2
  have map : MapsTo (tx (x 0)) {y | rad y < 0.133} bowl := by
    intro y hy
    change rad (sp _) < _
    rwa [sp_tx]
  simpa using! map.closure (continuous_const.tx continuous_id) hy

lemma bowl_room : Roomy 0.01 bowl where
  isOpen := isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
  small hx := by rw [closure_bowl] at hx; exact hx.2.trans (by norm_num)
  cone {x} hx {v} hv {t} ht := by
    rw [closure_bowl] at hx
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr (ht.2.trans (by norm_num))
    have h : rad (sp v + sp x) < 0.133 := by
      have hl := (norm_sp_le _).trans hv
      rw [sp_add, sp_tx] at hl
      exact (rad_le_two _).trans_lt
        ((mul_le_mul_of_nonneg_left hl (by norm_num)).trans_lt (by norm_num))
    change rad (sp _) < _
    rw [sp_add, sp_smul, show sp x + t • sp v = (1-t) • sp x + t • (sp v + sp x) by
      rw [sub_smul, one_smul, smul_add]; abel]
    apply (rad_add_le ..).trans_lt
    rw [rad_smul, rad_smul, abs_of_nonneg ht', abs_of_pos ht.1]
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 ht')
      (mul_lt_mul_of_pos_left h ht.1)).trans_eq (by ring)

section

variable [Cusp.Engine] [CabinetAPI] {τ : Take θ} {p : Props} {s : ℝ}

lemma Clear.yard (h : Clear τ) (T : Set ℝ) :
    Yard τ 0.01 Life.bowl T := by
  refine ⟨by norm_num, bowl_room, ?_, ?_⟩
  · rw [closure_bowl]
    exact fun _ hx _ => hx
  · rw [closure_bowl]
    exact fun _ hx _ => h.chamber_step _ hx

/-- Convert the (a priori two-sided) residual norm hypothesis into
a bound for the clipped operator, using density. -/
lemma Ticket.window_residual {u : Field} {δ : ℝ}
    (h : Ticket τ p) (high : m ≤ 1000000000) (az : a < z)
    (cu : u.Class (m+100) (Icc a z))
    (bound : ∀ x ∈ bowl, x 0 ∈ Icc a z →
      jnorm (m+50) (τ.linF false u).uncurry x ≤ δ) (x) (hx : x ∈ plot bowl (Icc a z)) :
    ContDiffAt ℝ (m+50 : ℕ) (localOp τ p u) x ∧
      jnorm (m+50) (localOp τ p u) x ≤ δ := by
  have head : m+50 ≤ θ.xt / 100 := by
    have := headroom h.valid
    have := orders_min h.valid
    omega
  have cd := h.local_cd head ((cu.of_le (by omega : m+50+2 ≤ _)).at hx.2)
  refine ⟨cd, le_of_tendsto_of_tendsto_of_frequently cd.continuousAt_jnorm tendsto_const_nhds
    (((thick_plot bowl_room (by norm_num) az).freq hx).mono ?_)⟩
  intro y hy
  have eq : (τ.linF false u).uncurry =ᶠ[𝓝 y] localOp τ p u :=
    (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hy)).mono fun _ hy =>
      h.local_eq _ (closure_bowl ▸ hy.1)
  rw [interior_plot bowl_room (by norm_num)] at hy
  rw [← jnorm_congr eq]
  exact bound y hy.1 (Ioo_subset_Icc_self hy.2)

variable [RunAPI] [RegAPI] [StencilOuterAPI]
  [PDE.FinitePropagation] [Lor.LimitAPI] [Lor.PathCalc]

theorem Clear.window
    (h : Clear τ)
    (low : 1000 ≤ m)
    (high : m ≤ 1000000000)
    (start : a ≤ s)
    (sz : s < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : Field} {δ : ℝ}, u.Class (m+100) (Icc a z) →
      (∀ x ∈ chamber, x 0 ∈ Icc a z →
        jnorm (m+50) (τ.linF false u).uncurry x ≤ δ) →
      (∀ y ∈ chamber, y 0 ∈ Icc s z → ∀ x ∈ chamber, x 0 = a →
        (Lor.ofSlice τ.I).Causal chamber x y → u.j1.uncurry x = 0) →
      ∀ y ∈ chamber, y 0 ∈ Icc s z → jnorm m u.uncurry y ≤ C * δ := by
  obtain ⟨p, ticket⟩ := h.exists_ticket
  have az := start.trans_lt sz
  have sub : Icc s z ⊆ Icc a z := Icc_subset_Icc_left start
  let test (d : Field × ℝ × V 4) : Prop :=
    d.1.Class (m+100) (Icc a z) ∧
    (∀ x ∈ bowl, x 0 ∈ Icc a z → jnorm (m+50) (τ.linF false d.1).uncurry x ≤ d.2.1) ∧
    First τ bowl a (Icc s z) d.1 0 ∧ d.2.2 ∈ plot bowl (Icc s z)
  have est (d : Hy (Field × ℝ × V 4)) (hd : Ev (test d)) :
      jnorm m d.1.uncurry d.2.2 ≲[.base] d.2.1 := by
    have P : Patch .base τ p a z 0.01 bowl := ⟨ticket.scope _, az, .of_forall (h.yard _)⟩
    have res : Pack .base (m+50) d.2.1 (plot bowl (Icc a z)) (localOp τ p d.1) := by
      intro x hx
      apply JetAt.of_bound .rfl
      filter_upwards [hd, hx] with _ e hx using ticket.window_residual high az e.1 e.2.1 x hx
    have jet := P.estimate (by omega) high
      (hd.left.mono fun c => c.of_le (by omega : m+2 ≤ _)) sub (res.of_le (by omega))
      (EvValid.zero (Ev.of_forall Shop.state_valid)) hd.right.right.left
    exact (jet.of_le (by omega : m ≤ _) _ hd.right.right.right).bound
  obtain ⟨C, _, hc, bound⟩ := Budget.base.uniform test (fun d => jnorm m d.1.uncurry d.2.2)
    (fun d => d.2.1) est
  obtain ⟨i, hc, bound⟩ := (hc.and bound).exists_point
  refine ⟨_, hc, ?_⟩
  intro u δ c e ic y hy ht
  have htst : test (u, δ, y) := by
    refine ⟨c, fun x hx => e x (closure_bowl ▸ subset_closure hx), ?_,
      (show y ∈ closure bowl by rwa [closure_bowl]), ht⟩
    intro z hz x hx ht rel
    rw [phaseJet_zero]
    exact ic z (closure_bowl ▸ hz.1) hz.2 x (closure_bowl ▸ hx) ht rel
  have pos := (jnorm_nonneg ..).trans (e y hy (sub ht))
  simpa only [abs_of_nonneg pos] using le_of_abs_le (bound _ htst)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Life
