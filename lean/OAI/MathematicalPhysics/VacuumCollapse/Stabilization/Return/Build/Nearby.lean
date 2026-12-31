module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVSpectralComparisonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue.StabS2Base
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacCrate
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Varying slab problems

Strong comparison at one derivative cost (use the smoother reference
solution as test solution in the moving equation). Strong convergence
at fixed level by density. Mixed differences with derivative cost.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {x : Return I} {r s : ℝ}

section

variable {l : Machine I} {P : ℝ} {c : Shop} {v : Hy (Machine I)}

variable [LabelAPI] [RunAPI] [BenchLAS]

public theorem strong (h : l.Similar r v) (he : l.Established P r)
    (hc : l.Fit c) (hv : Ev (v.Fit c)) (hp : c.Periodic P) (hi : s ≤ r+1) :
    Rescue.Strong l c P r s v := by
  have hu := h.upper he (hv.mono fun g => g.erase) hi
  have hs : Ev (Rescue.Slot P univ 0) := .of_forall (fun _ => mem_univ _)
  simpa only [Rescue.shift, Rescue.tick, Int.cast_zero, zero_mul, Machine.advance_zero] using
    Rescue.strong_shift (he.post hc hp) hu hs

variable [DelayAPI] [BoxAPI] [RegAPI] [TorBoxAPI]

omit [LabelAPI] [BenchLAS] in
theorem bond_diff (h : Rescue.Bond l c P r s v)
    (lo : 22 ≤ s)
    {a : Hy (StateV I)} {f : Hy (FieldV I)}
    (hx : a ≲g[c.state (s+1) 0] 1) (hf : f ≲g[c.force (s+1) (Icc 0 P)] 1) :
    v.solve c 0 P (a, f) - l.solve c 0 P (a, f) ≺₀g[Wave s (Icc 0 P)] 1 := by
  have lo' : 20 ≤ s+1 := by linarith
  have offer := (Rescue.reserve h.ref).offer (by linarith)
    (add_le_add_left h.range 1)
  have ha := hx.mem.mono fun g => Shop.state_mem_erase (Shop.state_mem_of_le g lo')
  have he : f ≲g[c.erase.force (s+1) (Icc 0 P)] 1 :=
    hf.map (.of_forall fun _ g => Shop.force_erase g)
  have hg := he.mem.mono fun g => Shop.force_mem_of_le g lo'
  have sol := offer.sol ha hg
  have sol' := h.offer.sol ha hg
  have fee := h.fee (s := s+1) (by linarith) (add_sub_cancel_right _ _).ge
    (sol.mono fun g => g.1.smooth) (offer.solve ha
      (hx.map (.of_forall fun _ g => g.2)) (.of_force lo' he))
  have hu : l.solve c 0 P (a, f) - v.solve c 0 P (a, f) ≺₀g[Wave s (Icc 0 P)] 1 := by
    refine h.offer.price ?_ (Phase.gauge_valid.evValid.zero.congr ?_) fee
    · filter_upwards [sol, sol'] with i g g'
      simpa only [add_sub_cancel_left] using (Rescue.competitor g.1).sub g'.1
    · filter_upwards [sol, sol'] with i g g'
      rw [map_sub, g.2, g'.2, sub_self]
  exact (Wave_valid.evValid.neg hu).congr (.of_forall (neg_sub ..))

end

open Stabilization.Branching.Ha.Bench in
theorem close {P} {l : Machine I} {v : Hy (Machine I)}
    (h : l.Similar r v) (he : l.Established P r) :
    He.Close P l.w v.w := by
  have hc : Crisp l.lc v.lc := ⟨Cake_mem_iso he.lc, h.lc.cake_iso⟩
  have hw := hc.clm includeComplex
  have ha := hw.clm (ContinuousLinearMap.fst ..)
  have hb := (hw.clm (ContinuousLinearMap.snd ..)).clm (ContinuousLinearMap.fst ..)
  exact fun t _ z => ((ha.value t z).add (ha.derivative _)).add (hb.value t z)

public theorem comparison [LabelAPI] [RunAPI] [BenchLAS]
    [DelayAPI] [BoxAPI] [RegAPI] [TorBoxAPI] [He.RenewalAPI] :
    Machine.ComparisonAPI where
  solve_diff {_ _ _ _ _ _ _ _ _} h he hh hl hc hv hp lo hi extra {_ _} hx hf := by
    have hs := strong h (he.of_le hh hl) hc hv hp hi
    have low := le_trans (show (1 : ℝ) ≤ 22 by norm_num) lo
    exact bond_diff
      ⟨he.post hc hp, low, extra, hs.wallet.offer low hi, hs.change⟩ lo hx hf
  persistent {I _ _ l P r s β v c} h he hp hc := by
    have reg : He.Regular P l.w := .of_region he.region (subset_univ _)
    obtain ⟨α, ha, _, _, sub, p⟩ := He.RenewalAPI.persist he.one reg hc
    have rg : Ev (He.Regular P v.w) :=
      (h.established he hp).mono fun g => .of_region g.region (subset_univ _)
    have d := sub.trans subset_closure
    have cold := (p _ (close he.similar he) (.of_forall reg)).exists.choose_spec
    exact ⟨α, ha, cold.subset hc.compact.isClosed d,
      (p _ (close h he) rg).mono fun h => h.subset hc.compact.isClosed d⟩

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Return.Build.comparison
end

public theorem density [StateAPI] (h : x.Base r) (lo : 20 ≤ s) {v} (hv : (x.X s).mem v)
    (t : ℝ) : ∃ w : ℕ → StateV I, (∀ k, (x.X t).mem (w k)) ∧
      (x.X s).Tendsto w Filter.atTop v := by
  obtain ⟨st, a⟩ := h.stencil
  let D := Drum.mk x.P st 0 1
  have g : D.Good x.c := ⟨h.pos, a.out, a.inner 0⟩
  have lim := StateAPI.low_tendsto h.fit.shop g lo hv
  refine ⟨_, fun k => ?_, lim⟩
  exact StateAPI.low_state h.fit.shop
    (D := { D with n := k, len := 1 }) ⟨h.pos, a.out, a.inner 0⟩ hv t

theorem endpoint {z : Return I} {K} (c : x.Cost z s K) {v f}
    (hv : (x.X s).mem v) (hf : (x.Y s).mem f) :
    (x.X s).mem (Ground.trace z.P (z.solve (v, f))) := by
  rw [show (v, f) = (v, 0) + (0, f) by simp, map_add, map_add]
  exact Shop.state_valid.add_mem ⟨_, c.A.2 hv.choose_spec⟩ ⟨_, c.kick.2 hf.choose_spec⟩

section

variable {y : Hy (Return I)} (h : x.Base r) (l : x.Limit r y)
include h l

theorem plan [LabelAPI] [BenchLAS] [RunAPI] [DelayAPI] :
    Machine.Plan .base y.m x.c r 0 x.P :=
  have d := (strong l.similar h.est h.fit l.fit h.periodic le_rfl).wallet.plan
  ⟨d.order, d.aligned, d.span, (l.similar.ready h.est l.fit).mono fun c =>
    c.mono (subset_univ _), d.bid⟩

variable [Machine.ComparisonAPI]

theorem solve_diff (lo : 22 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1))
    {v : Hy (StateV I)} {f : Hy (FieldV I)}
    (hv : v ≲g[x.X (s+1)] 1) (hf : f ≲g[x.Y (s+1)] 1) :
    y.solve (v, f) - x.solve (v, f) ≺₀g[Wave s x.slab] 1 := by
  obtain ⟨t, ht, st, b⟩ : ∃ t, r ≤ t ∧ s ≤ t ∧ x.Base t :=
    extra.elim (fun e => ⟨_, le_rfl, e, h⟩) fun e => ⟨_, (lt_add_one r).le, hi, e⟩
  refine (l.similar.solve_diff b.est h.level ht h.fit l.fit h.periodic lo hi st hv hf).congr ?_
  filter_upwards [l.period, l.shop] with _ e d
  rw [solve, solve, e, d]

variable [LabelAPI] [RunAPI] [BenchLAS] [DelayAPI] [StateAPI]
  (lo : 32 ≤ s) (hi : s ≤ r+1) (extra : s ≤ r ∨ x.Base (r+1))

section
include lo hi extra

theorem solve_limit {v f}
    (hv : (x.X s).mem v) (hf : (x.Y (s+1)).mem f) :
    y.solve (v, f) - x.solve (v, f) ≺₀g[Wave s x.slab] 1 := by
  have low : 20 ≤ s := le_trans (by norm_num) lo
  obtain ⟨C, c⟩ := h.cost low hi
  obtain ⟨D, d⟩ := l.cost (l.base h) (plan h l) low hi
  obtain ⟨w, hw, tend⟩ := density h low hv (s+1)
  refine Wave_valid.evValid.little_one.mpr fun ε e => ?_
  have p : 0 < C+D+1 := add_pos_of_nonneg_of_pos
    (add_nonneg c.solve.1 d.exists.choose_spec.solve.1) zero_lt_one
  let δ := ε / (C+D+1)
  have pos : 0 < δ := div_pos e p
  obtain ⟨k, hk⟩ := (tend δ pos).exists
  have b : ((x.X s).prod (x.Y s)) ((w k, f)-(v, f)) δ :=
    ⟨hk, by change x.Y s (f-f) δ
            rw [sub_self]
            exact Shop.force_valid.mono Shop.force_valid.zero pos.le⟩
  have sm := solve_diff h l (le_trans (by norm_num) lo) hi extra
    (Shop.state_valid.bound_const (hw k)) (Shop.force_valid.bound_const hf)
  filter_upwards [Wave_valid.evValid.little_one.mp sm _ pos, d] with i sm d
  have r := Wave_valid.add (Wave_valid.sub (c.solve.2 b) (d.solve.2 b)) sm
  rw [← add_mul, ← add_one_mul, mul_div_cancel₀ ε p.ne', map_sub, map_sub] at r
  convert r using 1
  abel

theorem trace_limit {v f}
    (hv : (x.X s).mem v) (hf : (x.Y (s+1)).mem f) :
    Ground.trace y.P (y.solve (v, f)) - Ground.trace x.P (x.solve (v, f)) ≺₀g[x.X s] 1 := by
  have low : 20 ≤ s := le_trans (by norm_num) lo
  obtain ⟨_, c⟩ := h.cost low hi
  obtain ⟨_, d⟩ := l.cost (l.base h) (plan h l) low hi
  have b := Rescue.trace_price (solve_limit h l lo hi extra hv hf) (.of_forall h.right)
  have m := Shop.force_mem_of_le hf (lt_add_one _).le
  apply b.map
  filter_upwards [d, l.period] with i d e _ hp
  refine ⟨(Shop.state_valid.sub_mem (endpoint d hv m) (endpoint c hv m)).choose_spec.1, ?_⟩
  rwa [e, ← map_sub]

end

public theorem nearby : x.Nearby r y where
  base := l.base h
  plan := plan h l
  solve_diff := solve_diff h l
  solve := solve_limit h l
  A lo hi extra := fun hv => trace_limit h l lo hi extra hv Shop.force_valid.zero_mem
  kick lo hi extra := fun hf => trace_limit h l lo hi extra Shop.state_valid.zero_mem hf

end

section
variable [LabelAPI] [RunAPI] [BenchLAS] [DelayAPI]
  {B : Hy Ultra.Box} {y : HC (Return I)}
  (h : x.Base r) (l : x.BoxLimit r B y)
include h l

theorem planned : Machine.Planned .base B y.m x.c r 0 x.P :=
  fun S hs => plan h (l.limit S hs)

variable [Ha.BoxAPI]

section
variable (lo : 20 ≤ s) {d : ℕ} (hi : s+d ≤ r+1)
  (hd : Ev (B.dim ≤ d))
  {v : HC (StateV I)} {f : HC (FieldV I)} {M : Hy ℝ}
  (hv : v ≲g[(x.X (s+d)).box B] M) (hf : f ≲g[(x.Y (s+d)).box B] M)
include lo hi hd hv hf

theorem solve_box : y.solve (v, f) ≲g[(Wave s x.slab).box B] M := by
  have sync := l.sync.weaken (sub_le_iff_le_add.mpr hi)
    (T' := x.slab) (.of_forall (fun ht => ht))
  refine ((planned h l).solve (.inr sync) (ev_at.mpr fun _ _ => .of_forall (.inl hi))
    lo le_rfl hd hv hf).box_congr (ev_at.mpr fun S hs => ?_)
  filter_upwards [(l.limit S hs).period, (l.limit S hs).shop] with _ e c
  change _ = (vertex S y).solve (vertex S v, vertex S f)
  rw [solve, e, c]; rfl

theorem trace_box : Ground.trace y.P (y.solve (v, f)) ≲g[(x.X s).box B] M := by
  have m : Ev (B.At ((x.X s).mem (Ground.trace y.P (y.solve (v, f))))) := by
    refine ev_at.mpr fun S hs => ?_
    have j := l.limit S hs
    have st : s ≤ s+d := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨_, c⟩ := j.cost (j.base h) (plan h j) (lo.trans st) hi
    filter_upwards [c, (hv.vertex hs).mem, (hf.vertex hs).mem] with _ c a b
    exact Shop.state_mem_of_le (endpoint c a b) st
  have p : Ground.trace y.P (y.solve (v, f)) ≲g[(Phase.gauge s).box B] M := by
    refine ((solve_box h l lo hi hd hv hf).box_map Phase.gauge_valid.evValid
      (Ground.trace x.P) (fun _ w => Rescue.trace_price w (.of_forall h.right))).box_congr ?_
    exact ev_at.mpr fun S hs => (l.limit S hs).period.mono fun e =>
      congrArg (fun t => Ground.trace t ((vertex S y).solve (vertex S v, vertex S f))) e.symm
  apply p.map
  filter_upwards [m] with _I m _ p g hg
  exact ⟨((Shop.state_valid.box_mem_iff.mpr m).choose_spec g hg).1, p g hg⟩

end

public theorem box_nearby : x.BoxNearby r B y where
  planned := planned h l
  solve := solve_box h l
  A lo _ hi hd := fun v => trace_box h l lo hi hd v (Shop.force_valid.evValid.box _).zero
  kick lo _ hi hd := fun f => trace_box h l lo hi hd (Shop.state_valid.evValid.box _).zero f

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build
