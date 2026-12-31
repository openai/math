module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2Past
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVSpectralComparisonAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVBorderPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.IVStableTilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVRoundtrip
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Provider for the periodic border solver

* At a cold stationary machine, at any level in question the homogeneous
  period map has discrete spectrum outside a smaller disk; solving the bordered
  period problem is a square finite-dimensional problem after eliminating
  the stable component of the seam data. Thus surjectivity follows from injectivity.
* For machines close to one with a trivial bordered kernel we show injectivity
  **and** a uniform estimate by compactness at level one lower. To rule out
  disappearance in the loss we use past shadowing (the underlying high-frequency
  argument: renewal through enough periods damps frequencies above a large
  cutoff while losses are affordable below that cutoff).
* Thus fixed observations and fixed knobs suffice. No transverse derivative
  or smoothness theorem for the invariant splittings is needed.
-/

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Ha Stabilization.Branching.Ha.Machine

open SmoothBranching.Ground Stabilization.Branching.Ground Set SmoothBranching.Ultra Stabilization.Branching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {d : ℕ}
  {B : Border I d} {l : Machine I} {c : Shop} {P s : ℝ}

/-- Also solve with a seam-data mismatch. Though the lap field in
this problem needn't be smooth across the seam, we can still read it. -/
public theorem NoKernel.range [RunAPI] [Green.Dichotomy] {α : ℝ}
    (hn : B.NoKernel l c P s) (hB : B.Regular c P s)
    (h : l.Stationary c P) (can : l.Can c s (Icc 0 P)) (hs : 20 ≤ s)
    (hc : Green.Clean (c.state s 0) (c.state s 0) (l.monoMap c P) α) (ha : α < 0)
    {z} (hz : (c.state s 0).mem z) (x) :
    ∃ y b, (c.state s 0).mem y ∧
      y - l.monoMap c P y = z + l.kick c P (B.emit b) ∧
      B.read (l.lap c P (y, B.emit b)) = x := by
  obtain ⟨u,_,hu,hv,hv',gap,_⟩ := hc.gaps le_rfl ha
  obtain ⟨_,split⟩ := hc.split hu gap
  have km {g} (hg : (c.force s univ).mem g) : (c.state s 0).mem (l.kick c P g) :=
    h.kick_mem can hs (Shop.force_mem_mono hg (subset_univ _))
  let R := B.read ∘ₗ l.lap c P ∘ₗ (LinearMap.prodMap LinearMap.id B.emit)
  exact split.border Shop.state_valid (hv.trans hv').le
    (K := l.kick c P ∘ₗ B.emit) (fun b => km (hB.force b)) R
    (by
      intro y b hy e r
      obtain ⟨sol,yi⟩ := h.lap_sol can hs (hB.force b) (hB.periodic b) hy
        (sub_eq_iff_eq_add'.mp e).symm
      obtain ⟨z,w⟩ := hn (u := _) (b := b) ⟨lap_periodic h.pos (y,B.emit b),
        by rw [zero_add]; exact sol, r⟩
      exact ⟨by rw [← yi, z, pair_zero], w⟩)
    hz x

theorem recover [RunAPI] [Green.Dichotomy] {α : ℝ}
    (hn : B.NoKernel l c P s) (hB : B.Regular c P s)
    (h : l.Stationary c P) (can : l.Can c s (Icc 0 P)) (hs : 20 ≤ s)
    (hc : Green.Clean (c.state s 0) (c.state s 0) (l.monoMap c P) α) (ha : α < 0)
    {f} (hf : (c.force s univ).mem f) (hp : Function.Periodic f P) (x) :
    B.Solution l c P s f x (B.solve l c P (f,x)).1 (B.solve l c P (f,x)).2 := by
  obtain ⟨y,b,hy,e,r⟩ := hn.range hB h can hs hc ha
    (h.kick_mem can hs (Shop.force_mem_mono hf (subset_univ _)))
    (x - B.read (l.lap c P (0,f)))
  have sy : B.Solution l c P s f x (l.lap c P (y,f+B.emit b)) b := {
    periodic := lap_periodic h.pos _
    sol := (h.lap_sol can hs (Shop.force_valid.add_mem hf (hB.force b))
      (hp.add (hB.periodic b)) hy (by rw [map_add]; exact (sub_eq_iff_eq_add'.mp e).symm)).1
    read := by
      rw [← zero_add y, ← Prod.mk_add_mk, map_add, map_add, r, add_sub_cancel] }
  rw [hn.solve_eq sy]
  exact sy

/- Normalize the target. -/

open Topology in
theorem estimate
    {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : Gauge E} (hp : p.Valid) {q : Gauge F} (hq : q.Valid) (T : Hy (E → F → Prop))
    (ht : Ev (∀ x y, T x y → q.mem y ∧ ∀ a : ℝ, T (a • x) (a • y)))
    (h : ∀ {x : Hy E} {y : Hy F}, Ev (T x y) → x ≺₀g[p] 1 → y ≲g[q] 1 → y ≺₀g[q] 1) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x y, T x y → ∀ A, p x A → q y (C * A)) := by
  obtain ⟨s,hs,he⟩ := exists_set_of_near (l := 𝓝[>] (0:ℝ))
    (fun e => ∀ x y, T x y → p x e → q y 1 → q y (1/2)) (by
      intro e he
      refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_imp.mpr fun hT =>
        ev_imp.mpr fun hx => ev_imp.mpr fun hy => ?_
      have hb : x ≺₀g[p] 1 := hp.evValid.little_one.mpr fun δ hδ => by
        filter_upwards [hx, (he.mono nhdsWithin_le_nhds).tendsto.eventually
          (ge_mem_nhds hδ)] with _ hx he using hp.mono hx he
      exact hq.evValid.little_one.mp (h hT hb (.of_ball hy)) _ (by norm_num))
  obtain ⟨e,hes,hpos⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem hs self_mem_nhdsWithin)
  change 0 < e at hpos
  have hinv := inv_pos.mpr hpos
  refine ⟨_,hinv,?_⟩
  filter_upwards [ht,he] with _ ht he x y hxy A hx
  obtain ⟨hy,ha⟩ := ht x y hxy
  refine hq.ball_iff.mpr ⟨hy, le_of_not_gt fun hg => ?_⟩
  have h0 := lt_of_le_of_lt (mul_nonneg hinv.le (hp.nonneg hx)) hg
  have nx : |(q.norm y)⁻¹| * A ≤ e := by
    rw [abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0, mul_comm]
    exact (inv_mul_le_iff₀ hpos).mp hg.le
  have ny : |(q.norm y)⁻¹| * q.norm y = 1 := by
    rw [abs_of_pos (inv_pos.mpr h0), inv_mul_cancel₀ h0.ne']
  have r := hq.norm_le (he e hes _ _ (ha _) (hp.mono (hp.smul _ hx) nx)
    (hq.mono (hq.smul _ (hq.self hy)) ny.le))
  rw [hq.norm_smul _ hy, ny] at r
  norm_num at r

/- Setup for the (unnormalized) a priori bound. -/

variable [DecidableEq I]

structure Setup (B : Border I d) (l : Machine I) (c : Shop) (P r s : ℝ)
    (v : Hy (Machine I)) : Prop where
  inj : B.NoKernel l c P s
  reg : B.Regular c P s
  est : l.Established P r
  fit : l.Fit c
  per : c.Periodic P
  lo : 32 ≤ s
  hi : s ≤ r + 1
  cold : l.Cold c P s 0
  sim : l.Similar r v
  fits : Ev (v.Fit c)
  periodic : Ev (v.Periodic P)

namespace Setup
open scoped FilterAll

variable {r : ℝ} {v : Hy (Machine I)} (m : Setup B l c P r s v)
include m

local notation "T" => Icc 0 P
local notation "W" => Ground (I → ℝ)
local notation "X" => Phase (I → ℝ)

theorem pos : 0 < P := zero_lt_one.trans_le m.est.one

theorem low : 22 ≤ s := (show (22:ℝ) ≤ 32 by norm_num).trans m.lo

theorem min : 20 ≤ s := (show (20:ℝ) ≤ 32 by norm_num).trans m.lo

theorem prev : 22 ≤ s - 1 := by
  rw [le_sub_iff_add_le]
  exact (show (22:ℝ)+1 ≤ 32 by norm_num).trans m.lo

theorem prev_min : 20 ≤ s - 1 := (show (20:ℝ) ≤ 22 by norm_num).trans m.prev

variable [LabelAPI]

theorem post : l.Post c P r := m.est.post m.fit m.per

theorem posts : Ev (v.Post c P r) :=
  filter_all _i => ¡(m.sim.established m.est m.periodic) |>.post ¡(m.fits) m.per

theorem can : l.Can c s T :=
  (m.post.ready.mono (subset_univ _)).can (.inl m.hi)

variable [BenchLAS]

theorem upper : Upper l c P r s v T := by
  have h := m.sim.upper (c := c) m.est (m.fits.mono Fit.erase) m.hi
  have su := subset_univ T
  exact {
    change := {
      bare := h.change.bare
      delay := {
        layout := h.change.delay.layout
        sensor := fun i hi => (h.change.delay.sensor i hi).map
          (.of_forall fun _ g => WS_mono g su)
        sender := fun i hi => (h.change.delay.sender i hi).map
          (.of_forall fun _ g => WS_mono g su) }
      lc := h.change.lc.map (.of_forall fun _ g => WS_mono g su) }
    regular := h.regular.imp fun _ h => h.mono fun g => g.mono su
    medium := fun i _ => h.medium i (.of_forall fun _ => mem_univ _) }

variable [PastAPI]

theorem plan : Plan .base v c r 0 P :=
  { PastAPI.plan m.post m.upper with
    ready := m.posts.mono fun h => h.ready.mono (subset_univ _) }

variable [StateAPI]

/-- A bounded approximate unit-multiplier state cannot disappear in the loss
of a derivative. Apply past shadowing to the constant ancient orbit. -/
theorem restore {x : Hy X}
    (hx : x ≲g[c.state s 0] 1)
    (hweak : x ≺₀g[c.state (s-1) 0] 1)
    (hd : x - v.monoMap c P x ≺₀g[Phase.gauge s] 1) :
    x ≺₀g[c.state s 0] 1 := by
  have agree : Ev (He.Match P v.w v.w) := by
    filter_upwards [m.sim.established m.est m.periodic] with _ h
    have e := h.w_periodic 0
    rw [zero_add] at e
    rw [He.Match, e]
  obtain ⟨M,_,hx⟩ := Shop.state_valid.evValid.bound_one.mp hx
  obtain ⟨y,_,_,hy,last⟩ := PastAPI.shadow
    («W» := univ) (Z := univ) (x := fun _ => x) (F := fun _ => v) (M := M)
    m.post m.low m.hi m.cold (fun _ _ => m.upper)
    (agree.mono fun h _ _ _ => h)
    (fun _ _ => by simpa only [Green.weight, zero_mul, mul_zero, Real.exp_zero, mul_one])
    (fun _ _ _ => ⟨.of_forall (mem_univ _),hd⟩)
  refine last (subset_univ _) (fun i _ => ?_) 0 le_rfl
  rw [← sub_eq_zero]
  apply Shop.state_sep
  refine Shop.state_valid.tendsto_unique
    (Shop.state_valid.tendsto_uf_iff.mpr (hy i (mem_univ _))) ?_
  apply Shop.state_valid.tendsto_uf_iff.mpr
  simpa only [sub_zero]

variable [RunAPI] [ComparisonAPI]

omit [StateAPI] in
theorem close
    {u f : Hy W} (hu : Ev (v.Sol c s T f u))
    {w g : W} (hw : l.Sol c s T g w) (hg : (c.force s T).mem g)
    (hf : f - g ≺₀g[c.force (s-1) T] 1)
    (hx : u.pair 0 - w.pair 0 ≺₀g[c.state (s-1) 0] 1) :
    u - w ≺₀g[Wave (s-1) T] 1 := by
  have hi := (sub_one_lt s).le.trans m.hi
  -- First vary machine, then vary data.
  have a := m.sim.solve_diff m.est m.est.level le_rfl m.fit m.fits m.per m.prev hi
    (sub_le_iff_le_add.mpr m.hi)
    (x := w.pair 0) (by
      rw [sub_add_cancel]
      exact Shop.state_valid.bound_const (hw.pair_mem (left_mem_Icc.mpr m.pos.le)))
    (f := g) (by rw [sub_add_cancel]; exact Shop.force_valid.bound_const hg)
  have b := m.plan.solve m.prev_min (.of_forall (.inl hi)) hx hf
  apply (Wave_valid.evValid.add b a).map
  filter_upwards [hu,m.posts] with _ hu hp _ h
  rw [← Prod.mk_sub_mk, map_sub, sub_add_sub_cancel] at h
  exact Wave_congr h (Span.Icc m.pos) (hu.class_one.sub hw.class_one)
    (fun _ ht => congrArg₂ (· - ·)
      (hp.stationary.ready.eq_solve m.pos aligned_zero (hu.of_le m.min) rfl ht).symm
      (m.post.stationary.ready.eq_solve m.pos aligned_zero (hw.of_le m.min) rfl ht).symm)

/-- The seam condition passes, producing a periodic limit. -/
theorem limit_sol
    {u f : Hy W} (hu : Ev (v.Sol c s univ f u)) (hp : Ev (Function.Periodic u P))
    {x : X} (hx : (c.state s 0).mem x)
    (hxi : u.pair 0 - x ≺₀g[c.state (s-1) 0] 1)
    {g : W} (hg : (c.force s univ).mem g) (hgp : Function.Periodic g P)
    (hf : f - g ≺₀g[c.force (s-1) T] 1) :
    ∃ w : W, l.Sol c s univ g w ∧ Function.Periodic w P ∧ w.pair 0 = x ∧
      u - w ≺₀g[Wave (s-1) univ] 1 := by
  have hg' := Shop.force_mem_mono hg (subset_univ T)
  have hu' := hu.mono fun h => h.mono (subset_univ T)
  let z := l.solve c 0 P (x,g)
  obtain ⟨hz,hzi⟩ := m.can.solve m.pos aligned_zero m.min hx hg'
  have near : u.pair 0 - z.pair P ≺₀g[Phase.gauge (s-1)] 1 := by
    apply (m.close hu' hz hg' hf (by rw [hzi]; exact hxi)).map
    filter_upwards [hu',hp] with _ hu hp _ h
    have hm := right_mem_Icc.mpr m.pos.le
    rw [← show u.pair P = u.pair 0 from zero_add P ▸ pair_periodic hp 0,
      ← hu.class_one.trace_eq hm, ← hz.class_one.trace_eq hm,
      ← map_sub, (hu.class_one.sub hz.class_one).trace_eq hm]
    exact h.pair _ hm
  have fix : z.pair P = x :=
    sub_eq_zero.mp (StateAPI.phase_separated (Phase.gauge_valid.tendsto_unique
      (Phase.gauge_valid.tendsto_uf_iff.mpr near)
      (Phase.gauge_valid.tendsto_uf_iff.mpr (hxi.map (.of_forall fun _ h => h.2)))))
  obtain ⟨w,pw,hw,e⟩ := (m.post.stationary.roundtrip m.can m.min hg hgp).mp
    ⟨hx, by simpa only [hzi] using (m.post.stationary.terminal m.min hz).symm.trans fix⟩
  refine ⟨w,hw,pw,e,(m.close hu' (hw.mono (subset_univ _)) hg' hf
    (by rw [e]; exact hxi)).map ?_⟩
  exact hp.mono fun p _ => wave_period m.pos (p.sub pw)

theorem small
    {f u : Hy W} {a b : Hy (V d)}
    (hu : Ev (B.Solution v c P s f a u b))
    (hf : f ≺₀g[c.force s univ] 1) (ha : a ≺₀g[Gauge.ofNorm] 1)
    (hw : u ≲g[Wave s univ] 1) (hb : b ≲g[Gauge.ofNorm] 1) :
    u ≺₀g[Wave s univ] 1 ∧ b ≺₀g[Gauge.ofNorm] 1 := by
  have hx : u.pair 0 ≲g[c.state s 0] 1 :=
    hw.map (hu.mono fun h _ g => ⟨h.sol.fits _ (mem_univ _), g.pair _ (mem_univ _)⟩)
  -- Compactness at the seam.
  obtain ⟨M,_,hxM⟩ := Shop.state_valid.evValid.bound_one.mp hx
  obtain ⟨x,px,hxi⟩ := (StateAPI.state_compact m.fit.shop m.min (sub_one_lt s) (t := 0) (A := M)).lim
    (u := ultra) (f := fun [UIdx] => u.pair 0) hxM
  have weak := Shop.state_valid.tendsto_uf_iff.mp hxi
  obtain ⟨C,_,hb⟩ := Gauge.ofNorm_valid.evValid.bound_one.mp hb
  obtain ⟨z,hz⟩ := exists_near_of_norm_le (show Ev (‖b‖ ≤ C) from hb)
  have db : b - z ≺₀g[Gauge.ofNorm] 1 :=
    Gauge.ofNorm_valid.evValid.little_one.mpr fun ε he =>
      (hz.mem (Metric.ball_mem_nhds _ he)).mono fun h =>
        (dist_eq_norm _ _).symm.trans_le (Metric.mem_ball.mp h).le
  have df : (f + B.emit b) - B.emit z ≺₀g[c.force s univ] 1 := by
    simpa only [add_sub_assoc, ← map_sub] using
      Shop.force_valid.evValid.add hf (db.of_op_mem m.reg.emit_mem)
  -- The only possible limit is zero.
  obtain ⟨w,sw,pw,xi,dw⟩ := m.limit_sol (hu.mono Solution.sol) (hu.mono Solution.periodic)
    ⟨_,px⟩ weak (m.reg.force z) (m.reg.periodic z) (df.map (.of_forall fun _ g =>
      Shop.force_of_le (Shop.force_mono g (subset_univ _)) (sub_one_lt s).le))
  have da : a - B.read w ≺₀g[Gauge.ofNorm] 1 :=
    (dw.of_op_mem (m.reg.read_mem m.prev_min)).congr (hu.mono fun h => by rw [map_sub,h.read])
  have rw0 : ‖B.read w - 0‖ ≤ 0 :=
    Gauge.ofNorm_valid.tendsto_unique (Gauge.ofNorm_valid.tendsto_uf_iff.mpr da)
      (Gauge.ofNorm_valid.tendsto_uf_iff.mpr (by simpa only [sub_zero]))
  obtain ⟨w0,z0⟩ := m.inj (b := z) ⟨pw, by rwa [zero_add], by simpa using rw0⟩
  have tiny : f + B.emit b ≺₀g[c.force s T] 1 := by
    rw [z0,map_zero] at df
    simp only [sub_zero] at df
    exact df.map (.of_forall fun _ g => Shop.force_mono g (subset_univ _))
  -- The defect is now negligible even at the top. Upgrade using the past.
  have he : Ev (v.Reaches r s) := .of_forall (.inl m.hi)
  have strong : u.pair 0 ≺₀g[c.state s 0] 1 := by
    refine m.restore hx (by simpa only [← xi, w0, pair_zero, sub_zero] using weak)
      ((m.plan.kick m.min he tiny).map ?_)
    filter_upwards [hu,m.posts] with _ hu hp _ g
    rw [sub_eq_iff_eq_add'.mpr (hp.stationary.periodic_match m.min hu.sol hu.periodic).symm]
    exact g.2
  refine ⟨(m.plan.solve m.min he strong tiny).map ?_, by simpa only [z0, sub_zero] using db⟩
  filter_upwards [hu,m.posts] with _ hu hp _ g
  have slab := hu.sol.mono (subset_univ T)
  exact wave_period m.pos hu.periodic (Wave_congr g (Span.Icc m.pos) slab.class_one
    (hp.stationary.ready.eq_solve m.pos aligned_zero (slab.of_le m.min) rfl).symm)

theorem uniform [Green.Dichotomy] : ∃ C : ℝ, Ev (B.Works v c P s C) := by
  obtain ⟨C,hC,cost⟩ := estimate
    (Shop.force_valid.prod Gauge.ofNorm_valid) (Wave_valid.prod Gauge.ofNorm_valid)
    (fun x y => B.Solution v c P s x.1 x.2 y.1 y.2)
    (.of_forall fun _ y h => by
      obtain ⟨A,hA⟩ := h.sol.wave
      exact ⟨⟨max A ‖y.2‖, Wave_valid.mono hA (le_max_left ..), le_max_right ..⟩,h.smul⟩)
    (fun h hx hy =>
      let ⟨hf,ha⟩ := (Shop.force_valid.evValid.prod_iff Gauge.ofNorm_valid.evValid).mp hx
      let ⟨hw,hb⟩ := (Wave_valid.evValid.prod_iff Gauge.ofNorm_valid.evValid).mp hy
      (Wave_valid.evValid.prod_iff Gauge.ofNorm_valid.evValid).mpr (m.small h hf ha hw hb))
  obtain ⟨α,ha,_,cold⟩ := m.sim.persistent m.est m.periodic m.cold
  refine ⟨C,?_⟩
  filter_upwards [cost,cold,m.posts] with _ cost cold hp
  have inj : B.NoKernel v c P s := by
    intro u b h
    have g := cost (0,0) (u,b) h 0 ⟨Shop.force_valid.zero,Gauge.ofNorm_valid.zero⟩
    rw [mul_zero] at g
    exact ⟨funext fun t => congrArg Prod.fst (StateAPI.phase_separated (g.1.pair t (mem_univ t))),
      norm_le_zero_iff.mp g.2⟩
  exact {
    nonneg := hC.le
    noKernel := inj
    spec := recover inj m.reg hp.stationary
      ((hp.ready.mono (subset_univ _)).can (.inl m.hi)) m.min
      (PastAPI.clean hp m.low m.hi cold) (mul_neg_of_neg_of_pos ha m.pos)
    cost := fun {f x u b} h _ hf hx => cost (f,x) (u,b) h _ ⟨hf,hx⟩ }

end Setup

public theorem provide [RunAPI] [LabelAPI] [BenchLAS] [PastAPI] [StateAPI]
    [Green.Dichotomy] [ComparisonAPI] : API where
  persist hn hB href hfit hp hs hr hc hv hvfit hvp :=
    Setup.uniform ⟨hn, hB, href, hfit, hp, hs, hr, hc, hv, hvfit, hvp⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Machine.Border.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border
