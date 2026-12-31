module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Braid.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFrontierAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Assembling the local paths

Exact neighbors of a leaf traverse between inherited choices.
Local joins chain without continuous selection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Braid

set_option autoImplicit false

noncomputable section

section
open Stab.Laser.GlobalK Control Control.Games
open Ultra Cyl Set Filter
open scoped Topology unitInterval FastInstances FastInstances.Normed
open Outward.Exact Front

/-! ## Ordinary choice of vacuum neighbor

This choice is not expected to have any continuity.
We'll just need agreement to negligible error and local joins.
-/

section Selector

/-- Ordinary test to select an exact neighbor (maximize through an order cap). -/
def fit (K : ℝ) (p : ℕ) (G H : Fabric) (n : ℕ) : Prop :=
  Echo p H ∧ Render.grav H = 0 ∧ ∀ j ≤ n,
    (cdGauge j).mem (H - G) ∧ ∀ d : ℝ, d ≤ n → K ^ d * |(cdGauge j).norm (H - G)| < 1

open scoped Classical in
def exactOf (K : ℝ) (p : ℕ) (G : Fabric) : Fabric :=
  let n := Nat.findGreatest (fun n => ∃ H, fit K p G H n) ⌊K⌋₊
  Classical.epsilon fun H => fit K p G H n

theorem fit_exactOf {K : ℝ} {p : ℕ} {G H : Fabric} {n : ℕ}
    (h : fit K p G H n) (hn : n ≤ K) :
    fit K p G (exactOf K p G) n := by
  classical
  let P m := ∃ B, fit K p G B m
  have hp : P n := ⟨_, h⟩
  have hn' := Nat.le_floor hn
  have hl := Nat.le_findGreatest hn' hp
  obtain ⟨he, hv, hf⟩ : fit K p G (exactOf K p G) (Nat.findGreatest P ⌊K⌋₊) :=
    Classical.epsilon_spec (Nat.findGreatest_spec hn' hp)
  refine ⟨he, hv, fun j hj => ?_⟩
  obtain ⟨hm, hb⟩ := hf j (hj.trans hl)
  exact ⟨hm, fun d hd => hb d (hd.trans (Nat.cast_le.mpr hl))⟩

variable {K : Hy ℝ} {p : Hy ℕ} {G H : Hy Fabric}

theorem near_iff (h : Huge 0 K) :
    NearVac K p G H ↔ ∀ n : ℕ, Ev (fit K p G H n) := by
  constructor
  · intro hn n
    unfold fit
    refine ev_and.mpr ⟨hn.echo, ev_and.mpr ⟨hn.vacuum, ?_⟩⟩
    apply (eventually_all_finite (finite_Iic n)).mpr
    intro j _
    obtain ⟨hm, hb⟩ := (Tiny.cdn j).iff.mp (hn.close j)
    have hs := h.strict_poly_iff.mp (Tiny.strict_one hb) n (.const _)
    filter_upwards [hm, hs, h.one_lt] with _ hm hs hp
    rw [abs_one] at hs
    refine ⟨hm, fun d hd => ?_⟩
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp.le hd) (abs_nonneg _)) hs
  · intro h'
    refine ⟨fun j => ?_, (h' 0).mono fun hn => hn.1, (h' 0).mono fun hn => hn.2.1⟩
    refine (Tiny.cdn j).iff.mpr ⟨(h' j).mono fun hn => (hn.2.2 j le_rfl).1,
      .inr (h.strict_poly_iff.mpr fun d hd => ?_)⟩
    obtain ⟨r, hr⟩ := std_zero_iff.mp hd
    obtain ⟨n, hn⟩ := exists_nat_gt (max (j : ℝ) r)
    filter_upwards [hr, h' n] with _ he hf
    rw [he, abs_one]
    exact (hf.2.2 j (Nat.cast_le.mp ((le_max_left _ _).trans hn.le))).2 _
      ((le_max_right _ _).trans hn.le)

theorem select (h : Huge 0 K) (hs : Safe K p G) :
    NearVac K p G (exactOf K p G) := by
  obtain ⟨H, hH⟩ := hs.exists_near
  refine (near_iff h).mpr fun n => ?_
  filter_upwards [(near_iff h).mp hH n, h n (.const _)] with _ hf hn
  exact fit_exactOf hf hn.le

theorem near_change {G' : Hy Fabric} (hn : NearVac K p G H) (hd : CdNegl K (G' - G)) :
    NearVac K p G' H :=
  ⟨hn.close.trans hd.symm, hn.echo, hn.vacuum⟩

end Selector

/-! ## Gain arcs -/

theorem curve_limited {c : I → Gain} (hc : Continuous c) (t : Hy I) : Limited (c t) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (hC t (mem_univ _)))).trans
    (Bound.const C)

theorem curve_local {c : I → Gain} (hc : Continuous c) (q : Budget)
    (t : Hy I) : ∃ U : Hy (Set I), Ev (U ∈ 𝓝 t) ∧
      ∀ s : Hy I, Ev (s ∈ U) → ‖c t - c s‖ ≺[q] 1 := by
  obtain ⟨ε, he, hp⟩ := q.exists_eps
  refine ⟨{s | ‖c t - c s‖ < ε}, ?_, ?_⟩
  · filter_upwards [hp] with _ hp
    exact (continuous_const.sub hc).norm.continuousAt.eventually (gt_mem_nhds (by simpa using hp))
  · intro s hs h
    exact he (h.trans (q.of_bound
      (Bound.of_le (.of_forall (norm_nonneg _)) (hs.mono fun h => le_of_lt h))))

/-- Curve on the quartic circle. The spoke only needs a line segment. -/
def spin (t : I) : Gain
  | false => (1 - t.val) ^ (1 / 4 : ℝ)
  | true => t.val ^ (1 / 4 : ℝ)

theorem spin_cont : Continuous spin := by
  refine continuous_pi fun b => ?_
  cases b
  · exact (continuous_const.sub continuous_subtype_val).rpow_const fun _ => .inr (by norm_num)
  · exact continuous_subtype_val.rpow_const fun _ => .inr (by norm_num)

theorem spin_zero : spin 0 = Gain.tip false := by
  funext b; cases b <;> simp [spin, Gain.tip]

theorem spin_one : spin 1 = Gain.tip true := by
  funext b; cases b <;> simp [spin, Gain.tip]

theorem spin_four (t : I) : spin t false ^ 4 + spin t true ^ 4 = 1 := by
  rw [spin, spin, ← Real.rpow_mul_natCast (sub_nonneg.mpr t.property.2),
    ← Real.rpow_mul_natCast t.property.1]
  norm_num

/-! ## Environment and vertices -/

/-- A common print and passage rule for vertex stations and all connectors. -/
structure Loom where
  forecast : Gate.Model
  press : Gate.Press
  printed : Gate.Printed forecast press
  enabled : Beacon.Enabled forecast

abbrev Near (w : Theater) (G H : Hy Fabric) : Prop :=
  NearVac w.site.K w.site.ticks G H

theorem Near.inherit {w v : Theater} {b : Bool} {G H : Hy Fabric}
    (hn : Near v G H) (h : w.Inherits v b) :
    Near w G H :=
  ⟨hn.close.of_poly_le h.poly.le, by
    filter_upwards [hn.echo, h.ticks] with _ he hd using he.of_dvd hd, hn.vacuum⟩

namespace Loom
open SmoothBranching.Extensions

variable (L : Loom)

/-- Selected exact metric at an ordinary vertex. -/
def stop (b : Bool) (s : Settle) : Fabric :=
  exactOf s.site.K s.site.ticks (L.press s b)

theorem stop_near {w : Theater} (hw : w.Full) (b : Bool) :
    Near w (L.press w.settle b) (L.stop b w.settle) :=
  select w.scale.huge (L.enabled.passage _ _ _ hw (limited_const _)
    (L.printed.vertex w hw.online b)).1

theorem stop_demo {w : Theater} (hw : w.Full) (b : Bool) :
    Beacon.Demonstrates w (Gain.tip b) (L.stop b w.settle) :=
  (L.enabled.passage _ _ _ hw (limited_const _) (L.printed.vertex w hw.online b)).2
    _ (L.stop_near hw b)

/-! ## Continuity through local joins -/

theorem nhds_transfer {α : Type} [TopologicalSpace α] {P : Hy (α → Prop)}
    {a : Hy α} {U : Hy (Set α)} (hU : Ev (U ∈ 𝓝 a))
    (h : ∀ b : Hy α, Ev (b ∈ U) → Ev (P b)) : Ev (∀ᶠ b in 𝓝 a, P b) := by
  have he : Ev (∀ b ∈ U, P b) :=
    ev_forall.mpr fun b => ev_imp.mpr (h b)
  filter_upwards [hU, he] with _ hu he
  filter_upwards [hu] using he

/--
Traverse an interval of WKB candidates, continuous to negligible error.
At each point all exact neighbors satisfy `Q` and can be joined through
such neighbors. Hence the two endpoints agree up to path connectivity
through `Q` stations. `R` is any internal transitive relation capturing
such connectivity.
-/
theorem connect {w : Theater} (hw : w.Full)
    {g : Hy (Gain → Fabric)} (hg : Gate.Leaf L.forecast w g)
    {c : I → Gain} (hc : Continuous c) (m : ℕ)
    (Q : Hy (Fabric → Prop)) (R : Hy (Fabric → Fabric → Prop))
    (htr : Ev (∀ x y z, R x y → R y z → R x z))
    (hpath : Ev (∀ f : I → Fabric, (∀ t, Q (f t)) →
      (∀ t, (cdGauge m).Tendsto f (𝓝 t) (f t)) → R (f 0) (f 1)))
    (cert : ∀ (t : Hy I) (x : Hy Fabric), Beacon.Demonstrates w (c t) x → Ev (Q x))
    {a b : Hy Fabric} (ha : Near w (g (c 0)) a) (hb : Near w (g (c 1)) b) :
    Ev (R a b) := by
  have hlim := curve_limited hc
  have hs (t : Hy I) := L.enabled.passage _ _ _ hw (hlim t) (hg.forecast (hlim t))

  -- Any pair of exact neighbors at one gain is related.
  have relate (t : Hy I) {x y : Hy Fabric} (hx : Near w (g (c t)) x)
      (hy : Near w (g (c t)) y) : Ev (R x y) := by
    obtain ⟨f, he, hq, hc⟩ := (hs t).1.join _ _ hx hy
    have h : Ev (∀ s, Q (f s)) := ev_forall.mpr fun s => cert t _ ((hs t).2 _ (hq s))
    filter_upwards [hpath, he, h, hc m] with _ hp he h hc
    rw [← he.1, ← he.2]
    exact hp f h hc

  -- The selection is internal but need not be continuous. It suffices
  -- that on internal neighborhoods it stays a neighbor.
  let v : Hy (I → Fabric) := fun t => exactOf w.site.K w.site.ticks (g (c t))
  have hv (t : Hy I) : Near w (g (c t)) (v t) := select w.scale.huge (hs t).1
  have hl : Ev (∀ t, ∀ᶠ s in 𝓝 t, R (v t) (v s) ∧ R (v s) (v t)) := by
    refine ev_forall.mpr fun t => ?_
    obtain ⟨U, hU, hl⟩ := curve_local hc w.scale.poly t
    refine nhds_transfer hU fun s hmem => ?_
    have hv' := near_change (hv s) (hg.micro (hlim t) (hlim s) (hl s hmem))
    exact ev_and.mpr ⟨relate t (hv t) hv', relate t hv' (hv t)⟩
  filter_upwards [hl, htr, relate 0 ha (hv _), relate 1 (hv _) hb] with _ hl ht ha hb
  have hall := PreconnectedSpace.induction₂' (fun t s => R (v t) (v s)) hl
    ⟨fun _ _ _ => ht _ _ _⟩
  exact ht _ _ _ (ht _ _ _ ha (hall 0 1)) hb

/-! ## Spoke at a vertex -/

variable {w : Theater}

/-- Join an emitting-knee candidate to the raw station through exact
vacuum stations. No gap/eigenvalue tests are needed on this spoke. -/
theorem spoke (hw : w.Full) (b : Bool) (m : ℕ) :
    Ev (RootPath m w.site.ticks (L.stop b w.settle) w.anchor.exact) := by
  obtain ⟨g, hg, ht⟩ := L.printed.leaf w hw.online
  let c : I → Gain := fun t => (1 - t.val) • Gain.tip b
  have hc : Continuous c :=
    (continuous_const.sub continuous_subtype_val).smul continuous_const
  refine L.connect hw hg hc m (Clean m w.site.ticks) (RootPath m w.site.ticks) ?_ ?_
    (fun _ _ hd => hd.clean m) ?_ ?_
  · exact .of_forall fun _ _ _ => RootPath.trans
  · exact .of_forall fun f h h' => ⟨f, rfl, rfl, h, h'⟩
  · rw [show c 0 = Gain.tip b by simp [c]]
    exact near_change (L.stop_near hw b) (ht b)
  · rw [show c 1 = 0 by simp [c]]
    have d := hw.online.cert
    exact ⟨d.base_negl.symm.trans hg.zero.symm, d.echo_exact, d.vac_exact⟩

/-! ## Connections along an edge -/

theorem join_fixed {T : V 4 → V 4} {p m : ℕ} {β : ℝ} (ht : IsCd m T)
    (f : I → Fabric) (h : ∀ t, Glows m p ⟨f t, T, β⟩)
    (hc : ∀ t, (cdGauge m).Tendsto f (𝓝 t) (f t)) :
    Lantern.Join m p ⟨f 0, T, β⟩ ⟨f 1, T, β⟩ :=
  ⟨fun t => ⟨f t, T, β⟩, rfl, rfl, ⟨
    fun t => of_cdGauge_tendsto (h t).clean.cd (hc t),
    fun _ _ hx => (ht.contDiffAt hx).tendsCAt, continuous_const⟩, h⟩

theorem tilt (hw : w.Full) (m : ℕ) : Ev (IsCd m w.site.T) :=
  hw.online.cert.cd_d.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)

variable {u v : Theater} {p : Hy ℕ} {α β : Hy ℝ}

/-- The central connection fixes the mixed damping and the second rate. -/
theorem center (hw : Linked w p α β) (hu : u.Full) (hv : v.Full)
    (ha : w.Inherits u false) (hb : w.Inherits v true) (m : ℕ) :
    Ev (Lantern.Join m p
      ⟨L.stop false u.settle, w.site.T, β⟩ ⟨L.stop true v.settle, w.site.T, β⟩) := by
  obtain ⟨g, hg, h⟩ := L.printed.edge w hw.full.online (fun b => if b then v else u)
    (by rintro (_ | _); exact hu.online; exact hv.online)
    (by rintro (_ | _); exact ha; exact hb)
  refine L.connect hw.full hg spin_cont m
    (fun x => Glows m w.site.ticks ⟨x, w.site.T, β⟩)
    (fun x y => Lantern.Join m p ⟨x, w.site.T, β⟩ ⟨y, w.site.T, β⟩) ?_ ?_ ?_ ?_ ?_
  · exact .of_forall fun _ _ _ => Lantern.Join.trans
  · filter_upwards [tilt hw.full m, hw.ticks] with _ ht he
    rw [← he]
    exact join_fixed ht
  · exact fun t _ d => d.glows β (hw.circle _ β (.of_forall (spin_four t))
      (.of_forall right_mem_uIcc)) m
  · rw [spin_zero]
    exact near_change ((L.stop_near hu false).inherit ha) (h false)
  · rw [spin_one]
    exact near_change ((L.stop_near hv true).inherit hb) (h true)

def lerp {E : Type*} [Add E] [SMul ℝ E] (x y : E) (t : I) : E :=
  (1 - t.val) • x + t.val • y

theorem join_lerp {m p : ℕ} {g : Fabric} {T S : V 4 → V 4} {δ γ : ℝ}
    (ht : IsCd m T) (hs : IsCd m S)
    (h : ∀ t, Glows m p ⟨g, lerp T S t, lerp δ γ t⟩) :
    Lantern.Join m p ⟨g, T, δ⟩ ⟨g, S, γ⟩ := by
  refine ⟨fun t => ⟨g, lerp T S t, lerp δ γ t⟩, by simp [lerp], by simp [lerp],
    ⟨?_, ?_, ?_⟩, h⟩
  · exact fun t _ hx => ((h t).clean.cd.contDiffAt hx).tendsCAt
  · intro t x hx
    have tc := continuous_subtype_val.tendsto t
    exact ((tendsCAt_const (tendsto_const_nhds.sub tc)).smul
      (ht.contDiffAt hx).tendsCAt).add
        ((tendsCAt_const tc).smul (hs.contDiffAt hx).tendsCAt)
  · exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)

/-- Side connection keeping the vertex metric and sliding damping and rate. -/
theorem side (hw : w.Full) (hv : v.Full) {b : Bool} (hs : Side w v b p α β)
    {δ : Hy ℝ} (hd : Ev (δ ∈ uIcc α β)) (m : ℕ) :
    Ev (Lantern.Join m p
      ⟨L.stop b v.settle, v.site.T, δ⟩ ⟨L.stop b v.settle, w.site.T, β⟩) := by
  suffices Ev (∀ t, Glows m p
      ⟨L.stop b v.settle, lerp v.site.T w.site.T t, lerp δ β t⟩) by
    filter_upwards [tilt hv m, tilt hw m, this] with _ ht hs h using join_lerp ht hs h
  refine ev_forall.mpr fun t => ?_
  obtain ⟨z, hz, hi, hdamp⟩ := hs.slide t
  obtain ⟨g, hg, hc⟩ := L.printed.single z v b hz.full.online hv.online hi
  have demo := (L.enabled.passage _ _ _ hz.full (limited_const _) hg).2 _
    (near_change ((L.stop_near hv b).inherit hi) hc)
  have spun : (Gain.tip b false) ^ 4 + (Gain.tip b true) ^ 4 = 1 := by
    cases b <;> simp [Gain.tip]
  have he : Ev (lerp δ β t ∈ uIcc α β) := hd.mono fun hd =>
    convex_uIcc _ _ hd right_mem_uIcc (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)
  filter_upwards [hz.ticks, hdamp, demo.glows _ (hz.circle _ _ (.of_forall spun) he) m]
    with _ hp hT h
  rw [hp, hT] at h
  exact h

def lamp (b : Bool) (s : Settle) (γ : ℝ) : Lantern :=
  ⟨L.stop b s, s.site.T, γ⟩

/-- Transfer between the actual vertex lanterns via linked stations. -/
theorem cross (hw : Linked w p α β) {s t : Hy Settle}
    (hu : Vertex u false s) (hv : Vertex v true t)
    (ha : Side w u false p α β) (hb : Side w v true p α β) (m : ℕ) :
    Ev (Lantern.Join m p (L.lamp false s α) (L.lamp true t β)) := by
  filter_upwards [hu.settle, hv.settle,
      L.side hw.full hu.full ha (.of_forall left_mem_uIcc) m,
      L.center hw hu.full hv.full ha.inherits hb.inherits m,
      L.side hw.full hv.full hb (.of_forall right_mem_uIcc) m]
    with _ hs ht hl hc hr
  rw [← hs, ← ht]
  exact hl.trans (hc.trans hr.symm)

/-! ## The braid -/

/-- Vertex candidates for all ordinary parameters. Only tested in `Lantern.Window`. -/
def candidate (f : Front) (b : Bool) (n : ℕ) (x : I) (K : ℝ) : Lantern :=
  L.lamp b (f.dot b n x K) (f.rate n x)

variable {a : Road} {f : Front}

include L in
theorem braided (hf : f.Ready a) :
    Braided f.schedule.ticks (fun n => a.raw n 1) := by
  refine ⟨L.candidate f false, .of_forall fun m n x K hw => ?_⟩
  unfold Shows
  refine ev_and.mpr ⟨?_, ?_⟩
  · -- Local joins via a common hub.
    obtain ⟨U, hU, edge⟩ := hf.edge n x K hw
    have hub : Ev (∀ᶠ z in 𝓝 (x,K), Lantern.Join m (f.schedule.ticks n)
        (L.candidate f false n z.1 z.2) (L.candidate f true n x K)) := by
      refine nhds_transfer hU fun z hz => ?_
      obtain ⟨_, _, _, hu, hv, hl, ha, hb⟩ := edge z.1 z.2 hz
      exact L.cross hl hu hv ha hb m
    exact hub.mono fun hs => hs.mono fun _ he => hs.self_of_nhds.trans he.symm
  · -- Knee duties: rate adjustment, rise, spoke.
    obtain ⟨w, vtx, hp, he, jump⟩ := hf.knee n K hw
    have rise := (L.stop_demo vtx.full false).rise _ _
      (jump _ (.of_forall (by simp [Gain.tip]))) m
    filter_upwards [hp, he, vtx.settle, rise, L.spoke vtx.full false m]
      with _ hp he hs hr hspoke
    intro hx
    rw [hx, candidate, candidate, ← hf.joined, ← hs, ← hp, ← he]
    exact ⟨rfl, hr, hspoke⟩

end Loom

public theorem api [FrontierAPI] [Gate.API] [Beacon.API] : API where
  insert := by
    obtain ⟨p, hp⟩ := Gate.API.ability
    let L : Loom := ⟨Forecast, p, hp, Beacon.API.enabled⟩
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 FrontierAPI.front
    refine ⟨k₀, fun k hk r hr => ?_⟩
    obtain ⟨f, hd, hf⟩ := hk₀ k hk r hr
    exact ⟨_, hd, L.braided hf⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Braid.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Braid
