module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacBenchLAS
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway.EntryProof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Guard stability and linear inversion in E

Damping, frequency growth and the studio conditions persist already
under C¹ perturbation. At higher regularity we also have persistence of
stability (exclusion of homogeneous past solutions), via the linear
stability toolkit at the *low* level 32. Together this means the guard
persists.

We also show how to solve a linear inhomogeneous problem with a source
on E. We work with periodic representatives which are controlled in
high norms, but the given source need not itself be periodic in any
variable; we first pass to auxiliary representatives to get spatial
periodicity. Conversely, for uniqueness, we use time periodicity *of the
coefficients*, not the solution, to apply past stability on a cofinal
family of past intervals.

At the end we also give the Reactor assembly with the linear stability
toolkit (`Reactor.makeSupply`, `Reactor.makeAPI`, `Reactor.makeAperture`).

For the main topic the result is `Extension.Stability`. `Shield` packages the studio,
regularity and periodicities, guard and a suitable clipping threshold.
Also here:

* change of representatives (`Same`);
* spatial saturation (`roll`) and pullback estimate (`pull_bd`);
* editing profiles (e.g. `bind` is used for a change from a field on a
  chamber with zero inner collar, to a field on the torus with zero inflow);
* solving a linear problem in clipped form (`Shield.fix`).

-/

set_option autoImplicit false

@[expose] public section
noncomputable section
section
namespace Archway
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Gear SmoothBranching.Gear Branching.Ultra SmoothBranching.Ultra Reactor
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped FastGround

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "Xi" => Slots ℝ

attribute [local irreducible] Nat.sub

variable {θ : Turf} {P r : ℝ} {γ k : ℕ} {e : Setup} {ξ : Xi} {u : U}

/-! ## First-jet proximity as a classical limit -/

section
variable {F : Type} [NormedAddCommGroup F]

theorem feel_tends {f : Ground F} {v : Hy (Ground F)}
    (c : Continuous f.uncurry) (h : Feeling f v univ) (z) :
    Tendsto (fun p => (@v p.1).uncurry p.2) (uf ×ˢ 𝓝 z) (𝓝 (f.uncurry z)) := by
  refine ((c.tendsto z).comp tendsto_snd).congr_dist (Metric.tendsto_nhds.mpr fun ε e => ?_)
  have a : Ev (∀ y, ‖v.uncurry y - f.uncurry y‖ < ε) := ev_forall.mpr fun y =>
    (inf_small.mp (Budget.little_base.mpr
      (h (y 0) (sp y) (.of_forall (mem_univ _))))).ev (eventually_lt_nhds e)
  filter_upwards [tendsto_fst.eventually a] with p hp
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  exact hp _

variable [NormedSpace ℝ F]

private theorem tends_deriv {ι : Type} {l : Filter ι} {f : ι → V 4 → F}
    {g : V 4 → F} {y : ι → V 4} {z}
    (h : Tendsto (fun i => grad (f i) (y i)) l (𝓝 (grad g z))) :
    Tendsto (fun i => fderiv ℝ (f i) (y i)) l (𝓝 (fderiv ℝ g z)) := by
  have a := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp h j)
  rw [Finset.sum_const_zero] at a
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
    (fun _ => norm_nonneg _) (fun _ => norm_clm_le_sum _) a)

theorem feel_first {f : Ground F} {v : Hy (Ground F)}
    (c : f.Class 2 univ) (d : Ev (v.Class 2 univ))
    (h : Feeling f.j1 v.j1 univ) (z) :
    TendsCAt 1 uf (fun i => (@v i).uncurry) f.uncurry z := by
  have a := feel_tends (ct (c.j1 (k := 1))) h z
  simp_rw [uncurry_j1,WJ.j1,nhds_prod_eq] at a
  have b (y) : ContDiffAt ℝ 2 f.uncurry y := c.at (mem_univ _)
  have e : ∀ᶠ p in uf ×ˢ 𝓝 z, ContDiffAt ℝ 2 (@v p.1).uncurry p.2 :=
    (tendsto_fst.eventually d).mono fun _ h => h.at (mem_univ _)
  exact TendsCAt.succ (N := 0) (a.fst :)
    (e.mono fun _ h => h.differentiableAt (by decide))
    (.of_forall fun y => (b y).differentiableAt (by decide))
    (.zero (tends_deriv (a.snd :))
      (e.mono fun _ h => h.continuousAt_fderiv (by decide))
      (.of_forall fun y => (b y).continuousAt_fderiv (by decide)))

end

theorem met_period (h : Function.Periodic u P) :
    Function.Periodic (met u) (tx P 0) := by
  intro z
  change Reduced.decode (u (z 0 + P) (sp (z + tx P 0))) = _
  rw [h, sp_add, sp_tx, add_zero]
  rfl

theorem met_regular (h : u.Class 2 univ) {z} (hz : Reduced.Good (u.uncurry z)) :
    Bichar.Regular (met u) z :=
  ⟨Reduced.decode_cd (h.at (mem_univ _)),
    (((ct h).tendsto z).eventually (Reduced.isOpen_good.eventually_mem hz)).mono fun _ =>
      (Reduced.sliced_decode _).mpr⟩

theorem feel_zephyr [ZephyrAPI] {ν σ K}
    (a : Zephyr P ν (met u) K) (c : u.Class 2 univ) {v : Hy U}
    (d : Ev (v.Class 2 univ)) (p : Ev (Function.Periodic v P))
    (h : Feeling u.j1 v.j1 univ) (hs : 0 < σ) (hl : ν < σ) :
    Ev (Zephyr P σ (met v) K) := by
  have t (z) : TendsCAt 1 uf (fun i => met (@v i)) (met u) z :=
    (feel_first c d h z).post (Reduced.decode_cd contDiffAt_id)
  let A := {z | Reduced.Good (u.uncurry z)}
  have sub : sp ⁻¹' K ⊆ A := fun z hz =>
    (Reduced.sliced_decode _).mp (a.reg z hz).sliced_near.self_of_nhds
  refine a.persists sub ⟨Reduced.isOpen_good.preimage (ct c), fun _ => met_regular c,
    ?_, fun z _ => (t z).of_le (by decide)⟩ (fun z _ => t z)
    (p.mono fun h => met_period h) hs hl
  intro z hz
  filter_upwards [tendsto_fst.eventually d,
    (feel_first c d h z).tendsto.eventually (Reduced.isOpen_good.eventually_mem hz)]
    with i hd hg
  exact met_regular hd hg

/-! ## Put close fields at endpoints of an infinitesimal edge -/

theorem iso_feel {F : Type} [NormedAddCommGroup F] {f : Ground F}
    {v : Hy (Ground F)} (h : v - f ≺₀g[Iso k univ] 1) {K} :
    Feeling f v K :=
  fun t x _ => Budget.little_base.mp (gbound_ofNorm_iff.mp
    (h.map (.of_forall fun _ h => Iso_eval h (mem_univ t) x)))

theorem rig_edge {s : Scene} {s' : Hy Scene} {j}
    (h : Shape k s) (p : s.Periodic P) (r : s.Resemble k s') (le : j+1 ≤ k) :
    ∀ᶠ a : Edge in atTop, Rig a.box j s.setup (tip s s') := by
  filter_upwards [Edge.eventually (x := (tip s s').sheet) (p := Score k)
    Score_valid (Score_valid.bound_const (h.score p) :) r.sheet] with a ha
  refine rig a.dim ?_ ?_ ha le
  · exact a.all_iff.mpr ⟨.of_forall (.refl _), r.keys⟩
  · exact a.all_iff.mpr ⟨.of_forall h, r.shape⟩

variable {v : Hy U}

theorem touch_edge [Wiring.API] (hu : (Iso 1 univ).mem u)
    (c : u.Class 2 univ) (d : Ev (v.Class 2 univ))
    (h : v - u ≺₀g[Iso 1 univ] 1) :
    ∀ᶠ a : Edge in atTop, Wiring.Touch .base a.box {z | z 0 ∈ univ} (tip u v) 1 := by
  filter_upwards [Edge.eventually (x := tip u v) Iso_valid
    (Iso_valid.bound_const hu :) h] with a ha
  exact Wiring.touch_of_iso ha (a.all_iff.mpr
    ⟨.of_forall (c.of_le (by decide)),d.mono fun h => h.of_le (by decide)⟩)
      (.of_forall .univ)

theorem touch_feel {a : Edge}
    (t : Wiring.Touch .base a.box {z | z 0 ∈ univ} (tip u v) 1) {K} :
    Feeling u.j1 v.j1 K := by
  intro q x _
  have b := a.diff Gauge.ofNorm_valid (t.jet (tx q x) (.of_forall (mem_univ _)))
  apply Budget.little_base.mp
  simpa only [uncurry_tx] using show ‖v.j1.uncurry (tx q x) - u.j1.uncurry (tx q x)‖
    ≺₀[Budget.base] 1 from (gbound_ofNorm_iff.mp b :)

theorem env_tiny [Wiring.API] [ClipAPI] {s : Scene} {s' : Hy Scene} {a : Edge}
    (r : Rig a.box k s.setup (tip s s'))
    (t : Wiring.Touch .base a.box {z | z 0 ∈ univ} (tip u v) 1)
    (m : MatchClip γ s u) (m' : Ev (MatchClip γ s' v)) :
    s'.env v - s.env u ≺₀g[Iso k univ] 1 := by
  have b : (clip γ).env s' v - (clip γ).env s u ≺₀g[Iso k univ] 1 :=
    (a.diff Iso_valid (r.env_box γ t) :)
  exact b.congr (m'.mono fun h => congrArg₂ _ h.env m.env)

/-! ## Expansion setup -/

theorem expand_sheet {e₁ e₂ : Hy Setup} {ξ₁ ξ₂ : Hy Xi} {δ}
    {R : Hy ℝ → Hy ℝ → Prop} {B} [GRel R B]
    (h : GBound R (Setup.iso k) (e₁.wires - e₂.wires) δ)
    (x : GBound R slotsGauge (ξ₁ - ξ₂) δ) :
    GBound R (Score k) ((e₁.expand ξ₁).sheet - (e₂.expand ξ₂).sheet) δ := by
  have b : GBound R ((Setup.iso k).prod slotsGauge) (e₁.wires - e₂.wires, ξ₁ - ξ₂) δ :=
    (EvValid.prod_iff (.of_forall Setup.iso_valid) Wiring.slots_ev).mpr ⟨h,x⟩
  apply b.map (.of_forall ?_)
  intro _ r hr
  have r0 := Setup.iso_valid.nonneg hr.1
  refine ⟨hr.1, ?_, ?_, hr.2⟩
  · change Iso _ univ ((Paint.basic 1).wires - (Paint.basic 1).wires) _
    rw [sub_self]
    exact Iso_valid.mono Iso_valid.zero r0
  · change Gauge.pi _ ((Paint.basic 1).bias - (Paint.basic 1).bias) _
    rw [sub_self]
    have val := Gauge.pi_valid fun _ : ℤ => Gauge.ofNorm_valid (E := ℝ)
    exact val.mono val.zero r0

structure Nearby (P : ℝ) (k : ℕ) (e : Setup) (ξ : Xi) (e' : Hy Setup) (ξ' : Hy Xi) :
    Prop where
  keys : Ev (e.Keys e')
  right : Ev (e'.RightE k P)
  valid : Ev (e'.Valid P ξ')
  wires : e'.wires - e.wires ≺₀g[Setup.iso k] 1
  xi : ξ' - ξ ≺₀g[slotsGauge] 1

variable {e' : Hy Setup} {ξ' : Hy Xi}

theorem Nearby.like (n : Nearby P k e ξ e' ξ') :
    (e.expand ξ).Resemble k (e'.expand ξ') :=
  ⟨n.right.mono (fun h => h.shape _), n.keys, expand_sheet n.wires n.xi⟩

theorem Nearby.down (n : Nearby P k e ξ e' ξ') {j} (le : j ≤ k) :
    Nearby P j e ξ e' ξ' :=
  ⟨n.keys, n.right.mono (fun h => h.of_le (by exact_mod_cast le)), n.valid,
   n.wires.map (.of_forall fun _ h => Setup.iso_of_le h le), n.xi⟩

theorem nearby_fixed (r : e.RightE k P) (valid : Ev (e.Valid P ξ'))
    (h : ξ' - ξ ≺₀g[slotsGauge] 1) : Nearby P k e ξ e ξ' :=
  ⟨.of_forall (.refl _), .of_forall r, valid, by
    simp only [sub_self]
    exact EvValid.zero (.of_forall Setup.iso_valid), h⟩

/-- The geometric data from a guard. -/
structure Fair (θ : Turf) (r P : ℝ) (e : Setup) (ξ : Xi) (u : U) : Prop where
  damped : (e.expand ξ).Damped P u (ke r)
  zephyr : ∃ ν < (1.001 : ℝ) / θ.S, Zephyr P ν (met u) (ke r)

theorem fair (h : Guard θ e ξ r u P) : Fair θ r P e ξ u := ⟨h.damped,h.zephyr⟩

namespace East

variable (e₀ : East γ r P e ξ u k)
include e₀

theorem periodicScene : (e.expand ξ).Periodic P :=
  e₀.studio.setup.periodic.expand e₀.studio.valid

theorem iso1 : (Iso 1 univ).mem u :=
  e₀.iso.imp fun _ h => Iso_of_le h (le_trans (by decide) e₀.level)

theorem season : Season (e.expand ξ) P u (ke r) :=
  ⟨e₀.shape.of_le (by exact_mod_cast le_trans (show 2 ≤ 20 by decide) e₀.level),
    e₀.periodicScene, e₀.cd, e₀.periodic, isCompact_ke _⟩

variable [ThermostatAPI]

theorem geometry (n : Nearby P k e ξ e' ξ') (f : Feeling u v (ke r)) :
    Ev (StudioE e' ξ' r v k P ∧ Ready γ (ke r) v) :=
  (e₀.studio.persistE (ct e₀.cd) e₀.periodic f n.right n.valid).and
    (ThermostatAPI.ready (isCompact_ke _) (ct e₀.cd) e₀.pos e₀.periodic e₀.ready f)

variable [ClipAPI] [Wiring.API] [ZephyrAPI]

/-- Geometric persistence under C¹ perturbation. -/
theorem weather (f : Fair θ r P e ξ u) (s : 0 < θ.S) (n : Nearby P k e ξ e' ξ')
    (d : Ev (v.Class 2 univ)) (p : Ev (Function.Periodic v P))
    (t : v - u ≺₀g[Iso 1 univ] 1) :
    Ev (StudioE e' ξ' r v k P ∧ Ready γ (ke r) v ∧ Fair θ r P e' ξ' v) := by
  obtain ⟨a,touch,rig⟩ := ((touch_edge e₀.iso1 e₀.cd d t).and
    (rig_edge e₀.shape e₀.periodicScene n.like (le_trans (by decide : 1+1 ≤ 20) e₀.level))).exists
  have g := e₀.geometry n (iso_feel t)
  have tiny := env_tiny rig touch e₀.core.matchClip
    (g.mono fun h => (Archway.core h.1 h.2).matchClip)
  have damp := e₀.season.damped f.damped (iso_feel tiny) (iso_feel t) (.inl (touch_feel touch))
  obtain ⟨ν,hν,z⟩ := f.zephyr
  obtain ⟨σ,hσ,le⟩ := exists_between (max_lt (show 0 < (1.001:ℝ)/θ.S by positivity) hν)
  have zeph := feel_zephyr z e₀.cd d p (touch_feel touch)
    (max_lt_iff.mp hσ).1 (max_lt_iff.mp hσ).2
  filter_upwards [g,damp,zeph] with i hg hd hz
  exact ⟨hg.1,hg.2,hd,_,le,hz⟩

end East

/-! ## Stability is open -/

theorem stay [LabelAPI] [ClipAPI] [RunAPI] [StabilityAPI] [GridAPI] [BenchLAS]
    {h : Cell} {x : Hy Cell}
    (w : Hub γ P h k) (top : Reactor.Top k)
    (st : Stable γ h 32) (cold : Reactor.Cold γ P h 32)
    (c : Calm P h k x) (hub : Ev (Hub γ P x k)) :
    Ev (Stable γ x 32) := by
  have lo : (22:ℝ) ≤ (32:ℕ) := by norm_num
  have lo' := le_trans (by norm_num : (20:ℝ) ≤ 22) lo
  have gap : (↑(32:ℕ):ℝ) ≤ reg k + 1 := by unfold reg; push_cast; rail [top.high]
  have est := w.established top
  have post := est.post (w.fit top) w.period.shop
  have zero := (post.zero_iff lo' gap).mpr ((stable_iff post.ready).mp st)
  have sim : (machine γ h).Similar (reg k) (machine γ x) :=
    (w.label top.label).similar γ top.threshold top.room c.resemble c.u c.per
  have ready : Ev ((machine γ x).Ready x.shop (reg k) univ) :=
    hub.mono fun a => (a.regular top).elim fun _ h => h.ready
  have fit : Ev ((machine γ x).Fit h.shop.erase) := by
    filter_upwards [hub, c.bend.erase] with i a e
    rw [← e]
    exact (a.fit top).erase
  obtain ⟨_,lt,_,gr⟩ := StabilityAPI.high post lo gap cold zero
    (sim.upper est fit gap) (bend_iff.mp c.bend) ready
  filter_upwards [ready,gr] with i hr g
  exact (stable_iff hr).mpr (g.noTrail lt lo' le_rfl (subset_univ _))

abbrev chamber (r : ℝ) (e : Setup) (ξ : Xi) (u : U) : Cell :=
  ⟨shopE r,e.expand ξ,u⟩

theorem rim : Rim 0.130 := by rail []

theorem East.guard [ClipAPI] (h : East γ r P e ξ u k) (f : Fair θ r P e ξ u)
    (st : Stable γ (chamber r e ξ u) 32) : Guard θ e ξ r u P where
  damped := f.damped
  zephyr := f.zephyr
  zero w hw cd fits eqn := by
    have c : Clear 0.130 w (Iic 0) :=
      clear_of_safe cd (by rail []) fun t ht => (fits t ht).1.2
    have c' : Clear 0.123 w (Iic 0) := fun t ht x hx => c t ht x (by rail [hx])
    apply st w _ cd fits ((h.zero_iff (screen_of_wave past_span hw cd) c').mpr eqn)
    norm_num
    exact hw

theorem iso_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ground F} {z : Hy (Ground F)} (h : (Iso k univ).mem f)
    (t : z - f ≺₀g[Iso k univ] 1) :
    Ev ((Iso k univ).mem z) :=
  t.mem.mono fun g => by simpa only [sub_add_cancel] using Iso_valid.add_mem g h

theorem East.calm [PanelAPI] (_h : East γ r P e ξ u k) (n : Nearby P k e ξ e' ξ')
    (p : Ev (v.Per univ)) (t : v - u ≺₀g[Iso k univ] 1) :
    Calm P (chamber r e ξ u) k (chamber r e' ξ' v) :=
  ⟨bend_iff.mpr ((Radius.good r rim).halo (fun _ => rfl)),
   n.like.shape,n.keys,p,n.like.sheet,t⟩

abbrev Range (θ : Turf) (k : ℕ) := 600000 ≤ k ∧ 200 * k ≤ 199 * θ.S

structure Shield (γ : ℕ) (θ : Turf) (r P : ℝ) (e : Setup) (ξ : Xi) (u : U) (k : ℕ) :
    Prop extends East γ r P e ξ u k where
  guard : Guard θ e ξ r u P
  range : Range θ k

theorem shield [ClipAPI] (rge : Range θ k) (h : Extension.Safe θ r P k e ξ u) :
    ∀ᶠ γ in atTop, Shield γ θ r P e ξ u k := by
  filter_upwards [ClipAPI.eventually_ready (isCompact_ke _)
    (ct (iso_cd h.iso (le_trans (by decide : 2+1 ≤ 600000) rge.1)))
    h.studio.setup.periodic.pos h.periodic h.studio.good] with _ ready
  exact ⟨⟨h.studio,ready,le_trans (by decide) rge.1,h.iso,h.per,h.periodic⟩,h.guard,rge⟩

namespace Shield

variable (h : Shield γ θ r P e ξ u k)
include h

theorem top : Reactor.Top k := le_trans (by decide) h.range.1

theorem safe : Extension.Safe θ r P k e ξ u :=
  ⟨h.studio,h.guard,h.iso,h.per,h.periodic⟩

theorem one : 1 ≤ P := East.one h.guard

theorem working [Entry] : Working γ P (chamber r e ξ u) k :=
  Entry.east h.range.1 h.range.2 h.studio h.guard h.iso h.per h.periodic h.ready rim

variable [ClipAPI] [PanelAPI] [LabelAPI] [ThermostatAPI] [ThermalLaw] [TurnAPI]
  [PDE.FinitePropagation]
variable [RunAPI] [StabilityAPI] [GridAPI] [BenchLAS] [Wiring.API] [ZephyrAPI]

theorem persist (n : Nearby P k e ξ e' ξ')
    (p : Ev (v.Per univ)) (q : Ev (Function.Periodic v P))
    (t : v - u ≺₀g[Iso k univ] 1) :
    Ev (Shield γ θ r P e' ξ' v k) := by
  have hi := h.range.1
  have le := h.range.2
  have m := iso_near h.iso t
  have w := h.weather (fair h.guard) (by omega) n (m.mono fun i => iso_cd i (by omega)) q
    (t.iso_of_le (by omega))
  have east : Ev (East γ r P e' ξ' v k) := by
    filter_upwards [m,w,p,q] with _ i g p q
    exact ⟨g.1,g.2.1,h.level,i,p,q⟩
  have st : Stable γ (chamber r e ξ u) 32 := h.stable rim h.guard le_rfl
  have c := h.cold h.guard hi rim (by decide : 1 ≤ 32) (by omega)
  have ok := stay (h.hub h.one rim) h.top st c (h.calm n p t)
    (east.mono fun g => g.hub h.one rim)
  filter_upwards [east,w,ok] with _ e g a
  exact ⟨e,e.guard g.2.2 a,h.range⟩

end Shield

/-! ## Invariance under change of representative -/

open scoped ENat

variable {u' w w' : U}

def Same (r : ℝ) (u v : U) := ∀ t, EqOn (u.j2 t) (v.j2 t) (ke r)

theorem same (hr : Radius r) (cu : u.Class 2 univ) (cv : u'.Class 2 univ)
    (eq : ∀ t, EqOn (u t) (u' t) (ke r)) :
    Same r u u' :=
  fun t => same_jet .univ cu cv (uniqueDiffOn_ke (by rail [hr])) (fun t _ => eq t) t trivial

namespace Same

theorem refl (r u) : Same r u u := fun _ _ _ => rfl

variable (hu : Same r u u')
include hu

theorem symm : Same r u' u := fun t => (hu t).symm

theorem trans (h : Same r u' w) : Same r u w := fun t => (hu t).trans (h t)

theorem jet (t) : EqOn (u.j1 t) (u'.j1 t) (ke r) :=
  fun _ hx => (congrArg Prod.fst (hu t hx) :)

theorem eq (t) : EqOn (u t) (u' t) (ke r) :=
  fun _ hx => (congrArg Prod.fst (hu.jet t hx) :)

theorem uncur {z} (hz : sp z ∈ ke r) : u.uncurry z = u'.uncurry z := hu.eq _ hz

theorem met_eq (z) (hz : sp z ∈ ke r) : met u z = met u' z :=
  congrArg Reduced.decode (hu.uncur hz)

theorem ready (h : Ready γ (ke r) u) : Ready γ (ke r) u' :=
  fun t x hx => hu.eq t hx ▸ h t x hx

variable {m : ℕ∞}

theorem out {J} (o : OutflowE (met u) J) (sub : J ⊆ Icc 0.123 r) : OutflowE (met u') J :=
  fun z hz => hu.met_eq z (sub hz) ▸ o z hz

theorem studio (s : StudioE e ξ r u m P) : StudioE e ξ r u' m P :=
  ⟨s.setup, s.valid, s.radius, fun t x hx => hu.eq t hx ▸ s.good t x hx,
    hu.out s.rim (fun _ h => by rail [h,s.radius]),
    hu.out s.edge (fun _ h => by rail [h])⟩

section
variable {s : Scene} (a : Arena r s) (g : Shape m s)
include a

theorem sense : EqOn u.j1.uncurry u'.j1.uncurry (s.region univ) :=
  fun z hz => hu.jet _ (a.sensors z hz.1)

include g
variable (d : Doctrine)

theorem env : d.env s u = d.env s u' :=
  funext fun _ => g.env_congr .univ d (hu.sense a) trivial

theorem state (t) : EqOn (d.state s u t) (d.state s u' t) (ke r) :=
  fun _ hx => by rw [Doctrine.state, Doctrine.state, hu t hx, hu.env a g]

theorem eval (t) : EqOn (d.eval s u t) (d.eval s u' t) (ke r) :=
  fun _ hx => congrArg d.form.resid (hu.state a g d t hx)

theorem denv (hw : Same r w w') (δ) :
    d.denvξ s u w δ = d.denvξ s u' w' δ :=
  funext fun _ => g.denvξ_congr .univ d (hu.sense a) (hw.sense a) (fun _ _ => rfl) trivial

theorem deval (hw : Same r w w') (δ t) :
    EqOn (d.devalξ s u w δ t) (d.devalξ s u' w' δ t) (ke r) :=
  fun _ hx => by
    rw [Doctrine.devalξ, Doctrine.devalξ, hu.denv a g d hw, hw t hx, hu.state a g d t hx]

theorem C (t) : EqOn (s.C u t) (s.C u' t) (ke r) :=
  fun _ hx => by
    unfold Scene.C Doctrine.Cfull
    rw [hu.env a g, hu.jet t hx]

theorem damp (h : s.Damped P u (ke r)) : s.Damped P u' (ke r) := by
  obtain ⟨_,p,c,h⟩ := h
  refine ⟨_,p,c,fun z hz => ?_⟩
  have e : (s.C u).uncurry z = (s.C u').uncurry z := hu.C a g _ hz
  have b : s.env u = s.env u' := hu.env a g orthodox
  rw [← hu.uncur hz, ← b, ← e]
  exact h z hz

end

theorem guard [ZephyrAPI] (s : StudioE e ξ r u m P)
    (h : Guard θ e ξ r u P) (d : u'.Class 2 univ) (p : Function.Periodic u' P) :
    Guard θ e ξ r u' P where
  damped := hu.damp (arena s.setup s.radius) (s.setup.shape _) h.damped
  zephyr := by
    obtain ⟨_,le,z⟩ := h.zephyr
    exact ⟨_,le,z.eqOn (met_period p)
      (fun _ hz => met_regular d ((hu.studio s).good _ _ hz)) hu.symm.met_eq⟩
  zero w m c f eq := h.zero w m c f fun t ht x hx =>
    (hu.deval (arena (ξ := ξ) s.setup s.radius) (s.setup.shape _) orthodox
      (.refl r w) 0 t hx).trans (eq t ht x hx)

end Same

theorem safe_congr [ZephyrAPI] (hi : 100 ≤ k) (h : Extension.Safe θ r P k e ξ u)
    (m : (Iso k univ).mem u') (p : u'.Per univ) (q : Function.Periodic u' P)
    (eq : ∀ t, EqOn (u t) (u' t) (ke r)) :
    Extension.Safe θ r P k e ξ u' := by
  have d : u'.Class 2 univ := iso_cd m (by omega)
  have s := same h.studio.radius (iso_cd h.iso (by omega)) d eq
  exact ⟨s.studio h.studio,s.guard h.studio h.guard d q,m,p,q⟩

private theorem multiple {F : Type} {f : V 4 → F} (h : Function.Periodic f (tx P 0)) (n : ℕ) :
    Function.Periodic f (tx (n*P) 0) := by
  have e := tx_smul P (0 : V 3) n
  rw [smul_zero, Nat.cast_smul_eq_nsmul] at e
  rw [e]
  exact h.nsmul n

theorem guard_multiple {n : ℕ} (h : Guard θ e ξ r u P) (hn : 0 < n) :
    Guard θ e ξ r u (n*P) where
  damped := let ⟨_,p,c,g⟩ := h.damped; ⟨_,multiple p _,c,g⟩
  zephyr :=
    let ⟨_,le,z⟩ := h.zephyr
    ⟨_, le, one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) z.one,
      z.shape,multiple z.period _,z.reg,z.mild⟩
  zero := h.zero

theorem studio_down {m n : ℕ∞} (h : StudioE e ξ r u m P) (le : n ≤ m) : StudioE e ξ r u n P :=
  ⟨h.setup.of_le le,h.valid,h.radius,h.good,h.rim,h.edge⟩

theorem safe_down {j} (h : Extension.Safe θ r P k e ξ u) (le : j ≤ k) :
    Extension.Safe θ r P j e ξ u :=
  ⟨studio_down h.studio (by exact_mod_cast le), h.guard,
    h.iso.imp fun _ i => Iso_of_le i le, h.per, h.periodic⟩

theorem Shield.down {j} (h : Shield γ θ r P e ξ u k) (hi : 600000 ≤ j) (le : j ≤ k) :
    Shield γ θ r P e ξ u j :=
  let s := safe_down h.safe le
  ⟨⟨s.studio,h.ready,by omega,s.iso,h.per,h.periodic⟩,h.guard,
   hi,(Nat.mul_le_mul_left 200 le).trans h.range.2⟩

theorem Shield.same [Extension.Stability] (h : Shield γ θ r P e ξ u k)
    (hu : Same r u u') (m : (Iso k univ).mem u')
    (p : u'.Per univ) (q : Function.Periodic u' P) :
    Shield γ θ r P e ξ u' k :=
  let s := Extension.Stability.congr (le_trans (by decide) h.range.1) h.safe m p q hu.eq
  ⟨⟨s.studio,hu.ready h.ready,h.level,m,p,q⟩,s.guard,h.range⟩

theorem Shield.near [Extension.Stability] [ClipAPI] (h : Shield γ θ r P e ξ u k)
    (n : Nearby P k e ξ e' ξ')
    (p : Ev (v.Per univ)) (q : Ev (Function.Periodic v P))
    (t : v - u ≺₀g[Iso k univ] 1) :
    Ev (Shield γ θ r P e' ξ' v k) := by
  obtain ⟨_,pos,g⟩ := ClipAPI.ready_open (isCompact_ke _) (ct h.cd) h.pos h.periodic h.ready
  have s := Extension.Stability.near_aux h.range h.safe
    n.keys n.right n.valid p q n.wires n.xi t
  filter_upwards [s, iso_close t pos] with _ a b
  exact ⟨⟨a.studio, g _ (fun t x _ => b t x), h.level, a.iso, a.per, a.periodic⟩,a.guard,h.range⟩

/-! ## Spatial saturation and chart operations -/

open Branching.Micro SmoothBranching.Micro

theorem exists_round : ∃ f : V 3 → V 3, ContDiff ℝ ∞ f ∧ TPer f ∧
    ∀ x, rad x ≤ 0.25 → f x = x := by
  obtain ⟨f,p,d,_,e⟩ := PDE.exists_contDiff_periodic_local_id_ball 0
    (by norm_num : (0.25:ℝ) < _) (one_pos) (by norm_num)
  refine ⟨f,d,p, fun x h => e ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans h

def roll : V 3 → V 3 := exists_round.choose

theorem roll_cd : ContDiff ℝ ∞ roll := exists_round.choose_spec.1
theorem roll_per : TPer roll := exists_round.choose_spec.2.1
theorem roll_eq {x} : rad x ≤ 0.25 → roll x = x := exists_round.choose_spec.2.2 x

theorem roll_eq_depth {x} (h : 0.1 ≤ radF x) : roll x = x :=
  roll_eq (((le_radF_iff (by norm_num) (by norm_num)).mp h).trans
    (by norm_num [rflip]))

def dome (z : V 4) := tx (z 0) (roll (sp z))

theorem dome_cd : ContDiff ℝ ∞ dome := by
  exact (txCLE 3).contDiff.comp ((txCLE 3).symm.contDiff.fst.prodMk
    (roll_cd.comp (txCLE 3).symm.contDiff.snd))

theorem dome_add (z) (t) (i) :
    dome (z + tx t (grid i)) = dome z + tx t 0 := by
  unfold dome
  rw [sp_add, sp_tx, roll_per, ← tx_add, add_zero]
  rfl

private theorem cube_recenter (z : V 4) :
    ∃ x ∈ cube, ∃ t i, z = tx 0 x + tx t (grid i) := by
  obtain ⟨j,h⟩ := exists_grid_cube (sp z)
  exact ⟨_,h,z 0,-j, by simp [← tx_add,grid_neg]⟩

section
open SmoothBranching.Extensions
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def pull (d : V 4 → V 4) : Ground F →ₗ[ℝ] Ground F where
  toFun f := Ground.curry (f.uncurry ∘ d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_bd [CompleteSpace F] {d} (hd : ContDiff ℝ ∞ d) (shift :
    ∀ t i, ∃ a, ∀ z, d (z + tx t (grid i)) = d z + a) (k : ℕ) :
    ∃ C ≥ 0, ∀ r (f : Ground F), Iso (k+1) univ f r →
      Iso k univ (pull d f) (C*r) := by
  have cd : ContDiff ℝ k d := hd.of_le (WithTop.coe_le_coe.mpr le_top)
  have c : Continuous (fun x => max 1 (jnorm k d (tx 0 x))) :=
    continuous_const.max (cd.continuous_jnorm.comp
      ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨B,hB⟩ := isCompact_cube.bddAbove_image c.continuousOn
  refine ⟨(k.factorial : ℝ) * (max 1 B)^k, by positivity, ?_⟩
  intro r f h
  have hc := Iso_class h isOpen_univ
  have eq : (pull d f).uncurry = f.uncurry ∘ d := uncurry_curry (f.uncurry ∘ d)
  have pc : (pull d f).Class k univ := by
    intro t _ x
    rw [eq]
    exact (hc.at trivial).comp (tx t x) cd.contDiffAt
  have rp := Iso_valid.nonneg h
  refine (Iso_jnorm_iff .univ pc).mpr ⟨by positivity, ?_⟩
  intro z _
  obtain ⟨x,hx,t,i,rfl⟩ := cube_recenter z
  have b := (hB (mem_image_of_mem _ hx)).trans (le_max_right 1 B)
  obtain ⟨a,ha⟩ := shift t i
  let g y := f.uncurry (y + a)
  rw [eq, ← jnorm_comp_add_right, show (fun z => (f.uncurry ∘ d) (z + tx t (grid i)))
    = g ∘ d from funext fun z => congrArg _ (ha z)]
  have cg (y) : ContDiffAt ℝ k g y :=
    (hc.at trivial).comp y (contDiffAt_id.add contDiffAt_const)
  refine (jnorm_comp (cg _) cd.contDiffAt).trans ?_
  rw [jnorm_comp_add_right, mul_right_comm _ _ r]
  gcongr
  exact Iso_jnorm h isOpen_univ trivial

end

/-! ## Editing profiles -/

structure Layer {F : Type} [NormedAddCommGroup F] (k : ℕ) (f : Ground F) : Prop where
  iso : (Iso k univ).mem f
  per : f.Per univ

abbrev box₀ := Box.unit ∅

section
variable {F : Type} [NormedAddCommGroup F] {f g : Ground F} {j : ℕ}

theorem Layer.down (h : Layer k f) (le : j ≤ k) : Layer j f :=
  ⟨h.iso.imp fun _ t => Iso_of_le t le,h.per⟩

variable [NormedSpace ℝ F]

theorem Layer.add (h : Layer k f) (l : Layer k g) : Layer k (f+g) :=
  ⟨Iso_valid.add_mem h.iso l.iso,fun t ht => (h.per t ht).add (l.per t ht)⟩

theorem Layer.sub (h : Layer k f) (l : Layer k g) : Layer k (f-g) :=
  ⟨Iso_valid.sub_mem h.iso l.iso,fun t ht => (h.per t ht).sub (l.per t ht)⟩

theorem Layer.zero : Layer k (0 : Ground F) := ⟨⟨_,Iso_valid.zero⟩,fun _ _ _ _ => rfl⟩

variable [FiniteDimensional ℝ F]

theorem Layer.screen (h : Layer k f) (hi : 3 ≤ k) : Screen f univ :=
  ⟨.univ,iso_cd h.iso hi,h.per⟩

theorem Layer.dome (h : (Iso k univ).mem f) (le : j+1 ≤ k) : Layer j (pull dome f) := by
  obtain ⟨_,_,a⟩ := pull_bd (F := F) dome_cd (fun _ _ => ⟨_, fun _ => dome_add ..⟩) j
  refine ⟨⟨_,a _ f (Iso_of_le h.choose_spec le)⟩,fun t _ x i => ?_⟩
  change f t (roll (x + grid i)) = f t (roll x)
  rw [roll_per]

variable [RegAPI]

theorem Layer.cargo (h : Layer k f) (le : j+13 ≤ k) : Cargo box₀ j f :=
  Cargo.fixed (.const _) h.iso h.per le

theorem layer (h : Cargo box₀ k f) : Layer k f :=
  ⟨ev_const.mp h.iso.of_const_box.mem,(ev_const.mp h.per).vertex (Finset.empty_subset _)⟩

end

structure Static {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V 3 → F) :
    Prop where
  cd : ContDiff ℝ ∞ f
  per : TPer f

theorem Static.cargo {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [RegAPI] {f : V 3 → F} (h : Static f)
    {B : Hy Box} (dim : Std 0 B.dim) : Cargo B k (fun _ => f) := by
  let w : Ground F := fun _ => f
  have p : Profile ↑(k+13) w :=
    ⟨(h.cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (txCLE 3).symm.contDiff.snd,
     fun _ => h.per⟩
  exact Cargo.fixed dim (p.iso (fun _ => rfl) one_pos) (fun _ _ => h.per) le_rfl

theorem roll_static : Static roll := ⟨roll_cd,roll_per⟩

def stencil (b : ℝ) (x : V 3) : ℝ :=
  Real.smoothTransition (500 * (b - torRadF x))

variable {x : V 3} {b : ℝ}

private theorem stencil_static (hb : 0.102 ≤ b) : Static (stencil b) where
  per x i := by unfold stencil; rw [torRadF_per]
  cd := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases lt_or_ge (torRadF x) 0.1 with h | h
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_torRadF.tendsto x).eventually (eventually_lt_nhds h)]
        with y hy
      exact Real.smoothTransition.one_of_one_le (by rail [hb,hy])
    · obtain ⟨k,_,e⟩ := torRadF_cube x
      have cd : ContDiffAt ℝ ∞ torRadF x := by
        refine (contDiff_radF.comp (contDiff_id.add
          (contDiff_const (c := grid k)))).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [((continuous_id.add continuous_const).tendsto x).eventually
          (mem_interior_iff_mem_nhds.mp (interior_cube_of_radF (e ▸ h)))]
          with y hy
        exact (torRadF_per y k).symm.trans (torRadF_eq hy)
      exact Real.smoothTransition.contDiff.contDiffAt.comp x
        (contDiffAt_const.mul (contDiffAt_const.sub cd))

def wick := stencil 0.132

theorem wick_static : Static wick := stencil_static (by rail [])

theorem wick_eq (h : x ∈ cube) : wick x = taper x := by
  rw [wick,stencil,torRadF_eq h]; rfl

theorem wick_one (h : torRadF x ≤ 0.130) : wick x = 1 :=
  Real.smoothTransition.one_of_one_le (by rail [h])

theorem taper_one (h : radF x ≤ 0.130) : taper x = 1 :=
  Real.smoothTransition.one_of_one_le (by rail [h])

theorem taper_zero (h : 0.132 ≤ radF x) : taper x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rail [h])

def mask (x : V 3) := 1 - stencil 0.126 x

theorem mask_static : Static mask :=
  let s := stencil_static (b := 0.126) (by rail [])
  ⟨contDiff_const.sub s.cd, fun _ _ => by unfold mask; rw [s.per]⟩

theorem mask_zero (h : torRadF x ≤ 0.123) : mask x = 0 := by
  rw [mask,stencil,Real.smoothTransition.one_of_one_le (by rail [h]), sub_self]

theorem mask_one (h : 0.126 ≤ torRadF x) : mask x = 1 := by
  rw [mask,stencil,Real.smoothTransition.zero_of_nonpos (by rail [h]), sub_zero]

def tint (f : V 3 → ℝ) : U →ₗ[ℝ] U where
  toFun w t x := f x • w t x
  map_add' _ _ := funext fun _ => funext fun _ => smul_add ..
  map_smul' a w := funext fun t => funext fun x => smul_comm (f x) a (w t x)

theorem tint_apply (f w t x) : tint f w t x = f x • w t x := rfl

theorem Static.tint [RegAPI] [MoserAPI] {f : V 3 → ℝ} (h : Static f)
    {B : Hy Box} {z : HC U} (hz : Cargo B k z) : Cargo B k (tint f z) :=
  ((h.cargo hz.dim).prod hz).smooth (f := fun p => p.1 • p.2)
    (contDiff_fst.smul contDiff_snd)

def project (r : ℝ) : U →ₗ[ℝ] U := (canonE r).compLeft _

theorem project_cargo [ParaPhysAPI] {B : Hy Box} {z : HC U} {r : ℝ}
    (h : Cargo B k z) : Cargo B k (project r z) :=
  h.cut bandStencil (tor_band r).isOpen

theorem canon_iff : Extension.Canon r w ↔ project r w = w := funext_iff.symm

def vacant (w : U) := Clear 0.130 w univ

def RimZero (w : U) := ∀ t x, radF x ∈ Icc 0.123 0.130 → w t x = 0

theorem vacant.rim (h : vacant w) : RimZero w := fun _ _ hx => h _ trivial _
  ((torRadF_eq (mem_cube_of_radF (le_trans (by rail []) hx.1))).le.trans hx.2)

theorem vacant.clear (h : vacant w) : Clear 0.123 w univ :=
  fun t ht x hx => h t ht x (by rail [hx])

theorem vacant.safe (h : vacant w) (t) :
    (shopE r).Safe t (w t) := Clear.safe h t trivial

theorem Layer.canon [RegAPI] [ParaPhysAPI]
    (l : Layer k w) (hi : 7 ≤ k) (r : ℝ) (t) :
    (shopE r).Canon (w t) := by
  have b := iso_wave (n := 6) l.iso l.per hi (by decide)
  norm_num at b
  obtain ⟨_,hb⟩ := b
  obtain ⟨_,f,_⟩ := Wave_iff.mp hb
  exact funext fun x => ((Shop.inward_univ _).eqOn_extendPhys
    (s := 6) (by norm_num) ⟨_, WS_apply f (mem_univ t)⟩) (mem_univ x)

theorem vacant.fit [PanelAPI] [RegAPI] [ParaPhysAPI] (h : vacant w)
    (l : Layer k w) (hi : 7 ≤ k) (r : ℝ) :
    (shopE r).FitsOn univ w := by
  have d := (l.screen (by omega)).safe_dt
    (a := 0.130) (by rail []) h
  have b := iso_wave (n := 6) l.iso l.per hi (by decide)
  norm_num at b
  have s := l.canon hi r
  exact fun t ht =>
    ⟨⟨s t,h.safe t⟩,canon_dt (Radius.good r Archway.rim) b s t,d t ht⟩

theorem vacant_of_fit (d : w.Class k univ) (h : (shopE r).FitsOn univ w) : vacant w :=
  clear_of_safe d (by rail []) fun t ht => (h t ht).1.2

namespace Radius

variable [PanelAPI] (hr : Radius r)
include hr

theorem projects : Projects (E := G) (ke r) (canonE r) := PanelAPI.projectsE hr.project

theorem ext (a : Extension.Canon r w) (b : Extension.Canon r w')
    (h : Screen w univ) (g : Screen w' univ)
    (e : ∀ t, EqOn (w t) (w' t) (ke r)) : w = w' := by
  funext t
  rw [← a, ← b]
  exact hr.projects.ext (h.per _ trivial) (slice_ct h.cd trivial)
    (g.per _ trivial) (slice_ct g.cd trivial) (e t)

variable {j : ℕ}

theorem project_layer (h : Layer k w) (le : j+6 ≤ k) (hi : 3 ≤ j) :
    Layer j (Archway.project r w) ∧ Extension.Canon r (Archway.project r w) ∧
    Same r (Archway.project r w) w := by
  obtain ⟨m,p,e,c⟩ := hr.projects.iso (h.down le).iso h.per
  exact ⟨⟨m,p⟩,fun t => c t trivial, same hr
    (iso_cd m hi) (iso_cd h.iso (by omega)) (fun t => e t trivial)⟩

end Radius

def bind := tint mask

theorem bind_cargo [RegAPI] [MoserAPI] {B : Hy Box} {z : HC U}
    (h : Cargo B k z) : Cargo B k (bind z) :=
  mask_static.tint h

theorem bind_layer [RegAPI] [MoserAPI] (hr : Radius r)
    (h : Layer k w) (g : RimZero w) {j} (le : j+19 ≤ k) (hi : 3 ≤ j) :
    Layer j (bind w) ∧ vacant (bind w) ∧ Same r (bind w) w := by
  have l : Layer j (bind w) := layer (bind_cargo (h.cargo (by omega)))
  refine ⟨l,?_,same hr (iso_cd l.iso hi) (iso_cd h.iso (by omega)) ?_⟩
  · intro t _ x hx
    change mask x • w t x = 0
    rcases le_total (torRadF x) 0.123 with a|a
    · rw [mask_zero a, zero_smul]
    · obtain ⟨i,_,e⟩ := torRadF_cube x
      rw [← h.per t trivial x i, g _ _ (by rail [a,hx,e]), smul_zero]
  · intro t x hx
    change mask x • w t x = w t x
    rcases le_total (radF x) 0.126 with a|a
    · rw [g t x (by rail [a,hx]), smul_zero]
    · rw [mask_one (a.trans (le_torRadF _)), one_smul]

theorem Layer.advance (h : Layer k w) (a) : Layer k (Ground.advance a w) :=
  ⟨h.iso.imp fun _ g => advance_iso g _,fun _ _ => h.per _ trivial⟩

/-! ## Bounded kernel on E -/

def homogeneous (r : ℝ) (s : Scene) (u w : U) :=
  ∀ t x, x ∈ ke r → s.dF u w t x = 0

namespace Shield

variable [RegAPI] [PanelAPI] (h : Shield γ θ r P e ξ u k)
include h

variable [ParaPhysAPI]

theorem kernel (w : U) (l : Layer 40 w) (c : vacant w)
    (eq : homogeneous r (e.expand ξ) u w) : w = 0 := by
  funext t
  obtain ⟨m,hm⟩ := exists_int_gt (t/P)
  have l' := l.advance (m*P)
  have c' : vacant (advance (m*P) w) := fun _ _ => c _ trivial
  have wave := iso_wave (n := 32) l'.iso l'.per (by decide) (by decide)
  norm_num at wave
  have fit := c'.fit l' (by decide) r
  change w t = 0
  rw [← sub_add_cancel t ((m:ℝ)*P)]
  refine h.guard.zero (advance (m*P) w)
    (wave.imp fun _ g => Wave_mono g (subset_univ _))
    ((l'.screen (by decide)).cd.mono (subset_univ _))
    (fun t _ => fit t trivial) ?_ _ (sub_nonpos.mpr ((div_lt_iff₀ h.pos).mp hm).le)
  intro t _ x hx
  have pu : (fun t => u (t + (m:ℝ)*P)) = u := by
    simpa only [zsmul_eq_mul] using funext (h.periodic.zsmul m)
  have e := h.periodicScene.deval_shift orthodox u w m t
  rw [pu] at e
  exact (congrFun e.symm x).trans (eq _ _ hx)

variable [MoserAPI]

theorem zeroOn (l : Layer 100 w) (c : RimZero w)
    (eq : homogeneous r (e.expand ξ) u w) :
    ∀ t x, x ∈ ke r → w t x = 0 := by
  obtain ⟨l,c,a⟩ := bind_layer (j := 40) h.core.radius l c (by decide) (by decide)
  have z := h.kernel _ l c fun t x hx =>
    ((Same.refl r u).deval h.core.toArena h.shape orthodox a 0 t hx).trans (eq t x hx)
  rw [z] at a
  exact fun t x hx => a.symm.eq t hx

theorem zero (ca : Extension.Canon r w) (l : Layer 100 w) (c : RimZero w)
    (eq : homogeneous r (e.expand ξ) u w) : w = 0 :=
  h.core.radius.ext ca (canon_iff.mpr (map_zero _))
    (l.screen (by decide)) (Layer.zero.screen (by decide : 3 ≤ 100))
    (fun _ _ => h.zeroOn l c eq _ _)

end Shield

/-! ## Linear inversion -/

theorem East.domEq (h : East γ r P e ξ u k)
    (x) (hx : x ∈ lip) : x ∈ ke r := by
  have : radF x ∈ Icc 0.123 0.133 := hx
  rail [this,h.core.radius]

variable {f : U}

structure Fix (γ : ℕ) (r : ℝ) (s : Scene) (u f w : U) : Prop where
  vacant : vacant w
  solve : ∀ t, EqOn ((clip γ).deval s u w t) (f t) (ke r)

theorem Fix.of_lin (lw : Screen w univ)
    (lin : Lin γ (chamber r e ξ u) f w) : Fix γ r (e.expand ξ) u f w :=
  ⟨vacant_of_fit (r := r) lw.cd lin.fits, fun t => (lin.solves t).mono (subset_univ _)⟩

theorem Shield.fix [Entry] [Reactor.API] (h : Shield γ θ r P e ξ u k)
    (lf : Layer k f) (c : vacant f) :
    ∃ w : U, Layer (k-100) w ∧ Fix γ r (e.expand ξ) u f w := by
  have hi := h.range.1
  have ff : Force (chamber r e ξ u) f := ⟨lf.per,c.safe (r := r)⟩
  obtain ⟨lin,b⟩ := API.inverts h.working h.working.hub.lit (.of_forall ff)
    (Iso_valid.bound_const lf.iso)
  have a := ev_const.mp lin
  have l : Layer (k-100) _ := ⟨ev_const.mp b.mem,a.per⟩
  exact ⟨_,l,Fix.of_lin (l.screen (by omega)) a⟩

theorem Shield.force [Entry] [ClipAPI] [Reactor.API] [RegAPI] [PanelAPI]
    [MoserAPI] [PDE.FinitePropagation]
    (h : Shield γ θ r P e ξ u k) (hi : 1000000 ≤ k)
    (m : (Iso k univ).mem f) (rim : Extension.ZeroRimE f) :
    ∃ w : U, Extension.Canon r w ∧ w.Per univ ∧ (Iso (k-1000) univ).mem w ∧
      Extension.ZeroRimE w ∧ ∀ t, EqOn ((e.expand ξ).dF u w t) (f t) (ke r) := by
  have hr := h.core.radius
  have eq (t) : EqOn (pull dome f t) (f t) (ke r) := by
    intro x hx
    change f t (roll x) = _
    rw [roll_eq_depth (by rail [hx])]
  have rz : RimZero (pull dome f) := fun t x hx =>
    (eq t (by rail [hr,hx])).trans (rim t x (by rail [hx]))
  obtain ⟨lf,c,a⟩ := bind_layer (j := k-20) hr
    (Layer.dome (j := k-1) m (by omega)) rz (by omega) (by omega)
  obtain ⟨w,l,wf⟩ := (h.down (by omega : 600000 ≤ k-20) (by omega)).fix lf c
  have solves (t) : EqOn ((clip γ).deval (e.expand ξ) u w t) (f t) (ke r) :=
    ((wf.solve t).trans (a.eq t)).trans (eq t)
  have clear := h.blow isLowerSet_univ (l.screen (by omega)) wf.vacant.clear
    (fun t _ x hx => (solves t (h.domEq x hx)).trans (rim t x hx))
  obtain ⟨lw,ca,b⟩ := hr.project_layer (j := k-1000) l (by omega) (by omega)
  refine ⟨_,ca,lw.per,lw.iso,
    fun t x hx => (b.eq t (h.domEq x hx)).trans (clear t trivial x
      ((torRadF_eq (ke_cube (h.domEq x hx))).le.trans hx.2)), ?_⟩
  exact fun t x hx =>
    ((Same.refl r u).deval h.core.toArena h.shape orthodox b 0 t hx).trans
      ((h.core.matchClip.deval (h.ready _ _ hx)).symm.trans (solves t hx))

theorem of_range (h : Extension.Range θ k) : Range θ k :=
  ⟨le_trans (by decide) h.1,h.2⟩

theorem mkStability [ParaPhysAPI] [Entry] [Reactor.API] [ClipAPI] [PanelAPI] [RegAPI]
    [PDE.FinitePropagation] [MoserAPI] [ZephyrAPI] [Wiring.API] [StabilityAPI]
    [GridAPI] [RunAPI] [BenchLAS] [LabelAPI] [ThermostatAPI] [ThermalLaw] [TurnAPI] :
    Extension.Stability where
  near_aux r h k i x p q w y t :=
    let ⟨_,a⟩ := (shield r h).exists
    (a.persist ⟨k,i,x,w,y⟩ p q t).mono fun g => g.safe
  congr := safe_congr
  guard_multiple := guard_multiple
  force r h := let ⟨_,a⟩ := (shield (of_range r) h).exists; a.force r.1
  zero r h c p m := let ⟨_,a⟩ := (shield (of_range r) h).exists; a.zero c ⟨m,p⟩
  zeroOn r h p m := let ⟨_,a⟩ := (shield (of_range r) h).exists; a.zeroOn ⟨m,p⟩

end Archway
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Archway.mkStability

/-! ## Reactor assembly using the linear stability toolkit -/

section
namespace Reactor
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro

variable {γ k : ℕ} {P : ℝ} {h : Cell}

theorem Hub.post [LabelAPI] (w : Hub γ P h k) (hk : Top k) :
    (machine γ h).Post h.shop P (reg k) :=
  (w.established hk).post (w.fit hk) w.period.shop

theorem makeSupply [RegAPI] [ClipAPI] [Wiring.API] [MoserAPI] [LabelAPI] [BenchLAS]
    [StabilityAPI] [RunAPI] [GridAPI] [ParaPhysAPI] [TorBoxAPI] [BoxAPI] : SupplyAPI where
  supply r s t := by
    have p : Pilot _ _ _ _ _ _ := ⟨r.level, r.hub, s, t⟩
    exact (p.power r (r.hub.post r.level)
      (p.similar.upper (r.hub.established r.level) p.base_erased (reaches _))).supply

theorem makeAperture [SupplyAPI] [RegAPI] [RunAPI] [ClipAPI] [LabelAPI]
    [StabilityAPI] [He.RenewalAPI] [StateAPI] [GridAPI] [DelayAPI] : Aperture where
  estimate w := estimate w.top (w.hub.post w.top.level)

theorem makeAPI [SupplyAPI] [RegAPI] [ClipAPI] [ParaExtraAPI] [Wiring.API] [ParaPhysAPI]
    [MoserAPI] [WaveRegAPI] [ParaNonlinearAPI] [StabilityAPI] [LabelAPI] : API where
  solves w := w.solves
  inverts w := w.inverts
  inverse_unique w s := w.inverse_unique s.calm
  control w := w.top.control
  linear w := w.top.linear
  persist hi le hub shape acc cold canon fits vp vi fp fi eval :=
    let ⟨_,a⟩ := acc
    Restoration.persist ⟨hi, le, hub, shape, a,
      (hub.post ((by decide : 500100 ≤ 600000).trans hi)).basic,
      cold, canon, fits, vp, vi, fp, fi, eval⟩

end Reactor
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Reactor.makeSupply
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Reactor.makeAperture
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Reactor.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
