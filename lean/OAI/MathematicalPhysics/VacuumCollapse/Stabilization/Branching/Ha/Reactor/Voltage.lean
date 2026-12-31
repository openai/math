module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ReactorCircuit
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacLabel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor

open scoped Names

open_stabilization_methods

/-!
# Using linear stability

Proofs powering the secant equation of `Ignition`.
This is where we apply the stability machinery (Ha2.2 and He)
for the extension problem (Ha4.1).

* Regularity and geometry of the machine.
* Use stability and time boot to prove the desired solvability and
  estimates (`Supply`).
* A variant (`estimate`) where we estimate a solution just on a
  smaller chamber, given that it contains all the sensors.
* Regularity restoration: upgrade regularity of an existing solution,
  by cold bounds alone.

The results here take hypotheses such as `Post` and `Upper`;
using the criteria for those on similar machines, this proves
`SupplyAPI` and `Aperture`.

## Preparing secant stability

The secant machine is similar (in the sense of the stability criteria)
to the linearization at the periodic background. Its coefficients
also have the stronger regularity for bootstrapping to high temporal
order. Here we use the estimate on an edge and read off both properties.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
open Filter Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro
open scoped FastGround

set_option synthInstance.maxSize 1024

attribute [local irreducible] Nat.sub

/-! ## Levels -/

/-- Orders for boot: field pitch `pitch`, path regularity `reg`,
time index `start` before boot of two derivatives. -/
abbrev reg (k : ℕ) : ℝ := pitch k - (1:ℝ)
abbrev start (k : ℕ) := k-54
abbrev slot (k : ℕ) := start k + 1

abbrev Top (k : ℕ) := 500100 ≤ k

variable {k : ℕ}

namespace Top

variable (hk : Top k)
include hk

theorem plus : pitch k + 40 = k := by unfold pitch; omega
theorem tick : slot k + 1 = order k := by unfold slot start order; omega
theorem slot_le : slot k + 53 = k := by unfold slot start; omega

theorem time : start k + 2 = order k := hk.tick
theorem label : 300000 ≤ k := by omega

theorem pitch_eq : (order k : ℝ) + 12 = pitch k := by
  exact_mod_cast show order k + 12 = pitch k by unfold order pitch; omega

theorem slot_eq : (slot k : ℝ) + 12 = reg k := by
  rw [reg, ← hk.pitch_eq, ← hk.tick]
  push_cast
  ring

theorem high : 500000 ≤ (pitch k : ℝ) := by
  have := hk.plus
  exact_mod_cast show 500000 ≤ pitch k by omega

theorem threshold : Machine.threshold ≤ reg k := by
  unfold Machine.threshold reg
  linarith only [hk.high]

theorem room : reg k + 20 ≤ k := by
  unfold reg
  have : (pitch k : ℝ) + 40 = k := by exact_mod_cast hk.plus
  linarith only [this]

theorem gap : start k + 10 ≤ (pitch k : ℝ) := by
  exact_mod_cast show start k + 10 ≤ pitch k by unfold start pitch; omega

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [RegAPI]
  {a : Edge} {u : HC (Ground E)}

theorem cake (h : Cargo a.box (slot k) u) :
    right u - left u ≺₀g[Cake (reg k)] 1 :=
  (a.diff Tri_valid h.tri).tri_cake (by have := hk.slot_le; omega)
    (by rw [hk.slot_eq]; unfold reg; linarith only [hk.high]) hk.slot_eq.ge

omit [FiniteDimensional ℝ E] [RegAPI] in
theorem warm (h : Cargo a.box (slot k) u) :
    right u ≲g[Tri (pitch k-2) (start k) univ] 1 :=
  (h.tri.vertex (ev_const.mpr (Finset.Subset.refl {0}))).tri_of_le
    (by rw [hk.slot_eq]; unfold reg; linarith only) (Nat.le_succ _)

end
end Top

/-! ## The stationary machine -/

variable {γ : ℕ} {P : ℝ} {h : Cell}

namespace Hub

theorem label (w : Hub γ P h k) (hk : 300000 ≤ k) : Label h.scene P k h.u where
  level := hk
  one := w.one
  shape := w.shape
  period := w.period.scene
  iso := w.iso
  per := w.per
  periodic := w.period.u

theorem established [LabelAPI] (w : Hub γ P h k) (hk : Top k) :
    (machine γ h).Established P (reg k) :=
  (w.label hk.label).established γ hk.threshold hk.room

theorem out (w : Hub γ P h k) :
    Shop.Past (optic γ h.u) univ (fun _ => h.shop.out) := by
  obtain ⟨_, e, g⟩ := w.robust
  exact g _ w.per (fun _ _ => by simpa using e)

theorem fit [LabelAPI] (w : Hub γ P h k) (hk : Top k) :
    (machine γ h).Fit h.shop where
  shop := w.equipped.good
  out := by rw [machine_g]; exact w.out
  inner := by rw [machine_g]; exact w.equipped.inner
  sender i hi := ((clip γ).duty h.scene h.u).sender_safe w.equipped.good w.equipped.quiet
    ((w.established hk).sender_per i hi) hi

theorem regular [LabelAPI] (w : Hub γ P h k) (hk : Top k) :
    ∃ C, (machine γ h).Regular h.shop (reg k) univ C :=
  (w.established hk).regular (w.fit hk)

end Hub

/-! ## The edge -/

theorem rig {B : Hy Box} {base : Setup} {s : HC Scene}
    (dim : Std 0 B.dim) (keys : Ev (B.At (base.Keys s.setup)))
    (shape : Ev (B.At (Shape k s)))
    (score : s.sheet ≲g[(Score k).box B] 1) {j} (le : j+1 ≤ k) :
    Rig B j base s where
  dim := dim
  keys := keys
  shape := shape.mono fun h _ i => (h i).of_le (by exact_mod_cast le)
  size := .const _
  score := Wiring.score_box_of_le score (ev_const.mpr le)

variable {x : Hy Cell} {v : Hy U}

theorem Calm.resemble (s : Calm P h k x) :
    h.scene.Resemble k x.scene :=
  ⟨s.shape, s.keys, s.sheet⟩

theorem Calm.rig (s : Calm P h k x) (w : Hub γ P h k) {j} (le : j+1 ≤ k) :
    ∀ᶠ a : Edge in atTop, Rig a.box j h.scene.setup (tip h x).scene := by
  have hb := Score_valid.bound_const (w.shape.score w.period.scene)
  filter_upwards [Edge.eventually (x := (tip h x).scene.sheet)
    (p := Score k) Score_valid hb s.sheet] with a ha
  refine Reactor.rig a.dim ?_ ?_ ha le
  · exact a.all_iff.mpr ⟨.of_forall (.refl _), s.keys⟩
  · exact a.all_iff.mpr ⟨.of_forall w.shape, s.shape⟩

theorem Calm.cargo [RegAPI] (s : Calm P h k x) (w : Hub γ P h k) {j} (le : j+13 ≤ k) :
    ∀ᶠ a : Edge in atTop, Cargo a.box j (tip h x).u := by
  have hb := Iso_valid.bound_const w.iso
  filter_upwards [Edge.eventually (x := (tip h x).u) Iso_valid hb s.u] with a ha
  exact Cargo.of_iso a.dim ha (a.all_iff.mpr ⟨.of_forall w.per, s.per⟩) le

theorem wire_edge [RegAPI] [ClipAPI] [MoserAPI] [Wiring.API]
    (s : Calm P h k x) (w : Hub γ P h k) (hk : Top k)
    (t : v ≺₀g[Tower k univ] 1) :
    ∀ᶠ a : Edge in atTop, WireBox a.box (slot k) γ (tip h x) (tip 0 v) := by
  have := hk.slot_le
  filter_upwards [s.rig w (by omega : slot k + 13 + 1 ≤ k),
    s.cargo w (by omega : slot k + 2 + 13 ≤ k),
    Edge.eventually (x := tip 0 v) (p := Tower k univ) Tri_valid Tri_evValid.zero
      (t.congr (.of_forall (sub_zero _).symm))]
    with a ha hu hv
  refine ha.wire γ hu ?_ le_rfl (Nat.succ_pos _)
  rw [hk.tick]
  exact ⟨a.dim, hv.box_tri_of_le hk.pitch_eq.le le_rfl⟩

/-! ## Operating conditions -/

theorem iso_close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Hy (Ground E)} (h : u - v ≺₀g[Iso k univ] 1)
    {ε : ℝ} (e : 0 < ε) :
    Ev (∀ t y, ‖u t y - v t y‖ < ε) := by
  have b := Iso_evValid.little_iff.mp h _ (half_pos e)
  simp only [abs_one, mul_one] at b
  exact b.mono fun h t y => (Iso_eval h (mem_univ t) y).trans_lt (half_lt_self e)

theorem Calm.outer (s : Calm P h k x) (w : Hub γ P h k) :
    Ev (Shop.Past (optic γ x.u) univ (fun _ => x.shop.out)) := by
  obtain ⟨_, e, g⟩ := w.robust
  filter_upwards [iso_close s.u e, s.per, s.bend.erase] with _ he hp eq
  have : x.shop.out = h.shop.out := (congrArg Shop.out eq :)
  rw [this]
  exact g _ hp he

/-- The relativized data: perturbed secant close to periodic reference. -/
structure Pilot (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) (x : Hy Cell) (v : Hy U) : Prop where
  top : Top k
  hub : Hub γ P h k
  calm : Calm P h k x
  tiny : v ≺₀g[Tower k univ] 1

namespace Pilot

variable (p : Pilot γ P h k x v)
include p

variable [RegAPI]

theorem outer :
    Ev (Shop.Past (sec γ x v).g univ (fun _ => x.shop.out)) := by
  have w := p.hub.down (Nat.sub_le k 100)
  have s := (calm_le p.calm (Nat.sub_le k 100)).offset_input
    (p.tiny.mem.mono fun h => h.elim fun _ => Tri_per) (spend p.top p.tiny)
  exact s.outer w

theorem erased : Ev ((sec γ x v).Fit x.shop.erase) := by
  filter_upwards [p.calm.bend.erase, p.outer] with _ e g
  exact ⟨e.symm ▸ p.hub.equipped.good.erase, g, Shop.past_empty,
    fun _ _ _ => Shop.safe_erase⟩

theorem base_erased : Ev ((sec γ x v).Fit h.shop.erase) := by
  filter_upwards [p.calm.bend.erase, p.erased] with _ e g
  exact e ▸ g

variable [ClipAPI] [Wiring.API] [MoserAPI]

theorem wired :
    ∃ a : Edge, WireBox a.box (slot k) γ (tip h x) (tip 0 v) :=
  (wire_edge p.calm p.hub p.top p.tiny).exists

variable [LabelAPI]

theorem similar : (machine γ h).Similar (reg k) (sec γ x v) := by
  obtain ⟨_, w⟩ := p.wired
  refine (p.hub.label p.top.label).similar_of_duty γ p.top.threshold p.top.room
    (d := duty γ x v) (l := (sec γ x v).lc) p.calm.resemble
    (.of_forall fun _ _ => Frame.lc_good ..) ?_ ?_ ?_
  · change _ - (machine γ h).lc ≺₀g[_] _
    rw [← sec_zero]
    have z := p.top.cake w.lc
    exact z
  · rw [← duty_zero]
    have z := p.top.cake w.feed
    exact z
  · rw [← duty_zero]
    have z := p.top.cake w.recv
    exact z

theorem fit (e : Ev (Equipped γ x)) (fv : Ev (x.shop.FitsOn univ v)) :
    Ev ((sec γ x v).Fit x.shop) := by
  have per := p.similar.sender_per (p.hub.established p.top)
  filter_upwards [e, fv, p.outer, per, p.tiny.mem] with _ e f g h m
  obtain ⟨_, m⟩ := m
  exact ⟨e.good, g, e.inner_offset ((depth p.top).cd m) f,
    fun i hi => (duty γ x v).sender_safe e.good e.quiet (h i hi) hi⟩

theorem ready : Ev ((sec γ x v).Ready x.shop.erase (reg k) univ) :=
  let ⟨_, hr⟩ := p.similar.regular (p.hub.established p.top) p.erased
  hr.mono fun h => h.ready

theorem full (e : Ev (Equipped γ x)) (fv : Ev (x.shop.FitsOn univ v)) :
    Ev ((sec γ x v).Ready x.shop (reg k) univ) :=
  let ⟨_, hr⟩ := p.similar.regular (p.hub.established p.top) (p.fit e fv)
  hr.mono fun h => h.ready

theorem warm : Warm (sec γ x v) x.shop.erase (pitch k) (start k) univ := by
  obtain ⟨_, w⟩ := p.wired
  exact {
    high := (by norm_num : (30:ℝ) ≤ 500000).trans p.top.high
    gap := p.top.gap
    span := ev_const.mpr .univ
    st := ⟨_, p.calm.bend.erase.mono fun e => congrArg Shop.st e⟩
    regular := ⟨_, p.similar.regular (p.hub.established p.top) p.erased⟩
    actual := .of_forall rfl
    k := .of_forall rfl
    window := p.ready.mono fun h => h.window_univ
    fixed := ⟨_, p.similar.span.mono fun h _ => h⟩
    lc := (p.top.warm w.lc :)
    sender i _ := (p.top.warm (w.sender i) :)
  }

end Pilot
end

/-!
# Completing the secant estimate

We apply high-level linear stability at the pitch, to the secant along
a small displacement. Along with the time boot this gives bounds and
uniqueness in the mixed regularity class, even without compatibility
of inner boundary and geometry. With compatibility we also get grid
estimates, existence, retardation and exponential decay.
-/

section
open scoped SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
open Filter Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro
open scoped FastGround

attribute [local irreducible] Nat.sub

variable {γ k : ℕ} {h : Cell} {P : ℝ}

/-! ## From chord to machine -/

theorem sec_raw (γ : ℕ) (x : Cell) (v w : U) :
    (sec γ x v).raw w = chord γ x.scene x.u x.scene (x.u+v) w 0 := by
  rw [Machine.raw, show (sec γ x v).k = 0 from rfl, He.Damp.op_off, add_zero]
  funext t y
  unfold chord
  rw [post_eq, Signals.alloc_zero, add_zero]
  simp only [Pi.add_apply]
  exact congrArg₂ (· + ·) (WaveChoice.op_actual (sec γ x v).lc w t y)
    ((duty γ x v).delay_act x.scene w t y)

theorem machine_raw [ClipAPI] (γ : ℕ) (x : Cell) (w : U) :
    (machine γ x).raw w = (clip γ).deval x.scene x.u w := by
  rw [← sec_zero, sec_raw, add_zero]
  exact chord_diag ..

theorem answer_iff [RegAPI] [RunAPI] {x : Cell} {v : U} {r}
    (hk : Top k) (hr : (sec γ x v).Ready x.shop.erase r univ) (f w) :
    Answer γ k x v f w ↔
      (sec γ x v).Sol x.shop (pitch k) univ f w ∧ (Tower k univ).mem w := by
  have raw (cd : w.Class 2 univ) :=
    (funext fun t => hr.op_eq hr.window_univ cd (mem_univ t)).trans (sec_raw ..)
  constructor
  · intro a
    have cd := a.mem.elim fun _ h => (depth hk).cd h
    refine ⟨⟨tri_wave a.mem (by unfold order; omega) (cd.of_le (by decide)), a.fits, cd,
      fun t _ => ?_⟩, a.mem⟩
    rw [congrFun (raw cd) t]
    exact fun y => a.test t y
  · rintro ⟨s, m⟩
    refine ⟨m, s.fits, fun t y hy => ?_⟩
    rw [← raw s.smooth]
    exact s.eqn t trivial hy

theorem stable_iff [ClipAPI] [RunAPI] {r n}
    (hr : (machine γ h).Ready h.shop r univ) :
    Stable γ h n ↔ (machine γ h).NoTrail h.shop n 0 := by
  rw [Machine.noTrail_zero_iff]
  have e {w : U} (hw : w.Class 2 (Iic 0)) :
      EqOn ((machine γ h).op w) ((clip γ).deval h.scene h.u w) (Iic 0) := by
    rw [← machine_raw]
    obtain ⟨_, hr⟩ := hr
    exact (hr.mono (subset_univ _)).ready.op_eq hr.delay.window_Iic hw
  constructor
  · intro stable w s
    exact fun _ ht => stable w s.wave s.smooth s.fits
      (fun t ht y hy => by rw [← e s.smooth ht]; exact s.eqn t ht hy) _ ht
  · intro g w hw cd fit eqn t ht
    refine g w ⟨hw, fit, cd, fun t ht => ?_⟩ ht
    rw [e cd ht]
    exact fun y => eqn t ht y

theorem near_iff {E : Type} [NormedAddCommGroup E] {x : E} {y : Hy E} :
    Near (𝓝 x) y ↔ ‖y-x‖ ≺ 1 := by
  rw [← little_one_iff, ← Budget.little_base, tiny_iff]
  simp only [Near]
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]

theorem bend_iff {c c'} : Bend P c c' ↔ c.Halo P c' :=
  ⟨fun h => ⟨h.erase, fun x hx y hy => h.inside x hx y (near_iff.mpr hy)⟩,
   fun h => ⟨h.fixed, fun x hx y hy => h.inner x hx y (near_iff.mp hy)⟩⟩

theorem bend_self {c : Shop} (g : c.Good) (p : c.Periodic P) : Bend P c c :=
  bend_iff.mpr (g.halo p)

set_option synthInstance.maxSize 1024 in
theorem Hub.lit (w : Hub γ P h k) : Lit γ P h k h := by
  refine ⟨⟨bend_self w.equipped.good w.period.shop, ev_const.mpr w.shape,
    ev_const.mpr (.refl _), ev_const.mpr w.per, ?_, ?_⟩, ev_const.mpr w.equipped⟩
  · simp only [sub_self]; exact Score_valid.evValid.zero
  · simp only [sub_self]; exact Iso_evValid.zero

/-! ## Power from stability -/

theorem Top.high22 (hk : Top k) : 22 ≤ (pitch k : ℝ) :=
  le_trans (by norm_num) hk.high

theorem Top.high20 (hk : Top k) : 20 ≤ (pitch k : ℝ) :=
  le_trans (by norm_num) hk.high

theorem reaches (k : ℕ) : (pitch k : ℝ) ≤ reg k + 1 :=
  le_of_eq (sub_add_cancel _ _).symm

theorem Rating.zero [StabilityAPI] [ClipAPI] [RunAPI]
    (w : Rating γ P h k)
    (post : (machine γ h).Post h.shop P (reg k)) :
    (machine γ h).Zero h.shop P (pitch k) 0 :=
  (post.zero_iff (Top.high20 w.level) (reaches k)).mpr
    ((stable_iff post.ready).mp w.stable)

/-- Results of linear stability for use in the secant estimate. -/
structure Power (γ k : ℕ) (P : ℝ) (x : Hy Cell) (v : Hy U) : Prop where
  top : Top k
  answer : Ev (∀ f w, Answer γ k x v f w ↔
    (sec γ x v).Sol x.shop (pitch k) univ f w ∧ (Tower k univ).mem w)
  grasp : ∃ C : ℝ, Ev ((sec γ x v).Grasp x.shop (pitch k) C)
  warm : Warm (sec γ x v) x.shop.erase (pitch k) (start k) univ
  brisk : Ev (Equipped γ x) → Ev (x.shop.FitsOn univ v) →
    Machine.Brisk (sec γ x v) x.shop P (pitch k) univ 0

variable {x : Hy Cell} {v : Hy U}

theorem Pilot.power [RegAPI] [ClipAPI] [Wiring.API] [MoserAPI] [LabelAPI]
    [StabilityAPI] [RunAPI] (p : Pilot γ P h k x v) (w : Rating γ P h k)
    (post : (machine γ h).Post h.shop P (reg k))
    (upper : (machine γ h).Upper h.shop P (reg k) (pitch k) (sec γ x v) univ) :
    Power γ k P x v :=
  have z := w.zero post
  have halo := bend_iff.mp p.calm.bend
  ⟨p.top, p.ready.mono (fun h => answer_iff p.top h),
    StabilityAPI.grasp post p.top.high22 (reaches k) w.cold z le_rfl upper halo,
    p.warm,
    fun e f => StabilityAPI.high post p.top.high22 (reaches k) w.cold z
      upper halo (p.full e f)⟩

/-! ## Pricing the source -/

theorem ct_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ground E} (h : f.Class k univ) : Continuous f := by
  have hc : Continuous f.uncurry :=
    continuous_iff_continuousAt.mpr fun _ => (h.at (mem_univ _)).continuousAt
  refine continuous_pi fun y => ?_
  have c : Continuous (fun t : ℝ => tx t y) :=
    (txCLE 3).continuous.comp (continuous_id.prodMk continuous_const)
  simpa only [Function.comp_def, uncurry_tx] using hc.comp c

variable {f w : Hy U} {δ : Hy ℝ}

section
variable [RegAPI]

theorem top_tri (hk : Top k) (bf : f ≲g[Iso k univ] δ) (pf : Ev (f.Per univ)) :
    f ≲g[Tri (pitch k) (start k) univ] δ :=
  ((bf.iso_of_le (by have := hk.plus; omega : pitch k+1 ≤ k)).iso_tri pf).tri_of_le
    le_rfl (by unfold start pitch; omega)

theorem top_force (hk : Top k) {c : Hy Shop} (bf : f ≲g[Iso k univ] δ)
    (pf : Ev (f.Per univ)) (sf : Ev (∀ t, c.Safe t (f t))) :
    f ≲g[c.force (pitch k) univ] δ := by
  refine ((top_tri hk bf pf).tri_ws_zero.ws_of_le (sub_le_self _ zero_le_one) le_rfl).map ?_
  filter_upwards [bf.mem, sf] with _ h s _ b
  exact ⟨fun _ _ => s _, (ct_time (iso_cd h (by omega : 0+1 ≤ k))).continuousOn, b⟩

end

/-! ## Decay on the wave level -/

section

variable [GridAPI]
variable {I : Type} [Fintype I] {s α C d : ℝ}
open Machine

theorem coast {l : Machine I} {c} (g : l.Grid c P s univ α C)
    (hd : 0 ≤ d) (hα : α < -d) (hs : 20 ≤ s)
    {f w : Ground (I → ℝ)} {a A : ℝ} (sol : l.Sol c s univ f w)
    (hf : c.erase.force s univ f A) (off : ∀ t ≥ a, f t = 0) (b : ℝ) :
    Wave s (Ici b) w ((toll P α C / (-d-α)) * A * Real.exp (d * (a-b))) := by
  have hA := Shop.force_valid.nonneg hf
  have ht : 0 ≤ toll P α C := by
    have : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    unfold toll; positivity
  have hc := (sub_pos.mpr hα).le
  have hx := div_nonneg ht hc
  refine ⟨by positivity, sol.class_one.mono (subset_univ _), fun t hb => ?_⟩
  have hh : ∀ z, TorBall (sob (s-1)) (f z) ((A * Real.exp (d*a)) * Real.exp (-d*z)) := by
    intro z
    rcases le_total a z with h|h
    · rw [off z h]
      exact TorBall.zero.mono (by positivity)
    · refine (WS_apply hf.ws (mem_univ z)).mono ?_
      rw [mul_assoc, ← Real.exp_add, neg_mul, ← sub_eq_add_neg, ← mul_sub]
      exact le_mul_of_one_le_right hA (Real.one_le_exp (mul_nonneg hd (sub_nonneg.mpr h)))
  refine Phase.gauge_valid.mono
    (g.weigh_global (hα.trans_le (neg_nonpos.mpr hd))
      (by rwa [max_eq_left hs]) (by rw [max_eq_left hs]; exact ⟨_, hf⟩)
      hα hh t)
    (le_trans (b := toll P α C / (-d-α) * A * Real.exp (d*(a-t))) ?_ ?_)
  · rw [mul_sub, sub_eq_add_neg (d*a), ← neg_mul, Real.exp_add]; exact le_of_eq (by ring)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hb a) hd)) (mul_nonneg hx hA)

theorem coast_bound {l : Hy (Machine I)} {c : Hy Shop} (g : Ev (l.Grid c P s univ α C))
    (hd : 0 ≤ d) (hα : α < -d) (hs : 20 ≤ s)
    {f w : Hy (Ground (I → ℝ))} (sol : Ev (l.Sol c s univ f w))
    (hf : f ≲g[c.erase.force s univ] δ)
    {a : Hy ℝ} (off : Ev (∀ t ≥ a, f t = 0)) (b : Hy ℝ) :
    w ≲g[Wave s (Ici b)] (δ * Real.exp (d * (a-b))) := by
  obtain ⟨A, hA, ha⟩ := hf
  refine ⟨(toll P α C / (-d-α)) * A * Real.exp (d * (a-b)), ?_, Budget.Bound.mul ?_ (.refl _)⟩
  · exact filter_all _i => coast ¡g hd hα hs ¡sol ¡hA ¡off b
  · simpa only [one_mul] using (Budget.Bound.const (toll P α C / (-d-α))).mul ha

end

theorem late {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s d : ℝ} {j : ℕ} {f : Hy (Ground E)} (hf : f ≲g[Tri s j univ] δ)
    {a : Hy ℝ} (off : Ev (∀ t ≥ a, f t = 0)) (hd : 0 ≤ d) (b : Hy ℝ) :
    f ≲g[Tri s j (Ici b)] (δ * Real.exp (d * (a-b))) := by
  rcases ev_or.mp (.of_forall (le_total a b)) with h|h
  · exact Tri_evValid.zero.tri_congr
      (filter_all _i => fun _ ht => ((¡off) _ ((¡h).trans ht)).symm)
  · refine (hf.tri_mono (.of_forall (fun _ => trivial))).trans (Budget.Bound.of_abs_le ?_)
    filter_upwards [h] with _ h
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hd (sub_nonneg.mpr h)))

theorem exp_move {a b t : Hy ℝ} {d : ℝ}
    (hd : 0 ≤ d) (ht : Ev (b ≤ t+P)) :
    Real.exp (d*(a-t)) ≲[Budget.base] Real.exp (d*(a-b)) := by
  refine Budget.bound_base.mpr ⟨Real.exp (d*P), Real.exp_pos _, ?_⟩
  filter_upwards [ht] with _ h
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    ← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [h]) hd)

/-! ## From power to supply -/

namespace Power

variable (p : Power γ k P x v)
include p

theorem sol (a : Ev (Answer γ k x v f w)) :
    Ev ((sec γ x v).Sol x.shop (pitch k) univ f w) :=
  filter_all _i => (((¡p.answer) _ _).mp ¡a).1

variable [RegAPI] [ParaPhysAPI] [TorBoxAPI] [BoxAPI]

theorem price (hw : Ev ((sec γ x v).Sol x.shop (pitch k) univ f w))
    (pf : Ev (f.Per univ)) (hf : f ≲g[Iso k univ] δ) :
    w ≲g[Tower k univ] δ := by
  rw [Tower, ← p.top.time]
  refine p.warm.boot (hw.mono fun h => h.erase) ?_
    ((top_tri p.top hf pf).tri_of_le (by linarith only) le_rfl)
  obtain ⟨A, ha, b⟩ := top_force p.top (c := x.shop.erase) hf pf
    (.of_forall fun _ => Shop.safe_erase)
  obtain ⟨C, g⟩ := p.grasp
  exact ⟨C*A, filter_all _i => (¡g) ¡hw ¡ha,
    by simpa only [one_mul] using (Budget.Bound.const C).mul b⟩

theorem unique : Ev (∀ f w z, Answer γ k x v f w → Answer γ k x v f z → w = z) := by
  refine ev_forall.mpr fun f => ev_forall.mpr fun w => ev_forall.mpr fun z =>
    ev_imp.mpr fun a => ev_imp.mpr fun b => ?_
  have dif : Ev ((sec γ x v).Sol x.shop (pitch k) univ 0 (w-z)) := by
    filter_upwards [p.sol a, p.sol b] with _ a b
    exact sub_self f ▸ a.sub b
  have pr := spend p.top (p.price dif (.of_forall fun _ _ => TPer.zero)
    (δ := 0) Iso_evValid.zero)
  exact (Iso_evValid.zero_iff.mp pr).mono fun h => funext fun t => funext fun y =>
    sub_eq_zero.mp (norm_le_zero_iff.mp (Iso_eval h (mem_univ t) y))

variable [GridAPI]

theorem ex (g : Machine.Brisk (sec γ x v) x.shop P (pitch k) univ 0)
    (hf : Ev (Force x f)) (hm : Ev ((Iso k univ).mem f)) :
    ∃ w : Hy U, Ev (Answer γ k x v f w) := by
  obtain ⟨r, b⟩ := ev_exists.mp hm
  have pf := hf.mono fun h => h.per
  have ff := top_force p.top (.of_ball b) pf (hf.mono fun h => h.safe)
  have s := g.retard p.top.high20 ff.mem
  have m := (p.price s pf (.of_ball b)).mem
  exact ⟨_, filter_all _i => ((¡p.answer) _ _).mpr ⟨¡s, ¡m⟩⟩

omit [RegAPI] [ParaPhysAPI] [TorBoxAPI] [BoxAPI] in
theorem retarded (g : Machine.Brisk (sec γ x v) x.shop P (pitch k) univ 0)
    (a : Ev (Answer γ k x v f w)) : Ev (Retarded P f w) := by
  obtain ⟨_, h, _, g⟩ := g
  filter_upwards [g, p.sol a] with _ g s
  intro n hf t ht
  refine g.zero_past h (z := n*P) ?_ ht
  rw [max_eq_left p.top.high20]
  exact (s.mono (subset_univ _)).congr_force fun t ht y _ => congrFun (hf t ht) y

omit [RegAPI] [ParaPhysAPI] [TorBoxAPI] [BoxAPI] [GridAPI] p in
private theorem span_Ici (a : ℝ) : Span (Ici a) :=
  let ⟨b, h⟩ := exists_gt a
  ⟨convex_Ici _, a, self_mem_Ici, b, h.le, h.ne⟩

theorem decays (g : Machine.Brisk (sec γ x v) x.shop P (pitch k) univ 0)
    (a : Ev (Answer γ k x v f w))
    (pf : Ev (f.Per univ)) (hf : f ≲g[Iso k univ] δ) :
    ∃ d > (0 : ℝ), ∀ A B : Hy ℝ, Ev (∀ t ≥ A, f t = 0) →
      w ≲g[Tower k (Ici B)] (δ * Real.exp (d*(A-B))) := by
  obtain ⟨α, hα, _, g⟩ := g
  obtain ⟨d, hd, hd'⟩ := exists_between (neg_pos.mpr hα)
  refine ⟨d, hd, fun A B off => ?_⟩
  let i : Hy ℤ := ⌊B/P⌋
  let t : Hy ℝ := i*P
  have hP := ev_const.mp (g.mono fun h => h.period)
  have lo : Ev (t ≤ B) := .of_forall ((le_div_iff₀ hP).mp (Int.floor_le _))
  have hi : Ev (B ≤ t+P) := by
    apply Ev.of_forall
    intro
    have h := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (B/P))
    simpa only [add_mul, one_mul] using h.le
  have warm := p.warm.mono (T' := Ici t)
    (.of_forall (fun _ => trivial)) (.of_forall (span_Ici _))
    (g.mono fun h => Delay.window_Ici (h.aligned.int_mul i))
  have s := p.sol a
  have coast := coast_bound g hd.le (by linarith only [hd']) p.top.high20 s
    (top_force p.top hf pf (.of_forall fun _ => Shop.safe_erase)) off t
  have b := warm.boot (s.mono fun h => h.erase.mono (subset_univ _)) coast
    (late ((top_tri p.top hf pf).tri_of_le (by linarith only) le_rfl) off hd.le t)
  rw [p.top.time] at b
  exact (b.tri_mono (lo.mono fun h => Ici_subset_Ici.mpr h)).trans
    ((Budget.Bound.refl δ).mul (exp_move hd.le hi))

theorem supply : Supply γ k P x v where
  unique := p.unique
  bound a := p.price (p.sol a)
  extra e hv _ hf m :=
    let g := p.brisk e hv
    ⟨p.ex g hf m, fun a => ⟨p.retarded g a, fun _ => p.decays g a (hf.mono fun h => h.per)⟩⟩

end Power
end

/-!
# Using an inner set of sensors

Propagate zero in a smaller chamber if the full delay only senses there.
Use grid decay from arbitrarily early times with bounded data, with
ordinary uniqueness on finite slabs of the smaller chamber.
This yields the interior estimate via the full-chamber linear correction.
-/

section
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
open Filter Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro Machine
open scoped FastGround

/-! ## Interior uniqueness lemma -/

section

variable {I : Type} [Fintype I]
variable {l : Machine I} {c d : Shop} {r s : ℝ}
  {u : Ground (I → ℝ)}

def Watches (l : Machine I) (d : Shop) : Prop :=
  ∀ i < l.delay.count, ∀ t, EqOn (l.delay.sensor i t) 0 (cube \ d.out)

theorem pair20 {T} (h : (Wave 20 T).mem u) (z) (hz : z ∈ T) :
    (Phase.gauge 20).mem (u.pair z) :=
  h.imp fun _ h => h.pair z hz

variable [StateAPI] [DelayAPI]

theorem inside {a z : ℝ} (h : l.Ready d r (Icc a z)) (ha : l.Aligned a) (haz : a < z)
    (hw : Watches l d)
    (cu : u.Class 2 (Icc a z)) (mu : (Wave 20 (Icc a z)).mem u)
    (eu : l.Eqn d (Icc a z) 0 u)
    {v : Ground (I → ℝ)}
    (cv : v.Class 2 (Icc a z)) (mv : (Wave 20 (Icc a z)).mem v)
    (ev : l.Eqn d (Icc a z) 0 v)
    (same : EqOn (u a) (v a) d.out ∧ EqOn (u.dt a) (v.dt a) d.out) :
    d.cutPair (u.pair z) = d.cutPair (v.pair z) := by
  have hz := right_mem_Icc.mpr haz.le
  have dt := (cu.of_le (by decide)).dt_sub (cv.of_le (by decide))

  obtain ⟨e, f⟩ := DelayAPI.vanish h ha haz (fun _ hi t _ => hw _ hi t)
    (cu.sub cv) (Wave_valid.sub_mem mu mv)
    (fun _ hy => sub_eq_zero.mpr (same.1 hy))
    (by rw [dt (left_mem_Icc.mpr haz.le)]
        exact fun _ hy => sub_eq_zero.mpr (same.2 hy))
    (by simpa only [sub_zero] using eu.sub ev) z hz
  rw [dt hz] at f
  exact (StateAPI.cut_congr h.shop (pair20 mu z hz) (pair20 mv z hz)).mpr
    ⟨fun _ hy => sub_eq_zero.mp (e hy), fun _ hy => sub_eq_zero.mp (f hy)⟩

variable [GridAPI] [RunAPI]

theorem interior_zero {α P C : ℝ}
    (g : l.Grid c P s univ α C) (hα : α < 0) (hs : 20 ≤ s)
    (h : l.Ready d r univ) (sub : d.out ⊆ c.out) (hw : Watches l d)
    (cu : u.Class 2 univ) (mu : (Wave s univ).mem u)
    (safe : ∀ t, c.Safe t (u t) ∧ c.Safe t (u.dt t))
    (eu : l.Eqn d univ 0 u)
    (z : ℝ) : EqOn (u z) 0 d.out := by
  have hc := g.can.ready.shop
  have mu' := Wave_mem_of_le mu hs
  suffices cut : d.cutPair (u.pair z) = 0 by
    have zero : d.cutPair (0 : Phase (I → ℝ)) = 0 :=
      Shop.cutPair_of_state (s := 0) (t := 0) Shop.state_valid.zero_mem
    exact ((StateAPI.cut_congr h.shop (pair20 mu' z trivial)
      Phase.gauge_valid.zero_mem).mp (cut.trans zero.symm)).1
  obtain ⟨A, ma⟩ := mu
  obtain ⟨B, _, bc⟩ := StateAPI.cut_bound I c.st s
  obtain ⟨D, _, bd⟩ := StateAPI.cut_bound I d.st s
  refine StateAPI.phase_separated (s := s) (Phase.gauge_valid.closed ?_)
  intro ε he
  have lim : Tendsto
      (fun t => D * (toll P α C * (Real.exp (α * t) * (B * A)))) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, Function.comp_def, id_eq] using
      (((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hα)).mul_const
        (B * A)).const_mul (toll P α C)).const_mul D
  obtain ⟨t, ht⟩ := eventually_atTop.mp
    ((lim.eventually (gt_mem_nhds he)).and (eventually_gt_atTop 0))
  let i := ⌊(z-t)/P⌋
  let a := (i : ℝ) * P
  obtain ⟨small, pos⟩ := ht (z-a)
    (le_sub_comm.mp ((le_div_iff₀ g.period).mp (Int.floor_le _)))
  have haz := sub_pos.mp pos
  have ha : l.Aligned a := g.aligned.int_mul i
  have ma0 := pair20 mu' a trivial
  have cut := StateAPI.cut_mem hc hs ⟨_, ma.pair a trivial⟩ (safe a).1 (safe a).2
  obtain ⟨v, sv, init⟩ : ∃ v, l.Sol c s (Icc a z) 0 v ∧ v.pair a = c.cutPair (u.pair a) :=
    ⟨_, (g.can.mono (subset_univ _)).solve haz ha hs cut Shop.force_valid.zero_mem⟩
  have mv := Wave_mem_of_le sv.wave hs
  have mv0 := pair20 mv a (left_mem_Icc.mpr haz.le)
  have agree := (StateAPI.cut_congr hc ma0 mv0).mp
    (by rw [init, Shop.cutPair_of_state cut])
  have id := inside (h.mono (subset_univ _)) ha haz hw
    (cu.mono (subset_univ _)) (Wave_mem_mono mu' (subset_univ _))
    (eu.mono (subset_univ _)) sv.smooth mv
    (fun _ ht => (sv.eqn _ ht).mono sub)
    ⟨agree.1.mono sub, agree.2.mono sub⟩
  have bound := GridAPI.weigh_exp (i := i) (j := ⌈z/P⌉)
    g (subset_univ _) haz.le ((div_le_iff₀ g.period).mp (Int.le_ceil _))
    (sv.of_le hs) (A := B*A)
    (by rw [init]; exact bc hc rfl ma0 (ma.pair a trivial))
    Shop.force_valid.zero_mem hα (B := 0) (fun _ _ => by rw [zero_mul]; exact .zero)
  rw [zero_mul, zero_div, add_zero] at bound
  rw [id]
  exact Phase.gauge_valid.mono
    (bd h.shop rfl (pair20 mv z (right_mem_Icc.mpr haz.le)) bound) small.le

end

/-! ## Stationary application -/

attribute [local irreducible] Nat.sub

variable {γ k : ℕ} {h : Cell} {P : ℝ}

theorem answers [SupplyAPI] [RegAPI] (r : Rating γ P h k) :
    ∃ C : ℝ, ∀ (f : U) (A : ℝ), Force h f → Iso k univ f A →
      ∃ v, Answer γ k h 0 f v ∧ Iso (k-100) univ v (C*A) := by
  have lit := r.hub.lit
  have s := SupplyAPI.at_zero r lit.calm
  obtain ⟨C, hC⟩ := exists_near (atTop : Filter ℝ)
  refine ev_const.mp (ev_exists.mpr ⟨C, ev_forall.mpr fun f => ev_forall.mpr fun A =>
    ev_imp.mpr fun hf => ev_imp.mpr fun b => ?_⟩)
  obtain ⟨v, av⟩ := (s.extra lit.equipped (.of_forall (fitting _).zero_mem.2) hf
    (b.mono fun h => ⟨_, h⟩)).1
  have price := spend r.level (s.bound av (hf.mono fun h => h.per) (.of_ball b))
  obtain ⟨c, _, bd⟩ := Iso_evValid.bound_iff.mp price
  filter_upwards [b, av, bd, hC.tendsto.eventually (eventually_ge_atTop c)]
    with _ b a d hc
  have pos := Iso_valid.nonneg b
  rw [abs_of_nonneg pos] at d
  exact ⟨_, a, Iso_valid.mono d (mul_le_mul_of_nonneg_right hc pos)⟩

theorem watches (γ : ℕ) (h : Cell) {d : Shop}
    (sens : ∀ z ∈ h.scene.sensors, sp z ∈ d.out) :
    Watches (machine γ h) d := by
  intro i _ t y hy
  by_contra ne
  have m : tx t y ∈ footprint ((machine γ h).delay.sensor i) :=
    ⟨subset_tsupport _ (show ((machine γ h).delay.sensor i).uncurry (tx t y) ≠ 0 by
      rw [uncurry_tx]; exact ne), show sp (tx t y) ∈ cube by rw [sp_tx]; exact hy.1⟩
  have g := sens _ (((clip γ).duty h.scene h.u).delay_sensor_subset _ i m)
  rw [sp_tx] at g
  exact hy.2 g

theorem estimate [SupplyAPI] [RegAPI] [RunAPI] [ClipAPI] [LabelAPI]
    [StabilityAPI] [He.RenewalAPI] [StateAPI] [GridAPI] [DelayAPI]
    {O : Set (V 3)}
    (r : Rating γ P h k) (post : (machine γ h).Post h.shop P (reg k))
    (sub : O ⊆ h.shop.out) (inward : ∃ st : Stencil 3, st.Inward O)
    (past : Shop.Past (optic γ h.u) univ (fun _ => O))
    (sens : ∀ z ∈ h.scene.sensors, sp z ∈ O) :
    ∃ C : ℝ, ∀ {f w : U} {A : ℝ},
      w.Per univ → (Iso k univ).mem w →
      (∀ t, h.shop.Safe t (w t)) →
      Force h f → Iso k univ f A →
      (∀ t, EqOn ((clip γ).deval h.scene h.u w t) (f t) O) →
      ∃ v : U, (∀ t, EqOn (w t) (v t) O) ∧ Iso (k-100) univ v (C*A) := by
  have hk : Top k := r.level
  obtain ⟨st, hst⟩ := inward
  let d := { h.shop.erase with out := O, st := st }
  have fit : (machine γ h).Fit d :=
    ⟨⟨hst, r.hub.equipped.good.erase.inner, fun _ => empty_subset _⟩,
     past, Shop.past_empty, fun _ _ _ _ hx => False.elim hx⟩
  have ready := (r.hub.established hk).regular fit
  obtain ⟨α, hα, _, g⟩ := post.grid hk.high22 (reaches k) r.cold (r.zero post)
  obtain ⟨C, ex⟩ := answers r
  refine ⟨C, ?_⟩
  intro f w A pw mw sw ff bf ew
  obtain ⟨v, av, bv⟩ := ex f A ff bf
  have hr : (sec γ h 0).Ready h.shop.erase (reg k) univ := by
    rw [sec_zero]
    exact post.ready.erase
  have sol := ((answer_iff hk hr f v).mp av).1
  rw [sec_zero] at sol
  have cw : w.Class 2 univ := iso_cd mw (by omega)
  have mw' : (Wave (pitch k) univ).mem w :=
    iso_wave mw pw (by have := hk.plus; omega) (by have := hk.plus; omega)
  have ew' : (machine γ h).Eqn d univ f w := by
    intro t ht
    rw [post.ready.op_eq post.ready.window_univ cw ht, machine_raw]
    exact ew t
  have ev : (machine γ h).Eqn d univ f v :=
    fun t ht => (sol.eqn t ht).mono sub
  have cu := cw.sub sol.smooth
  have su : ∀ t, h.shop.Safe t ((w-v) t) :=
    fun t => (sw t).sub (sol.fits t trivial).1.2
  have eq := interior_zero g hα hk.high20 ready sub (watches _ _ sens)
    cu (Wave_valid.sub_mem mw' sol.wave)
    (fun t => ⟨su t, r.hub.equipped.safe_dt cu su t⟩)
    (by simpa only [sub_self] using ew'.sub ev)
  exact ⟨_, fun t _ hy => sub_eq_zero.mp (eq t hy), bv⟩

end

/-!
# Regularity restoration

A profile solving the nonlinear chamber equation, with high regularity
inner data and forcing and on which the cold bounds hold successively,
gains high regularity. We do not solve any higher-regularity equation by
nonlinear inversion. Instead, use regularity gain after paralinearization,
and an upgrade theorem for the resulting para machine (StabilityAPI).

To see this, suppose the field is known at wave level s.

* Bootstrap in time for the quasilinear wave to reach nearly as many time
  derivatives.
* Apply nonlinear paralinearization. Its error has H^s regularity
  since the environment has this regularity and jet terms have at least
  s−2 derivatives.
* Subtract a more regular profile agreeing on the inner chamber; its
  para image also has this regularity. Thus the equation for this
  difference has the right force for s+1. Use inward locality to
  check vanishing on the inner chamber.
-/

open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

open Branching.Ultra SmoothBranching.Ultra Branching.Micro SmoothBranching.Micro
open scoped FastGround

private theorem cast_nn (n : ℕ) : (0 : ℝ) ≤ n := Nat.cast_nonneg _

section

open SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice
variable {I : Type} [Fintype I]

theorem inward_resid [ParaPhysAPI] {c d : ParaCfg 3}
    {O} (hc : c.stencil.Inward O) (hd : d.stencil.Inward O)
    {l : V 3 → LC I ℝ} {j : V 3 → Jet2 (I → ℝ)}
    (hl : (torGauge (sob 6)).mem l) (hj : (torGauge (sob 6)).mem j)
    (hz : EqOn j 0 O) : EqOn ((para c d).resid l j) 0 O := by
  obtain ⟨_,hl⟩ := hl
  obtain ⟨_,hj⟩ := hj
  intro x hx
  have h {p : ParaCfg 3} (hp : p.stencil.Inward O)
      (L : Jet2 (I → ℝ) →ₗ[ℝ] Jet2 (I → ℝ)) :
      p.phys (LC.residL I ℝ ∘ l) (L ∘ j) x = 0 :=
    p.phys_local (O := O) ⟨hp.torOpen, fun i _ h => hp.sub i (subset_closure h)⟩ hp.torOpen
      (by norm_num) (by norm_num)
      ⟨_, TorBall.clm hl (LC.residL I ℝ)⟩
      ⟨_, TorBall.clm hj L.toContinuousLinearMap⟩
      (.inr fun _ h => (congrArg L (hz h)).trans (map_zero L)) hx
  rw [resid_apply, physAccel_apply, hz hx]
  simp [physMul,mainT,potT,h hc,h hd]

def cfg (st : Stencil 3) : ParaCfg 3 := ⟨st,0,true⟩

def filterMachine (l : Machine I) (st : Stencil 3) : Machine I :=
  { l.free with choice := .para (cfg st) (cfg st) }

variable {st : Stencil 3} {l : Machine I}

omit [Fintype I] in
theorem filterMachine_para : (filterMachine l st).Para := ⟨(by intro h; cases h), rfl⟩

theorem filterMachine_op (hk : l.k = 0) {u} (hu : u.Class 2 univ) :
    (filterMachine l st).op u = (para (cfg st) (cfg st)).op l.lc u := by
  funext t
  rw [filterMachine_para.2.op_apply hu trivial, show (filterMachine l st).k = 0 from hk, He.Damp.op_off,
    Pi.zero_apply, add_zero]
  rfl

theorem filterMachine_stationary {c P} (h : l.Stationary c P) (hs : c.Accepts st) :
    (filterMachine l st).Stationary c P where
  pos := h.pos
  periodic := { h.periodic.free with }
  periodic_shop := h.periodic_shop
  basic := h.basic.imp fun _ r =>
    { r.free with
      choice := rfl
      stencil := fun _ _ e => by cases e; exact ⟨hs,hs⟩ }

end

set_option synthInstance.maxSize 1024

attribute [local irreducible] Nat.sub

theorem fixed_rig {B : Hy Box} {s : Scene} {P : ℝ} {k j : ℕ} (dim : Std 0 B.dim)
    (shape : Shape k s) (period : s.Periodic P) (le : j+1 ≤ k) :
    Rig B j s.setup s :=
  rig dim (.of_forall fun _ => .refl _) (.of_forall fun _ => shape)
    ((Score_valid.bound_const (shape.score period)).const_box (.of_forall Score_valid) _) le

structure Restoration (γ : ℕ) (P : ℝ) (x : Cell) (j k : ℕ)
    (f v : U) (st : Stencil 3) : Prop where
  hi : 600000 ≤ j
  le : j ≤ k
  hub : Hub γ P x j
  shape : Shape k x.scene
  accept : x.shop.Accepts st
  post : (machine γ x).Post x.shop P Machine.threshold
  cold : ∀ n ∈ Icc (j-1000) k, Cold γ P x n
  canon : ∀ t, x.shop.Canon (x.u t)
  fits : x.shop.FitsOn univ (x.u - v)
  vp : v.Per univ
  vi : (Iso k univ).mem v
  fp : f.Per univ
  fi : (Iso k univ).mem f
  eval : ∀ t, EqOn ((clip γ).eval x.scene x.u t) (f t) x.shop.out

def load (γ : ℕ) (x : Cell) (f v : U) (st : Stencil 3) : U :=
  let T := (filterMachine (machine γ x) st).op
  f - ((clip γ).eval x.scene x.u - T x.u) - T v

theorem small_cfg {st : Stencil 3} : ParaCfg.SmallCfg .base (cfg st) :=
  ⟨⟨_, .of_forall rfl⟩, Budget.base.of_bound (.const _)⟩

namespace Restoration
open scoped SmoothBranching.RealLinear

variable {γ j k n : ℕ} {P : ℝ} {x : Cell} {f v : U} {st : Stencil 3}
  (h : Restoration γ P x j k f v st)

local notation "B" => Box.unit ∅
local notation "S" => (n : ℝ) + 12
local notation "ECH" => Doctrine.env (clip γ) x.scene x.u

include h

theorem cd : x.u.Class 2 univ :=
  Iso_class (Iso_of_le h.hub.iso.choose_spec ((by decide : 2+1 ≤ 600000).trans h.hi))
    isOpen_univ

theorem vcd : v.Class 2 univ :=
  Iso_class (Iso_of_le h.vi.choose_spec
    ((by decide : 2+1 ≤ 600000).trans (h.hi.trans h.le))) isOpen_univ

variable [RegAPI]

theorem cargo2 : Cargo B 2 x.u :=
  Cargo.fixed (.const _) h.hub.iso h.hub.per ((by decide : 2+13 ≤ 600000).trans h.hi)

theorem cargoF (le : n+13 ≤ k) : Cargo B n f :=
  Cargo.fixed (.const _) h.fi h.fp le

theorem cargoV (le : n+13 ≤ k) : Cargo B n v :=
  Cargo.fixed (.const _) h.vi h.vp le

variable [ClipAPI] [Wiring.API]

theorem env (le : n+14 ≤ k) : Cargo B n ECH :=
  (fixed_rig (.const _) h.shape h.hub.period.scene le).env γ h.cargo2 le_rfl

theorem compact : BoxCompact B univ (fun t y => (ECH t y, x.u t y)) :=
  let ⟨_,hK,h⟩ := ((h.env ((by decide : 2+14 ≤ 600000).trans
    (h.hi.trans h.le))).prod h.cargo2).compact
  ⟨_,hK,h.mono fun h _ i t _ => h i t⟩

theorem boot [ParaPhysAPI] [MoserAPI] (le : n+14 ≤ k)
    (hu : (Wave S univ).mem x.u) : Cargo B n x.u := by
  have kit₀ := kit (c := x.shop) (j := n) (by rlinear) (.of_forall .univ)
    (.of_forall h.hub.equipped.good) ⟨_, .of_forall rfl⟩ (Wave_valid.bound_const hu)
    (.of_forall h.cd) (.of_forall fun _ _ => h.canon _)
  refine ⟨.const _, (kit₀.boot_form (ClipAPI.regular γ) (.of_forall le_rfl)
    h.compact (fun _ hi _ => (h.env le).tri.box_tri_ws (by rlinear) hi) ?_).box_tri_of_le
    le_rfl (by omega)⟩
  exact Boot.Charge.congr (f := f)
    (fun _ hi _ => Boot.rep ((h.cargoF (by omega)).tri.box_tri_ws (by rlinear) hi))
    (.of_forall fun _ t _ => (h.eval t).symm)

theorem wsdata (le : n+14 ≤ k) (lo : 3 ≤ n)
    (hu : Cargo B n x.u) :
    (clip γ).form.WSData .base B (S-3) 1 univ ECH x.u where
  regular := ClipAPI.regular _
  order := by rlinear [cast_nn n]
  dim := ⟨_, .of_forall le_rfl⟩
  env := (h.env le).tri.box_tri_ws (by push_cast; rlinear) (by omega)
  jet := (((hu.tri.box_tri_of_le le_rfl (by omega)).box_tri_j2x
    (.of_forall fun _ => h.cd) (.of_forall .univ)).box_tri_ws (by push_cast; rlinear) le_rfl)
  compact := h.compact

local notation "L" => machine γ x
local notation "M" => filterMachine L st

omit [RegAPI] [ClipAPI] [Wiring.API] in
theorem equation : (M).Eqn x.shop univ (load γ x f v st) (x.u-v) := by
  intro t _ y hy
  simp only [load,map_sub,Pi.sub_apply,h.eval t hy]
  abel

variable [ParaPhysAPI] [MoserAPI]

theorem load_ws [WaveRegAPI] [ParaNonlinearAPI] (le : n+17 ≤ k)
    (lo : 3 ≤ n) (hu : Cargo B n x.u) :
    (WS S 1 univ).mem (load γ x f v st) := by
  have b := h.wsdata (by omega) lo hu
  have gain : NonlinearGain 3 (S-3) (S-3) S := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast lo
    constructor <;> push_cast <;> rlinear [this]
  have g := b.remainder ((h.env (n := n+1) (by omega)).tri.box_tri_ws
    (by push_cast; rlinear) (by omega)) gain
    (small_cfg (st := st)) small_cfg (.of_forall rfl)
  have tv := (h.cargoV (n := n+3) (by omega)).tri
  have c : Ev ((B).At (v.Class 2 univ)) := .of_forall fun _ => h.vcd
  have d := tv.box_tri_dt (.of_forall fun _ => h.vcd.of_le (by decide)) (.of_forall .univ)
  have dd := d.box_tri_dt (.of_forall fun _ => h.vcd.dt) (.of_forall .univ)
  have pv := (b.coeff.box_ws_of_le (by rlinear [cast_nn n]) le_rfl).box_ws_op_para (u := v) (s := S)
    ((tv.box_tri_j2x c (.of_forall .univ)).box_tri_ws
      (by push_cast; rlinear) (by omega))
    (dd.box_tri_ws (by push_cast; rlinear) (by omega))
    (.of_forall fun _ _ _ _ => (ClipAPI.regular γ).coeff_tt ..)
    c (by rlinear [cast_nn n]) (small_cfg (st := st))
    (small_cfg (st := st)) b.powClosed
  unfold load
  dsimp only
  have lk : (L).k = 0 := rfl
  rw [filterMachine_op lk h.cd, filterMachine_op lk h.vcd]
  exact WS_valid.sub_mem (WS_valid.sub_mem
    (ev_const.mp ((h.cargoF (n := n+1) (by omega)).tri.box_tri_ws (by push_cast; rlinear)
      (by omega)).of_const_box.mem)
    (ev_const.mp g.of_const_box.mem))
    (ev_const.mp pv.of_const_box.mem)

theorem load_safe (le : n+17 ≤ k) (lo : 3 ≤ n)
    (hu : Cargo B n x.u) (t : ℝ) :
    x.shop.Safe t (load γ x f v st t) := by
  have lc : (WS 6 1 univ).mem (L).lc := ev_const.mp
    ((h.wsdata (by omega) lo hu).coeff.box_ws_of_le (by rlinear [cast_nn n]) le_rfl).of_const_box.mem
  have b := (hu.sub (h.cargoV (by omega))).down lo
  have hj : (WS 6 0 univ).mem (x.u-v).j2 := ev_const.mp
    (((b.j2 (k := 1) le_rfl).tri.box_tri_ws
      (by norm_num) (by decide)).of_const_box.mem)
  intro y hy
  rw [← h.equation t trivial (h.hub.equipped.good.sub t hy), filterMachine_op
    (show (L).k = 0 from rfl) (h.cd.sub h.vcd), WaveChoice.op_apply]
  exact inward_resid (h.accept.inner t) (h.accept.inner t)
    ⟨_, WS_apply lc.choose_spec trivial⟩ ⟨_, WS_apply hj.choose_spec trivial⟩
    (fun _ hz => h.hub.equipped.safe_j2 (h.cd.sub h.vcd)
      (fun _ => (h.fits _ trivial).1.2) t _ hz) hy

variable [WaveRegAPI] [ParaNonlinearAPI]

theorem load_force (le : n+17 ≤ k) (lo : 3 ≤ n) (hu : Cargo B n x.u) :
    (x.shop.force ((n+1 : ℕ)+12) univ).mem (load γ x f v st) := by
  obtain ⟨_,hw⟩ := h.load_ws le lo hu
  refine ⟨_, fun _ _ => h.load_safe le lo hu _, ?_, WS_of_le hw (by push_cast; rlinear)
    (by decide)⟩
  obtain ⟨_,_,m⟩ := Tri_iso (E := G) 1
  exact (ct_time (Iso_class (k := 0)
    (m (Tri_of_le (WS_tri hw) (by push_cast; rlinear [cast_nn n]) le_rfl)) isOpen_univ)).continuousOn

variable [StabilityAPI]

theorem step (lo : j ≤ n+17) (le : n+17 ≤ k)
    (hu : (Wave S univ).mem x.u) :
    (Wave ((n+1 : ℕ)+12) univ).mem x.u := by
  have hi := h.hi
  have hin : (20 : ℝ) ≤ n := by exact_mod_cast (show 20 ≤ n by omega)
  have hv (m : ℕ) (hm : m ≤ n+1) : (Wave (↑m+12) univ).mem v := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      iso_wave h.vi h.vp (n := m+12) (by omega) (by omega)
  have cold (m : ℕ) (floor : n ≤ m) (hm : m ≤ n+1) :
      (M).Cold x.shop P (↑m+12) 0 := by
    simpa only [Cold,Nat.cast_add,Nat.cast_ofNat] using!
      h.cold (m+12) ⟨by omega,by omega⟩
  have gt := Nat.le_succ n
  have hf := h.load_force le (by omega) (h.boot (by omega) hu)
  have sol := StabilityAPI.upgrade_para (filterMachine_stationary h.post.stationary h.accept)
    h.post.period filterMachine_para rfl h.post.regular
    (by rlinear [hin]) (by push_cast; rlinear) (cold _ le_rfl gt) (cold _ gt le_rfl)
    ⟨Wave_valid.sub_mem hu (hv _ gt), h.fits, h.cd.sub h.vcd, h.equation⟩ hf
  exact sub_add_cancel x.u v ▸ Wave_valid.add_mem sol.wave (hv _ le_rfl)

theorem restored : Cargo B (k-17) x.u := by
  have hi := h.hi
  have hk := h.le
  refine h.boot (by omega) ?_
  suffices ∀ m : ℕ, j-17 ≤ m → m+17 ≤ k → (Wave (↑m+12) univ).mem x.u from
    this _ (by omega) (by omega)
  intro m lo
  induction m, lo using Nat.le_induction with
  | base =>
      intro _
      simpa only [Nat.cast_add,Nat.cast_ofNat] using
        iso_wave h.hub.iso h.hub.per (n := j-17+12) (by omega) (by omega)
  | succ m lo ih =>
      intro le
      exact h.step (by omega) (by omega) (ih (by omega))

theorem persist : (Iso (k-50) univ).mem x.u :=
  ev_const.mp (h.restored.down (by omega)).iso.of_const_box.mem

end Restoration

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor
