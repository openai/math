module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension.Correction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Reactor.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Life.SeamLife
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Propagating probe estimates

First, stability estimates on layers. Then abstract probe propagation
and observation estimates.

## Stability for probe continuation

Small residuals imply small solutions on the layers of continuation,
for variations vanishing on the low side. In the first chamber this
is by finite lifetimes; in the second, use stability of the wave
problem with feedback. We work to high but finite orders throughout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
open SmoothBranching.Extensions
open scoped FilterAll RealArith

open _root_.Set _root_.Filter Topology Ultra WJ Ha EAlg
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Periodic test field, vanishing on the low side. -/
structure Test (P : ℝ) (h : V 4 → ℝ) (k : ℕ) (y : State) : Prop where
  time : Function.Periodic y P
  space : y.Per univ
  cd : ContDiff ℝ k y.uncurry
  low : ∀ z, r z < 1 / 4 → h z < -0.7 → y.uncurry z = 0

def Stable (D : State → State) (P : ℝ) (h : V 4 → ℝ)
    (R Q : ℝ) (m : ℕ) : Prop :=
  ∀ {y : Hy State} {A : Hy ℝ}, Ev (Test P h (m + 200) y) →
    Through (layer h R) (m + 200) A (D y).uncurry →
    Through (layer h Q) m A y.uncurry

section

variable {P : ℝ}

def disk (a : ℝ) : Set (V 4) := {x | r x < a}

lemma open_disk {a : ℝ} : IsOpen (disk a) := isOpen_lt continuous_r continuous_const

lemma layer_disk {h R} : layer h R ⊆ disk R := fun _ hx => hx.2

variable {Q R : ℝ}

structure Fold (Q R : ℝ) where
  f : V 3 → V 3
  per : PDE.IsPeriodic f
  cd : ContDiff ℝ ∞ f
  range : ∀ x, rad (f x) < R
  eq : ∀ x, rad x < Q → f x = x

lemma fold (hq : 0 < Q) (h : Q < R) (hr : Q < 1 / 2) : Nonempty (Fold Q R) := by
  obtain ⟨f, hp, hd, -, he⟩ := PDE.exists_contDiff_periodic_local_id_ball 0 hr (hq.trans h) h
  obtain ⟨c, cd, b, b1, b0⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (isClosed_le (continuous_rad (n := 3)) continuous_const)
    (isClosed_le continuous_const continuous_rad)
    (disjoint_left.mpr fun x hx hx' => h.not_ge (le_trans (show R ≤ rad x from hx') hx))
  refine ⟨⟨(fun x => c x • x) ∘ f, hp.comp (fun x => c x • x),
    (cd.smul contDiff_id).comp hd, ?_, ?_⟩⟩
  · suffices ∀ x, rad (c x • x) < R from fun x => this (f x)
    intro x
    rcases lt_or_ge (rad x) R with h' | h'
    · rw [rad_smul, abs_of_nonneg (b x).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (rad_nonneg _) (b x).2) h'
    · have hz := (b0.filter_mono (nhds_le_nhdsSet (show x ∈ {x|R ≤ rad x} from h'))).self_of_nhds
      rw [hz, zero_smul, rad_zero]
      exact hq.trans h
  · intro x hx
    have hz := (b1.filter_mono (nhds_le_nhdsSet (show x ∈ {x|rad x ≤ Q} from hx.le))).self_of_nhds
    rw [Function.comp_apply, he (mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans hx.le)),
      id_eq, hz, one_smul]

namespace Fold
variable (m : Fold Q R)

def z (x : V 4) := tx (x 0) (m.f (sp x))

def pull (u : State) : State := fun t x => u t (m.f x)

lemma time {u : State} (h : Function.Periodic u P) : Function.Periodic (m.pull u) P :=
  fun t => funext fun _ => congrFun (h t) _

lemma space (u : State) : (m.pull u).Per univ := fun _ _ => m.per.comp _

lemma pull_eq (u : State) : (m.pull u).uncurry = u.uncurry ∘ m.z :=
  funext fun _ => (Ground.uncurry_tx u ..).symm

lemma into (x) : m.z x ∈ disk R := by
  change rad (sp _) < R
  rw [z, sp_tx]
  exact m.range _

lemma agree (u : State) : EqOn (m.pull u).uncurry u.uncurry (disk Q) :=
  fun x hx => congrArg (u (x 0)) (m.eq _ hx)

lemma cd_z : ContDiff ℝ ∞ m.z :=
  (contDiff_apply ℝ ℝ 0).tx (m.cd.comp contDiff_sp)

end Fold

variable {E : Type}

lemma per_uncurry {u : Ground E} (h : Function.Periodic u P) :
    Per P u.uncurry := by
  intro z
  unfold Ground.uncurry
  rw [sp_add, Pi.add_apply, shift, tx_zero, sp_tx, add_zero, h]

lemma per_curry {u : V 4 → E} (h : Per P u) :
    Function.Periodic (Ground.curry u) P := by
  intro t
  funext x
  simpa only [Ground.curry, shift, ← tx_add, add_zero] using h (tx t x)

open PDE in
lemma translate (hp : 0 < P) {u : Ground E} (h : Function.Periodic u P) (sp : u.Per univ) (x) :
    ∃ a, Function.Periodic u.uncurry a ∧ a + x ∈ slabReps (Icc 0 P) := by
  obtain ⟨i, hi⟩ := on_period hp x
  obtain ⟨n, hn⟩ := exists_reduce4 (x + i • shift P)
  refine ⟨_ + latt4 n, ((per_uncurry h).zsmul i).add_period ?_, ?_⟩
  · intro z
    unfold Ground.uncurry
    rw [time_add_latt4, sp_add_latt4]
    exact sp _ trivial _ n
  · rw [add_comm _ x, ← add_assoc, ← hn]
    exact reduce4_mem_slabReps hi

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

lemma iso {u : Hy (Ground E)} (hp : 0 < P) (h : Ev (Function.Periodic u P)) (sp : Ev (u.Per univ))
    {A : Hy ℝ} (hj : Through univ k A u.uncurry) : u ≲g[.base, Ground.Iso k univ] A := by
  apply GBound.iso_univ_of_jet
  intro x
  obtain ⟨a, ha⟩ := ev_exists.mp (filter_all _i => translate hp ¡h ¡sp x)
  obtain ⟨z, -, hn⟩ := (PDE.isCompact_slabReps isCompact_Icc).exists_near ha.right
  have j := hj hn (.of_forall (mem_univ _))
  refine (JetAt.comp_add_left a j).congr ?_
  exact ha.left.mono fun p => .of_forall fun y => by dsimp only; rw [add_comm a y, p]

lemma iso_mem {u : Ground E} (hp : 0 < P) (h : Function.Periodic u P) (sp : u.Per univ)
    (hc : ContDiff ℝ k u.uncurry) : (Ground.Iso k univ).mem u :=
  ev_const.mp (iso hp (.of_forall h) (.of_forall sp)
    (fun _ _ hn _ => JetAt.of_near hc.contDiffAt hn)).mem

lemma Fold.through (m : Fold Q R) {u : Hy State} {A : Hy ℝ}
    (hj : Through (disk R) k A u.uncurry) :
    Through univ k A (m.pull u).uncurry := by
  simp only [m.pull_eq]
  intro z x hn _
  have cd := m.cd_z.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  exact (JetAt.of_near cd.contDiffAt hn).comp_left
    (hj (cd.continuous.continuousAt.tendsto.comp hn) (.of_forall (m.into _))) (.const _)

end

variable {k : ℕ} {h : V 4 → ℝ} {P R Q : ℝ}

lemma make_test {y : V 4 → Ten ℝ} (hp : Per P y)
    (hc : ContDiff ℝ k y) (hv : ∀ z, h z < -0.7 → y z = 0) :
    ∃ u, Test P h k u ∧ EqOn u.uncurry y (disk (1 / 4)) := by
  obtain ⟨m⟩ : Nonempty (Fold (1 / 4) 1) := fold (by norm_num) (by norm_num) (by norm_num)
  let u := Ground.curry y
  have eu : u.uncurry = y := Ground.uncurry_curry _
  have e := m.agree u
  rw [eu] at e
  refine ⟨_, ⟨m.time (per_curry hp), m.space _, ?_, fun z hz low => (e hz).trans (hv z low)⟩, e⟩
  rw [m.pull_eq, eu]
  exact hc.comp (m.cd_z.of_le (WithTop.coe_le_coe.mpr le_top))

lemma Test.off {y} (t : Test P h k y) (hc : Continuous h)
    {z} (hz : z ∈ disk (1 / 4)) (hh : h z < -0.7) :
    y.uncurry =ᶠ[𝓝 z] 0 :=
  ((open_disk.eventually_mem hz).and
    ((isOpen_lt hc continuous_const).eventually_mem hh)).mono fun _ g => t.low _ g.1 g.2

variable {s : Scene} {u y : State} {γ : ℕ} {x : V 4}

lemma inside_cube (hz : x ∈ disk (1 / 4)) : sp x ∈ Ha.cube :=
  mem_cube_of_rad (le_of_lt (lt_trans hz (by norm_num)))

lemma denv_off (hz : x ∈ disk (1 / 4)) (hoff : x ∉ s.senders) (D : Doctrine) (u y : State) :
    (D.denv s u y).uncurry =ᶠ[𝓝 x] 0 :=
  eventually_zero_of_notMem_footprint (inside_cube hz)
    (fun h => hoff (D.denvξ_subset s u y 0 h))

lemma linear (D : Doctrine) (s : Scene) (u y : State) (x : V 4) :
    (D.deval s u y).uncurry x =
    fderiv ℝ D.form.resid ((D.env s u).uncurry x, j2 u.uncurry x)
      ((D.denv s u y).uncurry x, j2 y.uncurry x) := by
  rw [← Ground.uncurry_j2, ← Ground.uncurry_j2]
  rfl

lemma lc_linear [ClipAPI] (s : Scene) (u : State) (x : V 4) (j) :
    (((clip γ).lc s u).uncurry x).resid j =
    fderiv ℝ (clip γ).form.resid (((clip γ).env s u).uncurry x, j2 u.uncurry x) (0, j) := by
  rw [← Ground.uncurry_j2]
  exact Form.smoothAt.lin_resid ((ClipAPI.regular γ).smooth _) _

lemma fill {v : Hy (V 4 → Ten ℝ)} {A : Hy ℝ} (hc : Continuous h)
    (hj : Through (layer h R) k A v)
    (low : Ev (∀ x ∈ disk R, h x < -0.7 → v x = 0)) :
    Through (disk R) k A v := by
  intro z x hn hx
  rcases ev_or.mp (show Ev (-1 < h x ∨ h x ≤ -1) from .of_forall (lt_or_ge ..)) with hb|hb
  · exact hj hn (hb.and hx)
  · apply JetAt.zero.congr
    filter_upwards [low, hx, hb] with _ lo hx hb
    have ha : x ∈ {x|h x < -0.7} := lt_of_le_of_lt hb (by norm_num)
    filter_upwards [open_disk.mem_nhds hx, (isOpen_lt hc continuous_const).mem_nhds ha]
      with z hz hz' using lo _ hz hz'

namespace East

def H (x : V 4) : ℝ := ((r x) ^ 2 - 0.123 ^ 2) * 1000 - 1

lemma cd : ContDiff ℝ ∞ H := by
  unfold H
  exact (((contDiff_sq_rad.comp contDiff_sp).sub
    contDiff_const).mul contDiff_const).sub contDiff_const

lemma per : Per P H := fun x => by rw [H, per_r]; rfl

lemma low (h : r x ≤ 0.123) : H x ≤ -1 := by
  unfold H
  rarith [sq_le_sq' (show -0.123 ≤ r x from le_trans (by norm_num) (rad_nonneg _)) h]

lemma high (h : 0.13 ≤ r x) : 0 < H x := by
  unfold H
  linarith only [pow_le_pow_left₀ (by norm_num) h 2]

lemma edge : -1 < H x ↔ 0.123 < r x := by
  refine ⟨fun hx => lt_of_not_ge (fun l => hx.not_ge (low l)), fun hx => ?_⟩
  unfold H
  rarith [pow_lt_pow_left₀ hx (by norm_num) (show 2 ≠ 0 by decide)]

lemma bottom (t : Test P H k y)
    (hs : ∀ z ∈ s.senders, 0 ≤ H z)
    (hx : x ∈ disk (1 / 4)) (l : H x < -0.7) (D : Doctrine) (u : State) :
    (D.deval s u y).uncurry x = 0 := by
  have ne : x ∉ s.senders :=
    fun hx => (lt_trans l (by norm_num : (-0.7 : ℝ) < 0)).not_ge (hs _ hx)
  rw [linear, (denv_off hx ne D u y).eq_of_nhds, j2_congr (t.off cd.continuous hx l),
    Stab.Laser.j2_zero, Pi.zero_apply, Prod.mk_zero_zero, map_zero]

lemma spatial (D : Doctrine) (hs : Shape 1 s)
    (hu : u.Per univ) (hy : y.Per univ) :
    (D.deval s u y).Per univ := by
  have h : Shape (0 + 1) s := by simpa
  intro t _ x i
  change D.devalξ s u y 0 _ _ = D.devalξ _ _ _ 0 _ _
  rw [Doctrine.devalξ, Doctrine.state, (h.env D u).per, (h.denvξ D u y 0).per,
    tper_j2 (fun t => hu t trivial), tper_j2 (fun t => hy t trivial)]
  rfl

open Ha.Reactor
abbrev cell (r : ℝ) (s : Scene) (u : State) : Cell := ⟨shopEAt r 0.123, s, u⟩

variable {cap : ℝ}

lemma force {f : State} (hp : f.Per univ) (hz : EqOn f.uncurry 0 (disk 0.123)) :
    Force (cell cap s u) f := by
  refine ⟨hp, ?_⟩
  rintro t x ⟨i, hi⟩
  have hx : tx t (x + Micro.grid i) ∈ disk 0.123 := by
    change rad (sp _) < _
    rw [sp_tx]
    exact hi
  have he := hz hx
  rw [Ground.uncurry_tx, hp t trivial] at he
  exact he

structure Window (γ : ℕ) (cap P R Q : ℝ) (s : Scene) (u : State) (k : ℕ) : Prop where
  work : Working γ P (cell cap s u) k
  room : Q < R
  lower : 0.123 ≤ Q
  upper : R ≤ 1 / 4
  sub : R ≤ cap
  past : Shop.Past (optic γ u) univ (fun _ => ball Q)
  listen : ∀ z ∈ s.sensors, sp z ∈ ball Q
  high : ∀ z ∈ s.senders, 0 ≤ H z

namespace Window

variable (w : Window γ cap P R Q s u k)
include w

lemma shape : Shape 1 s := w.work.hub.shape.of_le (by
  exact_mod_cast le_trans (by decide : 1 ≤ 600000) w.work.level)
lemma pos : 0 < P := one_pos.trans_le w.work.hub.one
lemma rad : Q ∈ Icc (0.05 : ℝ) 0.25 :=
  ⟨le_trans (by norm_num) w.lower, (le_trans w.room.le w.upper).trans (by norm_num)⟩

lemma diskR : disk R ⊆ disk (1 / 4) := fun _ hx => lt_of_lt_of_le hx w.upper
lemma diskQ : disk 0.123 ⊆ disk Q := fun _ hx => lt_of_lt_of_le hx w.lower

omit w in
lemma low_zone {x} (hx : x ∈ disk 0.123) : x ∈ disk (1 / 4) ∧ H x < -0.7 :=
  ⟨lt_trans hx (by norm_num : (0.123 : ℝ) < 1 / 4),
    lt_of_le_of_lt (low (le_of_lt hx)) (by norm_num)⟩

omit w in
lemma safe (t : Test P H k y) : ∀ t, (cell cap s u).shop.Safe t (y t) :=
  (force t.space (fun _ hx => t.low _ (low_zone hx).1 (low_zone hx).2)).safe

variable (q : Fold Q R)
local notation "D" => Doctrine.deval (clip γ) s u
local notation "src" => fun y => q.pull (D y)

lemma safe_src (t : Test P H k y) : Force (cell cap s u) (src y) :=
  force (q.space _) fun _ hx => (q.agree _ (w.diskQ hx)).trans
    (bottom t w.high (low_zone hx).1 (low_zone hx).2 _ _)

lemma exact_src (t : Test P H k y) : ∀ t, EqOn (D y t) (src y t) (ball Q) := by
  rintro time x ⟨i, hi⟩
  have hp : (D y).Per univ := spatial _ w.shape w.work.hub.per t.space
  rw [← hp time trivial x i, ← (w.safe_src q t).per time trivial x i]
  change _ = D y time (q.f _)
  rw [q.eq _ hi]

variable {v : Hy State} {A : Hy ℝ}

lemma source (t : Ev (Test P H k v))
    (hj : Through (layer H R) k A (D v).uncurry) :
    src v ≲g[.base, Ground.Iso k univ] A := by
  refine iso w.pos ?_ (.of_forall (q.space _)) (q.through (fill cd.continuous hj ?_))
  · have p := w.work.hub.period
    exact t.mono fun a => q.time (p.scene.devalξ _ p.u a.time (fun _ => rfl))
  · exact t.mono fun a _ hx l => bottom a w.high (w.diskR hx) l _ _

variable [Aperture] [PanelAPI]

lemma solution (t : Ev (Test P H k v))
    (hj : Through (layer H R) k A (D v).uncurry) :
    ∃ b : Hy State, Ev (∀ t, EqOn (v t) (b t) (ball Q)) ∧
      b ≲g[.base, Ground.Iso (k - 100) univ] A := by
  obtain ⟨q⟩ := fold (lt_of_lt_of_le (by norm_num) w.rad.1) w.room
    (lt_of_le_of_lt w.rad.2 (by norm_num))
  obtain ⟨C, est⟩ := Aperture.estimate w.work (ball_mono (w.room.le.trans w.sub))
    ⟨_, PanelAPI.forBall.2 Q w.rad⟩ w.past w.listen
  obtain ⟨B, hf, hb⟩ := w.source q t hj
  obtain ⟨b, hb'⟩ := ev_exists.mp (filter_all _i =>
    est (¡t).space (iso_mem w.pos (¡t).time (¡t).space (¡t).cd)
      (safe ¡t) (w.safe_src q ¡t) ¡hf (w.exact_src q ¡t))
  exact ⟨b, hb'.left, _, hb'.right, (Budget.Bound.const C).mul_left hb⟩

omit w in
lemma stable {m : ℕ} (w : Window γ cap P R Q s u (m + 200)) : Stable D P H R Q m := by
  intro y A t hj z x _ hx
  obtain ⟨b, e, hb⟩ := w.solution t hj
  have hb' : b ≲g[.base, Ground.Iso (m + 99 + 1) univ] A := hb
  refine (weaken (hb'.iso_univ_jet x) (by omega)).congr ?_
  filter_upwards [e, hx] with _ e hx
  exact (open_disk.eventually_mem (layer_disk hx)).mono fun z hz => e (z 0) (subset_copies _ hz)

end Window

lemma window [Entry] [PanelAPI] {e : Setup} {ξ : Slots ℝ} {θ : Turf}
    (studio : StudioE e ξ cap u k P) (guard : Guard θ e ξ cap u P)
    (profile : Profile k u) (time : Function.Periodic u P)
    (ready : Ready γ (ke cap) u)
    (hr : R ≤ cap) (hq : 0.184 ≤ Q) (h : Q < R)
    (hk : 600000 ≤ k) (top : k ≤ θ.S) :
    Window γ cap P R Q (e.expand ξ) u k := by
  have pos := studio.setup.periodic.pos
  have space : u.Per univ := fun t _ => profile.per t
  have hc : ContDiff ℝ k u.uncurry := by simpa using profile.cd
  have hi := hr.trans studio.radius.2
  have hi' := h.le.trans hr
  have lo := le_trans (by norm_num : (0.123 : ℝ) ≤ 0.184) hq
  refine ⟨Entry.east hk (by omega) studio guard (iso_mem pos time space hc) space time ready
    ⟨le_rfl, by norm_num⟩, h, lo, hi.trans (by norm_num), hr, ?_, ?_, ?_⟩
  · have hk' {x : V 3} (hx : rad x ∈ ({Q} : Set ℝ)) : x ∈ ke cap :=
      show rad x ∈ Icc 0.123 cap by rw [mem_singleton_iff.mp hx]; exact ⟨lo, hi'⟩
    have flux : Efflux (met u) 1 {Q} := by
      refine ⟨fun z hz => (Reduced.sliced_decode _).mpr (studio.good _ _ (hk' hz)), ?_⟩
      intro z hz
      rw [one_smul]
      exact studio.edge _ (by rw [mem_singleton_iff.mp hz]; exact ⟨le_trans (by norm_num) hq, hi'⟩)

    apply PanelAPI.past_ball (lt_of_lt_of_le (by norm_num) lo)
      (h.trans (lt_of_le_of_lt hi (by norm_num))) _
      (PanelAPI.efflux_panel (fun t x hx => ready t x (hk' hx)) flux)
    intro t x i
    simp only [panelMet, Ground.uncurry_tx, profile.per t x i]
  · rw [e.expand_sensors]
    exact fun z hz => subset_copies _ ((studio.setup.supp (e.sensors_subset hz)).2.trans_le hq)
  · rw [e.expand_senders]
    exact fun z hz => (high (le_trans (by norm_num)
      (studio.setup.supp (e.senders_subset hz)).1.le)).le

end East

namespace West

open Stab Stab.Life Wedge
variable {θ : Turf} {M : Mold}

lemma in_disk : disk 0.133 ⊆ chamber := fun _ hx => ⟨rad_nonneg _, le_of_lt hx⟩
lemma small : chamber ⊆ disk (1 / 4) := fun _ hx => lt_of_le_of_lt hx.2 (by norm_num)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : V 4 → E}

lemma through_edge {a B : ℝ}
    (cd : ContDiff ℝ k f)
    (hj : ∀ x ∈ disk 0.133, x 0 ∈ Icc a P → jnorm k f x ≤ B)
    (hx : x ∈ chamber) (ht : x 0 ∈ Icc a P) :
    jnorm k f x ≤ B := by
  let z (c : ℝ) := tx (x 0) (c • sp x)
  have cz : Continuous z := continuous_const.tx (continuous_id.smul continuous_const)
  have tz : Tendsto z (𝓝[<] 1) (𝓝 x) := by
    simpa [z] using (cz.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio _))
  refine le_of_tendsto ((cd.continuous_jnorm.tendsto _).comp tz) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with c hc
  apply hj
  · change rad (sp (tx _ _)) < _
    rw [sp_tx, rad_smul, abs_of_pos hc.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2 hc.1.le)
      (mul_lt_of_lt_one_left (by norm_num) hc.2)
  · simpa [z]

lemma slab_est {v : Hy (V 4 → E)} {A : Hy ℝ} (cd : Ev (ContDiff ℝ k v))
    (hj : Through (disk 0.133) k A v) (a P : ℝ) :
    ∃ B : Hy ℝ, B ≲[.base] A ∧ Ev (∀ x ∈ chamber, x 0 ∈ Icc a P → jnorm k v x ≤ B) := by
  have cp : IsCompact {x : V 4 | x 0 ∈ Icc a P ∧ r x ≤ 0.133} :=
    (txCLE 3).symm.toHomeomorph.isProperMap.isCompact_preimage
      ((isCompact_Icc (a := a) (b := P)).prod (isCompact_rad_le (n := 3) 0.133))
  have hu (x : Hy (V 4)) (hx : Ev (x 0 ∈ Icc a P ∧ x ∈ disk 0.133)) : jnorm k v x ≲[.base] A := by
    obtain ⟨_, _, hn⟩ := cp.exists_near (hx.mono fun h => ⟨h.1, le_of_lt h.2⟩)
    exact (hj hn hx.right).bound
  obtain ⟨_, hc, -, hb⟩ := GRel.uniform (fun x => x 0 ∈ Icc a P ∧ x ∈ disk 0.133)
    (jnorm k v) (fun _ => A) hu
  exact ⟨_, GRel.scale hc A, filter_all _i => fun _ hx ht => through_edge ¡cd
    (fun x h t => le_trans (le_abs_self _) ((¡hb) _ ⟨t, h⟩)) hx ht⟩

lemma per_est {B : ℝ} (hp : 0 < P) (p : Per P f)
    (hj : ∀ x ∈ chamber, x 0 ∈ Icc 0 P → jnorm k f x ≤ B)
    (hx : x ∈ chamber) : jnorm k f x ≤ B := by
  obtain ⟨i, hi⟩ := on_period hp x
  have he : (fun z => f (z + i • shift P)) = f := funext (p.zsmul i)
  rw [← he, jnorm_comp_add_right]
  apply hj _ _ hi
  change r _ ∈ Icc 0 0.133
  rw [per_r.zsmul]
  exact hx

end

variable [Cusp.Engine] {d : Show θ}

abbrev coeff (d : Show θ) (γ : ℕ) := ((clip γ).lc d.scene d.u).uncurry

structure Calm (d : Show θ) (γ : ℕ) (M : Mold) : Prop where
  built : M.Built d.ref
  clear : Clear d.toTake
  same : EqOn d.I d.ref.g chamber
  ready : Ready γ ki d.u
  orthodox : MatchClip γ d.scene d.u
  field : Continuous d.u.uncurry
  reg : ContDiff ℝ roof (coeff d γ)
  silent : ∀ x ∈ layer M.f 0.133, x ∉ d.scene.senders

namespace Calm

variable (g : Calm d γ M)
include g
lemma pos : 0 < d.P := one_pos.trans_le g.clear.one

lemma approx (x : Hy (V 4)) (hx : Ev (x ∈ chamber)) : Approx d.ref d.I x where
  close := by
    have h := hx.mono fun hz => g.same hz
    intro h'
    obtain ⟨_, n, e⟩ := ((h'.nz (.of_forall one_ne_zero)).and h).exists_point
    exact n (by rw [e, sub_self, norm_zero])
  symm := hx.mono fun hz =>
    ((Reduced.sliced_decode _).mpr (g.clear.studio.good _ _ hz.2)).isSymm

lemma catchment [MoldAPI] :
    ∃ a ≤ (0 : ℝ), ∀ y ∈ chamber, y 0 ∈ Icc 0 d.P → ∀ x ∈ chamber, x 0 = a →
      (Lor.ofSlice d.I).Causal chamber x y → M.f x < -0.7 := by
  obtain ⟨δ, hd, hm⟩ := g.built.margin
  obtain ⟨T, _, _, lt⟩ := MoldAPI.lifetime g.built.ok hd (U := chamber) (.of_forall id) g.approx
  have l := ev_const.mp lt
  refine ⟨min 0 (-T - 1), min_le_left .., fun y _ ht x _ hx c => ?_⟩
  apply lt_trans (hm x _) (by norm_num)
  by_contra! hn
  rarith [hx, ht.1, (l x y hn.le c).2, min_le_right (0 : ℝ) (-T - 1)]

variable [ClipAPI]

lemma same_lin (hx : x ∈ chamber) :
    (d.linF false y).uncurry =ᶠ[𝓝 x] Laser.wc (coeff d γ) y.uncurry := by
  have hx' : Safe γ (d.u.uncurry x) := g.ready _ _ hx.2
  filter_upwards [((ClipAPI.isOpen_safe γ).preimage g.field).mem_nhds hx'] with z hz
  rw [Take.linF, ite_eq_right (by decide), Take.dF0, g.clear.off, He.Damp.op_off, add_zero,
    Laser.wc, ← Ground.uncurry_j2]
  unfold coeff Ground.uncurry
  rw [g.orthodox.lc hz]

lemma same_layer (y : State) :
    EqOn (Laser.wc (coeff d γ) y.uncurry)
      ((clip γ).deval d.scene d.u y).uncurry (layer M.f 0.133) := by
  intro x hx
  have h := denv_off (small (in_disk (layer_disk hx))) (g.silent x hx) (clip γ) d.u y
  rw [Laser.wc, linear, h.eq_of_nhds]
  exact lc_linear ..

variable {v : Hy State} {A : Hy ℝ}

lemma paid (t : Ev (Test d.P M.f k v))
    (hj : Through (layer M.f 0.133) k A ((clip γ).deval d.scene d.u v).uncurry) :
    Through (disk 0.133) k A (Laser.wc (coeff d γ) v.uncurry) := by
  refine fill g.built.smooth.continuous ?_ ?_
  · have ho : IsOpen (layer M.f 0.133) := open_layer g.built.smooth.continuous
    exact fun _ _ hn hx => (hj hn hx).congr
      (filter_all _i => (g.same_layer v).eventuallyEq_of_mem (ho.mem_nhds ¡hx))
  · filter_upwards [t] with _ t
    intro x hx l
    rw [Laser.wc, j2_congr (t.off g.built.smooth.continuous (small (in_disk hx)) l),
       Laser.j2_zero, ← LC.residL_apply, map_zero]

lemma stable [MoldAPI] [Tracks] [LifeAPI] {m : ℕ} (hm : 1000 ≤ m)
    (top : m + 200 ≤ roof) :
    Stable ((clip γ).deval d.scene d.u) d.P M.f 0.133 0.133 m := by
  obtain ⟨a, ha, l⟩ := g.catchment
  obtain ⟨C, -, est⟩ := LifeAPI.window g.clear hm (le_trans (by omega) top) ha g.pos
  intro y B t hj
  have cd : Ev (ContDiff ℝ (m + 50 : ℕ) (Laser.wc (coeff d γ) y.uncurry)) := by
    filter_upwards [t] with _ t
    rw [contDiff_iff_contDiffAt]
    exact fun _ => Laser.wc_cd (g.reg.contDiffAt.of_le (Nat.cast_le.mpr (by omega)))
      t.cd.contDiffAt (by exact_mod_cast (show m + 50 + 2 ≤ m + 200 by omega))
  obtain ⟨F, hf, hj'⟩ := slab_est cd (fun _ _ hn hx => weaken (g.paid t hj hn hx) (by omega)) a d.P
  have res : Ev (∀ x ∈ chamber, jnorm m y.uncurry x ≤ C * F) := by
    filter_upwards [t, hj'] with _ t hj'
    refine fun _ hx => per_est g.pos (per_uncurry t.time) (est ?_ ?_ ?_) hx
    · exact fun _ _ _ => t.cd.contDiffAt.of_le (Nat.cast_le.mpr (by omega))
    · exact fun z hz ht => (jnorm_congr (g.same_lin hz)).trans_le (hj' z hz ht)
    · intro z hz ht x hx hxa c
      have o := t.off g.built.smooth.continuous (small hx) (l z hz ht x hx hxa c)
      rw [Ground.uncurry_j1, j1_congr o, Laser.j1_zero]

  intro z x _ hx
  refine JetAt.of_bound ((Budget.Bound.const C).mul_left hf) ?_
  exact filter_all _i => ⟨(¡t).cd.contDiffAt.of_le (Nat.cast_le.mpr (by omega)),
    (¡res) x (in_disk (layer_disk ¡hx))⟩

end Calm
end West
end

/-!
## Probe propagation estimate

Take one nonempty coefficient at a time, assuming already the
lower coefficients (if mixed) are accounted for and separate.
Our `Screen` houses the geometry-independent nonlinear problem;
`Away` expresses the key simplification in linearising local
observables (mixed terms products of lower coefficients are small).
For propagation of an oscillatory description we add hypotheses:

* a layer through which to continue, with a ray layout as used in
  `Correction`, wave stability (`Stable`), and the wave
  equation on that layer;
* an observation estimate: a coefficient of the field explained
  by a test variation plus an oscillatory wave yields an environment
  coefficient explained by just that same test variation.

See `advance`.
-/

section

open Set Filter Topology Ultra WJ Ha EAlg
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Laser Focus
open EAlg.Reduced (Param)

structure Screen where
  P : ℝ
  s : Scene
  u : State
  v : HC State
  γ : ℕ

abbrev Data2 := Param × Jet2 (Ten ℝ)
abbrev Input := V 4 × Data2
abbrev Face (t : Finset ℕ) := t.Nonempty ∧ t ⊆ axes

namespace Screen
variable (w : Screen)
abbrev D := clip w.γ

/-- Input for pointwise observables (including the residual). -/
def input (v : State) (x : V 4) : Input :=
  (x, (w.D.env w.s v).uncurry x, j2 v.uncurry x)

abbrev base := w.input w.u
abbrev cube : HC (V 4 → Input) := w.input w.v

def f (t : Finset ℕ) : Hy (V 4 → Ten ℝ) := (coef t w.v).uncurry

def n (t : Finset ℕ) : Hy (V 4 → Param) := fun x => coef t ((w.D.env w.s w.v).uncurry x)

def change (t : Finset ℕ) : Hy (V 4 → Data2) := fun x => (w.n t x, j2 (w.f t) x)

structure Sound : Prop where
  origin : Ev (vertex ∅ w.v = w.u)
  base : ContDiff ℝ roof w.base
  cd {t} : Face t → Ev (ContDiff ℝ roof (w.f t))
  per {t} : Face t → Ev (Per w.P (w.f t))
  coeff {t} : Face t → Ev (∀ x, coef t (w.cube x) = (0, w.change t x))
  modest {t} : Face t → ∀ x : Hy (V 4), JetAt poly roof 1 (w.change t) x

def Away (S : Set (V 4)) (t : Finset ℕ) (k : ℕ) : Prop :=
  ∀ ⦃z : V 4⦄ ⦃x : Hy (V 4)⦄, Near (𝓝 z) x → Ev (x ∈ S) → Apart k k t w.cube x

end Screen

variable {w : Screen} {S T : Set (V 4)} {t : Finset ℕ} {m k : ℕ}
    {z : V 4} {x : Hy (V 4)}

namespace Screen

lemma Away.mono (h : w.Away S t m) (sub : T ⊆ S) (hk : k ≤ m) : w.Away T t k := by
  intro z x hn hx
  rcases h hn (hx.mono fun h => sub h) with h|⟨i, j, r, n, e, u, v⟩
  · exact .inl h
  exact .inr ⟨i, j, r, n, e, weaken u hk, (weaken v hk).mono (gap_le (by omega))⟩

lemma Sound.same (g : w.Sound) : Ev (vertex ∅ w.cube = w.base) :=
  g.origin.mono fun h => congrArg w.input h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma Sound.observe (g : w.Sound) (ht : Face t) (apart : w.Away S t k)
    (hn : Near (𝓝 z) x) (hx : Ev (x ∈ S))
    (hk : k ≤ roof) {G : Input → E}
    (hf : ContDiffAt ℝ (k + 2 : ℕ) G (w.base z)) :
    J k (gap k) (fun z => coef t (G (w.cube z)) -
      fderiv ℝ G (w.base z) (0, w.change t z)) x := by
  have h₀ : Point k x (w.base z) (vertex ∅ w.cube) :=
    ⟨(hn.map_nhds g.base.continuous.continuousAt).congr (g.same.mono fun h => congrFun h.symm x),
      (weaken (.of_near g.base.contDiffAt hn) hk).congr (g.same.mono fun h => h.eventuallyEq)⟩
  have modest : JetAt poly k 1 (fun z => coef t (w.cube z)) x :=
    (JetAt.zero.prodMk ((g.modest ht x).of_le (.of_forall hk))).congr
      ((g.coeff ht).mono fun h => .of_forall fun z => h z)
  apply (chain hf h₀ (apart hn hx) modest).congr
  filter_upwards [g.same, g.coeff ht] with _ he hc
  exact .of_forall fun z => by dsimp only; rw [he, hc]

lemma Sound.look (g : w.Sound) (ht : Face t) (apart : w.Away S t k)
    (hn : Near (𝓝 z) x) (hx : Ev (x ∈ S)) (hk : k ≤ roof)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Input →L[ℝ] F) {G : F → E} (hf : ContDiffAt ℝ (k + 2 : ℕ) G (L (w.base z))) :
    J k (gap k) (fun z => coef t (G (L (w.cube z))) -
      fderiv ℝ G (L (w.base z)) (L (0, w.change t z))) x := by
  have h : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℝ G (L (w.base z')) :=
    ((L.continuous.comp g.base.continuous).continuousAt.eventually
      (hf.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _)))).mono
      fun _ h => h.differentiableAt (by norm_cast)
  apply (g.observe ht apart hn hx hk (hf.comp _ L.contDiff.contDiffAt)).congr
  filter_upwards [hn h.eventually_nhds] with _ h
  filter_upwards [h] with z h
  rw [(h.hasFDerivAt.comp _ L.hasFDerivAt).fderiv]
  rfl

variable (w)

def L : Coeff SymIx := (w.D.lc w.s w.u).uncurry
abbrev N (y : State) := (w.D.denv w.s w.u y).uncurry
abbrev lin := w.D.deval w.s w.u

def tangent (x : V 4) : Data2 →L[ℝ] Ten ℝ :=
  fderiv ℝ w.D.form.resid (w.base x).2

def Exact (S : Set (V 4)) : Prop :=
  Ev (OnCube axes (EqOn (w.D.eval w.s w.v).uncurry 0 S))

structure Profile (S : Set (V 4)) (p : Ray) (a : ℝ) (t : Finset ℕ) (k : ℕ) : Prop where
  wave : Represented p w.P a S k (w.f t)
  env : Through S k (gap k) (w.n t)

structure Deck (p : Ray) (h : V 4 → ℝ) (R Q : ℝ) (m : ℕ) : Prop where
  room : R ≤ 1 / 4
  sub : Q ≤ R
  ray : ∃ l R', Passage p l h w.P R R' ∧ EqOn l w.L (layer h R)
  send : ∀ x ∈ layer h R, x ∈ w.s.senders → 0 ≤ h x
  sound : w.Sound
  exact : w.Exact (layer h R)
  stable : Stable w.lin w.P h R Q (m + 5)
  listen {t a k} {y : Hy State} : Face t → a < 2 → k ∈ Icc m (m + 205) →
    w.Away (layer h Q) t k →
    Ev (Test w.P h k y) →
    Represented p w.P a (layer h Q) (k + 5) (w.f t - y.uncurry) →
    Through (layer h R) k (gap k) (w.n t - w.N y)

end Screen

variable {p : Ray} {P a R Q : ℝ} {h : V 4 → ℝ}

section Estimates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v u : Hy (V 4 → E)} {A : Hy ℝ}

lemma Through.mono (h : Through S m A v) (sub : T ⊆ S) (hk : k ≤ m) :
    Through T k A v := fun _ _ hn hx => weaken (h hn (hx.mono fun h => sub h)) hk

lemma Through.drop (h : Through S m (gap m) v) (sub : T ⊆ S) (hk : k ≤ m) :
    Through T k (gap k) v := fun _ _ hn hx => (h.mono sub hk hn hx).mono (gap_le hk)

lemma Through.congr (h : Through S m A v) (op : IsOpen S) (he : Ev (EqOn u v S)) :
    Through S m A u := by
  intro z x hn hx
  apply (h hn hx).congr
  filter_upwards [he, hx] with _ he hx using he.eventuallyEq_of_mem (op.mem_nhds hx)

variable {ι : Type} [Fintype ι] {v u : Hy (Field ι)}

lemma Represented.drop (h : Represented p P a S m v) (sub : T ⊆ S) (hk : k ≤ m) :
    Represented p P a T k v := by
  obtain ⟨A, h⟩ := h
  exact ⟨A, h.per, h.mask.mono (fun f x hx => f x (sub hx)), h.amp.mono sub hk, h.error.drop sub hk⟩

lemma Represented.close (h : Represented p P a S m v) (e : Through S m (gap m) (u - v)) :
    Represented p P a S m u := by
  obtain ⟨A, h⟩ := h
  refine ⟨A, h.per, h.mask, h.amp, ?_⟩
  intro z x hn hx
  rw [show (fun [UIdx] => u - pulse p A) = fun [UIdx] => u - v + (v - pulse p A) by
    simp only [sub_add_sub_cancel]]
  exact (e hn hx).add (h.error hn hx)

lemma Represented.congr (h : Represented p P a S m v) (op : IsOpen S) (he : Ev (EqOn u v S)) :
    Represented p P a S m u := by
  have e : Through S m (gap m) (0 : Hy (Field ι)) := fun _ _ _ _ => JetAt.zero
  exact h.close (e.congr op (he.mono fun e _ hx => sub_eq_zero.mpr (e hx)))

end Estimates

lemma cd_level : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

namespace Screen

section Linearisation

variable [ClipAPI]

lemma reg : ContDiff ℝ ∞ w.D.form.resid :=
  contDiff_iff_contDiffAt.2 fun _ => Form.smoothAt.resid ((ClipAPI.regular w.γ).smooth _)

lemma tangent_cd (g : w.Sound) : ContDiff ℝ roof w.tangent :=
  ((reg (w := w)).fderiv_right (by exact_mod_cast cd_level (k := roof + 1))).comp g.base.snd

omit [ClipAPI] in
lemma residual (w : Screen) (v : State) (x : V 4) :
    w.D.form.resid (w.input v x).2 = (w.D.eval w.s v).uncurry x := by
  unfold input
  rw [← Ground.uncurry_j2]
  rfl

lemma Exact.approx (he : w.Exact S) (g : w.Sound) (op : IsOpen S)
    (ht : Face t) (apart : w.Away S t k) (hk : k ≤ roof) :
    Through S k (gap k) (fun z => w.tangent z (w.change t z)) := by
  intro z x hn hx
  apply (g.look ht apart hn hx hk (.snd ..) ((reg (w := w)).of_le cd_level).contDiffAt).neg.congr
  filter_upwards [he, hx] with _ he hx
  filter_upwards [op.eventually_mem hx] with z hz
  change _ = -(coef t (w.D.form.resid (w.cube z).2) - w.tangent z (w.change t z))
  have h : coef t (w.D.form.resid (w.cube z).2) = 0 := by
    rw [← coef_zero t]
    apply coef_congr
    intro i hi
    change w.D.form.resid (w.input (w.v) z).2 = 0
    rw [w.residual]
    exact he (hi.trans ht.2) hz
  rw [h, zero_sub, neg_neg]

lemma wave (w : Screen) (v : V 4 → Ten ℝ) (x : V 4) :
    wc w.L v x = w.tangent x (0, j2 v x) := lc_linear ..

lemma combine (w : Screen) [UIdx] (t) (y : State) (x : V 4) (a : ℝ)
    (h : a • w.N y x = w.N y x) :
    (w.lin y).uncurry x =
    wc w.L y.uncurry x - a • wc w.L (w.f t) x +
    a • (w.tangent x (w.change t x) - w.tangent x (w.n t x - w.N y x, 0)) := by
  unfold lin
  rw [linear]
  change w.tangent x (w.N y x, j2 y.uncurry x) = _
  rw [w.wave, w.wave, ← map_smul, ← map_sub, ← map_sub, ← map_smul, ← map_add]
  apply congrArg (w.tangent x)
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, change, smul_zero, sub_self,
      zero_add, sub_sub_cancel, h]
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, change, sub_zero, sub_add_cancel]

end Linearisation

namespace Deck
variable (d : w.Deck p h R Q m)
include d

lemma cd : ContDiff ℝ roof h := by obtain ⟨_, _, g, _⟩ := d.ray; exact g.cd
lemma op : IsOpen (layer h R) := open_layer d.cd.continuous
lemma narrower : layer h Q ⊆ layer h R := fun _ hx => ⟨hx.1, hx.2.trans_le d.sub⟩
lemma disk : layer h R ⊆ Extension.disk (1 / 4) := fun _ hx => hx.2.trans_le d.room

lemma activated (y : State) (hz : z ∈ layer h R) :
    μ h z • w.N y z = w.N y z := by
  by_cases hs : z ∈ w.s.senders
  · obtain ⟨_, _, g, _⟩ := d.ray
    rw [(g.μ_one ((by norm_num : - (1 / 4 : ℝ) < 0).trans_le (d.send z hz hs))).eq_of_nhds,
      one_smul]
  · have e : w.N y z = 0 := (denv_off (d.disk hz) hs w.D w.u y).eq_of_nhds
    rw [e, smul_zero]

variable {y : Hy State}

lemma residual [ClipAPI] (ht : Face t) (apart : w.Away (layer h R) t k) (hk : k ≤ roof)
    (wave : Through (layer h R) k (gap k) (wc w.L y.uncurry - μ h • wc w.L (w.f t)))
    (obs : Through (layer h R) k (gap k) (w.n t - w.N y)) :
    Through (layer h R) k (gap k) (w.lin y).uncurry := by
  obtain ⟨_, _, g, _⟩ := d.ray
  intro z x hn hx
  have approx := d.exact.approx d.sound d.op ht apart hk hn hx
  have mu := weaken (.of_near g.cd_μ.contDiffAt hn) hk
  have lin := weaken (.of_near (tangent_cd d.sound).contDiffAt hn) hk
  have err : J k (gap k) (fun z => w.tangent z (w.n t z - w.N y z, 0)) x := by
    simpa only [one_mul] using! lin.clm_apply ((obs hn hx).prodMk JetAt.zero) (.const _)
  apply ((wave hn hx).add (by_scalar mu (approx.sub err))).congr
  filter_upwards [hx] with _ hx
  filter_upwards [d.op.eventually_mem hx] with z hz using w.combine t y z _ (d.activated y hz)

lemma trial [SolverAPI] (hm : 2000 ≤ m) (top : 6 * m ≤ roof)
    (ht : Face t) (ha : a < 2)
    (seed : Represented p w.P a (collar h R) (6 * m) (w.f t)) :
    ∃ y : Hy State, Ev (Test w.P h (m + 205) y) ∧
      Represented p w.P a (layer h Q) (m + 210) (w.f t - y.uncurry) ∧
      Through (layer h R) (m + 205) (gap (m + 205)) (wc w.L y.uncurry - μ h • wc w.L (w.f t)) := by
  obtain ⟨l, _, g, e⟩ := d.ray
  obtain ⟨v, hp, hc, hv, rep, res⟩ := g.correct (k := m + 210) seed
    ((d.sound.cd ht).mono fun h => h.of_le (by norm_cast; omega)) (d.sound.per ht)
    ha (by omega) top
  have ex : Ev (∃ y, Test w.P h (m + 205) y ∧ EqOn y.uncurry v (layer h R)) := by
    filter_upwards [hp, hc, hv] with _ hp hc hv
    obtain ⟨y, t, ey⟩ := make_test (k := m + 205) hp (hc.of_le (by norm_cast; omega)) hv
    exact ⟨y, t, ey.mono d.disk⟩
  obtain ⟨y, hy⟩ := ev_exists.mp ex
  refine ⟨y, hy.mono fun h => h.1, ?_, ?_⟩
  · apply Represented.drop _ d.narrower le_rfl
    apply rep.congr d.op
    exact hy.mono fun h _ hz => congrArg (_ - ·) (h.2 hz)
  apply (res.drop .rfl (by omega)).congr d.op
  filter_upwards [hy] with _ hy
  intro z hz
  simp only [Pi.sub_apply, Pi.smul_apply']
  rw [wc_congr (e hz).symm (hy.2.eventuallyEq_of_mem (d.op.mem_nhds hz)),
    wc_congr (e hz).symm .rfl]

omit d in
lemma test_zero : Test w.P h k 0 :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, contDiff_const, fun _ _ _ => rfl⟩

/-- Propagate one coefficient through the layer. -/
theorem advance [SolverAPI] [ClipAPI]
    (hm : 2000 ≤ m) (top : 6 * m ≤ roof)
    (ht : Face t) (ha : a < 2)
    (apart : w.Away (layer h R) t (m + 205))
    (seed : Represented p w.P a (collar h R) (6 * m) (w.f t)) :
    w.Profile (layer h Q) p a t m := by
  obtain ⟨y, test, rep, res⟩ := d.trial hm top ht ha seed
  have obs := d.listen ht ha ⟨by omega, le_rfl⟩ (apart.mono d.narrower le_rfl) test rep
  have small := d.stable test (d.residual ht apart (by omega) res obs)
  have final : Represented p w.P a (layer h Q) (m + 5) (w.f t) := by
    apply (rep.drop .rfl (by omega)).close
    simp only [sub_sub_cancel]
    exact fun _ _ hn hx => (small hn hx).mono (gap_le (by omega))
  refine ⟨final.drop .rfl (by omega), ?_⟩
  have rep0 : Represented p w.P a (layer h Q) (m + 5) (w.f t - (0 : State).uncurry) := by
    change Represented _ _ _ _ _ (w.f t - 0)
    simpa only [sub_zero]
  have obs := d.listen ht ha ⟨le_rfl, by omega⟩ (apart.mono d.narrower (by omega))
    (.of_forall test_zero) rep0
  have e : w.N 0 = 0 := by rw [N, Doctrine.denv_zero]; rfl
  simpa only [e, sub_zero] using obs.mono d.narrower le_rfl

end Deck
end Screen

section Pair

lemma face0 : Face {0} := ⟨by simp, by simp [axes]⟩
lemma face1 : Face {1} := ⟨by simp, by simp [axes]⟩
lemma face2 : Face axes := ⟨by simp [axes], fun _ h => h⟩

lemma Face.cases (h : Face t) : t = {0} ∨ t = {1} ∨ t = axes := by
  have e : t ∈ axes.powerset := Finset.mem_powerset.mpr h.2
  rw [show axes.powerset = {∅, {0}, {1}, axes} by decide] at e
  simpa [h.1.ne_empty] using e

section
variable {ι : Type} [Fintype ι] {v : Hy (Field ι)}

lemma Represented.bound (h : Represented p P a S k v)
    (hn : Near (𝓝 z) x) (hx : Ev (x ∈ S)) (hp : J k 1 p.φ x) :
    J k (K ^ k) v x := by
  obtain ⟨A, h⟩ := h
  have pv : J k (K ^ k) (pulse p A) x := by
    simpa only [mul_one] using! (modulate_jet hp (h.amp hn hx)).map readout
  have ev := (h.error hn hx).mono (gap_one.trans (K_one (k := k)))
  apply (ev.add pv).congr
  exact .of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm)

lemma Represented.off (h : Represented p P a S k v)
    (ho : IsOpen S) (hp : ContinuousOn p.ρ S)
    (hn : Near (𝓝 z) x) (hx : Ev (x ∈ S)) (hb : Ev (a < p.ρ x)) :
    J k (gap k) v x := by
  obtain ⟨A, h⟩ := h
  apply (h.error hn hx).congr
  filter_upwards [hx, hb, h.mask] with _ hx hb e
  filter_upwards [ho.eventually_mem hx, (hp.continuousAt (ho.mem_nhds hx)).eventually
    (lt_mem_nhds hb)] with y hy hb
  change _ = v y - readout (tone (p.φ y) • A y)
  rw [e y hy hb, smul_zero, map_zero, sub_zero]
end

namespace Screen

lemma away_single (i : ℕ) : w.Away S {i} k := fun _ _ _ _ => .inl ⟨_, rfl⟩

lemma input_coeff (g : w.Sound) (ht : Face t) {A : Hy ℝ}
    (hf : J (k + 2) A (w.f t) x) (he : J k A (w.n t) x) :
    J k A (fun z => coef t (w.cube z)) x := by
  apply (JetAt.zero.prodMk (he.prodMk (j2_bound hf))).congr
  exact (g.coeff ht).mono fun h => .of_forall fun z => h z

lemma Deck.ρ (d : w.Deck p h R Q m) : ContinuousOn p.ρ (layer h Q) := by
  obtain ⟨_, _, g, _⟩ := d.ray
  intro x hx
  have hx := g.wider (d.narrower hx)
  exact (g.ρ _ ⟨hx.1.le, hx.2.le⟩).continuousWithinAt

lemma Profile.bounds (f : w.Profile (layer h Q) p a t m) (d : w.Deck p h R Q m)
    (ht : Face t) (hk : k + (k + 2) ≤ m) (hm : m ≤ roof)
    (hn : Near (𝓝 z) x) (hx : Ev (x ∈ layer h Q)) :
    J k (K ^ (k + 2)) (fun z => coef t (w.cube z)) x ∧
    (Ev (a < p.ρ x) → J k (gap (k + (k + 2))) (fun z => coef t (w.cube z)) x) := by
  have he := weaken (f.env hn hx) (show k ≤ m by omega)
  have kn : k + 2 ≤ m := by omega
  constructor
  · obtain ⟨_, _, g, _⟩ := d.ray
    exact input_coeff d.sound ht
      ((f.wave.drop .rfl kn).bound hn hx (g.phase.mono d.narrower (kn.trans hm) hn hx))
      (he.mono (gap_one.trans K_one))
  · intro hb
    have hf := f.wave.off (open_layer d.cd.continuous) d.ρ hn hx hb
    exact (input_coeff d.sound ht (weaken hf kn) he).mono (gap_le hk)

/-- Propagate the whole pair. The mixed coefficient may use the same ray and
width as the first; only off-ray estimates are needed even for that coefficient. -/
theorem pair [SolverAPI] [ClipAPI] {ps : Finset ℕ → Ray} {U : ℝ}
    (hm : 2000 ≤ m) (top : 18 * m ≤ roof) (ha : a < 2)
    (single : ∀ t, Face t → w.Deck (ps t) h R Q (3 * m))
    (mixed : w.Deck (ps axes) h Q U m)
    (sep : ∀ x ∈ layer h Q, a < (ps {0}).ρ x ∨ a < (ps {1}).ρ x)
    (seed : ∀ t, Face t → Represented (ps t) w.P a (collar h R) (18 * m) (w.f t)) :
    ∀ t, Face t → Represented (ps t) w.P a (layer h U) m (w.f t) ∧ w.Away (layer h U) t m := by
  have one (i) (ht : Face {i}) : w.Profile (layer h Q) (ps {i}) a {i} (3 * m) :=
    (single _ ht).advance (by omega) (by omega) ht ha (away_single _)
      ((seed _ ht).drop .rfl (by omega))
  intro t ht
  rcases ht.cases with rfl|rfl|rfl
  · exact ⟨(one 0 ht).wave.drop mixed.narrower (by omega), away_single _⟩
  · exact ⟨(one 1 ht).wave.drop mixed.narrower (by omega), away_single _⟩
  have away : w.Away (layer h Q) axes (m + 205) := by
    intro z x hn hx
    have b (i) (h : Face {i}) :=
      (one i h).bounds (single _ h) h (k := m + 205) (by omega) (by omega) hn hx
    rcases ev_or.mp (hx.mono fun h => sep _ h) with e|e
    · exact .inr ⟨1, 0, _, by decide, by decide, (b 1 face1).1, (b 0 face0).2 e⟩
    · exact .inr ⟨0, 1, _, by decide, rfl, (b 0 face0).1, (b 1 face1).2 e⟩
  have sub : collar h Q ⊆ collar h R := fun _ hx => ⟨(single _ ht).narrower hx.1, hx.2⟩
  exact ⟨(mixed.advance hm (by omega) ht ha away ((seed _ ht).drop sub (by omega))).wave,
    away.mono mixed.narrower (by omega)⟩

end Screen
end Pair

end

/-!
## Observation estimates

To see how a coefficient of the signal can be explained by a test
variation, first linearise the observable integrand, then use
nonstationarity to discount oscillatory terms. Use compactly supported
smooth probes since sensors have margin from slab boundaries.
-/

open Set Filter Topology Ultra WJ Ha EAlg
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open MeasureTheory Stab.Laser Focus

structure Nonstall (S : Set (V 4)) (p : Ray) : Prop where
  openS : IsOpen S
  φ x : x ∈ S → ContDiffAt ℝ roof p.φ x
  ρ x : x ∈ S → ContinuousAt p.ρ x
  run x : x ∈ S → p.ρ x < 2 → fderiv ℝ p.φ x ≠ 0

section Listen
variable {ι : Type} [Fintype ι] {S : Set (V 4)} {p : Ray}
variable {P a : ℝ} {k : ℕ} {f : Hy (Field ι)} {A : Hy (Wave ι)} {x : Hy (V 4)}

lemma jet_demod (hp : J (k + 1) 1 p.φ x) (ha : J (k + 1) 1 A x) :
    J k K (demod p.φ (j1 (modulate p.φ A))) x := by
  have hv := weaken ha k.le_succ
  have hK : 1 ≲[Budget.base] K := by simpa only [pow_one] using K_one (k := 1)
  refine JetAt.prodMk ?_ (JetAt.pi fun i => ?_)
  · exact (hv.mono hK).congr (.of_forall (.of_forall fun z => congrFun (demod_modulate ..) _))
  have hz : J k K (fun z => iK • pd i p.φ z • A z) x := by
    have en : ∀ [UIdx], ‖iK‖ = K := by intro; simp [iK, abs_of_pos K_pos]
    have hi : J k K (fun _ => iK) x := .const (by simp only [en]; exact .refl _)
    let L := (ContinuousLinearMap.lsmul ℝ ℂ (E := ι → ℂ))
    simpa only [mul_one] using! hi.bilinear L (by_scalar (hp.pd i) hv) (.const _)
  apply (((ha.pd i).mono hK).add hz).congr
  filter_upwards [hp.cd, ha.cd] with _ h g
  have ne : ((k + 1 : ℕ) : ℕ∞ω) ≠ ∞ := WithTop.coe_injective.ne (ENat.natCast_ne_top _)
  filter_upwards [h.eventually ne, g.eventually ne] with z h g
  change untone (p.φ z) • pd i (modulate p.φ A) z = _
  rw [pd_modulate (h.differentiableAt (by norm_cast)) (g.differentiableAt (by norm_cast)),
    ← mul_smul, untone_mul_tone, one_smul]

variable {T : Set (V 4)}

lemma fade [FadesAPI]
    (st : Nonstall S p) (ha : a < 2) (g : Fit p P a S (k + 2) f A) (hk : k + 2 ≤ roof)
    (cp : IsCompact T) (sub : T ⊆ S)
    {L : V 4 → Jet1 (ι → ℂ) →L[ℝ] ℝ} (cd : ContDiff ℝ (k + 1 : ℕ) L)
    (supp : Function.support L ⊆ T) :
    (∫ z, L z (j1 (modulate p.φ A) z)) ≲ gap k := by
  have cont : ContinuousOn p.ρ T := fun _ h => (st.ρ _ (sub h)).continuousWithinAt
  have c : IsCompact (T ∩ p.ρ ⁻¹' Iic a) :=
    cp.of_isClosed_subset (cont.preimage_isClosed_of_isClosed cp.isClosed isClosed_Iic)
      inter_subset_left
  have eq : ∀ [UIdx], gap k = K / K ^ (k + 1) := by
    intro; rw [pow_succ, mul_comm, ← div_div, div_self K_pos.ne', one_div]; rfl
  simp only [eq]
  apply FadesAPI.estimate (φ := p.φ) c
  · filter_upwards [g.mask] with _ h
    intro z hz hne
    have hzs := sub (supp hz)
    refine ⟨supp hz, show p.ρ z ≤ a from le_of_not_gt fun hgt => hne ?_⟩
    have e : modulate p.φ A =ᶠ[𝓝 z] 0 := by
      filter_upwards [st.openS.eventually_mem hzs,
        (st.ρ _ hzs).eventually (lt_mem_nhds hgt)] with x hx hl
      rw [modulate, h x hx hl, smul_zero]; rfl
    rw [j1_congr e, j1_zero]

  intro x hx
  obtain ⟨z, hz, hn⟩ := c.exists_near hx
  have hzs := sub hz.1
  have hp := st.φ z hzs
  have j := weaken (.of_near hp hn) hk
  refine ⟨j, ?_, jet_demod j (g.amp hn (hx.mono fun h => sub h.1)), .of_near cd.contDiffAt hn⟩
  let r := ‖fderiv ℝ p.φ z‖ / 2
  have pos : 0 < ‖fderiv ℝ p.φ z‖ := norm_pos_iff.mpr (st.run z hzs (lt_of_le_of_lt hz.2 ha))
  have cont := (hp.continuousAt_fderiv (by norm_cast)).norm
  refine ⟨r⁻¹, inv_pos.mpr (half_pos pos), ?_⟩
  filter_upwards [hn (cont.eventually (lt_mem_nhds (half_lt_self pos)))] with _ h
  rw [abs_one, abs_norm, ← div_eq_inv_mul, le_div_iff₀ (half_pos pos), one_mul]
  exact h.le

lemma fade_approx (cp : IsCompact T) {u v : Hy (V 4 → ℝ)}
    (e : Ev (∀ z ∉ T, (u - v) z = 0))
    (diff : Through T k (gap k) (u - v))
    (b : (∫ z, v z) ≲ gap k) :
    (∫ z, u z) ≲ gap k := by
  have h (x : Hy (V 4)) (hx : Ev (x ∈ T)) : J k (gap k) (u - v) x := by
    obtain ⟨_, _, hn⟩ := cp.exists_near hx
    exact diff hn hx
  have i : Ev (Integrable (u - v)) := by
    have cd : Ev (∀ z ∈ T, ContinuousAt (u - v) z) := by
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).cd.mono fun h => h.continuousAt
    filter_upwards [cd, e] with _ cd e
    have hi : ContinuousOn (u - v) T := fun z hz => (cd z hz).continuousWithinAt
    exact (hi.integrableOn_compact cp).integrable_of_forall_notMem_eq_zero e
  have bd : ‖∫ z, (u - v) z‖ ≲[Budget.base] gap k :=
    .norm_integral (.of_forall cp.measure_lt_top) e fun x hx =>
      .mul_left (.const _) (h x hx).val
  by_cases hi : Ev (Integrable u)
  · have bd' : (∫ z, (u - v) z) ≲ gap k := by
      obtain ⟨c, h, g⟩ := Budget.bound_base.mp bd
      exact ⟨c, h, by simpa only [abs_norm, Real.norm_eq_abs, abs_abs] using g⟩
    apply Bound.trans _ (bd'.add b)
    apply Bound.of_ev_eq
    filter_upwards [i, hi] with _ i hi
    have hv : Integrable v := by simpa only [sub_sub_cancel] using hi.sub i
    rw [integral_sub' hi hv, sub_add_cancel]
  exact Bound.trans (.of_ev_eq ((ev_not.mpr hi).mono fun h => integral_undef h)) .zero

def realJet : Jet1 (ι → ℂ) →L[ℝ] Jet1 (ι → ℝ) :=
  (readout.comp (.fst ..)).prod
    (.pi fun i => readout.comp ((.proj i : _ →L[ℝ] _).comp (.snd ..)))

lemma j1_pulse [UIdx] {z : V 4} (d : DifferentiableAt ℝ (modulate p.φ A) z) :
    j1 (pulse p A) z = realJet (j1 (modulate p.φ A) z) := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact DFunLike.congr_fun (readout.hasFDerivAt.comp _ d.hasFDerivAt).fderiv _

lemma j1_error (g : Fit p P a S (k + 2) f A) {z : V 4}
    (hn : Near (𝓝 z) x) (hx : Ev (x ∈ S)) (hp : J (k + 2) 1 p.φ x) :
    J k (gap k) (fun z => j1 f z - realJet (j1 (modulate p.φ A) z)) x := by
  have d := modulate_jet hp (g.amp hn hx)
  have b := g.error hn hx
  apply ((j2_bound b).fst.mono (gap_le (by omega))).congr
  filter_upwards [d.cd, b.cd] with _ d b
  have ne : ((k + 2 : ℕ) : ℕ∞ω) ≠ ∞ := WithTop.coe_injective.ne (ENat.natCast_ne_top _)
  filter_upwards [d.eventually ne, b.eventually ne] with z d b
  have dp := d.differentiableAt (by norm_cast)
  have de : DifferentiableAt ℝ (pulse p A) z := readout.differentiableAt.comp _ dp
  rw [← j1_pulse dp, sub_eq_iff_eq_add]
  change _ = j1 _ z + _
  rw [← j1_add (b.differentiableAt _) de, sub_add_cancel]
  norm_cast

lemma Represented.listen [FadesAPI] (g : Represented p P a S (k + 2) f)
    (st : Nonstall S p) (ha : a < 2) (hk : k + 2 ≤ roof)
    (cp : IsCompact T) (sub : T ⊆ S)
    {L : V 4 → Jet1 (ι → ℝ) →L[ℝ] ℝ} (cd : ContDiff ℝ (k + 1 : ℕ) L)
    (supp : Function.support L ⊆ T) :
    (∫ z, L z (j1 f z)) ≲ gap k := by
  obtain ⟨A, g⟩ := g
  have zero z (h : z ∉ T) : L z = 0 := not_not.mp fun he => h (supp he)
  apply fade_approx cp _ _ (fade st ha g hk cp sub (cd.clm_comp (contDiff_const (c := realJet))) ?_)
  · exact .of_forall fun z h => by simp [zero z h]
  · intro z x hn hx
    have hz : z ∈ T := cp.isClosed.mem_of_tendsto hn hx
    have j := j1_error g hn (hx.mono fun h => sub h) (weaken (.of_near (st.φ _ (sub hz)) hn) hk)
    have l := weaken (.of_near cd.contDiffAt hn) k.le_succ
    have q := l.clm_apply j (.const _)
    simp only [one_mul, map_sub] at q
    exact q
  · exact fun z h => by_contra fun hz => h (by simp [zero z hz])

end Listen

section Filter
variable {ι : Type} [Fintype ι]
def dotL : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

variable {span : ℝ} {n : ℤ} {r : Ground (ι → ℝ)} {S : Set (V 4)} {k : ℕ}

def scan (span : ℝ) (n : ℤ) (r : Ground (ι → ℝ)) (g : V 4 → ι → ℝ) : ℝ :=
  sample span n (fun t x => r t x ⬝ᵥ g (tx t x))

structure Filtered (S : Set (V 4)) (k : ℕ) (span : ℝ) (r : Ground (ι → ℝ)) : Prop where
  pos : 0 < span
  pad : ∃ p > 0, Early span p r
  cd : ContDiff ℝ k r.uncurry
  sub : footprint r ⊆ S
  small : footprint r ⊆ disk (1 / 4)

lemma Filtered.exists_probe (h : Filtered S k span r) (n : ℤ) :
    ∃ (T : Set (V 4)) (L : V 4 → (ι → ℝ) →L[ℝ] ℝ),
      IsCompact T ∧ T ⊆ S ∧ ContDiff ℝ k L ∧ Function.support L ⊆ T ∧
      ∀ g : V 4 → ι → ℝ, Continuous g → Integrable (fun z => L z (g z)) ∧
        scan span n r g = ∫ z, L z (g z) := by
  let w := window span n
  let T := w ∩ footprint r
  let L : V 4 → (ι → ℝ) →L[ℝ] ℝ := w.indicator (dotL ∘ r.uncurry)

  have cp : IsCompact T := isCompact_window.inter_right isClosed_footprint
  have off z (hz : z ∉ T) : L z = 0 := by
    by_cases e : z ∈ w
    · have hr : r.uncurry z = 0 :=
        by_contra fun h => hz ⟨e, mem_footprint e.2 h⟩
      simp [L, e, hr]
    · exact indicator_of_notMem e _
  have c : ContDiff ℝ k L := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : z ∈ T
    · obtain ⟨p, hp, e⟩ := h.pad
      obtain ⟨hl, hu⟩ := e.tsupport h.pos hp hz.2.1
      rw [slabNo_first h.pos hz.1.1] at hl hu
      have htime : first span n ∈ 𝓝 (z 0) := Icc_mem_nhds (by linarith) (by linarith)
      have hsp : cube ∈ 𝓝 (sp z) := Metric.closedBall_mem_nhds_of_mem (by
        rw [Metric.mem_ball, dist_zero_right]
        exact ((norm_le_rad _).trans_lt (h.small hz.2)).trans (by norm_num))
      apply (dotL.contDiff.comp h.cd).contDiffAt.congr_of_eventuallyEq
      filter_upwards [(continuous_apply _).continuousAt htime, continuous_sp.continuousAt hsp]
        with x ht hx
      exact indicator_of_mem (show x ∈ w from ⟨ht, hx⟩) _
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [cp.isClosed.isOpen_compl.eventually_mem hz] with x hx using off x hx
  refine ⟨T, L, cp, inter_subset_right.trans h.sub, c,
    fun z hz => by_contra fun h => hz (off z h), ?_⟩

  intro g cg
  let f z := dotL (r.uncurry z) (g z)
  have eq : (fun z => L z (g z)) = w.indicator f := by
    ext z; by_cases hz : z ∈ w <;>simp[L, hz, f]
  have i : IntegrableOn f w :=
    ((dotL.continuous.comp h.cd.continuous).clm_apply cg).continuousOn.integrableOn_compact
      isCompact_window
  have m : MeasurableSet w := isCompact_window.measurableSet
  rw [eq, integrable_indicator_iff m, integral_indicator m]
  refine ⟨i, ?_⟩
  change _ = ∫ z in txProd (first span n) cube, f z
  rw [integral_txProd i]
  simp only [f, Ground.uncurry_tx]
  rfl
end Filter

lemma integral_coef [UIdx] {t : Finset ℕ} {f : Cu (V 4 → ℝ)}
    (h : OnCube t (Integrable f)) :
    Integrable (fun z => coef t (f z)) ∧ coef t (∫ z, f z) = ∫ z, coef t (f z) := by
  let w i := (((-1 : ℤ) ^ (t\i).card) : ℝ)
  have a i (hi : i ∈ t.powerset) : Integrable (fun z => w i • vertex i (f z)) :=
    (show Integrable (vertex i f) volume from @h ⟨i⟩ (Finset.mem_powerset.mp hi)).smul (w i)
  have e i (x : ℝ) : ((-1 : ℤ) ^ (t\i).card) • x = w i • x := by simp [w]
  simp only [coef_eq, cdif, e]
  refine ⟨(integrable_finsetSum _ a).smul ((step ^ t.card)⁻¹), ?_⟩
  rw [integral_smul, integral_finsetSum _ a]
  simp only [integral_smul]
  rfl

namespace Screen

open EAlg.Reduced (Param)

abbrev Jet := Jet1 (Ten ℝ)
abbrev Raw := V 4 × Jet

def raw : Input →L[ℝ] Raw :=
  (.fst .. : Input →L[ℝ] V 4).prod
    ((.fst .. : _ →L[ℝ] _).comp ((.snd .. : _ →L[ℝ] _).comp (.snd ..)))

def sense {ι : Type} (G : Raw → ι → ℝ) (v : State) (z : V 4) : ι → ℝ :=
  G (z, j1 v.uncurry z)

variable {w : Screen} {ι : Type} [Fintype ι] {S : Set (V 4)} {p : Ray} {a : ℝ} {k : ℕ}
  {t : Finset ℕ} {y : Hy State}

def rate (w : Screen) (G : Raw → ι → ℝ) (z : V 4) : Jet →L[ℝ] (ι → ℝ) :=
  (fderiv ℝ G (raw (w.base z))).comp (.inr ..)

structure Watch (w : Screen) (S : Set (V 4)) (p : Ray) (a : ℝ) (t : Finset ℕ) (k : ℕ)
    (y : Hy State) : Prop where
  sound : w.Sound
  cont : Ev (OnCube axes (Continuous w.cube))
  order : k + 2 ≤ roof
  angle : a < 2
  face : Face t
  away : w.Away S t k
  ray : Nonstall S p
  cd : Ev (ContDiff ℝ 1 y.uncurry)
  wave : Represented p w.P a S (k + 2) (w.f t - y.uncurry)

variable {span : ℝ} {r : Ground (ι → ℝ)}

lemma j1_cont {f : V 4 → Ten ℝ} (hf : ContDiff ℝ 1 f) : Continuous (j1 f) :=
  hf.continuous.prodMk (continuous_pi fun _ =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

lemma Watch.scan [FadesAPI] (h : w.Watch S p a t k y)
    (hr : Filtered S (k + 1) span r) (n : ℤ)
    {G : Raw → ι → ℝ} (hf : ContDiff ℝ (k + 2 : ℕ) G) :
    coef t (scan span n r (sense G w.v)) -
      scan span n r (fun z => w.rate G z (j1 y.uncurry z)) ≲ gap k := by
  obtain ⟨T, L, cp, sub, c, su, i⟩ := hr.exists_probe n
  have hk := le_trans (Nat.le_succ _) h.order
  have rate_cd : ContDiff ℝ (k + 1 : ℕ) (w.rate G) :=
    ((hf.fderiv_right (by norm_cast)).comp (raw.contDiff.comp
      (h.sound.base.of_le (by exact_mod_cast hk)))).clm_comp contDiff_const
  let u : Hy (V 4 → ℝ) := fun z => L z (coef t (sense G w.v z)) - L z (w.rate G z (j1 y.uncurry z))
  apply Bound.trans (y := ∫ z, u z)
  · apply Bound.of_ev_eq
    filter_upwards [h.cont, h.cd] with _ hc hy
    have a : OnCube t (Continuous (sense G w.v)) :=
      fun _ hs => hf.continuous.comp (raw.continuous.comp (hc (hs.trans h.face.2)))
    obtain ⟨b, e⟩ := integral_coef (f := fun z => L z (sense G w.v z))
      (t := t) (fun _ hs => (i _ (a hs)).1)

    simp only [coef_map] at b e
    obtain ⟨d, f⟩ := i _ (rate_cd.continuous.clm_apply (j1_cont hy))
    rw [f, integral_sub b d, ← e]
    exact congrArg (· - _) (coef_congr (fun _ hs => (i _ (a hs)).2))
  have off z (hz : z ∉ T) : L z = 0 := by_contra fun e => hz (su e)
  apply fade_approx cp _ _ (h.wave.listen h.ray h.angle h.order cp sub (c.clm_comp rate_cd) ?_)
  · exact .of_forall fun z hz => by simp [u, off z hz]
  · intro z x hn hx
    have g := h.sound.look h.face h.away hn (hx.mono fun hz => sub hz)
      ((Nat.le_succ k).trans hk) raw hf.contDiffAt
    have g' : J k (gap k) (fun z => coef t (sense G w.v z) - w.rate G z (j1 (w.f t) z)) x := g
    have l := weaken (.of_near c.contDiffAt hn) (Nat.le_succ k)
    have b := l.clm_apply g' (.const _)
    simp only [one_mul, map_sub] at b
    apply b.congr
    filter_upwards [h.sound.cd h.face, h.cd] with _ d cd
    refine .of_forall fun z => ?_
    rw [Pi.sub_apply, ContinuousLinearMap.comp_apply,
      j1_sub ((d.differentiable (by norm_cast)) z) (cd.differentiable one_ne_zero z),
      map_sub, map_sub]
    exact sub_sub_sub_cancel_right _ _ _
  · exact fun z h => by_contra fun hz => h (by simp [off z hz])

structure Sight (s : Scene) (S : Set (V 4)) (k : ℕ) : Prop where
  shape : Shape (k.succ.succ + (1 : ℕ∞)) s
  sub : s.sensors ⊆ S
  small : S ⊆ disk (1 / 4)

lemma Sight.filter {s : Scene} (h : Sight s S k)
    (hr : footprint r ⊆ s.sensors)
    (cd : Ha.Profile (k.succ.succ + (1 : ℕ∞)) r)
    (e : ∀ {pad}, s.Timed pad → Early s.setup.span pad r) :
    Filtered S (k + 1) s.setup.span r := by
  obtain ⟨p, hp, t⟩ := h.shape.timed
  exact ⟨h.shape.span_pos, ⟨p, hp, e t⟩, cd.cd.of_le (by norm_cast; omega),
    hr.trans h.sub, (hr.trans h.sub).trans h.small⟩

def sampleR (span : ℝ) (r g : Ground (ι → ℝ)) (n : ℤ) : ℝ :=
  sample span n (fun t x => r t x ⬝ᵥ g t x)

lemma scan_eq {g : V 4 → ι → ℝ} {u : Ground (ι → ℝ)} (e : ∀ t x, g (tx t x) = u t x) (n : ℤ) :
    scan span n r g = sampleR span r u n := by simp only [scan, sampleR, e]

namespace Watch
variable [FadesAPI] (h : w.Watch S p a t k y)
include h

lemma read (hr : Filtered S (k + 1) span r) (n : ℤ)
    {G : Raw → ι → ℝ} (hf : ContDiff ℝ (k + 2 : ℕ) G)
    {f g : State → Ground (ι → ℝ)}
    (e : ∀ (v : State) t x, sense G v (tx t x) = f v t x)
    (e' : ∀ (v : State) t x, w.rate G (tx t x) (j1 v.uncurry (tx t x)) = g v t x) :
    coef t (sampleR span r (f w.v) n) - sampleR span r (g y) n ≲ gap k := by
  have e' (v) := scan_eq (span := span) (r := r)
    (g := fun z => w.rate G z (j1 (Ground.uncurry v) z)) (e' v) n
  simpa only [scan_eq (e _), e'] using h.scan hr n hf

lemma read_state {r : State} (hr : Filtered S (k + 1) span r) (n : ℤ) :
    coef t (sampleR span r w.v n) - sampleR span r y n ≲ gap k := by
  let L : Raw →L[ℝ] Ten ℝ := (.fst .. : Jet →L[ℝ] Ten ℝ).comp (.snd ..)
  refine h.read hr n L.contDiff (f := id) (g := id) (fun v t x => v.uncurry_tx t x) ?_
  intro v t x
  rw [rate, L.fderiv]
  exact v.uncurry_tx t x

variable (l : Sight w.s S k)
include l

lemma readC [ClipAPI] (n : ℤ) (i : ℕ) :
    coef t (w.s.setup.readC (w.D.localC w.s w.v) n i) -
    w.s.setup.readC (w.D.dlocalC w.s w.u y) n i ≲ gap k := by
  let b := w.s.envBase.uncurry
  let B : Raw → Param × Jet := fun z => (b z.1, z.2)
  have cb : ContDiff ℝ (k + 2 : ℕ) b := l.shape.smooth.envBase.cd

  have C := ClipAPI.C_cd w.γ
  have hf : ContDiff ℝ (k + 2 : ℕ) (w.D.C ∘ B) :=
    (C.of_le cd_level).comp ((cb.comp contDiff_fst).prodMk contDiff_snd)
  have hr := l.filter ((w.s.setup.recvC_subset i).trans subset_union_left)
    (l.shape.smooth.setup.recvC i) (fun t => t.setup.recvC i)
  refine h.read hr n hf (f := w.D.localC w.s) (g := w.D.dlocalC w.s w.u) ?_ ?_
  · intro v t x
    change w.D.C (w.s.envBase.uncurry _, j1 v.uncurry _) = _
    rw [Ground.uncurry_tx]; rfl
  intro v t x
  let z := raw (w.base (tx t x))
  have d : DifferentiableAt ℝ w.D.C (B z) := C.differentiable (by decide) _
  have db := ((cb.differentiable (by norm_cast)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  rw [rate, (d.hasFDerivAt.comp z (db.prodMk hasFDerivAt_snd)).fderiv]
  change fderiv ℝ w.D.C (w.s.envBase.uncurry (tx t x), _) ((fderiv ℝ b z.1) 0, j1 v.uncurry _) = _
  rw [Ground.uncurry_tx, map_zero]; rfl

lemma readX (n : ℤ) (i : ℕ) :
    coef t (w.s.setup.readX w.v n i) - w.s.setup.readX y n i ≲ gap k :=
  h.read_state (l.filter ((w.s.setup.recvX_subset i).trans subset_union_left)
    (l.shape.smooth.setup.recvX i) (fun t => t.setup.recvX i)) n

lemma output (n : ℤ) (i : ℕ) :
    coef t (w.s.output w.v n i) - w.s.setup.readA y n i ≲ gap k := by
  simp only [Scene.output, Pi.add_apply, coef_add, coef_const, h.face.1, add_zero]
  exact h.read_state (l.filter ((w.s.setup.recvA_subset i).trans subset_union_left)
    (l.shape.smooth.setup.recvA i) (fun t => t.setup.recvA i)) n

lemma readScale (n : ℤ) :
    coef t (w.s.readScale w.v n - w.s.paint.bias n) - w.s.readScale y n ≲ gap k := by
  simp only [coef_sub, coef_const, h.face.1, sub_zero]
  exact h.read_state (l.filter subset_union_right l.shape.smooth.paint.recv (fun t => t.recv)) n

end Watch

section Response
variable {x : Hy (V 4)} {z : V 4}
variable {f g : HC (Ground Param)} {f' g' : Hy (Ground Param)}

def Response (x : Hy (V 4)) (t : Finset ℕ) (k : ℕ) (f : HC (Ground Param))
    (f' : Hy (Ground Param)) : Prop :=
  J k (gap k) (fun z => coef t (f.uncurry z) - f'.uncurry z) x

lemma Response.add (hf : Response x t k f f') (hg : Response x t k g g') :
    Response x t k (f + g) (f' + g') := by
  apply (JetAt.add hf hg).congr
  exact .of_forall (.of_forall fun _ => by simp [Ground.uncurry, coef_add, add_sub_add_comm])

lemma Response.fixed (hf : t.Nonempty) (u : Ground Param) : Response x t k u 0 := by
  apply JetAt.zero.congr
  exact .of_forall (.of_forall fun _ => by simp [Ground.uncurry, coef_const hf])

lemma Response.add_fixed (hf : t.Nonempty) (u : Ground Param) (hg : Response x t k g g') :
    Response x t k (u + g) g' := by simpa only [zero_add] using (Response.fixed hf u).add hg

variable {pad : ℝ} (hn : Near (𝓝 z) x) (hs : 0 < span) (hp : 0 < pad)
include hn hs hp

private lemma Response.pulse {u : Ground Param} {m : HC (ℤ → ℝ)} {m' : Hy (ℤ → ℝ)}
    (prof : Ha.Profile k u) (late : Late span pad u)
    (small : ∀ n, coef t (m n) - m' n ≲ gap k) :
    Response x t k (poke span u m) (poke span u m') := by
  let n := slabNo span (z 0)
  have ju : J k 1 u.uncurry x := .of_near prof.cd.contDiffAt hn
  have jm : J k (gap k) (fun _ => coef t (m n) - m' n) x := .const (by
    apply Budget.bound_base.mpr
    obtain ⟨_, a, b⟩ := small n
    exact ⟨_, a, by simpa using b⟩)
  have prod := jm.smul ju (.const _)
  simp only [mul_one] at prod
  apply prod.congr
  have ev : ∀ᶠ z in 𝓝 z, slabNo span (z 0) = n ∨ u (z 0) = 0 := by
    rcases lt_or_ge ((slabNo span (z 0) : ℝ) * span) (z 0) with h|h
    · exact ((continuous_apply _).continuousAt.eventually (eventually_slabNo hs h)).mono fun _ hx =>
        .inl hx
    · exact ((continuous_apply _).continuousAt.eventually (late.eventually_zero hs hp (t := z 0)
        (by linarith))).mono fun _ hx => .inr hx

  filter_upwards [hn ev.eventually_nhds] with _ hz
  filter_upwards [hz] with z hz
  rcases hz with h|h
  · simp only [poke, Ground.uncurry, h, sub_smul]
    exact congrArg (·-_) (coef_map t (LinearMap.id.smulRight (u.uncurry z)) (m n))
  · simp [poke, Ground.uncurry, h, coef_zero]

lemma Response.pushes (hf : t.Nonempty) {c} {u : ℕ → Ground Param}
    {m : HC (Slots ℝ)} {m' : Hy (Slots ℝ)}
    (prof : ∀ i, Ha.Profile k (u i)) (late : ∀ i, Late span pad (u i))
    (small : ∀ n i, coef t (m n i) - m' n i ≲ gap k) :
    Response x t k (push span c u m) (push span c u m') := by
  simp only [push_eq_sum]
  induction c with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact .fixed hf 0
  | succ i ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (.pulse hn hs hp (prof i) (late i) (fun n => small n i))

end Response

theorem Watch.response [FadesAPI] [ClipAPI] (h : w.Watch S p a t k y)
    (l : Sight w.s S k) (T : Set (V 4)) :
    Through T k (gap k) (w.n t - w.N y) := by
  intro z x hn _
  change Response x t k (w.D.env w.s w.v) (w.D.denv w.s w.u y)
  obtain ⟨pad, hp, e⟩ := l.shape.timed
  have g := l.shape.span_pos
  have C : w.s.Smooth (k + (1 : ℕ∞)) :=
    l.shape.smooth.of_le (by exact_mod_cast show k + 1 ≤ _ by omega)
  have c := C.of_le (show (k : ℕ∞) ≤ _ from le_self_add)
  have r := h.face.1
  simp only [Doctrine.env, Doctrine.denv, Doctrine.denvξ, Doctrine.signals, Doctrine.dsignalsξ,
    Scene.act, Signals.x, Signals.c, Signals.a, Signals.scale, add_zero]
  refine Response.add_fixed r w.s.envBase ?_
  refine (Response.pushes hn g hp r C.XWire (e.XWire g hp) (h.readX l) |>.add
    (.pushes hn g hp r c.CWire e.CWire (h.readC l)) |>.add
    (.pushes hn g hp r c.AWire e.AWire (h.output l)) |>.add
    (.pulse hn g hp C.scaleWire (e.scaleWire g hp) (h.readScale l)))

lemma Watch.allocation [FadesAPI] (h : w.Watch S p a t k 0)
    (l : Sight w.s S k) (n : ℤ) (i : ℕ) :
    coef t (w.s.output w.v n i) ≲ gap k := by
  have e : w.s.setup.readA 0 n i = 0 := by simp [Setup.readA, senses, sample]
  simpa only [e, sub_zero] using h.output l n i

lemma off (op : IsOpen S) (off : ∀ z ∈ S, sp z ∈ Ha.cube ∧ z ∉ w.s.senders) (f : Face t) :
    Through S k (gap k) (w.n t - w.N y) := by
  intro z x _ hx
  apply JetAt.zero.congr
  filter_upwards [hx] with _ hx
  filter_upwards [op.eventually_mem hx] with z hz
  have e (m) : (w.s.act m).uncurry z = 0 :=
    by_contra fun h => (off z hz).2 (w.s.footprint_act _ (mem_footprint (off z hz).1 h))
  simp only [Ground.uncurry] at e
  simp [n, N, Doctrine.env, Doctrine.denv, Doctrine.denvξ, Ground.uncurry, e, coef_const f.1]

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension
