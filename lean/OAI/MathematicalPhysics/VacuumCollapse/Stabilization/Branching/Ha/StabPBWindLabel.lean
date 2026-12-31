module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWind
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacLabel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacThermostat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Machines for the auxiliary equations: regularity and dependence

Smooth pointwise operations act continuously at a periodic profile
(with a small loss, to easily pass to classical jets). Therefore the
clipped auxiliary machines have the regularity and similarity estimates
needed for stability theory. The nonlocality in the environment is
already accounted for by the label estimates.

Also: agreement of the operators with their unclipped counterparts
through a safe region containing all sensor locations.

We check these machines fit with chamber geometry, establish equivalence
of stability conditions, derive transport rates using damping. This
gives `WindAPI`.

Helpers to use these results (in `PB`):
* `Forecast`: for regularity and closeness using the labels.
* `Static`: shop geometry for a constant chamber with static inlet,
  described in the central cube.
* `Service`: low-level certificate valid for various machines, not
  necessarily periodic in time: for working with the raw equation
  modulo outlet and inlet.
* `Harbor`: for a chamber with sender/sensor locations and clipping.
* `Boreas`: at a periodic station; `.post`, `.armored_iff`, `.cold` etc.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Ha

open _root_.Set Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra
open EAlg.Reduced (Param)
open scoped _root_.ContDiff

open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

namespace PB

section Near

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : ℝ} {k j : ℕ} {u : Ground E} {v : Hy (Ground E)}

/-- A time periodic profile, and an isotropically close one. -/
structure Track (P : ℝ) (k : ℕ) (u : Ground E) (v : Hy (Ground E)) : Prop where
  pos : 0 < P
  periodic : Function.Periodic u P
  per : u.Per univ
  iso : (Iso k univ).mem u
  ev_per : Ev (v.Per univ)
  close : v - u ≺₀g[Iso k univ] 1

namespace Track

omit [NormedSpace ℝ E] in
theorem of_le (h : Track P k u v) (hle : j ≤ k) : Track P j u v where
  pos := h.pos
  periodic := h.periodic
  per := h.per
  iso := h.iso.imp fun _ g => Iso_of_le g hle
  ev_per := h.ev_per
  close := h.close.iso_of_le hle

theorem bound (h : Track P k u v) : v ≲g[Iso k univ] 1 :=
  (Iso_evValid.add h.close.bound (Iso_valid.bound_const h.iso)).congr
    (.of_forall (sub_add_cancel ..))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem iso_pair {q : Ground (E × F)} {r : ℝ} :
    Iso k univ q r ↔ Iso k univ (fun t x => (q t x).1) r ∧
      Iso k univ (fun t x => (q t x).2) r := by
  simp only [← IsoOn_univ, IsoOn_prod_iff]

theorem prod {u' : Ground F} {v' : Hy (Ground F)}
    (h : Track P k u v) (h' : Track P k u' v') :
    Track P k (fun t x => (u t x, u' t x)) (fun t x => (v t x, v' t x)) where
  pos := h.pos
  periodic t := by dsimp; rw [h.periodic, h'.periodic]
  per t ht x z := Prod.ext (h.per t ht x z) (h'.per t ht x z)
  iso :=
    let ⟨_, hu⟩ := h.iso
    let ⟨_, hu'⟩ := h'.iso
    ⟨_, iso_pair.mpr ⟨Iso_valid.mono hu (le_max_left ..), Iso_valid.mono hu' (le_max_right ..)⟩⟩
  ev_per := filter_all _i => fun t ht x z =>
    Prod.ext ((¡(h.ev_per)) t ht x z) ((¡(h'.ev_per)) t ht x z)
  close := h.close.iso_prod h'.close

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem fst {u : Ground (E × F)} {v : Hy (Ground (E × F))}
    (h : Track P k u v) :
    Track P k (fun t x => (u t x).1) (fun t x => (v t x).1) where
  pos := h.pos
  periodic t := funext fun x => congrArg Prod.fst (congrFun (h.periodic t) x)
  per t ht x z := congrArg Prod.fst (h.per t ht x z)
  iso := h.iso.imp fun _ g => (iso_pair.mp g).1
  ev_per := h.ev_per.mono fun g t ht x z => congrArg Prod.fst (g t ht x z)
  close := h.close.map (.of_forall fun _ g => (iso_pair.mp g).1)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem snd {u : Ground (E × F)} {v : Hy (Ground (E × F))}
    (h : Track P k u v) :
    Track P k (fun t x => (u t x).2) (fun t x => (v t x).2) where
  pos := h.pos
  periodic t := funext fun x => congrArg Prod.snd (congrFun (h.periodic t) x)
  per t ht x z := congrArg Prod.snd (h.per t ht x z)
  iso := h.iso.imp fun _ g => (iso_pair.mp g).2
  ev_per := h.ev_per.mono fun g t ht x z => congrArg Prod.snd (g t ht x z)
  close := h.close.map (.of_forall fun _ g => (iso_pair.mp g).2)

variable [FiniteDimensional ℝ E]

theorem j1 (h : Track P (k+1) u v) (hk : 1 ≤ k) :
    Track P k u.j1 v.j1 := by
  have reg {w : Ground E} (hw : (Iso (k+1) univ).mem w) : w.Class 1 univ :=
    let ⟨_, hw⟩ := hw
    (Iso_class hw isOpen_univ).of_le hk
  have hu := reg h.iso
  have hv : Ev (v.Class 1 univ) := h.bound.mem.mono reg
  refine ⟨h.pos, periodic_j1 h.periodic, h.per.j1 hu .univ,
    h.iso.imp (fun _ g => Iso_j1 g hu .univ),
    filter_all _i => Per.j1 ¡(h.ev_per) ¡hv .univ, ?_⟩
  exact (h.close.iso_j1 (hv.mono fun g => g.sub hu) (.of_forall .univ)).congr
    (hv.mono fun g => funext fun _ => funext fun _ =>
      g.onSpace.j1_sub hu.onSpace (mem_univ _) (mem_univ _))

theorem cake [RegAPI] (h : Track P k u v) {r : ℝ}
    (hk : 200010 ≤ k) (hr : r + 1 ≤ k) :
    (Cake r).mem u ∧ (v - u ≺₀g[Cake r] 1) :=
  ⟨Iso_mem_cake h.iso h.per hk hr,
    h.close.iso_cake (h.ev_per.mono fun hv t ht => (hv t ht).sub (h.per t ht)) hk hr⟩

variable {f : E → F}

theorem comp_bound (hf : ContDiff ℝ k f) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : V 4 → E} {z}, ContDiffAt ℝ k g z →
      jnorm k g z ≤ r → jnorm k (f ∘ g) z ≤ B := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) r).image hf.continuous_jnorm).bddAbove
  refine ⟨k.factorial * max 0 C * max 1 r ^ k, by positivity, fun {g z} hg hr => ?_⟩
  have h : jnorm k f (g z) ≤ C :=
    hC ⟨g z, mem_closedBall_zero_iff.mpr ((norm_le_jnorm ..).trans hr), rfl⟩
  refine (jnorm_comp hf.contDiffAt hg).trans ?_
  gcongr
  exact h.trans (le_max_right ..)

variable [CompleteSpace F]

private lemma leInf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private theorem diff_bound (hf : ContDiff ℝ ∞ f) (k : ℕ) (r : ℝ) :
    ∃ C : ℝ, ∀ {a b : Ground E} {d},
      Iso (k+1) univ a r → Iso (k+1) univ b r → Iso (k+1) univ (a - b) d →
      Iso k univ (fun t x => f (a t x) - f (b t x)) (C*d) := by
  have hc : ContDiff ℝ k (chord f) := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_chord (fun _ _ => hf.contDiffAt.of_le (by simp)) (by simp)
  obtain ⟨B, hB0, hB⟩ := comp_bound hc r
  refine ⟨2 ^ k * B, fun {a b d} ha hb hd => ?_⟩
  have h₀ := Iso_class ha isOpen_univ
  have h₁ := Iso_class hb isOpen_univ
  have hf' : ContDiff ℝ k f := hf.of_le (leInf _)
  have hdn := hd.1
  refine (Iso_jnorm_iff .univ ((h₀.comp fun _ _ _ => hf'.contDiffAt).sub
    (h₁.comp fun _ _ _ => hf'.contDiffAt))).mpr ⟨by positivity, ?_⟩
  intro z hz
  let w := fun y => (a.uncurry y, b.uncurry y)
  have hw := (h₀.at hz).prodMk (h₁.at hz)
  have bw : jnorm k w z ≤ r := (jnorm_prodMk (h₀.at hz) (h₁.at hz)).trans_le
    (max_le (Iso_jnorm ha isOpen_univ hz) (Iso_jnorm hb isOpen_univ hz))
  have e : (fun y => f (a.uncurry y) - f (b.uncurry y)) =
      fun y => (chord f ∘ w) y ((a-b).uncurry y) :=
    funext fun _ => (chord_apply_sub (fun _ _ => hf.contDiffAt.of_le (by simp))).symm
  change jnorm k (fun y => f (a.uncurry y) - f (b.uncurry y)) z ≤ _
  rw [e]
  refine (jnorm_clm_apply (hc.contDiffAt.comp z hw) ((h₀.sub h₁).at hz)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB hw bw) (by positivity))
    (Iso_jnorm hd isOpen_univ hz) (jnorm_nonneg ..) (by positivity)

theorem comp (h : Track P (k+1) u v) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    Track P k (fun t x => f (u t x)) (fun t x => f (v t x)) := by
  have hp : Function.Periodic (fun t x => f (u t x)) P :=
    fun t => funext fun x => congrArg f (congrFun (h.periodic t) x)
  have hp' {w : Ground E} (hw : w.Per univ) : Per (fun t x => f (w t x)) univ :=
    fun _ ht x z => congrArg _ (hw _ ht x z)
  obtain ⟨a, ha⟩ := h.iso
  have hu : ContDiff ℝ k u.uncurry := contDiff_iff_contDiffAt.mpr fun _ =>
    (Iso_class ha isOpen_univ).at (mem_univ _)
  refine ⟨h.pos, hp, hp' h.per, Profile.iso ⟨?_, fun _ => hp' h.per _ (mem_univ _)⟩ hp h.pos,
    h.ev_per.mono hp', ?_⟩
  · exact (hf.of_le (leInf k)).comp hu
  obtain ⟨b, _, hb⟩ := Iso_evValid.bound_one.mp h.bound
  obtain ⟨d, hd, hs⟩ := h.close
  obtain ⟨C, hC⟩ := diff_bound hf k (max b a)
  refine ⟨C * d, filter_all _i =>
    hC (Iso_valid.mono ¡hb (le_max_left ..)) (Iso_valid.mono ha (le_max_right ..)) ¡hd, ?_⟩
  simpa only [one_mul] using GRel.mul_right (Budget.base.of_bound (.const C)) hs

end Track
end Near

end PB

local notation "Z" => (Param × Jet1 G)

namespace Aux

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {n : ℕ∞ω} {z : E → Z}

theorem wave_cd (a : Aux) (hz : ContDiffAt ℝ n z x) (h : Reduced.Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => a.wave (z y)) x := by
  cases a
  · exact Reduced.cw_cd hz h
  · exact Reduced.xw_cd hz h

theorem xScan_cd (hz : ContDiffAt ℝ n z x) (h : Reduced.Good (z x).2.1)
    {q} (hq : ContDiffAt ℝ n q x) :
    ContDiffAt ℝ n (fun y => xScan (z y) (q y)) x :=
  .prodMk
    (contDiffAt_pi.mpr fun _ => hq.dotProduct ((Reduced.J_cd hz h).clm_apply contDiffAt_const))
    (contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ =>
      hq.dotProduct ((Reduced.J_cd hz h).clm_apply contDiffAt_const))

theorem cSend_cd (hz : ContDiffAt ℝ n z x) (h : Reduced.Good (z x).2.1)
    {q} (hq : ContDiffAt ℝ n q x) :
    ContDiffAt ℝ n (fun y => cSend (z y) (q y)) x :=
  ((Reduced.normC_cd hz.snd.fst h).matrix_inv h.normC_det).matrix_mulVec
    ((Reduced.D_cd hz h).clm_apply (raiseJ_cd hz.snd h hq))

theorem xSend_cd (hz : ContDiffAt ℝ n z x) (h : Reduced.Good (z x).2.1)
    {q} (hq : ContDiffAt ℝ n q x) :
    ContDiffAt ℝ n (fun y => xSend (z y) (q y)) x :=
  ((Reduced.normX_cd hz.snd.fst h).matrix_inv h.normX_det).matrix_mulVec hq

end

/-! ### Timing and locus -/

theorem xScan_zero (z : Z) : xScan z 0 = 0 := by simp only [xScan, zero_dotProduct]; rfl

theorem cSend_zero (z : Z) : cSend z 0 = 0 := by simp [cSend]

theorem xSend_zero (z : Z) : xSend z 0 = 0 := by simp [xSend]

variable {s : Setup} {z : Ground Z} {i : ℕ}

private theorem sc (t x) (h : s.recvC i t x = 0) :
    (c.delay s z).sensor i t x = 0 :=
  Prod.ext h rfl

private theorem sx (t y) (h : s.recvX i t y = 0) :
    (x.delay s z).sensor i t y = 0 :=
  (congrArg (xScan _) h).trans (xScan_zero _)

private theorem ac (t x) (h : (s.sendC i).j1 t x = 0) :
    (c.delay s z).sender i t x = 0 :=
  (congrArg (cSend _) h).trans (cSend_zero _)

private theorem ax (t y) (h : s.sendX i t y = 0) :
    (x.delay s z).sender i t y = 0 :=
  (congrArg (xSend _) h).trans (xSend_zero _)

theorem delay_timed (a : Aux) {pad} (h : s.Timed pad) (hs : 0 < s.span) (hp : 0 < pad) :
    (a.delay s z).Timed pad := by
  cases a
  · exact ⟨fun i => (h.recvC i).of_zero sc, fun i => ((h.sendC i).j1 hs hp).of_zero ac⟩
  · exact ⟨fun i => (h.recvX i).of_zero sx, fun i => (h.sendX i).of_zero ax⟩

theorem sensors (a : Aux) : footprint ((a.delay s z).sensor i) ⊆ s.sensors := by
  intro y h
  apply mem_iUnion.mpr
  refine ⟨i, .inl ?_⟩
  cases a
  · exact .inr (footprint_of_zero sc h)
  · exact .inl (footprint_of_zero sx h)

theorem senders (a : Aux) : footprint ((a.delay s z).sender i) ⊆ s.senders := by
  intro y h
  apply mem_iUnion.mpr
  refine ⟨i, .inl ?_⟩
  cases a
  · exact .inr (footprint_j1 (footprint_of_zero ac h))
  · exact .inl (footprint_of_zero ax h)

theorem sensor_congr (a : Aux) {z'} {t x} (h : z t x = z' t x) :
    (a.delay s z).sensor i t x = (a.delay s z').sensor i t x := by
  cases a <;> simp only [delay, h]

theorem sender_congr (a : Aux) {z'} {t x} (h : z t x = z' t x) :
    (a.delay s z).sender i t x = (a.delay s z').sender i t x := by
  cases a <;> simp only [delay, h]

end Aux

def Setup.Tempo (s : Setup) : Prop :=
  0 < s.span ∧ ∃ pad > 0, s.Timed pad

theorem Shape.tempo {k} {s} (h : Shape k s) : s.setup.Tempo :=
  let ⟨_, hp, ht⟩ := h.timed
  ⟨h.span_pos, _, hp, ht.setup⟩

theorem wind_layout [ClipAPI] {s : Scene} (h : s.setup.Tempo) (γ : ℕ) (a : Aux) (u) :
    (s.auxMach γ a u).Layout where
  choice := rfl
  damp := rfl
  k := rfl
  good t x := by
    cases a
    · exact Reduced.cw_good ((ClipAPI.clips γ).good _)
    · exact Reduced.xw_good ((ClipAPI.clips γ).good _)
  schedule _ :=
    let ⟨hs, _, hp, ht⟩ := h
    ⟨hs, _, hp, a.delay_timed ht hs hp⟩

namespace PB

/-! ### The state pair (clipped environment and unclipped jet) -/

def pair (s : Scene) (γ : ℕ) (u : Ground G) : Ground Z :=
  fun t x => ((clip γ).env s u t x, u.j1 t x)

def roll (γ : ℕ) (z : Z) : Z :=
  (z.1, clipValue γ z.2.1, z.2.2)

theorem roll_cd [ClipAPI] (γ : ℕ) : ContDiff ℝ ∞ (roll γ) :=
  .prodMk contDiff_fst (((ClipAPI.clips γ).cd.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

theorem roll_good [ClipAPI] (γ : ℕ) (z : Z) : Reduced.Good (roll γ z).2.1 :=
  (ClipAPI.clips γ).good _

structure Forecast (P : ℝ) (k : ℕ) (s : Scene) (u : Ground G)
    (s' : Hy Scene) (v : Hy (Ground G)) : Prop where
  label : Label s P (k+2) u
  resemble : s.Resemble (k+2) s'
  close : v - u ≺₀g[Iso (k+2) univ] 1
  per : Ev (v.Per univ)

structure Weather (P : ℝ) (k : ℕ) (s : Scene) (u : Ground G)
    (s' : Hy Scene) (v : Hy (Ground G)) (γ : ℕ) : Prop where
  label : Label s P (k+2) u
  tempo : Ev s'.setup.Tempo
  keys : Ev (s.setup.Keys s'.setup)
  track : Track P (k+1) (pair s γ u) (pair s' γ v)
  wires (i : ℕ) : Track P (k+2) (s.setup.wires i) (s'.setup.wires i)

namespace Forecast

variable {P : ℝ} {k : ℕ} {s : Scene} {u : Ground G} {s' : Hy Scene} {v : Hy (Ground G)}

set_option synthInstance.maxSize 2048 in
theorem refl (h : Label s P (k+2) u) : Forecast P k s u s u :=
  ⟨h, ⟨.of_forall h.shape, .of_forall ⟨rfl, rfl, rfl, rfl⟩,
    Score_valid.evValid.zero.congr (.of_forall (sub_self _).symm)⟩,
    Iso_evValid.zero.congr (.of_forall (sub_self _).symm), .of_forall h.per⟩

variable (h : Forecast P k s u s' v)
include h

theorem track_pair [LabelAPI] (γ : ℕ) :
    Track P (k+1) (pair s γ u) (pair s' γ v) :=
  have hp := zero_lt_one.trans_le h.label.one
  have hu : Track P (k+2) u v :=
    ⟨hp, h.label.periodic, h.label.per, h.label.iso, h.per, h.close⟩
  let ⟨ha, hb⟩ := h.label.env γ
  let ⟨hc, hd⟩ := h.label.env_close γ h.resemble h.close h.per
  Track.prod ⟨hp, h.label.period.env _ h.label.periodic, hb, ha, hd, hc⟩ (hu.j1 (by omega))

set_option synthInstance.maxSize 2048 in
theorem wires (i : ℕ) :
    Track P (k+2) (s.setup.wires i) (s'.setup.wires i) :=
  have hp := zero_lt_one.trans_le h.label.one
  have hw := h.label.shape.smooth.setup.wires i
  have hw' := h.label.period.setup.wires i
  ⟨hp, hw', fun _ _ => hw.per _, hw.iso hw' hp,
    h.resemble.shape.mono (fun g _ _ => (g.smooth.setup.wires _).per _),
    h.resemble.sheet.map (.of_forall fun _ g => g.1.2 i)⟩

theorem weather [LabelAPI] (γ : ℕ) : Weather P k s u s' v γ :=
  ⟨h.label, h.resemble.shape.mono Shape.tempo, h.resemble.keys, h.track_pair γ, h.wires⟩

end Forecast

namespace Weather

variable [ClipAPI] {γ} {P k s u s' v} (h : Weather P k s u s' v γ)
include h

theorem lc (a : Aux) :
    Track P k (s.auxMach γ a u).lc (s'.auxMach γ a v).lc :=
  h.track.comp (f := a.wave ∘ roll γ) <| contDiff_iff_contDiffAt.mpr fun _ =>
    a.wave_cd (roll_cd γ).contDiffAt (roll_good ..)

theorem sender (a : Aux) (i : ℕ) :
    Track P k ((s.auxMach γ a u).delay.sender i) ((s'.auxMach γ a v).delay.sender i) := by
  cases a
  · exact (h.track.prod ((h.wires i).snd.snd.snd.snd.fst.j1 (by omega))).comp
      (f := fun p => Aux.cSend (roll γ p.1) p.2) <| contDiff_iff_contDiffAt.mpr fun _ =>
        Aux.cSend_cd ((roll_cd γ).comp contDiff_fst).contDiffAt (roll_good ..) contDiffAt_snd
  · exact (h.track.prod ((h.wires i).snd.snd.fst.of_le (by omega))).comp
      (f := fun p => Aux.xSend (roll γ p.1) p.2) <| contDiff_iff_contDiffAt.mpr fun _ =>
        Aux.xSend_cd ((roll_cd γ).comp contDiff_fst).contDiffAt (roll_good ..) contDiffAt_snd

theorem sensor (a : Aux) (i : ℕ) :
    Track P k ((s.auxMach γ a u).delay.sensor i) ((s'.auxMach γ a v).delay.sensor i) := by
  cases a
  · have hq := (h.wires i).snd.snd.snd.fst.of_le (show k+1 ≤ k+2 by omega)
    exact hq.comp (f := fun q => ((q, 0) : Jet1 X)) (contDiff_id.prodMk contDiff_const)
  · exact (h.track.prod ((h.wires i).snd.fst.of_le (by omega))).comp
      (f := fun p => Aux.xScan (roll γ p.1) p.2) <| contDiff_iff_contDiffAt.mpr fun _ =>
        Aux.xScan_cd ((roll_cd γ).comp contDiff_fst).contDiffAt (roll_good ..) contDiffAt_snd

variable [RegAPI]

theorem similar (a : Aux) {r : ℝ} (hr : r + 1 ≤ k) :
    (s.auxMach γ a u).Similar r (s'.auxMach γ a v) := by
  have hk : 200010 ≤ k := by have := h.label.level; omega
  refine ⟨h.tempo.mono (fun g => wind_layout g ..), ?_,
    h.keys.mono (fun g => g.span.symm), ((h.lc a).cake hk hr).2,
    fun i _ => ((h.sensor a i).cake hk hr).2,
    fun i _ => ((h.sender a i).cake hk hr).2⟩
  cases a
  · exact h.keys.mono fun g => g.nc.symm
  · exact h.keys.mono fun g => g.nx.symm

end Weather
end PB

theorem Label.wind [RegAPI] [LabelAPI] [ClipAPI] {s P k u} (h : Label s P (k+2) u)
    (γ : ℕ) (a : Aux) {r : ℝ} (hl : Machine.threshold ≤ r) (hr : r + 1 ≤ k) :
    (s.auxMach γ a u).Established P r := by
  have hk : 200010 ≤ k := by have := h.level; omega
  have f := (PB.Forecast.refl h).weather γ
  refine ⟨h.one, hl, wind_layout h.shape.tempo ..,
    ⟨(f.lc a).periodic, fun _ => rfl,
      ?_, fun i _ => (f.sensor a i).periodic, fun i _ => (f.sender a i).periodic⟩,
    ((f.lc a).cake hk hr).1, fun i _ => ((f.sensor a i).cake hk hr).1,
    fun i _ => ((f.sender a i).cake hk hr).1⟩
  intro _
  refine ⟨s.setup.reps P, ?_⟩
  push_cast
  exact h.period.setup.reps.symm

/-! ### Removing the clip locally -/

theorem Aux.act_state_congr (a : Aux) {s : Setup} {z z' : Ground Z}
    (hs : ∀ t x, tx t x ∈ s.sensors → z t x = z' t x)
    {t x} (h : z t x = z' t x) (w) :
    (a.delay s z).act w t x = (a.delay s z').act w t x := by
  have e (i : ℕ) t x (hx : x ∈ cube) :
      (a.delay s z).sensor i t x = (a.delay s z').sensor i t x := by
    by_cases he : tx t x ∈ s.sensors
    · exact a.sensor_congr (hs _ _ he)
    · have hz (q : Ground Z) : (a.delay s q).sensor i t x = 0 := by
        by_contra hq
        exact he (a.sensors (tx_mem_footprint hx hq))
      exact (hz z).trans (hz z').symm
  have r : (a.delay s z).readings w = (a.delay s z').readings w :=
    funext fun _ => funext fun i => sample_congr fun _ _ _ hx =>
      congrArg (Delay.dot · _) (e i _ _ hx)
  unfold Delay.act push
  rw [r]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (a.sender_congr h (i := i))

theorem Machine.raw_simple_pb {I : Type} [Fintype I] {l : Machine I}
    (hc : l.choice = .actual) (hk : l.k = 0) (w t x) :
    l.raw w t x = (l.lc t x).resid (w.j2 t x) + l.delay.act w t x := by
  rw [Machine.raw, hc, hk, He.Damp.op_off, add_zero, Pi.add_apply, Pi.add_apply,
    WaveChoice.op_actual]

namespace Ready

variable [ClipAPI] {γ : ℕ} {u : Ground G} {K} (h : Ready γ K u) {s : Scene}
  (hs : ∀ z ∈ s.setup.sensors, sp z ∈ K) {x}
include h hs

theorem windState (t) (hx : x ∈ K) :
    s.windState γ u t x = s.auxState u t x :=
  Prod.ext (congrFun (congrFun (ClipAPI.match_ready h hs).env t) x)
    (Prod.ext ((ClipAPI.clips γ).eq _ (h t _ hx)) rfl)

theorem windLC (a : Aux) (t) (hx : x ∈ K) :
    (s.auxMach γ a u).lc t x = s.auxLC a u t x :=
  congrArg a.wave (h.windState hs t hx)

theorem windRaw (a : Aux) (w t) (hx : x ∈ K) :
    (s.auxMach γ a u).raw w t x = s.aux a u w t x := by
  rw [Machine.raw_simple_pb rfl rfl, h.windLC hs a t hx]
  change _ = (s.auxLC a u t x).resid (w.j2 t x) + (s.auxDelay a u).act w t x
  apply congrArg
  rw [show (s.auxMach γ a u).delay = a.delay s.setup (s.windState γ u) from rfl, Scene.auxDelay]
  apply a.act_state_congr _ (h.windState hs t hx)
  intro τ y hy
  exact h.windState hs τ (by simpa using hs _ hy)

end Ready

namespace PB
open scoped SmoothBranching.Ultra.UPar

/-! ### Machines in a static chamber -/

open _root_.Filter

variable {T : Set ℝ}

theorem span_Iic (b : ℝ) : Span (Iic b) :=
  ⟨convex_Iic _, b-1, (sub_lt_self b zero_lt_one).le, b, mem_Iic.mpr le_rfl,
    (sub_lt_self _ zero_lt_one).ne⟩

theorem jets_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Ground E} {S : Set (V 3)} (hu : u.Class 2 T) (hv : v.Class 2 T)
    (hT : Span T) (hS : IsOpen S) (h : ∀ t ∈ T, EqOn (u t) (v t) S)
    {t} (ht : t ∈ T) :
    EqOn (u.j2 t) (v.j2 t) (closure S) := by
  have u' := hu.j2 (k := 0)
  have v' := hv.j2 (k := 0)
  refine EqOn.closure ?_ (u'.space ht).continuous (v'.space ht).continuous
  intro x hx
  have e : EqOn (fun t => u.j2 t x) (fun t => v.j2 t x) (interior T) := by
    intro τ hτ
    suffices u.j2.uncurry (tx τ x) = v.j2.uncurry (tx τ x) by simpa [uncurry] using this
    rw [Ground.uncurry_j2, Ground.uncurry_j2]
    apply j2_congr
    have op := (isOpen_interior (s := T) |>.preimage (continuous_apply (0 : Fin 4))).inter
      (hS.preimage continuous_sp)
    filter_upwards [op.mem_nhds (by simpa using And.intro hτ hx)] with z hz
    exact h _ (interior_subset hz.1) hz.2
  refine e.of_subset_closure ?_ ?_ interior_subset ?_ ht
  · exact fun y hy => (u'.time hy x).continuousAt.continuousWithinAt
  · exact fun y hy => (v'.time hy x).continuousAt.continuousWithinAt
  · rw [hT.convex.closure_interior_eq_closure_of_nonempty_interior hT.interior_nonempty]
    exact subset_closure

structure Static (c : Shop) (K : Set (V 3)) : Prop where
  shop : c.Good
  inner (t : ℝ) : c.inner t = c.inner 0
  covers : (closure c.out \ c.inner 0) ∩ cube ⊆ K
  subset : K ⊆ closure c.out
  compact : IsCompact K
  central : K ⊆ cube

namespace Static

variable {c : Shop} {K : Set (V 3)}

theorem periodic (h : Static c K) {P : ℝ} : c.Periodic P :=
  fun _ => (h.inner _).trans (h.inner _).symm

theorem jets_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} (h : Static c K) (hT : Span T) (hu : u.Class 2 T)
    (hs : ∀ t ∈ T, c.Safe t (u t)) {t} (ht : t ∈ T) {x}
    (hx : x ∈ closure (c.inner 0)) :
    u.j2 t x = 0 := by
  obtain ⟨_, hs'⟩ := h.shop.inner 0
  have z : (0 : Ground E).j2 = 0 := by simpa using Ground.j2_smul 0 u
  rw [jets_eq hu (Class.zero) hT hs'.torOpen.isOpen
    (fun τ hτ _ hy => hs _ hτ _ ((h.inner τ).symm ▸ hy)) ht hx, z]
  rfl

theorem eqOn_out {E : Type} [NormedAddCommGroup E] (h : Static c K) {f g : V 3 → E} (hf : TPer f)
    (hg : TPer g) {t : ℝ} (hs : c.Safe t f) (ht : c.Safe t g) (he : EqOn f g K) :
    EqOn f g c.out := by
  intro x hx
  obtain ⟨k, hk⟩ := exists_grid_cube x
  rw [← hf x k, ← hg x k]
  by_cases hi : x + grid k ∈ c.inner t
  · exact (hs _ hi).trans (ht _ hi).symm
  · rw [h.inner t] at hi
    exact he (h.covers ⟨⟨subset_closure ((h.shop.out.torOpen.shift ..).mpr hx), hi⟩, hk⟩)

end Static

variable {I : Type} [Fintype I]

structure Service (l : Machine I) (c : Shop) (r : ℝ) : Prop where
  layout : l.Layout
  fit : l.Fit c
  lc : (Cake r).mem l.lc
  sensor (i : ℕ) : i < l.delay.count → (Cake r).mem (l.delay.sensor i)
  sender (i : ℕ) : i < l.delay.count → (Cake r).mem (l.delay.sender i)
  ready : l.Ready c r univ

namespace Service

variable {c : Shop} {l : Machine I} {r P : ℝ}

theorem of_station [LabelAPI] (h : l.Established P r) (hf : l.Fit c) : Service l c r :=
  ⟨h.layout, hf, h.lc, h.sensor, h.sender, h.regular hf⟩

theorem of_similar [LabelAPI] {v : Hy (Machine I)} (h : l.Established P r)
    (hv : l.Similar r v) (hf : Ev (v.Fit c)) : Ev (Service v c r) := by
  obtain ⟨_, hr⟩ := hv.regular h hf
  have hs : Ev (∀ i ∈ Iio l.delay.count, (Cake r).mem (v.delay.sensor i)) :=
    (finite_Iio _).eventually_all.mpr fun i hi => (hv.sensor_bound h i hi).mem
  have ha : Ev (∀ i ∈ Iio l.delay.count, (Cake r).mem (v.delay.sender i)) :=
    (finite_Iio _).eventually_all.mpr fun i hi => (hv.sender_bound h i hi).mem
  exact filter_all _i => ⟨¡(hv.layout), ¡hf, ¡((hv.lc_bound h).mem),
    (¡(hv.count)).symm ▸ ¡hs, (¡(hv.count)).symm ▸ ¡ha, _, ¡hr⟩

variable (h : Service l c r)
include h

theorem raw (u t x) : l.raw u t x =
    (l.lc t x).resid (u.j2 t x) + l.delay.act u t x :=
  Machine.raw_simple_pb h.layout.choice h.layout.k ..

omit h in
private theorem cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : Ground E} (hw : (Cake r).mem w) (t : ℝ) : Continuous (w t) :=
  let ⟨_, hi⟩ := Cake_mem_iso hw
  ((Iso_class (k := 200009) hi isOpen_univ).space (mem_univ t)).continuous

variable {u : Ground (I → ℝ)}

theorem raw_cont (hu : u.Class 2 T) {t} (ht : t ∈ T) : Continuous (l.raw u t) := by
  rw [funext (h.raw u t)]
  refine ((LC.resid_cd (n := 0)).continuous.comp
    ((cont h.lc t).prodMk ((hu.j2 (k := 0)).space ht).continuous)).add ?_
  unfold Delay.act push
  exact continuous_finsetSum _ fun i hi =>
    (cont (h.sender _ (Finset.mem_range.mp hi)) t).const_smul
      (l.delay.readings u (slabNo l.delay.span t) i)

theorem raw_per (hT : Span T) (hu : u.Class 2 T) (hp : u.Per T) : (l.raw u).Per T := by
  intro t ht x k
  rw [h.raw, h.raw, Cake_mem_per h.lc t (mem_univ t) x k, hp.j2 hu hT t ht x k]
  apply congrArg
  unfold Delay.act push
  exact Finset.sum_congr rfl fun _ hi => congrArg (_ • ·)
    (Cake_mem_per (h.sender _ (Finset.mem_range.mp hi)) t (mem_univ t) x k)

variable {K : Set (V 3)}

theorem raw_safe (hc : Static c K) (hT : Span T) (hu : u.Class 2 T) (hs : c.FitsOn T u)
    {t} (ht : t ∈ T) : c.Safe t (l.raw u t) := by
  intro x hx
  rw [h.raw, hc.jets_zero hT hu (fun _ hg => (hs _ hg).1.2) ht
    (subset_closure (hc.inner t ▸ hx)), ← LC.residL_apply, map_zero, zero_add]
  unfold Delay.act push
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h.fit.sender i (Finset.mem_range.mp hi) _ _ hx, smul_zero]

theorem window_Iic (z : ℝ) : l.Window (Iic z) :=
  let ⟨_, hr⟩ := h.ready
  hr.delay.window_Iic

variable [RunAPI]

theorem op_eq (hw : l.Window T) (hu : u.Class 2 T) : EqOn (l.op u) (l.raw u) T :=
  (h.ready.mono (subset_univ _)).op_eq hw hu

theorem eq_closure (hw : l.Window T) (hu : u.Class 2 T) {f}
    (he : l.Eqn c T f u) {t} (ht : t ∈ T) (hf : Continuous (f t)) :
    EqOn (l.raw u t) (f t) (closure c.out) := by
  refine EqOn.closure ?_ (h.raw_cont hu ht) hf
  rw [← h.op_eq hw hu ht]
  exact he _ ht

theorem trail_iff (hc : Static c K) {s α} :
    l.Trail c s α u ↔
      u.Class 2 (Iic 0) ∧ c.FitsOn (Iic 0) u ∧
      (∀ t ≤ 0, ∀ x ∈ K, l.raw u t x = 0) ∧
      (∃ B, ∀ t ≤ 0, Phase.gauge s (u.pair t) (B * Real.exp (α * t))) := by
  have hw := h.window_Iic 0
  have hT := span_Iic 0
  constructor
  · intro g
    exact ⟨g.smooth, g.fits, fun _ ht _ hx =>
      h.eq_closure hw g.smooth g.eqn ht continuous_const (hc.subset hx), g.bound⟩
  · rintro ⟨hu, hs, he, B, hb⟩
    refine ⟨hu, hs, fun t ht => ?_, B, hb⟩
    have hp : u.Per (Iic 0) := fun _ ht => TorBall.per (hb _ ht).1
    rw [h.op_eq hw hu ht]
    exact hc.eqOn_out (h.raw_per hT hu hp _ ht) (fun _ _ => rfl)
      (h.raw_safe hc hT hu hs ht) Shop.safe_zero (fun _ hx => he _ ht _ hx)

end Service

/-! ### Back to auxiliary machines -/

structure Harbor (s : Scene) (γ : ℕ) (u : Ground G) (K : Set (V 3)) (c : Shop)
    : Prop extends Static c K where
  sensors : ∀ z ∈ s.setup.sensors, sp z ∈ K
  senders : ∀ z ∈ s.setup.senders, sp z ∉ c.inner 0
  ready : Ready γ K u
  out : Shop.Past (panelMet γ u) univ (fun _ => c.out)
  inlet : Shop.Past (panelMet γ u) univ c.inner

namespace Harbor

variable {s : Scene} {γ : ℕ} {u : Ground G} {K} {c}
  (h : Harbor s γ u K c) (a : Aux)
include h

theorem fit
    (hp : ∀ i, i < (s.auxMach γ a u).delay.count →
      ((s.auxMach γ a u).delay.sender i).Per univ) :
    (s.auxMach γ a u).Fit c where
  shop := h.shop
  out := by
    cases a <;> exact h.out
  inner := by
    cases a <;> exact h.inlet
  sender i hi t x hx := by
    obtain ⟨k, hk⟩ := exists_grid_cube x
    rw [← hp i hi t (mem_univ _) x k]
    by_contra hn
    rw [h.inner t] at hx
    obtain ⟨_, hi'⟩ := h.shop.inner 0
    exact h.senders _ (a.senders (tx_mem_footprint hk hn)) (by
      rw [sp_tx]
      exact (hi'.torOpen.shift ..).mpr hx)

variable [ClipAPI] [RunAPI]

theorem armored_iff {r}
    (hg : ∀ a, Service (s.auxMach γ a u) c r) :
    s.Armored u K c ↔ ∀ a, (s.auxMach γ a u).NoTrail c 32 (-4) := by
  constructor
  · intro ha a w g
    obtain ⟨hw, hs, he, hb⟩ := ((hg a).trail_iff h.toStatic).mp g
    exact fun _ ht => ha a w hw hs (fun t ht x hx =>
      (h.ready.windRaw h.sensors a _ t hx).symm.trans (he t ht x hx)) hb _ ht
  · intro ha a w hw hs he hb _ ht
    exact ha a (((hg a).trail_iff h.toStatic).mpr
      ⟨hw, hs, fun t ht _ hx => (h.ready.windRaw h.sensors a _ t hx).trans (he t ht _ hx), hb⟩) ht

end Harbor

/-! ### Periodic stations -/

structure Boreas (s : Scene) (γ : ℕ) (u : Ground G) (K : Set (V 3)) (c : Shop)
    (P r : ℝ) : Prop extends Harbor s γ u K c where
  label : ∃ k : ℕ, Label s P (k+2) u ∧ r + 1 ≤ k
  level : Machine.threshold ≤ r
  mode : ∃ v ∈ Icc (-1 : ℝ) 1, s.paint = Paint.basic (-v)

namespace Boreas

variable {s : Scene} {γ : ℕ} {u : Ground G} {K} {c} {P r}
  (h : Boreas s γ u K c P r)
include h

theorem season {K'} (hc : IsCompact K') : Season s P u K' := by
  obtain ⟨k, hl, _⟩ := h.label
  obtain ⟨_, hi⟩ := hl.iso
  have hk := hl.level
  exact ⟨hl.shape.of_le (by exact_mod_cast show 2 ≤ k+2 by omega),
    hl.period, (Iso_class hi isOpen_univ).of_le (by omega), hl.periodic, hc⟩

variable [ClipAPI] [RegAPI] [LabelAPI] (a : Aux)

theorem est : (s.auxMach γ a u).Established P r :=
  let ⟨_, hl, hr⟩ := h.label
  hl.wind γ a h.level hr

theorem reel : Gear.Reel P (s.auxMach γ a u).w :=
  ⟨(h.est a).region, (h.est a).w_periodic⟩

theorem service : Service (s.auxMach γ a u) c r :=
  Service.of_station (h.est a) (h.fit a (h.est a).sender_per)

theorem post : (s.auxMach γ a u).Post c P r :=
  ⟨(h.est a).one, ⟨rfl, rfl⟩, (h.est a).period, h.periodic, (h.service a).ready,
    (h.reel a).regular⟩

theorem armored_iff [RunAPI] :
    s.Armored u K c ↔ ∀ a, (s.auxMach γ a u).NoTrail c 32 (-4) :=
  h.toHarbor.armored_iff h.service

variable [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]

theorem cold_big {K'} (hc : IsCompact K') (hk : K ⊆ K') (hr : Ready γ K' u)
    {θ : Turf} (hθ : θ.Valid) (hd : s.Damped P u K')
    {ν : ℝ} (hν : ν < 1.1 / (θ.S : ℝ)) (hz : Gear.Zephyr P ν (met u) K')
    {j : ℝ} (hj : j ∈ Icc 1 (2 * (θ.S : ℝ))) :
    (s.auxMach γ a u).Cold c P j (-4) := by
  have hm : Gear.Realizes P K' (s.auxLC a u) (s.auxMach γ a u).w :=
    Machine.realizes (h.reel a)
      (fun t _ hx => hr.windLC (fun _ hs => hk (h.sensors _ hs)) a t hx)
  obtain ⟨v, ⟨vl, vu⟩, hv⟩ := h.mode
  have hv' : ν ≤ 1 := hν.le.trans (by upar at hθ.tower)
  have rates := (h.season hc).rates hd.dry hv hz hv' vl vu
  have rate : Gear.Rated P K' (met u) (s.auxLC a u) (-30) := by
    cases a
    · exact rates.2.1
    · exact rates.2.2
  refine h.shop.cold_panel (h.covers.trans hk) (hz.cold rate hm ?_)
  have hj' : |j - 1/2| ≤ 2 * (θ.S : ℝ) :=
    le_trans (abs_le.mpr (by constructor <;> linarith only [hj.1])) hj.2
  have e := mul_le_mul hν.le hj' (abs_nonneg _) (by positivity)
  exact (add_le_add le_rfl e).trans_lt (by upar at hθ.tower)

theorem cold {θ : Turf} (hθ : θ.Valid) (hd : s.Damped P u K)
    {ν : ℝ} (hν : ν < 1.1 / (θ.S : ℝ)) (hz : Gear.Zephyr P ν (met u) K)
    {j : ℝ} (hj : j ∈ Icc 1 (2 * (θ.S : ℝ))) :
    (s.auxMach γ a u).Cold c P j (-4) :=
  h.cold_big a h.compact Subset.rfl h.ready hθ hd hν hz hj

end Boreas

theorem Boreas.postAux [ClipAPI] [RegAPI] [LabelAPI] [RunAPI]
    [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw]
    {s γ u K c P} (h : Boreas s γ u K c P 250000) :
    s.PostAux γ u K c P where
  post := h.post
  armored_iff := h.armored_iff
  cold a _ hθ hd _ hν hz _ hj :=
    h.cold a hθ hd hν hz ⟨hj.1, hj.2.trans (by upar at hθ.tower)⟩

open scoped ENat

/-! ### Radial chamber geometry

In E we allow moving the inflow
boundary in the rim. This movement changes the homogeneous-inflow
solution condition but not the restriction and extension operations
on those solutions.
-/

def inlet (b : ℝ) : Shop where
  out := univ
  inner _ := ballE b
  st := ballStencil

section
variable [PanelAPI]

theorem staticI : Static shopI ki where
  shop := PanelAPI.goodI
  inner _ := rfl
  covers := by
    rintro x ⟨⟨hx, -⟩, hx'⟩
    exact (torRad_eq hx').ge.trans
      ((mem_closure_ball (r := 0.133) (by norm_num) (by norm_num)).mp hx)
  subset := by
    change ki ⊆ closure (ball 0.133)
    rw [closure_ballI]
    exact subset_copies _
  compact := isCompact_ki
  central := ki_cube

theorem staticE {r b : ℝ} (hr : r ∈ Icc 0.182 0.25) (hb : b ∈ Icc 0.123 0.133) :
    Static (inlet b) (ke r) := by
  have hi : 0.18 ≤ r := le_trans (by norm_num) hr.1
  refine ⟨?_, fun _ => rfl, ?_, ?_, isCompact_ke _, ke_cube⟩
  · refine ⟨Shop.inward_univ _, fun _ => ⟨outerStencil, ?_⟩, fun _ => subset_univ _⟩
    have lo : 0.1 ≤ b := le_trans (by norm_num) hb.1
    have top : b ≤ 0.175 := hb.2.trans (by norm_num)
    unfold inlet
    rw [ballE_eq_outer (lt_of_lt_of_le (by norm_num) lo) top]
    exact PanelAPI.forOuter.2 _ (rflip_mem lo top)
  · rintro x ⟨⟨-, hn⟩, hx⟩
    exact ⟨hb.1.trans ((not_lt.mp (mt mem_ballE.mpr hn)).trans (torRadF_eq hx).le),
      (radF_lt x).le.trans hi⟩
  · exact fun _ _ => subset_closure (mem_univ _)

theorem staticR : Static (shopR 0.120) ki where
  shop :=
    ⟨Shop.inward_univ _, fun _ => ⟨_, PanelAPI.forOuter.2 _ (by constructor <;> norm_num)⟩,
      fun _ => subset_univ _⟩
  inner _ := rfl
  covers := by
    rintro x ⟨⟨-, hn⟩, hx'⟩
    exact (torRad_eq hx').ge.trans ((not_lt.mp (mt mem_outer.mpr hn)).trans (by norm_num))
  subset := fun _ _ => subset_closure (mem_univ _)
  compact := isCompact_ki
  central := ki_cube

variable {s : Scene} {γ : ℕ} {u : Ground G} {k : ℕ∞} {P : ℝ}

theorem harborI (hs : s.setup.RightI k P) (ho : Outflow (met u) (Icc 0.112 0.133))
    (hp : u.Per univ) (hr : Ready γ ki u) :
    Harbor s γ u ki shopI where
  toStatic := staticI
  sensors z hz :=
    (show rad (sp z) < 0.120 from hs.supp (.inl hz)).le.trans (by norm_num)
  senders _ _ := notMem_empty _
  ready := hr
  out := PanelAPI.pastI ho hr hp
  inlet := Shop.past_empty

omit [PanelAPI] in
theorem panel_per (γ : ℕ) (hp : u.Per univ) (t) : TPer (fun x => panelMet γ u (tx t x)) := by
  intro x k
  simp only [panelMet, uncurry_tx, hp t (mem_univ _) x k]

variable [ClipAPI]

theorem eff_panel {σ r : ℝ} {K} (hr : Ready γ K u)
    (h : ∀ x, rad x = r → x ∈ K)
    (hflow : ∀ z, rad (sp z) = r →
      (Cone.ofSlice (met u z)).temporal (σ • grad (fun y => rad (sp y)) z)) :
    Efflux (panelMet γ u) σ {r} :=
  PanelAPI.efflux_panel (fun t x hx => hr t x (h x hx))
    ⟨fun z hz => (Reduced.sliced_decode _).mpr (ClipAPI.safe_good (hr (z 0) _ (h _ hz))), hflow⟩

theorem eff_panelE {σ r : ℝ} {K} (hr : Ready γ K u)
    (h : ∀ x, radF x = r → x ∈ K)
    (hflow : ∀ z, radF (sp z) = r →
      (Cone.ofSlice (met u z)).temporal (σ • grad (fun y => radF (sp y)) z)) :
    EffluxE (panelMet γ u) σ {r} :=
  PanelAPI.efflux_panelE (fun t x hx => hr t x (h x hx))
    ⟨fun z hz => (Reduced.sliced_decode _).mpr (ClipAPI.safe_good (hr (z 0) _ (h _ hz))), hflow⟩

theorem harborR {i : Setup} (h : StudioR i u k P) (hp : u.Per univ) (hr : Ready γ ki u) :
    Harbor (i.expand 0) γ u ki (shopR 0.120) where
  toStatic := staticR
  sensors z hz :=
    (show rad (sp z) < 0.120 from h.setup.supp (.inl hz)).le.trans (by norm_num)
  senders z hz hy := (mem_outer.mp hy).not_ge ((torRad_le _).trans
    (show rad (sp z) < 0.120 from h.setup.supp (.inr hz)).le)
  ready := hr
  out := Shop.past_univ
  inlet := PanelAPI.past_outer (by norm_num) (by norm_num) (panel_per _ hp)
    (eff_panel hr (fun _ he => he.le.trans (by norm_num))
      (fun _ he => by rw [neg_one_smul]; exact h.rim _ ⟨he.ge, he.le.trans (by norm_num)⟩))

theorem harborE {e : Setup} {ξ r} (h : StudioE e ξ r u k P) (hp : u.Per univ)
    {b} (hb : b ∈ Icc 0.123 0.133) (hr : Ready γ (ke r) u) :
    Harbor (e.expand ξ) γ u (ke r) (inlet b) := by
  refine ⟨staticE ⟨le_trans (by norm_num) h.radius.1, h.radius.2.trans (by norm_num)⟩ hb,
    fun z hz => ⟨le_trans (by norm_num) (h.setup.supp (.inl hz)).1.le,
      (radF_lt (sp z)).le.trans (le_trans (by norm_num) h.radius.1)⟩,
    ?_, hr, Shop.past_univ, ?_⟩
  · intro z hz hin
    have hl := (h.setup.supp (.inr hz)).1.le
    exact (mem_ballE.mp hin).not_ge (hb.2.trans
      (le_trans (by norm_num) (hl.trans (le_torRadF _))))
  · exact PanelAPI.past_ballE (le_trans (by norm_num) hb.1) (hb.2.trans (by norm_num))
      (panel_per _ hp) (eff_panelE hr
        (fun _ he => ⟨hb.1.trans he.ge, (radF_lt _).le.trans (le_trans (by norm_num) h.radius.1)⟩)
        (fun _ he => by
          rw [one_smul]; exact h.rim _ ⟨hb.1.trans he.ge, he.le.trans (hb.2.trans (by norm_num))⟩))

end

/-! ### Applying in the two chambers -/

variable {i e : Setup} {ξ : Slots ℝ} {r : ℝ} {γ : ℕ} {u : Ground G} {k : ℕ∞} {P : ℝ}

/-- Choose r under available levels; room for losses after `r`. -/
def Gap (k : ℕ∞) (r : ℝ) : Prop :=
  Machine.threshold ≤ r ∧ ∃ n : ℕ, 300000 ≤ n ∧ r + 1 ≤ n ∧ (↑(n+2 : ℕ) : ℕ∞) ≤ k

theorem gap_250 (hk : 1000000 ≤ k) : Gap k 250000 :=
  ⟨by norm_num [Machine.threshold], 300000, le_rfl, by norm_num,
   le_trans (by norm_num) hk⟩

structure Station (s : Scene) (u : Ground G) (k : ℕ∞) (P : ℝ) : Prop where
  shape : Shape k s
  period : s.Periodic P
  profile : Profile k u
  periodic : Function.Periodic u P
  mode : ∃ v ∈ Icc (-1 : ℝ) 1, s.paint = Paint.basic (-v)

theorem stationI (h : HallI i u k P) : Station i.shrink u k P :=
  ⟨h.setup.shape, h.setup.periodic.shrink, h.profile, h.periodic, 1, ⟨by norm_num, le_rfl⟩, rfl⟩

theorem stationE (h : HallE e ξ r u k P) : Station (e.expand ξ) u k P :=
  ⟨h.studio.setup.shape _, h.studio.setup.periodic.expand h.studio.valid,
    h.profile, h.periodic, -1, ⟨le_rfl, by norm_num⟩, by rw [neg_neg]; rfl⟩

theorem Station.label {s} (h : Station s u k P) (hp : 1 ≤ P)
    {n : ℕ} (hl : 300000 ≤ n) (hk : (n : ℕ∞) ≤ k) : Label s P n u :=
  ⟨hl, hp, h.shape.of_le hk, h.period, (h.profile.of_le hk).iso h.periodic
    (zero_lt_one.trans_le hp), fun _ _ => h.profile.per _, h.periodic⟩

theorem Station.boreas {s} (h : Station s u k P) (hp : 1 ≤ P)
    {K c} (hh : Harbor s γ u K c) {m} (hm : Gap k m) :
    Boreas s γ u K c P m :=
  let ⟨h₀, n, hl, hb, hk⟩ := hm
  ⟨hh, ⟨n, h.label hp (by omega) hk, hb⟩, h₀, h.mode⟩

variable [PanelAPI]

theorem boreasI (h : HallI i u k P) (hp : 1 ≤ P) (hr : Ready γ ki u)
    {m} (hm : Gap k m) : Boreas i.shrink γ u ki shopI P m :=
  (stationI h).boreas hp (harborI h.setup h.out (fun _ _ => h.profile.per _) hr) hm

theorem boreasE [ClipAPI] (h : HallE e ξ r u k P) (hp : 1 ≤ P) (hr : Ready γ (ke r) u)
    {m} (hm : Gap k m) : Boreas (e.expand ξ) γ u (ke r) (shopE r) P m :=
  (stationE h).boreas hp (harborE h.studio (fun _ _ => h.profile.per _)
    (show (0.130 : ℝ) ∈ _ from ⟨by norm_num, by norm_num⟩) hr) hm

end PB

theorem windApi [ClipAPI] [RegAPI] [LabelAPI] [RunAPI] [PanelAPI]
    [Gear.TurnAPI] [ThermostatAPI] [Gear.ThermalLaw] : WindAPI :=
  ⟨fun h hk hl _ hr => (PB.boreasI h hl hr (PB.gap_250 hk)).postAux,
    fun h hk hl _ hr => (PB.boreasE h hl hr (PB.gap_250 hk)).postAux⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.windApi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
