module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Join
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Support
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.ShellProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Modes
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketEpochValid
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchTrace
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cue
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchEquations
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import all Mathlib.Basic.Complex.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.PrepAxis
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriScaling

/-!
# The fine spin pulse

Producing and estimating the exact family using the through-zero
mode analysis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching

open Filter Set Block Scri
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Making the spin pulse and analyzing its boundary traces

We target parameter `a` of the model after factoring out the squared
stretch parameter. The amplitude of `a` comes from the profile.

We apply the through-zero block construction. In the pulse itself apply
`Stretched.faint` to get extra smallness of ψ₄; just after the pulse we
know **all** the required boundary data through second order. Thus we
can feed `Post`.
-/

def drum (H : Beam) : Cue ℝ := ⟨1, level, fun _ => H⟩

structure Packet (n : ℕ) (m Z : ℝ) (a : V 3) where
  H : Beam
  b : Cell ℝ
  c : Cell ℝ
  y : ℝ → Face
  z : ℝ → Face
  high : 3 ≤ n
  prof : Profile H
  energy_eq : ∀ u, energy level H u = 1 - m
  third (e : ℝ) (u : Q) : u ≠ 0 →
    (pay e level (e • H) 0 ((Sch.faceRest m).stretch e).bill (1, u)).third =
      e * axial (e ^ 2 • a) u
  btop : b.top = taper 0.8 0.7
  ctop : c.top = fun _ => 0.7
  bzero : b.u 0 = fun _ => flatState
  czero : c.u 0 = Sch.state 0 1
  bplay : b.Plays n {0} id ((drum H).amp id) (fun e => (Sch.faceRest m).stretch e)
    (fun e => (y e).stretch e)
  cplay : c.Valid n {0} (Sch.cue 0 Z) y z

namespace Packet
open scoped CR

variable {n : ℕ} {m Z : ℝ}

lemma drum_good {H : Beam} (prof : Profile H) : (drum H).Good {0} where
  pos := one_pos
  cdL := contDiff_const
  tilt_pos _ _ _ := by rw [show (drum H).L = level from rfl, tilt_level]; exact one_pos
  ends := by
    refine ⟨0.4, by norm_num, fun _ _ => rfl, fun _ _ => rfl, .of_forall fun _ v hv u _ => ?_⟩
    refine prof.quiet v (fun h => ?_) u
    rcases hv with h₁ | h₂
    · exact h.1.not_ge h₁
    · exact h.2.not_ge ((show (0.6 : ℝ) ≤ 1 - 0.4 by norm_num).trans h₂)
  cdS := .of_forall fun p z hz => (prof.cd _ hz).comp (p, z) contDiffAt_snd
  weight := .of_forall fun _ => prof.weight

lemma jump {H : Beam} (he : ∀ u, energy level H u = 1 - m) :
    (Sch.faceRest m).jump (drum H) 0 = Sch.faceRest 1 := by
  have h : (fun u => Sch.mass 0 m u + energy level H u) = Sch.mass 0 1 :=
    funext fun u => by rw [Sch.mass_zero, Sch.mass_zero, he, add_sub_cancel]
  exact congrArg (fun f => Face.mk f 0 0) h

lemma make [ProfileTheory] [TwinAPI] (hn : 3 ≤ n) (hm : m < 1) (hZ : 0 < Z) (v : V 3) :
    ∃ c : ℝ, 0 < c ∧ Nonempty (Packet n m Z (c • v)) := by
  obtain ⟨k, hk, H, prof, he, ht⟩ := ProfileTheory.spin v (sub_pos.mpr hm)
  obtain ⟨q, twin⟩ := TwinAPI.twin n
  have href : (Sch.cell 0 (fun _ : ℝ => 1) 0.7).Valid q {0} (Sch.cue 0 Z)
      (fun _ => (Sch.faceRest m).jump (drum H) 0) (fun _ => Sch.faceRest 1) := by
    rw [jump he]
    exact Sch.valid_rest 1 hZ (by norm_num) (by norm_num)
  obtain ⟨b, c, y, z, _, _, bt, ct, b0, c0, bp, cp⟩ :=
    twin (drum_good prof) rfl (Sch.ready Sch.pos_zero m) rfl rfl href
      (show (0.7 : ℝ) < 0.8 by norm_num)
  refine ⟨k, hk, ⟨H, b, c, y, z, hn, prof, he, ?_, bt, ct, b0, c0, bp, cp⟩⟩
  intro e u hu
  have hb : ((Sch.faceRest m).stretch e).bill = fun _ => (e ^ 2 * m, 0, 0) := by
    funext w
    change (e ^ 2 * Sch.mass 0 m w, (e : ℂ) * 0, (0 : ℂ)) = _
    rw [Sch.mass_zero, mul_zero]
  rw [hb, ht e m u hu, axial_smul, axial_smul, Complex.ofReal_pow]
  ring

variable {a : V 3} (r : Packet n m Z a)

abbrev cue : Cue ℝ := (drum r.H).amp id

lemma bwidth {v : ℝ} (hv : v ∈ Icc 0 1) : r.b.top v ∈ Icc 0.7 0.8 := by
  rw [r.btop]
  have h : (0.7 : ℝ) < 0.8 := by norm_num
  exact ⟨taper.lower h hv.2, taper.upper h hv.1⟩

lemma bsub : (rect 1).set ⊆ (r.b.box r.cue).set :=
  fun _ hp => ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.trans (r.bwidth hp.1).1⟩, hp.2.2⟩

lemma cbox : r.c.box (Sch.cue 0 Z) = rect Z := by rw [Cell.box, r.ctop]; rfl

lemma bjoint : Joint n (rect 1).set r.b.u (fun _ => flatState) :=
  ⟨fun _ hp => r.bplay.cd _ ⟨rfl, r.bsub hp⟩, r.bzero⟩

lemma cjoint : Joint n (rect Z).set r.c.u (Sch.state 0 1) := by
  rw [← r.cbox]
  exact ⟨fun _ hp => r.cplay.cd _ ⟨rfl, hp⟩, r.czero⟩

lemma small_le_set : small ≤ 𝓝ˢ {(0 : ℝ)} := small_le.trans (nhds_le_nhdsSet rfl)

lemma bsol :
    ∀ᶠ e in small, (((Sch.faceRest m).stretch e).problem e level (e • r.H)).Solves n
      (rect 1) (r.b.u e) :=
  (r.bplay.solves.filter_mono small_le_set).mono fun _ he => he.mono rfl rfl r.bsub

lemma csol :
    ∀ᶠ e in small, ((r.y e).problem 1 level 0).Solves n (rect Z) (r.c.u e) := by
  rw [← r.cbox]
  exact r.cplay.solves.filter_mono small_le_set

lemma full_level {e : ℝ} {p : Pt} {s : Pt → State} (h : FullAt e (lapse level) s p) :
    FullAt e 1 s p :=
  (show lapse level = (1 : Pt → ℝ) from funext lapse_level) ▸ h

/-! ### The stationary trace on the incoming face -/

def still (m e : ℝ) (p : Pt) : State := (Sch.rest m p.w).stretch e

lemma still_cd {e : ℝ} {p : Pt} : ContDiffAt ℝ 2 (still m e) p := by
  have h : ContDiffAt ℝ 2 (fun q => (e, Sch.rest m q.w)) p :=
    contDiffAt_const.prodMk (Sch.cd_rest contDiffAt_const contDiffAt_fst.snd)
  have g := State.contDiff_stretch.comp_contDiffAt p h
  exact g

lemma still_full {e : ℝ} {p : Pt} (hp : p.u ≠ 0) :
    FullAt e 1 (still m e) p := by
  have hs := Sch.fullAt_rest m (p := Stretch.time e 0 p) hp
  have cd : ContDiffAt ℝ 1 (fun q => Sch.rest m q.w) (Stretch.time e 0 p) :=
    Sch.cd_rest contDiffAt_const contDiffAt_fst.snd
  have h := hs.stretch (cd.differentiableAt one_ne_zero) (differentiableAt_const _)
  rw [mul_one] at h
  exact h

lemma still_ψ (m e : ℝ) (p : Pt) (j : ℕ) :
    (still m e p).ψ j = e ^ 2 • (if j = 2 then (m : ℂ) else 0) := by
  rw [still, State.stretch_ψ]
  by_cases hj : j < 5
  · interval_cases j <;>
      simp [State.ψ, Sch.rest, Sch.model, Complex.real_smul]
  · simp [State.ψ, hj, show j ≠ 2 by omega]

lemma still_init (e : ℝ) (u : Q) :
    broadcast e level (e • r.H) 0 ((Sch.faceRest m).stretch e).bill (0, u) =
    still m e ((0, 0), u) := by
  have hS : (e • r.H) =ᶠ[𝓝 ((0 : ℝ), u)] 0 := by
    filter_upwards [continuousAt_fst.eventually
      (ge_mem_nhds (show (0 : ℝ) < 0.4 by norm_num))] with z hz
    exact (smul_eq_zero_of_right e (r.prof.quiet z.1 (fun h => h.1.not_ge hz) z.2))
  have he := Trace.stretch_emit e 0 1 (L := level) (S := 0) (p := (0, u)) (L' := level)
    (Sch.bill 0 m u) .rfl hS
  have hg : Sky.stretch e 0 (0, u) = (0, u) := by simp [Sky.stretch]
  rw [mul_one, hg, ← Sch.tilt_zero, Sch.emit, Sch.state_zero] at he
  rw [broadcast_self]
  exact he

lemma stretched : Stretched m r.b.u where
  joint := r.bjoint.of_le r.high
  full p hp := r.bsol.mono fun _ he => full_level (he.onSet p hp).full
  axis p hp := by
    filter_upwards [r.bsol] with e he
    let A := axisPart 0 0 0.7 {u | u ≠ 0}
    have sub : A ⊆ (rect 1).set := fun q hq =>
      ⟨show q.v ∈ Icc 0 1 by rw [hq.1]; exact ⟨le_rfl, zero_le_one⟩, hq.2⟩
    have eq : EqOn (r.b.u e) (still m e) A := by
      refine AP.Prep.Axis.unique_part (e := e) (l := 1) (by norm_num) isOpen_compl_singleton
        (fun _ _ => contDiffAt_const) (fun q hq => ⟨?_, ?_⟩) (fun _ hq =>
          ⟨still_cd, (still_full hq.2.2).axisAt⟩) ?_ ?_
      · have hn : 2 ≤ n := le_trans (by decide) r.high
        exact (he.cd q (sub hq)).of_le (by exact_mod_cast hn)
      · exact (full_level (he.onSet q (sub hq)).full).axisAt
      · intro q hq
        rw [still_ψ, ite_eq_right (by decide), smul_zero]
        exact (he.onSet q (sub hq)).left hq.1
      · intro u hu
        exact ((he.onSet _ (sub ⟨rfl, ⟨le_rfl, by norm_num⟩, hu⟩)).bot rfl).trans
          (r.still_init e u)
    rw [eq ⟨hp.2, hp.1.2⟩]
    exact still_ψ m e p

/-! ### Charges just after the pulse -/

def GoodBill (v : V 3) (b : Q → Bill) : Prop :=
  ∀ u, u ≠ 0 → (b u).mass = 1 ∧ (b u).third = axial v u

lemma paid : ∀ᶠ e in small, GoodBill (e ^ 2 • a) (r.y e).bill := by
  filter_upwards [eventually_pos, r.bplay.paid.filter_mono small_le_set] with e he hp
  intro u hu
  let out := pay e level (e • r.H) 0 ((Sch.faceRest m).stretch e).bill (1, u)
  have hb : out = ((r.y e).bill u).stretch e := hp u hu
  constructor
  · have ho : out.mass = e ^ 2 * (Sch.mass 0 m u + energy level r.H u) :=
      Trace.Weak.mass level r.H (Sch.faceRest m).bill e (1, u)
    rw [hb, Sch.mass_zero, r.energy_eq, add_sub_cancel] at ho
    exact mul_left_cancel₀ (pow_ne_zero 2 he.ne') ho
  · have ho : out.third = e * axial (e ^ 2 • a) u := r.third _ _ hu
    rw [hb] at ho
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr he.ne') ho

lemma final_mass : ∀ᶠ e in small, ∀ q, q ≠ 0 → ((r.z e).bill q).mass = 1 := by
  filter_upwards [r.paid, r.cplay.paid.filter_mono small_le_set] with e hm hp
  intro q hq
  rw [← hp q hq]
  change (pay 1 level 0 0 (r.y e).bill (Z, q)).mass = _
  rw [pay_zero_mass]
  exact (hm q hq).1

/-! ### Quiet propagation; axial third charge implies constant fourth -/

lemma haul_axial {f g : Beam} {j : ℕ} {b : Q → ℂ} {u : Q} {v : ℝ}
    (h : Q → ℂ) (hh : ethBar h u = 0) (hu : u ≠ 0)
    (he : ∀ z, z ≠ 0 → ∀ t, g (t, z) = h z) :
    haul 0 b (source 1 level 0 j f g) (v, u) = b u := by
  have hz (t) : source 1 level 0 j f g (t, u) = 0 := by
    have eq : (fun z => g (t, z)) =ᶠ[𝓝 u] h :=
      (eventually_ne_nhds hu).mono fun z h => he z h t
    simp only [source_level_zero, dzBar, ethBar_congr eq, hh, mul_zero]
  simp only [haul, hz, intervalIntegral.integral_zero, add_zero]

lemma pay_axial {b : Q → Bill} (hb : GoodBill a b) {v : ℝ} {u : Q} (hu : u ≠ 0) :
    pay 1 level 0 0 b (v, u) = b u := by
  have ht {t z} (hz : z ≠ 0) : (pay 1 level 0 0 b (t, z)).third = (b z).third := by
    rw [pay_third]
    apply haul_axial (fun _ => 1) (ethBar_const ..) hz
    intro q hq s
    simp only [weyl2_zero, pay_zero_mass, (hb q hq).1, Complex.ofReal_one]
  refine Bill.ext (pay_zero_mass ..) (ht hu) ?_
  rw [pay_fourth]
  apply haul_axial (axial a) (ethBar_axial hu _) hu
  exact fun z hz _ => (ht hz).trans (hb z hz).2

def last (x : ℂ) : State := .ofConn 0 (pent 0 0 0 0 x)

lemma last_limit {f : ℝ → ℂ} (h : Tendsto f small (𝓝 0)) :
    Tendsto (fun e => last (f e)) small (𝓝 0) := by
  have t : Tendsto (fun e => pent 0 0 0 0 (f e)) small (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => by
      fin_cases j <;> first | exact h | exact tendsto_const_nhds (x := 0)
  exact (tendsto_const_nhds (x := (0 : Conn))).prodMk_nhds t

lemma trace_axial {b : Q → Bill} (hb : GoodBill a b)
    {p : Pt} (hw : p.w = 0) (hu : p.u ≠ 0) (t : ℝ) :
    t • (broadcast 1 level 0 0 b (p.v, p.u) - model 1 a p) =
    last (t • (b p.u).fourth) := by
  have hd : dyad p.u (level p.v).2 = 0 := by simp [level, dyad]
  simp only [broadcast, pay_axial hb hu, emit, weyl0_zero, weyl1_zero, weyl2_zero,
    (hb _ hu).1, (hb _ hu).2, tilt_level, hd, dot_zero, dz_zero, Pi.zero_apply,
    model, hw]
  generalize axial a p.u = κ
  generalize Complex.I * ((a ⬝ᵥ AP.n p.u : ℝ) : ℂ) = h
  generalize (b p.u).fourth = z
  apring

lemma model_rest : model m 0 = Sch.state 0 m := by
  funext p
  have h : axial 0 p.u = 0 := by simp [axial, dyad]
  rw [Sch.state_zero, model, h, zero_dotProduct]
  apring

lemma faint {w : ℝ} {u : Q} (hw : w ∈ Icc 0 0.7) (hu : u ≠ 0) :
    Faint 2 (fun e => (r.y e).psi (w, u)) := by
  have h := r.stretched.faint (p := ((1, w), u)) ⟨⟨zero_le_one, le_rfl⟩, hw, hu⟩
  unfold Faint at *
  obtain ⟨_, hd, hs⟩ := r.bplay.margin
  have hw' := hw.2.trans (r.bwidth ⟨zero_le_one, le_rfl⟩).1
  exact h.congr' <| (hs.filter_mono small_le_set).mono fun _ he =>
    congrArg _ <| he.psi w ⟨hw.1, le_add_of_le_of_nonneg hw' hd.le⟩ u hu

lemma post {k : ℕ} (hk : k ≤ n) : Post k Z a r.c.u where
  speed p hp := by
    have h := Sch.speed 0 1 p (by simp)
    rw [Sch.lapse_zero] at h
    rw [model_rest, h, hp]
    norm_num [Sch.rate]
  joint := by rw [model_rest]; exact r.cjoint.of_le hk
  full p hp := r.csol.mono fun _ he => full_level (he.onSet p hp).full
  axis p hp := by
    have h := r.faint hp.1.2.1 hp.1.2.2
    unfold Faint at *
    exact h.congr' <| r.csol.mono fun _ he => congrArg _ ((he.onSet p hp.1).left hp.2).symm
  base p hp := by
    have h := r.faint (w := 0) ⟨le_rfl, by norm_num⟩ hp.1.2.2
    refine (last_limit h).congr' ?_
    filter_upwards [r.csol, r.paid] with e he hb
    rw [(he.onSet p hp.1).bot hp.2]
    exact (trace_axial hb hp.2 hp.1.2.2 _).symm

end Packet

/-!
## Making the physical solution from the two blocks

Having worked with joint parameter regularity to high finite order,
now upgrade the solution on the joined box by smooth persistence.
Keep the two old extensions as auxiliaries, so we can still use
the joint statements and difference quotients.
-/

section

variable {n k : ℕ} {m Z e : ℝ}

lemma domain_sub (T) : Shot.domain T ⊆ (rect T).set := fun _ hp =>
  ⟨hp.1, ⟨hp.2.1.1, hp.2.1.2.trans (show (0.65 : ℝ) ≤ 0.7 by norm_num)⟩, hp.2.2⟩

lemma tail_null {S : Beam} (he : e ^ 2 < 0.01)
    (quiet : ∀ v, v ≤ 0 ∨ e ^ 2 ≤ v → ∀ u, u ≠ 0 → S (v, u) = 0) {p : Sky}
    (hp : p.1 ≤ 1) (hu : p.2 ≠ 0) : tail S =ᶠ[𝓝 p] 0 := by
  have h : p.1 < 2 := hp.trans_lt (by norm_num)
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds h),
    continuousAt_snd.eventually_ne hu] with q hq hn
  exact Chest.tail_zero hq fun v hv =>
    quiet v (.inr (he.le.trans ((by norm_num : (0.01 : ℝ) ≤ 1 / 2).trans hv))) q.2 hn

lemma late {s : Shot} (he : e ^ 2 < 0.01)
    (quiet : ∀ v, v ≤ 0 ∨ e ^ 2 ≤ v → ∀ u, u ≠ 0 → s.S (v, u) = 0)
    (time : s.T = e ^ 2 + Z) (width : ∀ v ∈ Icc 0 s.T, 0.7 ≤ s.top v)
    (cd : ∀ z ∈ ((s.cell (P := ℝ)).box s.cue).set, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ s.u y)
    (valid : s.cell.Valid 0 {(0 : ℝ)} s.cue (fun _ => Sch.faceRest m) (fun _ => s.outFace)) :
    s.toChest.Late ∞ Z := by
  have hg := valid.good
  let prob := (Sch.faceRest m).problem 1 level s.S
  let box := (s.cell (P := ℝ)).box s.cue
  have solves : prob.Solves 0 box s.u :=
    valid.solves.self_of_nhdsSet 0 rfl
  have sub : (Chest.late Z).set ⊆ box.set := by
    intro p hp
    have ht : p.v ∈ Icc 0 s.T := by
      rw [time]
      exact ⟨(show (0 : ℝ) ≤ 0.01 by norm_num).trans hp.1.1,
        hp.1.2.trans (le_add_of_nonneg_left (sq_nonneg _))⟩
    exact ⟨ht, ⟨hp.2.1.1, hp.2.1.2.trans ((show (0.65 : ℝ) ≤ 0.7 by norm_num).trans
      (width _ ht))⟩, hp.2.2⟩
  exact {
    equiv := solves.equiv
    full := fun p hp => (solves.onSet p (sub hp)).full
    ev_cd := fun p hp => cd p (sub hp)
    live := (hg.live.self_of_nhdsSet 0 rfl).mono (subset_univ _)
    trace := fun hv hu => ⟨_, (solves.onSet _ (sub
      ⟨hv, ⟨le_rfl, show (0 : ℝ) ≤ 0.65 by norm_num⟩, hu⟩)).bot rfl⟩
    tail := fun hp hu => contDiffAt_const.congr_of_eventuallyEq (tail_null he quiet hp.2 hu)
  }

lemma pack {c : Cell ℝ} {d : Cue ℝ} {z : ℝ → Face}
    (up : CanUpgrade k)
    (hc : c.Valid k {0} d (fun _ => Sch.faceRest m) z)
    (hm : ∀ q, q ≠ 0 → ((z 0).bill q).mass = 1)
    (hl : d.L = level)
    (he : e ^ 2 < 0.01)
    (ht : d.T = e ^ 2 + Z)
    (start : c.top 0 = 0.8)
    (width : ∀ v ∈ Icc 0 d.T, 0.7 ≤ c.top v)
    (tiny : c.Small d)
    (quiet : ∀ v, v ≤ 0 ∨ e ^ 2 ≤ v → ∀ u, u ≠ 0 → d.S 0 (v, u) = 0)
    {ins post : Pt → State}
    (hi : ∀ p ∈ Shot.domain 1, Stretch.time e 0 p ∈ (c.box d).set ∧
      ins p = (c.u 0 (Stretch.time e 0 p)).stretch e)
    (hp : ∀ p ∈ Shot.domain Z, ((e ^ 2 + p.v, p.w), p.u) ∈ (c.box d).set ∧
      post p = c.u 0 ((e ^ 2 + p.v, p.w), p.u)) :
    ∃ s : Shot, s.inside = ins ∧ s.post = post ∧ s.Good m Z e := by
  obtain ⟨u, f, cdU, eq, valid, cd⟩ := up hc (fun _ _ => contDiffAt_const)
    (by rw [Cue.start, hl]; exact Sch.corner Sch.pos_zero m _ rfl _)
  let s : Shot := ⟨⟨u, d.S 0⟩, d.T, c.top, f, ins, post⟩
  have cue : s.cue (P := ℝ) = d.reindex (fun _ => 0) := by rw [Cue.reindex, hl]; rfl
  have vs (n) : s.cell.Valid n {(0 : ℝ)} s.cue (fun _ => Sch.faceRest m)
      (fun _ => s.outFace) := by
    rw [cue]
    exact valid n
  refine ⟨s, rfl, rfl, he, ht, start, width, tiny, quiet, ?_, ?_,
    late he quiet ht width cdU (vs 0), ?_, ?_, ?_⟩
  · intro P _ _ n K
    exact (vs n).reindex (f := fun _ => 0) contDiff_const (fun _ _ => rfl)
  · intro P _ _ n K
    exact (cd n).reindex (f := fun _ => 0) contDiff_const (fun _ _ => rfl)
  · intro p h
    change ins p = (u _).stretch _
    rw [eq (hi p h).1]
    exact (hi p h).2
  · intro p h
    exact (hp p h).2.trans (eq (hp p h).1).symm
  · intro q hq
    have h := hm q hq
    rw [← hc.paid.self_of_nhdsSet 0 rfl q hq] at h
    change Sch.mass 0 m q + (∫ v in 0..s.T, flux d.L s.S (v, q)) = 1 at h
    rw [Sch.mass_zero, hl] at h
    exact eq_sub_of_add_eq' h

namespace Packet

variable {a : V 3} (r : Packet n m Z a)

def cueB (e : ℝ) : Cue ℝ :=
  ⟨e ^ 2, level, ((drum r.H).pulse e).S⟩

def cueC (Z : ℝ) : Cue ℝ := Sch.cue 0 Z

def cellB (e : ℝ) : Cell ℝ :=
  (r.b.reindex (fun _ => e)).squeeze e

def cellC (e : ℝ) : Cell ℝ :=
  r.c.reindex (fun _ => e)

lemma validB [SupportAPI] :
    ∀ᶠ e in small, (r.cellB e).Valid n {0} (r.cueB e) (fun _ => Sch.faceRest m)
      (fun _ => r.y e) := by
  filter_upwards [(SupportAPI.nearby r.bplay).filter_mono small_le_set, eventually_pos]
    with e h he
  have hd : r.cueB e = (drum r.H).pulse e := by
    unfold cueB Cue.pulse drum
    simp only [mul_one]
    rfl
  rw [hd]
  apply SupportAPI.squeeze (le_trans (by decide) r.high) he.ne'
  exact h.reindex (f := fun _ => e) contDiff_const (fun _ _ => rfl)

lemma validC [SupportAPI] :
    ∀ᶠ e in small, (r.cellC e).Valid n {0} (cueC Z) (fun _ => r.y e) (fun _ => r.z e) :=
  ((SupportAPI.nearby r.cplay).filter_mono small_le_set).mono fun e h =>
    h.reindex (f := fun _ => e) contDiff_const (fun _ _ => rfl)

lemma start : (r.cellB e).top 0 = 0.8 := by
  change r.b.top (0 / e ^ 2) = _
  rw [r.btop, zero_div, taper.start]

lemma seam (he : 0 < e) :
    (r.cellB e).top (r.cueB e).T = (r.cellC e).top 0 := by
  change r.b.top (e ^ 2 / e ^ 2) = r.c.top 0
  rw [r.btop, r.ctop, div_self (pow_pos he _).ne', taper.finish]

lemma widthB (he : 0 < e) {v : ℝ} (hv : v ∈ Icc 0 (r.cueB e).T) :
    (r.cellB e).top v ∈ Icc 0.7 0.8 :=
  r.bwidth ⟨div_nonneg hv.1 (sq_nonneg _), (div_le_one (pow_pos he _)).mpr hv.2⟩

lemma widthC (v) : (r.cellC e).top v = 0.7 := congrFun r.ctop v

lemma shoot [SupportAPI] [JoinAPI] (up : CanUpgrade k) (hk : k ≤ n) :
    ∀ᶠ e in small, ∃ s : Shot, s.inside = r.b.u e ∧ s.post = r.c.u e ∧ s.Good m Z e := by
  have hs : ∀ᶠ e in small, e ^ 2 < 0.01 :=
    ((tendsto_id.mono_left small_le).pow 2).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_pos, hs, r.validB, r.validC, r.final_mass] with e he hsq hb hc hm
  obtain ⟨c, vc, j, _⟩ := JoinAPI.join (le_trans (by decide) r.high) isCompact_singleton
    hb hc rfl (r.seam he) one_pos
  refine pack up (vc.lower hk) hm ?_ hsq rfl (j.start.trans r.start) ?_ (j.tiny ?_ ?_)
    ?_ ?_ ?_
  · funext v
    rw [Cue.concat]
    dsimp only
    split <;> rfl
  · intro v hv
    change v ∈ Icc 0 (e ^ 2 + Z) at hv
    rcases le_total v (e ^ 2) with h | h
    · exact (r.widthB he ⟨hv.1, h⟩).1.trans (j.first.le v ⟨hv.1, h⟩)
    · rw [← add_sub_cancel (e ^ 2) v]
      exact (r.widthC _).ge.trans (j.last.le _ ⟨sub_nonneg.mpr h, sub_le_iff_le_add'.mpr hv.2⟩)
  · exact fun _ hv => (r.widthB he hv).2.trans_lt (by norm_num)
  · exact fun v _ => (r.widthC v).trans_lt (by norm_num)
  · intro v hv u hu
    obtain ⟨δ, hδ, ends⟩ := hb.good.ends
    change (r.cueB e).S 0 (v, u) + 0 = 0
    rw [add_zero]
    exact ends.quiet.self_of_nhdsSet 0 rfl v (hv.imp (fun h => h.trans hδ.le)
      (fun h => (sub_le_self _ hδ.le).trans h)) u hu
  · intro p hp
    have ht : (Stretch.time e 0 p).v ∈ Icc 0 (e ^ 2) := by
      rw [Stretch.time_v, zero_add]
      exact ⟨mul_nonneg (sq_nonneg _) hp.1.1, mul_le_of_le_one_right (sq_nonneg _) hp.1.2⟩
    have hp' : Stretch.time e 0 p ∈ ((r.cellB e).box (r.cueB e)).set :=
      ⟨ht, ⟨hp.2.1.1, (domain_sub _ hp).2.1.2.trans (r.widthB he ht).1⟩, hp.2.2⟩
    have hZ : 0 ≤ Z := hc.good.pos.le
    refine ⟨⟨⟨ht.1, ht.2.trans (le_add_of_nonneg_right hZ)⟩,
      ⟨hp'.2.1.1, hp'.2.1.2.trans (j.first.le _ ht)⟩, hp.2.2⟩, ?_⟩
    rw [j.first.eq.self_of_nhdsSet 0 rfl hp']
    change r.b.u e p = ((r.b.u e (((0 + e ^ 2 * p.v) / e ^ 2, p.w), p.u)).stretch e⁻¹).stretch e
    rw [zero_add, mul_div_cancel_left₀ _ (pow_pos he _).ne',
      ← State.stretch_mul, mul_inv_cancel₀ he.ne', State.stretch_one]
  · intro p hp
    have hp' : p ∈ ((r.cellC e).box (cueC Z)).set := by
      change _ ∈ (r.c.box _).set
      rw [cueC, r.cbox]
      exact domain_sub Z hp
    exact ⟨⟨⟨add_nonneg (sq_nonneg _) hp.1.1, add_le_add le_rfl hp.1.2⟩,
      ⟨hp.2.1.1, hp'.2.1.2.trans (j.last.le _ hp.1)⟩, hp.2.2⟩,
      (j.last.eq.self_of_nhdsSet 0 rfl hp').symm⟩

lemma family [SupportAPI] [JoinAPI] (up : CanUpgrade k) (hk : k ≤ n) :
    ∃ s : ℝ → Shot, (fun e => (s e).inside) = r.b.u ∧ (fun e => (s e).post) = r.c.u ∧
      ∀ᶠ e in small, (s e).Good m Z e := by
  let P (e : ℝ) (s : Shot) := s.inside = r.b.u e ∧ s.post = r.c.u e ∧ s.Good m Z e
  have h (e : ℝ) : ∃ s : Shot, s.inside = r.b.u e ∧ s.post = r.c.u e ∧
      ((∃ s, P e s) → s.Good m Z e) := by
    by_cases h : ∃ s, P e s
    · obtain ⟨s, hi, hp, hg⟩ := h
      exact ⟨s, hi, hp, fun _ => hg⟩
    · exact ⟨⟨0, 0, 0, default, _, _⟩, rfl, rfl, fun he => (h he).elim⟩
  choose s hi hp hg using h
  exact ⟨s, funext hi, funext hp, (r.shoot up hk).mono hg⟩

end Packet

end

/-!
## Conclusion of spin construction

We turn the mode computation into the desired fine convergence
to the linear Kerr model, uniformly and to high order. The smooth
cubic remainder used for the estimates need not give exact equality
**off** the closed domain.
-/

variable {m e Z δ : ℝ} {k : ℕ}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Joint.strong {D D' : Set E} {u : ℝ → E → F} {x : E → F}
    (h : Joint k D u x) (hd : D' ⊆ D) : StrongNear k small u x D' := by
  rw [← h.base]
  intro p hp
  have ht : Tendsto (fun q => ((0 : ℝ), q)) (𝓝 p) (𝓝 (0, p)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually ((h.reg p (hd hp)).eventually (by simp))).mono
    fun _ hq => slice hq

lemma jetNear {f g h : E → F} {x : E} {K : Set E}
    (hd : UniqueDiffOn ℝ K) (hx : x ∈ K)
    (cfg : ContDiffAt ℝ k (f - g) x)
    (bound : Chest.JetNear k h 0 x δ)
    (eq : EqOn (f - g) (e ^ 2 • h) K) : Chest.JetNear k f g x (δ * e ^ 2) := by
  rw [Chest.JetNear, sub_zero] at bound
  have ch : ContDiffAt ℝ k (e ^ 2 • h) x := contDiffAt_const.smul bound.1
  refine ⟨cfg, ?_⟩
  rw [← jnormWithin_eq_jnorm hd hx cfg,
    jnormWithin_congr (eventually_nhdsWithin_of_forall eq) hx,
    jnormWithin_eq_jnorm hd hx ch, jnorm_const_smul _ bound.1,
    Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right bound.2 (sq_nonneg _)

lemma jetNear_eq {f g : E → F} {x : E} (he : f =ᶠ[𝓝 x] g) (hδ : 0 ≤ δ) :
    Chest.JetNear k f g x δ := by
  have hz : f - g =ᶠ[𝓝 x] 0 := he.mono fun _ h => sub_eq_zero.mpr h
  refine ⟨contDiffAt_const.congr_of_eventuallyEq hz, ?_⟩
  rw [jnorm_congr hz, jnorm_zero_fun]
  exact hδ

end

lemma maps_lens {p : Pt} (hp : p ∈ (Chest.late Z).set) :
    MapsTo p.lens (Chest.late Z).set (Chest.late Z).set := by
  intro q hq
  refine ⟨hq.1, ?_, hq.2.2⟩
  have hpw : p.w ∈ Icc 0 0.65 := hp.2.1
  have hqw : q.w ∈ Icc 0 0.65 := hq.2.1
  have hn : 0 ≤ 1 - p.w := sub_nonneg.mpr (hpw.2.trans (by norm_num))
  change p.w * (1 + q.w - p.w) ∈ Icc 0 0.65
  rw [show p.w * (1 + q.w - p.w) = (1 - p.w) • p.w + p.w • q.w by
    simp only [smul_eq_mul]; ring]
  exact convex_Icc _ _ hpw hqw hn hpw.1 (sub_add_cancel ..)

def earlier (e : ℝ) (p : Pt) : Pt := ((p.v - e ^ 2, p.w), p.u)

lemma cd_earlier : ContDiff ℝ k (Function.uncurry earlier) :=
  (((contDiff_snd.fst.fst.sub (contDiff_fst.pow 2)).prodMk contDiff_snd.fst.snd).prodMk
    contDiff_snd.snd)

lemma maps_earlier (he : e ^ 2 < 0.01) : MapsTo (earlier e) (Chest.late Z).set (Shot.domain Z) :=
  fun _ hp => ⟨⟨sub_nonneg.mpr (he.le.trans hp.1.1), (sub_le_self _ (sq_nonneg _)).trans hp.1.2⟩,
    hp.2⟩

lemma late_unique (hZ : 1 < Z) : UniqueDiffOn ℝ (Chest.late Z).set :=
  unique_rectangle ((show (0.01 : ℝ) < 1 by norm_num).trans hZ) (by norm_num)

lemma unit_ne {u : Q} (hu : ‖u‖ ∈ Icc (1 / 2 : ℝ) 2) : u ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu.1)

variable [ModelTheory]

lemma fine {a : V 3} {s : ℝ → Shot} {r : ℝ → Pt → State}
    (hZ : 1 < Z) (hδ : 0 < δ)
    (good : ∀ᶠ e in small, (s e).Good m Z e)
    (exp : Expansion k 3 (rect Z).set (fun e => (s e).post) (refField a) r) :
    ∀ᶠ e in small,
      Chest.Near k Z (s e).toChest ⟨refField a e, 0⟩ (δ * e ^ 2) := by
  -- Use the regular remainder (after time translation) as the only
  -- field in an auxiliary chest; after rescaling by the spin scale,
  -- it still tends to zero to high order.
  let g (e : ℝ) (p : Pt) := e • r e (earlier e p)
  have hg : TendsCOn k small g 0 (Chest.late Z).set := by
    rw [show (0 : Pt → State) = g 0 from funext fun _ => (zero_smul _ _).symm]
    exact fun p hp => slice (contDiffAt_fst.smul
      ((exp.reg _ (domain_sub _ (maps_earlier (by norm_num) hp))).comp (0, p)
        (contDiffAt_fst.prodMk cd_earlier.contDiffAt)))
  have ht : ∀ᶠ e in small, Chest.Near k Z ⟨g e, 0⟩ ⟨0, 0⟩ δ := by
    refine Chest.Near.of_tends hg ?_ hδ
    simp only [tail_zero]
    exact fun _ _ => tendsCAt_const tendsto_const_nhds
  filter_upwards [good, ht] with e hg hb
  have nn : 0 ≤ δ * e ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
  refine ⟨nn, ?_, ?_⟩
  · intro p hp hu
    change Chest.JetNear k ((s e).u ∘ p.lens) (refField a e ∘ p.lens) _ _
    refine jetNear (late_unique hZ) hp ?_ (hb.slab _ hp hu) ?_
    · have cl : ContDiffAt ℝ k p.lens p :=
        ((contDiffAt_fst.fst.prodMk (contDiffAt_const.mul
          ((contDiffAt_const.add contDiffAt_fst.snd).sub contDiffAt_const))).prodMk contDiffAt_snd)
      have cn : ContDiffAt ℝ ∞ (refField a e) p := ModelTheory.cd _ _ _ hp.2.2
      have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have both : ContDiffAt ℝ k ((s e).u - refField a e) (p.lens p) := by
        rw [Pt.lens_self]
        exact ((hg.late.cd p hp).sub cn).of_le hk
      exact both.comp p cl
    · intro q hq
      let q' := earlier e (p.lens q)
      have hm : q' ∈ Shot.domain Z := maps_earlier hg.sq_small (maps_lens hp hq)
      have eq := hg.post_eq _ hm
      have heq : ((e ^ 2 + q'.v, q'.w), q'.u) = p.lens q :=
        Prod.ext (Prod.ext (add_sub_cancel ..) rfl) rfl
      rw [heq] at eq
      change (s e).u (p.lens q) - refField a e (p.lens q) = e ^ 2 • (e • r e q')
      rw [← eq, ← mul_smul, ← pow_succ]
      exact exp.eqn _ _ (domain_sub _ hm)
  · intro p hp hu
    refine jetNear_eq ?_ nn
    change _ =ᶠ[𝓝 p] tail 0
    rw [tail_zero]
    exact tail_null hg.sq_small hg.quiet hp.2 (unit_ne hu)

public theorem spinTheory
    [ProfileTheory] [TwinAPI] [JoinAPI] [SupportAPI] :
    SpinTheory where
  make k axis := by
    intro m Z hm hZ
    have hp := zero_lt_one.trans hZ
    obtain ⟨j, up⟩ := TwinAPI.upgrade
    let n := max j (k + 3)
    have hn : 3 ≤ n := (Nat.le_add_left ..).trans (le_max_right ..)
    have hk : k ≤ n := (Nat.le_add_right ..).trans (le_max_right ..)
    obtain ⟨c, hc, ⟨r⟩⟩ := Packet.make hn hm hp ((-3 : ℝ) • axis)
    obtain ⟨s, hi, hw, good⟩ := r.family up (le_max_left ..)
    refine ⟨c, hc, s, ⟨?_, ?_⟩, good, ?_⟩
    · rw [hi]
      exact (r.bjoint.of_le hk).strong (domain_sub 1)
    · rw [hw]
      exact (r.cjoint.of_le hk).strong (domain_sub Z)
    · intro δ hδ
      obtain ⟨_, exp⟩ := (r.post (le_max_right ..)).expansion hp
      rw [← hw] at exp
      filter_upwards [fine hZ hδ good exp] with e he
      dsimp only
      rw [smul_comm (-3 : ℝ), mul_smul]
      exact he

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP
