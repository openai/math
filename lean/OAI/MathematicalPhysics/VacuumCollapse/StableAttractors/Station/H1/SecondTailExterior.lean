module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Chop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Undisturbed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEWaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CylReg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveRecipeEBlockAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralQuasi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Realign
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap

/-!
# Extinction for exterior data

Part of [V H1]. `Lamp` packages a radial certificate at the station.
`lit h` is an expanding sublevel, `face h t` its slice *in aligned coordinates*.
For h = 0 it is exactly the open inner horizon region;
after one period it returns with parameter multiplied by some factor > 1.
Energy escapes through its boundary.

For augmented data (real, at working level) vanishing on such a face and
with zero slots:
* First solve **without** channel variations or slot variations.
  We solve in aligned coordinates but use energy uniqueness in lab
  coordinates, to show vanishing up to the sublevel.
* Restore channels: sensors are supported within horizon so have no effect.
  And field jets vanish on ray, so slot and cusp variations are also zero.
  Thus this *is* the augmented solution. We also allow an acceleration
  source vanishing on sublevel through any chosen lid of the block.

Iterating this:
* `extinct`, `outer_buffer`: when h > 0, some power of the monodromy
  extinguishes the data. Thus the outer projection already vanishes.
* `outer_zero`: by density the outer projection still vanishes for h = 0.
* `black`: for the retarded response to a source vanishing on `lit 0`
  through time t, the snapshot vanishes on face and field on closed
  horizon region at t.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.H1

noncomputable section
open StableAttractors.Extensions

set_option autoImplicit false

open scoped Accelerate FastAdditive

section
open Set _root_.Filter
open scoped Topology

-- Common station hypotheses throughout.

set_option linter.unusedSectionVars false

open Cyl Wave Wave.Energy Aug

variable {c : Source.Config} [c.Ready] {s : Station c}

/-- Choice of a radial certificate f (at level 1/4 on the inner horizon),
periodic instead of growing exponentially. Used to build the growing
sublevels. -/
structure Lamp (s : Station c) where
  good : s.Good
  f : X 4 → ℝ
  rate : ℝ
  cert : Cert (c.M - 10 : ℕ) .inner (s.G .inner) univ (s.H .inner) f rate
  per : Periodic f s.L

theorem lamp_exists (hs : s.Good) : Nonempty (Lamp s) := by
  obtain ⟨f, r, hc, hp⟩ := hs.geo.cert .inner
  exact ⟨⟨hs, f, r, hc, hp⟩⟩

variable (l : Lamp s)

namespace Lamp
open scoped Source.Config

local notation "gap'" => (gap (s.H Side.inner))
local notation "tube'" => (Cyl.tube 1)
variable {x : X 4}

include l

lemma rad_lt (hx : gap' x ≤ 0) : rad x < 1 :=
  (l.good.geo.horizon .inner).rad_lt_of_gap hx

lemma reg (hx : x ∈ tube') : CAt 1 l.f x :=
  (l.cert.reg x (mem_univ _) hx).lower (by
    exact_mod_cast show 1 ≤ c.M - 10 by
      have := Source.Config.Ready.large (c := c); omega)

lemma temporal (hx : x ∈ tube') : Temporal (s.G .inner x) :=
  (l.good.geo.good.good .inner _ hx).2.self_of_nhds

/-- Certificate speed is strict on future-timelike vectors:
perturb v slightly in the inward radial direction and use positive slope. -/
lemma faster {v : X 4} (hx : x ∈ tube') (he : 0.25 ≤ l.f x)
    (hv : Timelike (s.G .inner x) dtCov v) :
    l.rate * (l.f x - 0.25) * v 0 < fderiv ℝ l.f x v := by
  have hw := tendsto_const_nhds (x := s.G .inner x) |>.prodMk_nhds
    (tendsto_const_nhds (x := (dtCov : X 4)) |>.prodMk_nhds (tendsto_ray_right v (-radial x)))
  obtain ⟨ε, hε, h⟩ := ((eventually_mem_nhdsWithin).and (hw.eventually hv.eventually)).exists
  change Timelike _ _ (v + ε • (-radial x)) at h
  rw [smul_neg, ← sub_eq_add_neg] at h
  have hv₀ : 0 < v 0 := by simpa [dtCov_dot] using hv.2
  have hg : 0 ≤ gap' x := not_lt.mp fun hn =>
    he.not_gt ((l.cert.lt _ (mem_univ _) hx).mpr hn)
  have hf := l.cert.speed _ (mem_univ _) hx hg ((v 0)⁻¹ • (v - ε • radial x))
    (by simp [radial, hv₀.ne']) (h.smul (inv_pos.mpr hv₀)).future
  simp only [Side.sign, neg_neg, one_mul, map_smul, map_sub, smul_eq_mul] at hf
  rw [← div_eq_inv_mul, le_div_iff₀ hv₀] at hf
  exact hf.trans_lt (sub_lt_self _ (mul_pos hε
    (l.cert.pos.trans_le (l.cert.slope _ (mem_univ _) hx hg))))

/-- Spatially open sublevel; h measured as height at time 0. -/
def lit (h : ℝ) : Set (X 4) :=
  {x | rad x < 1 ∧ l.f x - 0.25 < h * Real.exp (l.rate * x 0)}

variable {h t : ℝ}

lemma lit_tube (hx : x ∈ l.lit h) : x ∈ tube' :=
  tube_mem.mpr hx.1.le

lemma open_lit : IsOpen (l.lit h) :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    (continuous_rad.continuousAt.eventually (gt_mem_nhds hx.1)).and
      (ContinuousAt.eventually_lt
        ((l.reg (l.lit_tube hx)).continuousAt.sub continuousAt_const)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_apply _)))).continuousAt) hx.2)

lemma lit_zero : x ∈ l.lit 0 ↔ gap' x < 0 := by
  simp only [lit, mem_ofPred_eq, zero_mul, sub_neg]
  constructor
  · exact fun ⟨hr, hf⟩ => (l.cert.lt _ (mem_univ _) (tube_mem.mpr hr.le)).mp hf
  · intro hg
    have hr := l.rad_lt hg.le
    exact ⟨hr, (l.cert.lt _ (mem_univ _) (tube_mem.mpr hr.le)).mpr hg⟩

lemma lit_mono {k} (hk : h ≤ k) : l.lit h ⊆ l.lit k := fun _ hx =>
  ⟨hx.1, hx.2.trans_le (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)⟩

def region (h t : ℝ) := Wave.slab (Icc 0 t) ∩ l.lit h

lemma closed_sub : closure (l.region h t) ⊆ Cyl.slab (Icc 0 t) :=
  closure_minimal (fun _ hx => slab_mem.mpr ⟨l.lit_tube hx.2, hx.1⟩) (slab_closed isClosed_Icc)

lemma window : Wave.Energy.Window (Icc 0 t) (l.region h t) where
  sub := inter_subset_left
  nhds _ hx := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (l.open_lit.mem_nhds hx.2))
  bounded := (slab_compact isCompact_Icc).isBounded.subset
    (subset_closure.trans l.closed_sub)

lemma f_line (hx : x ∈ tube') (v : X 4) :
    HasDerivAt (fun t : ℝ => l.f (x + t • v)) (fderiv ℝ l.f x v) 0 :=
  ((l.reg hx).diff le_rfl).along_line _

lemma gap_closed (hh : 0 ≤ h) (ht : x 0 ∈ Icc 0 t) (hx : gap' x ≤ 0) :
    x ∈ closure (l.region h t) := by
  rcases hx.lt_or_eq with hn|he
  · exact subset_closure ⟨ht, l.lit_mono hh (l.lit_zero.mpr hn)⟩
  have hr := l.rad_lt hx
  have hx' := tube_mem.mpr hr.le
  let v := -radial x
  apply mem_closure_of_tendsto (tendsto_ray_right x v)
  have hf := Outflow.rises (l.f_line hx' v).neg.hasDerivWithinAt (by
    rw [show v = _ from rfl, map_neg, neg_neg]
    exact l.cert.pos.trans_le (l.cert.slope _ (mem_univ _) hx' he.ge))
  filter_upwards [(continuous_rad.continuousAt.tendsto.comp (tendsto_ray_right x v)).eventually
      (gt_mem_nhds hr), hf] with a ha hf
  constructor
  · simpa [Wave.slab, v, radial] using ht
  refine l.lit_mono hh ⟨ha, ?_⟩
  rw [zero_mul, sub_neg, ← (l.cert.eq _ (mem_univ _) hx').mpr he]
  simpa using hf

/-- Sublevel window is outflow: at a lateral boundary point a small step in
any future-timelike direction exits. Split rim of tube vs pure sublevel. -/
lemma escapes (hh : 0 ≤ h) :
    Escapes (fun x => (wpOf (s.G .inner x)).metric) 1 (l.region h t) := by
  intro x hx hn v hv
  simp only [one_mul]
  obtain ⟨hx', ht⟩ := slab_mem.mp (l.closed_sub hx)
  have hv' := (l.temporal hx').wpOf_timelike.mp hv
  have hv₀ : 0 < v 0 := by simpa [dtCov_dot] using hv'.2
  have hc := l.cert.pos
  rcases (tube_mem.mp hx').eq_or_lt with he|hr
  · have hr : 0.49 < rad x := by rw [he]; norm_num
    have hf : l.f x = 1 := (l.cert.rim _ (mem_univ _) hx' hr.le).trans he
    have hd := l.faster hx' (by rw [hf]; norm_num) hv'
    rw [hf] at hd
    filter_upwards [(continuous_rad.continuousAt.tendsto.comp (tendsto_ray_right x v)).eventually
      (lt_mem_nhds hr), Outflow.rises (l.f_line hx' v).hasDerivWithinAt
        (lt_trans (by positivity) hd)] with a ha hf' h
    apply h.2.1.not_gt
    simpa [l.cert.rim _ (mem_univ _) (l.lit_tube h.2) ha.le, hf] using hf'
  have he : h * Real.exp (l.rate * x 0) ≤ l.f x - 0.25 :=
    not_lt.mp (fun hx => hn ⟨ht, hr, hx⟩)
  have hd := l.faster hx'
    (sub_nonneg.mp ((mul_nonneg hh (Real.exp_pos _).le).trans he)) hv'
  have dx : HasDerivAt (fun t : ℝ => (x + t • v) 0) (v 0) 0 := by
    simpa [Pi.add_apply, smul_eq_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).const_add (x 0))
  have dh := Outflow.rises (((l.f_line hx' v).sub_const 0.25).sub
    ((dx.const_mul l.rate).exp.const_mul h)).hasDerivWithinAt (by
      rw [sub_pos]
      apply lt_of_le_of_lt _ hd
      simp only [zero_smul, add_zero]
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) hv₀.le using 1
      ring)
  simp only [Pi.sub_apply, zero_smul, add_zero] at dh
  filter_upwards [dh] with a ha h
  exact (sub_pos.mp ((sub_nonneg.mpr he).trans_lt ha)).not_gt h.2.2

/-! ## Cauchy solution for the local part of the field equation -/

omit l

/-- Linearized equation, aligned, ignoring all nonlocal terms. -/
def block (s : Station c) : LinearBlock ER.IdS where
  eqn := s.orbit.alignedEqn
  channels := []

local notation "ball'" => (ball 1)

include l

lemma block_valid : (block s).CylValid (4*c.W : ℕ) .out ball' 0 s.L := by
  have hp := l.good.host
  refine ⟨⟨?_, ?_, by simp [block]⟩, ball_cylDomain_pi zero_lt_one (by linarith only [Real.two_le_pi]),
    l.good.pos, ?_, by simp⟩
  · intro x hx
    exact hp.solves.alignedEqn_reg hp.stage hp.settings x hx.2
  · exact fun x hx => hp.solves.alignedEqn_good hp.stage hp.settings hx.2
  intro x hx
  have hf : x ∈ frontier tube' := by
    rw [tube_frontier]
    have := hx.2
    rw [frontier, (ball_compact _).isClosed.closure_eq, ball_interior] at this
    exact le_antisymm this.1 (le_of_not_gt this.2)
  obtain ⟨f, d, n, h⟩ := hp.solves.barrier hp.stage hp.settings hp.out hf
  exact ⟨f, d, n.filter_mono (nhdsWithin_mono _ fun y hy => hy.2), h⟩

lemma charts : s.orbit.Charts (mid c) := l.good.solves.charts

omit l in
lemma jetsB {f : ER.TenF} {k : ℕ} {D} (hf : COn k f D) (hc : IsCompact D) :
    ∀ᶠ B in atTop, JetsBd k f D B := by
  obtain ⟨M, hm⟩ := exists_jetBound_of_isCompact hc hf
  filter_upwards [eventually_ge_atTop M] with B h
  refine ⟨hf, fun w hw x hx => ((hm x hx).mono h |>.pds w ?_ (m := 0)).norm_le⟩
  exact_mod_cast (show (0 : ℕ∞) + w.length ≤ k by simpa using hw)

local notation "box" => (cyl ball' 0 s.L)

def pair (u : ER.TenF) (x : X 4) : ER.Ten ℂ × ER.Ten ℂ :=
  (fun i => u x i, fun i => pd 0 u x i)

/-- Aligned solution to that equation with data v and acceleration source f. -/
structure Frozen (s : Station c) (v : Aug.State c) (f u : ER.TenF) : Prop where
  reg : COn c.W u (cyl ball' 0 s.L)
  eqn (x : X 4) (hx : x ∈ cyl ball' 0 s.L) :
    pds [0, 0] u x - (s.orbit.alignedEqn x).acc u x = f (s.orbit.phi x)
  start (z) (hz : z ∈ ball') : pair u (X.cons 0 z) = v.wave.value z

variable {v : Aug.State c} {f u : ER.TenF}

omit l in
lemma box_slab (s : Station c) : cyl ball' 0 s.L = Cyl.slab (Icc 0 s.L) := by
  ext; rw [slab_mem]; exact and_comm

lemma frozen (hv : v.Has (work c)) (hr : v.Real) (hf : COn (mid c) f univ) :
    ∃ u, Frozen s v f u := by
  have := c.wave_sizes
  have : mid c ≤ work c := by budget c []
  have ha : COn (c.W+20 : ℕ) (f ∘ s.orbit.phi) box := fun x _ =>
    CAt.lower ((hf _ (mem_univ _)).comp x (l.charts.phi_reg x))
      (by exact_mod_cast (show c.W+20 ≤ mid c by omega))
  have hw : (Y ER.IdS).Has (c.W+10) v.wave := (Aug.State.has_wave hv).lower
    (by exact_mod_cast (show c.W+10 ≤ work c by omega))
  obtain ⟨_, -, solve⟩ := l.block_valid.cauchy (by omega) c.W (by omega) (by omega)
  obtain ⟨B, hB, hj⟩ := ((eventually_ge_atTop ((Y ER.IdS).norm (c.W+10) v.wave)).and
    (jetsB ha (by rw [box_slab]; exact slab_compact isCompact_Icc))).exists
  push_cast at hj
  have hbar : (Y ER.IdS).bar v.wave = v.wave := congrArg Prod.snd hr
  obtain ⟨u, hu, -, he, htr⟩ := solve hbar (hw.bd.mono hB) ⟨hj.smooth, by simp⟩ hj
  refine ⟨u, ⟨hu.smooth, ?_, ?_⟩⟩
  · intro x hx
    simpa [LinearBlock.resid, LinearBlock.acc, LinearBlock.vel, LinearBlock.force, block,
      Coeff.acc] using! he hx
  have hu' : CylReg 2 .out ball' 0 s.L u :=
    ⟨fun _ hx => (hu.smooth _ hx).lower c.two_W, by simp⟩
  intro z hz
  exact (hu'.trace_point_out l.block_valid.domain l.good.pos (left_mem_Icc.mpr l.good.pos.le)
    (hw.lower (by linarith only [Nat.cast_nonneg (α := ℝ) c.W])) htr hz).symm

lemma psi_box : s.orbit.psi x ∈ box ↔ x ∈ box := by
  rw [box_slab, slab_mem, slab_mem, l.charts.psi_tube (by norm_num : (0.33 : ℝ) ≤ 1), Play.psi_time]

omit l in
lemma le_mid : (c.W : ℕ∞) ≤ Aug.mid c := by exact_mod_cast c.W_mid

omit l in
lemma one_W : (1 : ℕ∞) ≤ c.W := le_trans (by decide) c.two_W

namespace Frozen
variable (hu : Frozen s v f u)
include hu

lemma reg_lab : COn c.W (u ∘ s.orbit.psi) box := fun x hx =>
  (hu.reg _ (l.psi_box.mpr hx)).comp x ((l.charts.psi_reg x).lower le_mid)

omit hu in
lemma lab_phi : (u ∘ s.orbit.psi) ∘ s.orbit.phi = u := by ext; simp [l.charts.psi_phi]

lemma eqn_lab (hx : x ∈ box) :
    pds [0, 0] (u ∘ s.orbit.psi) x - (s.orbit.eqn x).acc (u ∘ s.orbit.psi) x = f x := by
  let y := s.orbit.psi x
  have he : s.orbit.phi y = x := l.charts.phi_psi _
  rw [← he]
  have hc := l.charts.lower (c.two_W.trans le_mid)
  rw [← hc.align_acc _ ((hu.reg_lab l _ (he.symm ▸ hx)).lower c.two_W), lab_phi l]
  exact hu.eqn _ (l.psi_box.mpr hx)

end Frozen

lemma compiled : Compiled 200 .out 1 0 s.L (s.orbit.par.eBlock s.orbit.g)
    s.orbit.eqn (s.orbit.law.linF s.orbit.g) :=
  (l.good.bg.piece .inner).e Background.size_200

omit l in
lemma prin : s.orbit.eqn.prin = fun x => wpOf (s.G .inner x) := rfl

/-- Aligned lit slice. -/
def face (h t : ℝ) : Set (X 3) := {z | s.orbit.phi (X.cons t z) ∈ l.lit h}

lemma open_face : IsOpen (l.face h t) :=
  l.open_lit.preimage (l.charts.homeo.continuous.comp (by fun_prop))

lemma face_ball : l.face h t ⊆ ball' := fun _ hx =>
  tube_mem_cons.mp ((l.charts.phi_tube (by norm_num)).mp (l.lit_tube hx))

omit l in
lemma slice_eq (s : Station c) (t : ℝ) : s.orbit.slice t = ball' := by
  ext; exact tube_mem_cons

lemma face_slice : l.face h t ⊆ s.orbit.slice t := by rw [slice_eq]; exact l.face_ball

/-- A scenario where evolution should stay dark on `lit h`
through time t. Next we confirm this in three steps:
1. Prove vanishing there by energy uniqueness in lab coordinates.
2. Conclude zero feedback and slots, thus true augmented solution.
3. Show snapshots match data (`snap_start`) and stay zero on face (`snap_dark`). -/
structure Dark (l : Lamp s) (v : Aug.State c) (f u : ER.TenF) (h t : ℝ) : Prop
    extends Frozen s v f u where
  start_dark : Snap.Agree (l.face h 0) v.decode 0
  force_dark : EqOn f 0 (l.region h t)
  force_cont : Continuous f
  nonneg : 0 ≤ h
  pos : 0 < t
  le : t ≤ s.L

namespace Dark
variable {l} (a : Dark l v f u h t)
include a

lemma sub : closure (l.region h t) ⊆ box := by
  rw [box_slab]
  intro x hx
  obtain ⟨h1, h2, h3⟩ := slab_mem.mp (l.closed_sub hx)
  exact slab_mem.mpr ⟨h1, h2, h3.trans a.le⟩

lemma quiet : Quiet s.orbit.eqn.prin (u ∘ s.orbit.psi) (pd 0 (u ∘ s.orbit.psi))
    (closure (l.region h t)) := by
  refine Quiet.of_linear ⟨fun x hx => ?_, fun x hx => ?_⟩ (fun x hx => ?_)
    (fun x hx => (a.toFrozen.reg_lab l _ (a.sub hx)).lower c.two_W) ?_
  · exact ((l.compiled.reg _ (a.sub hx).2).lower (by decide : (1 : ℕ∞) ≤ 200)).fst
  · rw [prin]; exact (l.temporal (a.sub hx).2).wpOf_good
  · exact (l.compiled.reg _ (a.sub hx).2).continuousAt.snd.continuousWithinAt
  · intro x hx
    rw [← sub_eq_zero, a.toFrozen.eqn_lab l (a.sub hx)]
    exact a.force_dark.closure a.force_cont continuous_zero hx

lemma init_zero {z} (hz : z ∈ l.face h 0) :
    u (X.cons 0 z) = 0 ∧ pd 0 u (X.cons 0 z) = 0 := by
  have he : pair u (X.cons 0 z) = 0 := (a.start _ (l.face_ball hz)).trans (a.start_dark.2 hz)
  constructor
  · ext i; simpa [pair] using congrFun (congrArg Prod.fst he) i
  · ext i; simpa [pair] using congrFun (congrArg Prod.snd he) i

lemma vanishes : EqOn (u ∘ s.orbit.psi) 0 (closure (l.region h t)) := by
  intro x hx
  refine congrFun (a.quiet.zero (a := 0) (b := t)
    (by rw [uIcc_of_le a.pos.le]; exact l.window)
    (by rw [prin, Real.sign_of_pos (sub_pos.mpr a.pos)]; exact l.escapes a.nonneg)
    ?_ hx) none
  intro y hy he
  let z := X.tail (s.orbit.psi y)
  have eq : X.cons 0 z = s.orbit.psi y := by
    rw [← he, ← s.orbit.psi_time y]
    exact X.cons_tail _
  have hz : z ∈ l.face h 0 := by
    change s.orbit.phi (X.cons 0 z) ∈ l.lit h
    rw [eq, l.charts.phi_psi]; exact hy.2
  have hw := one_W (c := c)
  have du := (a.reg _ (l.psi_box.mpr (a.sub (subset_closure hy)))).diff hw
  change u _ = _ ∧ pd 0 (fun z => u (s.orbit.psi z)) y = _
  rw [pd_comp _ du ((l.charts.psi_reg y).diff (hw.trans le_mid)), ← eq]
  refine ⟨(a.init_zero hz).1, Finset.sum_eq_zero fun j _ => ?_⟩
  apply smul_eq_zero_of_right
  cases j using Fin.cases with
  | zero => exact (a.init_zero hz).2
  | succ j =>
    rw [← pd_slice _ (by rwa [eq])]
    have he' : slice u 0 =ᶠ[𝓝 z] fun _ => 0 :=
      (l.open_face.eventually_mem hz).mono fun _ hz => (a.init_zero hz).1
    rw [pd_congr _ he', pd_const]

lemma vanishes_jet (hx : x ∈ closure (l.region h t)) : JEq x c.W (u ∘ s.orbit.psi) 0 := by
  have hm := closure_minimal (l.window.thick a.pos) isClosed_closure hx
  exact .of_closure (a.toFrozen.reg_lab l _ (a.sub hx)) (CAt.const _)
    (closure_mono (interior_mono (fun _ hy => a.vanishes (subset_closure hy))) hm)

lemma vanishes_pair {z r} (hz : z ∈ l.face h r) (hr : r ∈ Icc 0 t) :
    pair u (X.cons r z) = 0 := by
  have hx : s.orbit.phi (X.cons r z) ∈ closure (l.region h t) :=
    subset_closure ⟨by simpa [Wave.slab] using hr, hz⟩
  have hj := (a.vanishes_jet hx).pre ((l.charts.phi_reg _).lower le_mid)
  rw [Frozen.lab_phi l] at hj
  have h0 : pd 0 u (X.cons r z) = 0 :=
    (hj.jets [0] (by simpa using one_W (c := c))).trans (pds_zero _)
  have hz : u (X.cons r z) = 0 := hj.value
  simp only [pair, hz, h0, Pi.zero_apply, Complex.ofReal_zero]
  rfl

/-! ## Restoring feedback and augmentation -/

end Dark

local notation "B" => (s.orbit.par.eBlock s.orbit.g)

/-- Block with feedback on, in lab coordinates. Sensors read inside horizon region. -/
lemma inboard : (B).Valid 200 (l.region 0 s.L) := by
  have L := l.good.bg.piece .inner
  obtain ⟨d, hd, hc⟩ := l.good.bg.setup.inner.channels
  have sub : l.region 0 s.L ⊆ tube' := fun _ hx => l.lit_tube hx.2
  refine ER.BlockOK.e_valid ?_ (Background.size_200 (c := c))
  refine ⟨L.base.mono sub, ⟨d, hd, hc.weaken le_top ?_ le_rfl⟩,
    fun x hx => L.field x (sub hx), fun x hx => L.temporal x (sub hx)⟩
  intro x hx
  have ht : x 0 ∈ Ioo 0 s.L := by simpa using hx.1
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [(continuous_apply _).continuousAt.eventually (isOpen_Ioo.mem_nhds ht),
    l.open_lit.mem_nhds (l.lit_zero.mpr hx.2.1)] with y hy hy'
  exact ⟨Ioo_subset_Icc_self hy, hy'⟩

/-- Restore slots (zero) and unalign u. -/
def rider (s : Station c) (u : ER.TenF) : Run c ℝ := (u ∘ s.orbit.psi, 0)

namespace Dark
variable {l} (a : Dark l v f u h t)
include a
local notation "w" => (Run.g (rider s u))

lemma chan_force {d} (hd : d ∈ (B).channels) (hx : x ∈ box) (ht : x 0 ≤ t) :
    d.force w (pd 0 w) x = 0 := by
  by_cases hn : d.act x = 0
  · ext i; simp [LF.force, hn]
  have hz : d.read w (pd 0 w) = 0 := by
    refine (MeasureTheory.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans
      (MeasureTheory.integral_zero ..)
    refine Eventually.of_forall fun y => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun i _ => ?_
    by_cases hs : y ∈ tsupport d.sensor
    · have hy := interior_subset ((l.inboard.channels d hd).sensorSupp hs)
      have hr := (l.compiled.valid.channels d hd).delay _ hs _ hx hn
      have hy' : y ∈ closure (l.region h t) := subset_closure
        ⟨⟨hy.1.1, hr.le.trans ht⟩, l.lit_mono a.nonneg hy.2⟩
      apply smul_eq_zero_of_right
      cases j with
      | none => exact congrFun (a.vanishes hy') i
      | some j =>
        have bz := congrFun (((a.vanishes_jet hy').jets [j]
          (by simpa using one_W (c := c))).trans (pds_zero _)) i
        cases j using Fin.cases <;> exact bz
    · rw [image_eq_zero_of_notMem_tsupport hs]
      simp
  ext i; simp [LF.force, hz]

lemma force (hx : x ∈ box) (ht : x 0 ≤ t) : (B).force w (pd 0 w) x = 0 := by
  unfold LinearBlock.force
  change (Pi.evalAddMonoidHom _ x) (List.sum _) = 0
  rw [map_list_sum, List.map_map]
  apply List.sum_eq_zero
  rintro _ hz
  obtain ⟨_, hd, rfl⟩ := List.mem_map.mp hz
  exact a.chan_force hd hx ht

lemma wave (hx : x ∈ box) (ht : x 0 ≤ t) :
    s.orbit.law.linF s.orbit.g w x = f x := by
  have hr : COn 2 w box :=
    fun _ hy => (a.toFrozen.reg_lab l _ hy).lower c.two_W
  rw [← l.compiled.resid hr hx, LinearBlock.resid, Pi.sub_apply, LinearBlock.acc,
    LinearBlock.vel, a.force hx ht, add_zero, l.compiled.eqn hx]
  exact a.toFrozen.eqn_lab l hx

lemma ray_mem {r} (hr : r ∈ Icc 0 t) : s.orbit.ray r ∈ closure (l.region h t) :=
  l.gap_closed a.nonneg (by simpa using hr) (l.good.gap_ray _).le

lemma velocity {r} (hr : r ∈ Icc 0 t) :
    s.orbit.linVelocity (.ofForce f) (rider s u) r = 0 :=
  l.good.host.linVelocity_zero (a.vanishes_jet (a.ray_mem hr)) f

lemma lab {y} (hy : y ∈ s.orbit.lab (Icc 0 t)) : y ∈ box ∧ y 0 ≤ t := by
  rw [l.good.lab] at hy
  exact ⟨⟨⟨hy.2.1, hy.2.2.trans a.le⟩, hy.1⟩, hy.2.2⟩

/-- The augmented solution property. -/
lemma lin : s.orbit.Lin (Icc 0 t) (.ofForce f) (rider s u) where
  reg := ⟨fun _ _ => CAt.const 0, fun _ hx => a.toFrozen.reg_lab l _ (a.lab hx).1⟩
  wave := fun _ hx => a.wave (a.lab hx).1 (a.lab hx).2
  slots r hr := by rw [a.velocity hr]; exact hasDerivAt_const _ _

/-- Tail-field variation is just u. No cusp correction:
the cusp uses only rates, profile, slots and the metric at the ray. -/
lemma tail (hx : x 0 ∈ Icc 0 t) :
    s.orbit.linTail (.ofForce f) (rider s u) x = u x := by
  rw [Play.linTail_fixed _ _ (z := rider s u) rfl (a.vanishes (a.ray_mem hx))]
  exact congrFun (Frozen.lab_phi l) _

lemma tail_pd (hx : x ∈ s.orbit.slab (Icc 0 t)) :
    pd 0 (s.orbit.linTail (.ofForce f) (rider s u)) x = pd 0 u x := by
  have hw := one_W (c := c)
  exact pd_eq_boundary (slab_Icc_thick a.pos hx.2)
    (eventually_mem_nhdsWithin.mono fun _ hy => a.tail hy) _
    ((l.good.host.linTail_reg Source.Valid.zero a.lin.reg x hx).lower hw)
    ((a.reg x ⟨⟨hx.2.1, hx.2.2.trans a.le⟩, hx.1⟩).lower hw)

local notation "sn" => (s.orbit.linSnap (Feed.ofForce f) (rider s u))

lemma snap {r} (hr : r ∈ Icc 0 t) {z} (hz : z ∈ s.orbit.slice r) :
    (sn r).ofReal.pair z = pair u (X.cons r z) := by
  have ht : X.cons r z 0 ∈ Icc 0 t := by simpa using hr
  change pair (s.orbit.linTail (.ofForce f) (rider s u)) (X.cons r z) = _
  rw [pair, a.tail ht, a.tail_pd ⟨hz, ht⟩]; rfl

lemma snap_slots (r) : (sn r).ofReal.slots = 0 := by
  change Desk.ofReal 0 = _
  ext <;> exact Complex.ofReal_zero

lemma snap_start : Snap.Agree (s.orbit.slice 0) (sn 0).ofReal v.decode := by
  refine ⟨(a.snap_slots _).trans a.start_dark.1.symm, fun z hz => ?_⟩
  rw [a.snap (left_mem_Icc.mpr a.pos.le) hz]
  exact a.start _ (by rwa [slice_eq] at hz)

lemma snap_dark {r} (hr : r ∈ Icc 0 t) :
    Snap.Agree (l.face h r) (sn r).ofReal 0 :=
  ⟨a.snap_slots _, fun _ hz => (a.snap hr (l.face_slice hz)).trans (a.vanishes_pair hz hr)⟩

end Dark

open Kernel

lemma dark (hv : v.Has (work c)) (hr : v.Real) (hs : Snap.Agree (l.face h 0) v.decode 0)
    (hf : Retarded c f) (hh : 0 ≤ h) (ht : t ∈ Ioc 0 s.L)
    (hz : EqOn f 0 (l.region h t)) :
    ∃ u, Dark l v f u h t := by
  obtain ⟨_, hb⟩ := hf.bounded
  have ha : COn (mid c) f univ := fun _ _ => CAt.lower
    (show CAt (c.r + 1000 : ℕ) f _ from hb.reg.contDiffAt)
    (by exact_mod_cast (show mid c ≤ c.r + 1000 by unfold mid; omega))
  obtain ⟨u, hu⟩ := l.frozen hv hr ha
  exact ⟨u, hu, hs, hz,
    continuous_iff_continuousAt.mpr (fun _ => (ha _ trivial).continuousAt), hh, ht.1, ht.2⟩

lemma lit_shift (m : ℤ) :
    x + X.cons (m*s.L) 0 ∈ l.lit h ↔ x ∈ l.lit (h * Real.exp (l.rate * (m*s.L))) := by
  simp only [lit, mem_ofPred, rad, X.tail_add, X.tail_cons, add_zero, Pi.add_apply, X.cons_zero]
  rw [l.per.int_mul m x, mul_add, Real.exp_add, mul_comm (Real.exp (l.rate * x 0)),
    ← mul_assoc]

lemma face_shift (m : ℤ) :
    l.face h (t + m*s.L) = l.face (h * Real.exp (l.rate * (m*s.L))) t := by
  ext z
  simp only [face, mem_ofPred]
  have eq : X.cons (t + m*s.L) z = X.cons t z + X.cons (m*s.L) 0 := by
    ext i; cases i using Fin.cases <;> simp
  rw [eq]
  erw [l.charts.phi_shift m]
  exact l.lit_shift m

/-! ## Extinction -/

local notation "M" => (s.orbit.mono (work c))
local notation "Sp" => (Space c (work c))

structure Shaded (l : Lamp s) (h : ℝ) (y : Sp) : Prop where
  pos : 0 < h
  real : y.val.Real
  dark : Snap.Agree (l.face h 0) y.val.decode 0

/-- One step via the constructed dark Run. -/
lemma advance {y} (hy : l.Shaded h y) :
    l.Shaded (h * Real.exp (l.rate * s.L)) (M y) := by
  obtain ⟨u, a⟩ := l.dark y.2 hy.real hy.dark Retarded.zero hy.pos.le
    ⟨l.good.pos, le_rfl⟩ (fun _ _ => rfl)
  have hd := l.good.host.holds work_working (l.good.host.window false) l.good.pos
    (.zero) y.2 a.lin a.snap_start (right_mem_Icc.mpr l.good.pos.le)
  have hp : s.orbit.propR false 0 s.orbit.L 0 y.val = (M y).val := by
    have hz : (0 : Feed ℝ).ofReal = 0 := by ext <;> exact Complex.ofReal_zero
    rw [Play.propR, hz, l.good.host.mono_val work_working]; rfl
  rw [hp] at hd
  refine ⟨mul_pos hy.pos (Real.exp_pos _), hd.real l.good.host.stage five_work, ?_⟩
  have e := l.face_shift (h := h) (t := 0) 1
  norm_num at e; rw [← e]
  exact (hd.agree.symm.mono l.face_slice).trans (a.snap_dark ⟨l.good.pos.le, le_rfl⟩)

lemma phi_open_ball {z : X 3} :
    rad (s.orbit.phi (X.cons t z)) < 1 ↔ z ∈ interior ball' := by
  have e : (l.charts.homeo) ⁻¹' tube' = tube' := Set.ext fun _ =>
    l.charts.phi_tube (by norm_num)
  have he := l.charts.homeo.preimage_interior tube'
  rw [e, tube_interior] at he
  rw [ball_interior]
  simpa using! Set.ext_iff.mp he (X.cons t z)

def glow (z : X 3) := l.f (s.orbit.phi (X.cons 0 z))

lemma glow_reg {z} (hz : z ∈ ball') : CAt 1 l.glow z := by
  have h1 := (one_W (c := c)).trans le_mid
  exact (l.reg ((l.charts.phi_tube (by norm_num)).mpr (tube_mem_cons.mpr hz))).comp z
    (f := s.orbit.phi ∘ X.cons 0)
    (((l.charts.phi_reg _).lower h1).comp z (by fun_prop))

lemma high : ∀ᶠ h in atTop, ball' ⊆ closure (l.face h 0) := by
  obtain ⟨C, hc⟩ := (ball_compact 1).bddAbove_image (f := fun z => l.f (s.orbit.phi (X.cons 0 z)))
    (fun _ hz => (l.glow_reg hz).continuousAt.continuousWithinAt)
  filter_upwards [eventually_ge_atTop C] with h hh
  have sub : interior ball' ⊆ l.face h 0 := by
    intro z hz
    have hb : l.f (s.orbit.phi (X.cons 0 z)) ≤ h :=
      (hc ⟨z, interior_subset hz, rfl⟩).trans hh
    refine ⟨l.phi_open_ball.mpr hz, ?_⟩
    simpa using (sub_lt_self _ (by norm_num : (0 : ℝ) < 0.25)).trans_le hb
  have hi : MapsTo X.tail (interior tube') (interior ball') := by
    rw [tube_interior, ball_interior]; exact fun _ hx => hx
  intro z hz
  apply closure_mono sub
  simpa using hi.closure (by fun_prop)
    (tube_thick zero_lt_one (a := X.cons 0 z) (tube_mem_cons.mpr hz))

omit l in
lemma pair_cont (y : Sp) : Continuous y.val.decode.pair := by
  have h : y.val.decode.HasC univ (work c) := Snap.hasC_iff.mpr ⟨_, y.2, .refl ..⟩
  obtain ⟨f, hf, he⟩ := Snap.reg_of_hasC (m := 0) h (by unfold work; omega)
  rw [show y.val.decode.pair = f from funext fun _ => he trivial]
  exact continuous_iff_continuousAt.mpr fun _ => (hf _ trivial).continuousAt

omit l in
lemma mono_zero_of_agree {q : Play c} (hq : q.Host) (y : Sp)
    (hy : Snap.Agree (q.slice 0) y.val.decode 0) :
    q.mono (work c) y = 0 := by
  rw [← (q.mono (work c)).map_zero]
  apply HScale.Space.ext
  rw [hq.mono_val work_working, hq.mono_val work_working]
  have ht : 0 ≤ q.L := by exact hq.stage.pos.le
  have he (y : Sp) : q.mon y.val = q.mon (q.project 0 y.val) :=
    (hq.prop_project work_working (hq.window false) ht .zero y.2).symm
  have e : q.project 0 y.val = q.project 0 (0 : Sp).val :=
    (hq.stage.project_eq_iff five_work y.2 (0 : Sp).property).mpr (by
      change Snap.Agree _ _ (Aug.State.decode 0)
      rwa [Aug.State.decode_zero])
  rw [he y, he 0, e]

lemma extinct {y} (hy : l.Shaded h y) : outerProj M 1 y = 0 := by
  let r := Real.exp (l.rate * s.L)
  have hr := Real.one_lt_exp_iff.mpr (mul_pos l.cert.pos l.good.pos)
  have sh (n : ℕ) : l.Shaded (h * r^n) ((M ^ n) y) := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, pow_succ']
      exact l.advance ih
  apply ((l.good.host.mono_quasi work_working).outerProj_eq_zero_iff _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_const_nhds.congr'
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hy.pos
  filter_upwards [ht.eventually l.high] with n hn
  symm
  rw [pow_succ']
  apply mono_zero_of_agree l.good.host
  rw [slice_eq]
  exact ⟨(sh n).dark.1, ((sh n).dark.2.closure (pair_cont _) continuous_zero).mono hn⟩

def Blind (L : Set (X 3)) (y : Sp) : Prop := Snap.Agree L y.val.decode 0

omit l in
lemma Blind.smul {L y} (hy : Blind (c := c) L y) (z : ℂ) : Blind L (z • y) := by
  rw [Blind, HScale.Space.val_smul, Aug.State.decode_smul five_work y.2]
  simpa using Snap.Agree.smul z hy

lemma outer_buffer {y : Sp} (hy : Blind (l.face h 0) y) (hh : 0 < h) :
    outerProj M 1 y = 0 := by
  let R := (level c).reality (work c)
  have e (x : Sp) (hx : Blind (l.face h 0) x) : outerProj M 1 (R.re x).val = 0 := by
    have hrc : Blind (l.face h 0) (R.conj x) := by
      change Snap.Agree _ x.val.bar.decode 0
      rw [Aug.State.decode_bar five_work x.2]
      convert Snap.Agree.map _ hx using 1
      ext <;> exact (map_zero _).symm
    have hb : Blind (l.face h 0) (x + R.conj x) := by
      rw [Blind, HScale.Space.val_add, Aug.State.decode_add five_work x.2 (R.conj x).property]
      simpa using Snap.Agree.add hx hrc
    apply l.extinct (h := h)
    exact ⟨hh, RealSpace.real (R.re x), hb.smul (Complex.ofReal ((2 : ℝ)⁻¹))⟩
  rw [← R.re_add_I_im y, map_add, map_smul, e y hy]
  have him : outerProj M 1 (R.im y).val = 0 := e _ (hy.smul _)
  rw [him, smul_zero, add_zero]

/-! ## Retarded exterior source -/

structure Black (l : Lamp s) (x : Run c ℝ) (t : ℝ) : Prop where
  snap : Snap.Agree (l.face 0 t) (s.orbit.linSnap 0 x t).ofReal 0
  g (y : X 4) : y 0 = t → gap' y ≤ 0 → x.g y = 0

lemma black_lid {x : Run c ℝ} (hf : Retarded c f)
    (ht : t ∈ Ioc 0 s.L) (hz : EqOn f 0 (l.region 0 t))
    (hx : s.orbit.Lin (Icc 0 t) (.ofForce f) x)
    (hh : (s.orbit.linSnap 0 x 0).Has (s.orbit.slice 0) (work c))
    (hd : Black l x 0) :
    Black l x t := by
  have hp := l.good.host
  have hv := hp.stage.holds_encode five_work hh
  obtain ⟨u, a⟩ := l.dark hv.has (hv.real hp.stage five_work)
    ((hv.agree.symm.mono l.face_slice).trans hd.snap) hf le_rfl ht hz
  have he := hp.unique ht.1 ⟨by rw [zero_add]; exact ht.2, fun _ => rfl⟩
    Source.Valid.zero hx a.lin (Snap.agree_real.mp (hv.agree.trans a.snap_start.symm))
  have hm := right_mem_Icc.mpr ht.1.le
  constructor
  · have eq := hp.linSnap_congr (u := Feed.ofForce f) ht.1 Source.Valid.zero
      (v := Feed.ofForce f) rfl rfl hx.reg a.lin.reg he hm
    exact ((Snap.agree_real.mpr eq).mono l.face_slice).trans (a.snap_dark hm)
  intro y hy hg
  have hd := l.gap_closed (h := 0) le_rfl (show y 0 ∈ Icc 0 t from hy ▸ hm) hg
  have mem : y ∈ s.orbit.lab (Icc 0 t) := by rw [l.good.lab]; exact l.closed_sub hd
  exact (he.g mem).trans (a.vanishes hd)

lemma gap_shift (m : ℤ) : gap' (x + X.cons (m*s.L) 0) = gap' x := by
  rw [gap, gap, (l.good.geo.horPeriodic .inner).int_mul m x]
  simp [rad, X.tail_add]

lemma snap_shift (m : ℤ) (x : Run c ℝ) :
    s.orbit.linSnap 0 (x.shift (m*s.L)) t = s.orbit.linSnap 0 x (t + m*s.L) :=
  l.good.host.linSnap_shift m 0 x _

lemma black_shift (m : ℤ) {x : Run c ℝ} :
    Black l (x.shift (m*s.L)) t ↔ Black l x (t + m*s.L) := by
  have eq : l.face 0 t = l.face 0 (t + m*s.L) := by rw [l.face_shift, zero_mul]
  constructor
  · intro hm
    refine ⟨by rw [← eq, ← l.snap_shift m]; exact hm.snap, ?_⟩
    intro y hy hg
    let z := y - X.cons (m*s.L) 0
    have he : z + X.cons (m*s.L) 0 = y := sub_add_cancel _ _
    rw [← he]
    exact hm.g z (by simp [z, hy]) (by rw [← l.gap_shift m, he]; exact hg)
  · intro hm
    exact ⟨by rw [eq, l.snap_shift]; exact hm.snap,
      fun y hy hg => hm.g (y + X.cons _ _) (by simp [hy]) (by rwa [l.gap_shift])⟩

lemma black_first (hf : Retarded c f) (hs : During (Ici t) f) :
    Black l (s.orbit.ret f) t := by
  have hp := l.good.host
  have hr := hp.dynamics.ret hf
  have he := hp.dynamics.ret_start hf hs
  constructor
  · have ht := sub_lt_self t zero_lt_one
    have eq := hp.linSnap_congr (u := 0) (v := 0) ht Source.Valid.zero rfl rfl
      (hr.lin.mono (subset_univ _)).reg (Play.LinWith.zero hp false _).reg
      (he.mono Icc_subset_Iic_self) (right_mem_Icc.mpr ht.le)
    have zz : (0 : Snap c ℝ).ofReal = 0 := by ext <;> exact Complex.ofReal_zero
    rw [← zz]
    exact (Snap.agree_real.mpr (eq.trans (hp.linSnap_zero t))).mono l.face_slice
  · intro y hy hg
    have hy' : y ∈ s.orbit.lab (Iic t) := by
      rw [l.good.lab]
      exact ⟨tube_mem.mpr (l.rad_lt hg).le, hy.le⟩
    exact he.g hy'

/-- Retarded solution through a lid. Iterate `black_lid` on period translates
starting in the remote past (`black_first`); take one final, possibly short step
to hit the lid. -/
lemma black (hf : Retarded c f)
    (hs : ∀ x, x 0 ≤ t → gap' x < 0 → f x = 0) :
    Black l (s.orbit.ret f) t := by
  have hp := l.good.host
  have hr := hp.dynamics.ret hf
  have step (i : ℤ) (r : ℝ) (hl : r ∈ Ioc 0 s.L) (ht : r + i*s.L ≤ t)
      (h : Black l (s.orbit.ret f) (i*s.L)) :
      Black l (s.orbit.ret f) (r + i*s.L) := by
    refine (l.black_shift i).mp (l.black_lid (hf.shift (i*s.L)) hl ?_ ?_ ?_ ?_)
    · intro y hy
      apply hs (y + X.cons (i*s.L) 0)
      · simpa using (add_le_add_left hy.1.2 _).trans ht
      · rw [l.gap_shift]; exact l.lit_zero.mp hy.2
    · exact hr.lin.shift hp i (fun _ _ => trivial)
    · rw [l.snap_shift, slice_eq, ← slice_eq s (0+i*s.L)]
      exact hr.has _
    · rw [l.black_shift, zero_add]; exact h
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ioc l.good.pos t 0
  rw [zero_add, zsmul_eq_mul] at hm
  have ht := (sub_pos.mp hm.1).le
  obtain ⟨a, ha⟩ := hf.start
  obtain ⟨k, hk⟩ := exists_int_lt (min a (m*s.L) / s.L)
  rw [lt_div_iff₀ l.good.pos, lt_min_iff, mul_lt_mul_iff_left₀ l.good.pos] at hk
  have ind (i : ℤ) (hi : k ≤ i) (him : i ≤ m) :
      Black l (s.orbit.ret f) (i*s.L) := by
    induction i, hi using Int.leInduction with
    | base => exact l.black_first hf (ha.mono (Ici_subset_Ici.mpr hk.1.le))
    | succ i hi ih =>
      have he : ((i+1 : ℤ) : ℝ)*s.L = s.L + i*s.L := by push_cast; ring
      rw [he]
      apply step i _ ⟨l.good.pos, le_rfl⟩ _ (ih (by omega))
      rw [← he]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast him) l.good.pos.le).trans ht
  rw [← sub_add_cancel t (m*s.L)]
  exact step _ _ hm (sub_add_cancel _ _).le (ind m (by exact_mod_cast hk.2.le) le_rfl)

lemma Black.slots {x : Run c ℝ} (hb : Black l x t) : x.slots t = 0 := by
  have hz : (0 : Snap c ℝ).ofReal = 0 := by ext <;> exact Complex.ofReal_zero
  have hs := hb.snap
  rw [← hz] at hs
  exact (Snap.agree_real.mp hs).1

end Lamp
end

/-!
## Density argument to remove the buffer

For each point in the closed ball, take an inward direction (only important
at horizon level). After localization near the point by a smooth
multiplier, the data can be nudged slightly outward to achieve a positive
buffer; these translations converge strongly, so the unstable projection of
localized data is zero. Finally we peel away such localized pieces by
compact induction.
-/

open Set _root_.Filter
open scoped Topology

open Cyl Wave Torus Aug

variable {c : Source.Config}

local notation "Sp" => (Space c (work c))

namespace Lamp

variable [c.Ready] {s : Station c}

def mask {f} (hf : Test (d := 3) f) (y : Sp) : Sp :=
  ⟨chop true f y.val, (chop_op_test true c _ hf).choose_spec.has y.property⟩

omit [c.Ready] in
lemma mask_pair {f} (hf : Test (d := 3) f) (y : Sp) (z) :
    (mask hf y).val.decode.pair z = f z • y.val.decode.pair z :=
  chop_pair_test true hf five_work y.property z

/-! ## Inward translations on patches -/

variable (l : Lamp s) {z : X 3}

lemma face_glow {h} :
    z ∈ l.face h 0 ↔ z ∈ interior (ball 1) ∧ l.glow z - 0.25 < h := by
  simp [face, lit, glow, l.phi_open_ball]

lemma downhill (hz : z ∈ ball 1) (he : l.glow z = 0.25) :
    z ∈ interior (ball 1) ∧ ∃ v, fderiv ℝ l.glow z v = -2 := by
  let x := s.orbit.phi (X.cons 0 z)
  have hx : x ∈ Cyl.tube 1 :=
    (l.charts.phi_tube (by norm_num)).mpr (tube_mem_cons.mpr hz)
  have hg := (l.cert.eq x (mem_univ _) hx).mp he
  refine ⟨l.phi_open_ball.mp (l.rad_lt hg.le), ?_⟩
  let line' (t : ℝ) := x + t • radial x
  let g t := X.tail (s.orbit.psi (line' t))
  have hd : DifferentiableAt ℝ g 0 :=
    (X.tailL 3).differentiableAt.comp _
      (((l.charts.psi_reg _).diff (le_trans (by norm_num) (c.two_W.trans le_mid))).comp _
        (hasDerivAt_affine ..).differentiableAt)
  have h0 : g 0 = z := by simp [g, line', x, l.charts.psi_phi]
  have a := ((l.glow_reg hz).diff le_rfl).along_path hd.hasDerivAt h0
  have cge : (fun s => l.glow (g s)) = fun t => l.f (line' t) := by
    funext t
    have htime : s.orbit.psi (line' t) 0 = 0 := by simp [line', radial, x]
    have hu : X.cons 0 (g t) = s.orbit.psi (line' t) := by
      simpa only [htime] using X.cons_tail (s.orbit.psi (line' t))
    rw [glow, hu, l.charts.phi_psi]
  rw [cge] at a
  have b := l.cert.pos.trans_le (l.cert.slope _ (mem_univ _) hx hg.ge)
  refine ⟨(-2 / fderiv ℝ l.f x (radial x)) • deriv g 0, ?_⟩
  rw [map_smul, a.unique (l.f_line hx _), smul_eq_mul, div_mul_cancel₀ _ b.ne']

/-- A uniform inward nudge near z. In the hard case (z at horizon level),
moving by t v reduces `glow` by at least t. -/
lemma nudge (hz : z ∈ ball 1) :
    ∃ v : X 3, ∀ᶠ p in 𝓝 ((0 : ℝ), z), 0 < p.1 →
      p.2 - p.1 • v ∈ l.face p.1 0 → p.2 ∈ l.face 0 0 := by
  let T := 𝓝 ((0 : ℝ), z)
  have h1 : Tendsto Prod.fst T (𝓝 0) := continuous_fst.tendsto _
  have h2 : Tendsto Prod.snd T (𝓝 z) := continuous_snd.tendsto _
  have h3 := ((l.glow_reg hz).continuousAt.tendsto.comp h2).sub_const 0.25
  simp_rw [l.face_glow]
  rcases lt_trichotomy (l.glow z) 0.25 with h | h | h
  · use 0; simp only [smul_zero, sub_zero]
    filter_upwards [h3.eventually (gt_mem_nhds (sub_neg.mpr h))] with p hp _ e
    exact ⟨e.1, hp⟩
  · obtain ⟨hi, v, hv⟩ := l.downhill hz h
    use v
    have hs := ((l.glow_reg hz).hasStrictFDerivAt (by norm_num)).isLittleO.bound
      (show 0 < (‖v‖+1)⁻¹ by positivity)
    have ht : Tendsto (fun p => (p.2, p.2 - p.1 • v)) T (𝓝 (z, z)) :=
      h2.prodMk_nhds (by simpa using h2.sub (h1.smul_const v))
    filter_upwards [ht.eventually hs, h2.eventually (isOpen_interior.mem_nhds hi)] with p hp hi hp₁ e
    refine ⟨hi, ?_⟩
    rw [sub_sub_cancel, map_smul, hv, smul_eq_mul, norm_smul, Real.norm_of_nonneg hp₁.le] at hp
    have b : _ ≤ p.1 := le_trans (le_trans (le_abs_self _) hp) (by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith only [hp₁])
    linarith only [b, e.2]
  · use 0; simp only [smul_zero, sub_zero]
    filter_upwards [h1.eventually_lt h3 (sub_pos.mpr h)] with p hp _ e
    exact False.elim ((not_lt_of_ge hp.le) e.2)

local notation "Pr" => (outerProj (s.orbit.mono (work c)) 1)

lemma cut_mask (hz : z ∈ ball 1) :
    ∃ f, ∃ hf : Test (d := 3) f, (∀ᶠ x in 𝓝 z, f x = 1) ∧
      ∀ y : Sp, Blind (l.face 0 0) y → Pr (mask hf y) = 0 := by
  have hπ := Real.two_le_pi
  obtain ⟨v, hv⟩ := l.nudge hz
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.mp hv
  have hic : z ∈ interior (cube 3) := by
    rw [interior_cube, Metric.mem_ball, dist_zero_right]
    exact ((norm_le_len z).trans hz).trans_lt (by linarith only [hπ])
  obtain ⟨f, hf, hsub, hone⟩ := exists_test_one (interior_subset_cell (V ∩ cube 3)
    (mem_interior_iff_mem_nhds.mpr (inter_mem hV (mem_interior_iff_mem_nhds.mp hic))))
  refine ⟨f, hf, hone, ?_⟩
  intro y hy
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).smul_const v
  apply tendsto_nhds_unique_of_eventuallyEq
    (((Pr).continuous.tendsto _).comp ((shiftSpace_lim (mask hf y)).comp ht)) tendsto_const_nhds
  filter_upwards [ht.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : X 3)‖ < 1)),
    mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with t ht htU ht0
  change ‖t • v‖ < 1 at ht
  refine l.outer_buffer (y := shiftSpace (t • v) (mask hf y)) ⟨hy.1, ?_⟩ ht0
  intro x hx
  change (shiftData _ _).decode.pair _ = 0
  rw [shiftData_pair, mask_pair]
  by_cases e : f (x+t • v) = 0
  · rw [e, zero_smul]
  have hc : x + t • v ∈ cube 3 :=
    mem_cube_of_lt ((norm_add_le ..).trans_lt <| by
      have hn : ‖x‖ ≤ 1 := (norm_le_len _).trans (l.face_ball hx)
      linarith only [ht, hn, hπ])
  have hxV : x + t • v ∈ V := by
    have hi : x + t • v ∈ interior (V ∩ cube 3) := by
      rw [←cell_inter_cube inter_subset_right]
      exact ⟨hsub (subset_tsupport f e), hc⟩
    exact (interior_subset hi).1
  have hd := h (a := (t, x+t • v)) ⟨htU, hxV⟩ ht0 (by simpa using hx)
  rw [hy.2 hd]
  exact smul_zero _

/-- Enlarge the blind set without changing the projection. -/
def Trim (d : Set (X 3)) : Prop :=
  ∀ A, l.face 0 0 ⊆ A → ∀ y : Sp, Blind A y → ∃ w, Blind (A ∪ d) w ∧ Pr w = Pr y

lemma trim : l.Trim (ball 1) := by
  refine (ball_compact 1).induction_on ?_ ?_ ?_ ?_
  · intro A _ y h
    exact ⟨y, by rwa [union_empty], rfl⟩
  · intro _ _ hsub ht A h y hy
    obtain ⟨w, hw, e⟩ := ht A h y hy
    exact ⟨w, Snap.Agree.mono hw (union_subset_union_right _ hsub), e⟩
  · intro _ _ h₁ h₂ A h y hy
    obtain ⟨w, hw, e⟩ := h₁ A h y hy
    obtain ⟨w', hw', e'⟩ := h₂ _ (h.trans subset_union_left) w hw
    exact ⟨w', (union_assoc ..) ▸ hw', e'.trans e⟩
  intro z hz
  obtain ⟨f, hf, hone, h⟩ := l.cut_mask hz
  refine ⟨{x | f x = 1}, mem_nhdsWithin_of_mem_nhds hone, ?_⟩
  intro A hA y hy
  refine ⟨y - mask hf y, ?_, by rw [map_sub, h y (Snap.Agree.mono hy hA), sub_zero]⟩
  change Snap.Agree _ (Aug.State.decode (y.val - _)) _
  rw [Aug.State.decode_sub five_work y.property (mask hf y).property]
  refine ⟨sub_self y.val.slots, ?_⟩
  intro x hx
  change y.val.decode.pair x - (mask hf y).val.decode.pair x = 0
  rw [mask_pair]
  rcases hx with ha|hf'
  · rw [show y.val.decode.pair x = 0 from hy.2 ha, smul_zero, sub_self]
  · rw [show f x = 1 from hf', one_smul, sub_self]

theorem outer_zero {y} (hy : Blind (l.face 0 0) y) : Pr y = 0 := by
  obtain ⟨w, hw, e⟩ := l.trim _ (Subset.refl _) y hy
  rw [← e]
  exact l.outer_buffer (Snap.Agree.mono hw (l.face_ball.trans subset_union_right)) zero_lt_one

end Lamp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.H1
