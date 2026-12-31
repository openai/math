module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Second
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Korn
public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Faint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Periodic modes and quadratic obstruction (B)

Here the action on the spectral subspace is identity.
Measure second-order solvability by the square. In particular the
compatibility argument at low regularity handles quadratic vacuum
corrections without assuming they decompose cleanly into second-order
gauge plus a smooth part. We obtain normal form at the station and
powered stations.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.East

variable {d : ℕ} {P β : ℝ}
local notation "U" => Ground G

/-!
## Return identity and the if direction at second order

If the quadric vanishes (kick projection), then the canonical
representative extends. Lift the second-order forced wave equation,
then use the Ward identities and gauge stability to turn this into a
vacuum jet. Also, canonical modes are disjoint from pure gauge.
-/

namespace Station

variable (p : Station d P β)

structure Neutral : Prop where
  rate : β < 0
  action : p.action = 1

abbrev cell := East.cell p.s p.u

abbrev Q := p.cell.square p.γ P β p.R

theorem aux_neg (a) : (p.y a).rate ≤ 0 :=
  (mul_neg_of_neg_of_pos p.frame.neg p.pos).le

variable {c : Ground X} {j : ℕ}

private theorem twist_one (hc : Cycle P outside j c) :
    Twist P 1 j (LinearMap.toSpanSingleton ℝ _ c) :=
  ⟨fun z => (hc.smul z).toSupported, fun z => periodic_iff.mp (hc.smul z).periodic⟩

variable [ClipAPI] [PanelAPI] [LabelAPI] [RunAPI] [Green.Dichotomy] [StateAPI]

theorem packet : Square.WeakPacket p.γ P β p.cell p.k p.R :=
  ⟨p.frame.firm, p.base, p.split, p.frame.reads⟩

section
variable [Square.API]

theorem square_eq (x) :
    p.Q x x = p.x.get p.R (p.x.kick (p.sourceF (p.H x))) := by
  rw [p.packet.formulas.square, p.packet.formulas.recoil]
  rfl

theorem formula [Taylor.API] (x y) :
    p.Q x y = p.x.get p.R (p.x.kick
      ((-(1/2) : ℝ) • p.scene.d2F p.u (p.H x) (p.H y))) := by
  have h : p.sys.d2eval p.scene p.u (p.H x) (p.H y) =
      p.scene.d2F p.u (p.H x) (p.H y) :=
    funext fun _ => funext fun _ => (Taylor.API.clip_eq (s := p.scene) (u := p.u)
      (fun _ _ => p.frame.ready _ _ trivial) _ _ (p.frame.ready _ _ trivial)).1
  rw [p.packet.formulas.square, p.packet.formulas.recoil, ← h, ← neg_div]
  rfl

end

section
variable [RegAPI]

theorem kill_cycle [Micro.ParaPhysAPI] (a)
    (hc : Cycle P outside 40 c) (he : (p.y a).m.op c = 0) :
    c = 0 := by
  suffices (1:ℝ) • c = 0 by rwa [one_smul] at this
  exact p.vanish a (p.aux_neg _) Return.grows_one (twist_one hc)
    (fun _ => by rw [LinearMap.toSpanSingleton_apply, map_smul, he, smul_zero]) 1

variable [Machine.ThermalAPI] [WardAPI]

theorem solve_cycle (hc : Cycle P outside 160 c) :
    ∃ w, Cycle P outside 128 w ∧ p.dC (pureGauge p.u w) = c := by
  obtain ⟨Y,tY,hY⟩ := p.solve_gauge (p.aux_neg _) Return.grows_one (twist_one hc)
  exact ⟨Y 1, ⟨tY.support 1, periodic_iff.mpr (tY.shift 1)⟩,
    (hY 1).trans (one_smul ℝ c)⟩

variable [Micro.ParaPhysAPI] [Taylor.API] [GeometryAPI]

theorem disjoint (x) {w} (hw : Cycle P outside 2 w) (he : p.H x = pureGauge p.u w) :
    x = 0 ∧ w = 0 := by
  have hy : Cycle P outside 40 w :=
    ⟨⟨(p.background.of_le p.lo).boot_gauge hw.regular
      (p.mode_support (j := 39) p.lo x).regular he, hw.per, hw.vanish⟩, hw.periodic⟩
  have h := (p.dC_pure_iff hw.regular).mp
    (show p.dC (pureGauge p.u w) = 0 from he ▸ p.mode_constraint x)
  have hw0 := p.kill_cycle .x hy (h.trans (map_zero _))
  have hz : pureGauge p.u 0 = 0 := by simpa using pureGauge_smul p.u 0 w
  exact ⟨p.injective (by rw [map_zero, he, hw0, hz]), hw0⟩

end

namespace Neutral

variable {p : Station d P β} (n : p.Neutral)
include n

theorem facts [Square.API] : Square.Neutral p.γ P β p.cell p.k p.R :=
  p.packet.neutral n.rate.le n.action

theorem rep {m} (hm : 0 < m) : (p.rep hm).Neutral :=
  ⟨n.rate, by rw [p.rep_action, n.action, one_pow]⟩

variable [Machine.ThermalAPI]

theorem cycle (hj : j+100 ≤ p.k) (x) : Cycle P outside j (p.H x) :=
  ⟨p.mode_support hj x,
    periodic_iff.mpr (by rw [p.shifts, p.auto, n.action]; rfl)⟩

variable [WardAPI] [GeometryAPI]
variable [Micro.ParaPhysAPI] [Taylor.API] [RegAPI]

theorem input (x) {k} (hk : Supported outside 5 k) : p.Input (p.H x) k :=
  ⟨n.cycle p.lo _, hk, p.mode_wave x, p.mode_constraint x⟩

theorem exists_shift [Square.API] (x) :
    ∃ k, Supported outside (p.k - 501) k ∧ advance P k = k + p.H (p.Q x x) ∧ JetOK p.u (p.H x) k := by
  obtain ⟨k,hk,hs⟩ := n.facts.shift x x
  have := p.frame.low
  have hyv : Supported outside (p.k - 501) k := by
    refine supported_of_global rfl (p.frame.firm.hub.shiny p.frame.firm.level) p.hot p.base.fit
      (by omega) ?_ ?_ hk
    · rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    · exact (p.wave.source (by omega) (n.cycle (by omega) x)).toSupported
  have hf : p.quadF (p.H x) k = 0 := sub_eq_zero.mpr
    ((p.dF_eq_op (hyv.regular.of_le (by omega))).trans (op_of_global rfl hk))
  obtain ⟨w,j⟩ := p.second (n.input x (hyv.of_le (by omega)))
  have hc : Cycle P outside 40 (p.quadC (p.H x) k) :=
    (p.gauge.cycle_shift p.lo (hyv.of_le (by omega))
      (n.cycle p.lo _).regular hs (p.mode_constraint _)).sub
      (p.gauge.source p.lo (n.cycle p.lo x))
  have h2 := hc.regular.of_le (by decide : 2 ≤ 40)
  have hec := p.kill_cycle .c hc ((p.aux_op .c h2).trans (w.propagate h2 hf))
  exact ⟨k, hyv, hs, j.mpr ((w.zero_iff hec).mp hf)⟩

theorem extends_mode [Square.API] {x} (hq : p.Q x x = 0) :
    ∃ k, Cycle P outside (p.k - 501) k ∧ JetOK p.u (p.H x) k := by
  obtain ⟨k,hk,hs,e⟩ := n.exists_shift x
  exact ⟨k, ⟨hk, periodic_iff.mpr (by rw [hs,hq,map_zero,add_zero])⟩, e⟩

end Neutral

end Station

/-!
## Gauge restoring rough variations via approximation

We use a low-regularity argument avoiding the need to formulate
either PDE inverse at low regularity. Suppose we have a (linear or
second-order) solution before gauge fixing. Approximate and gauge
fix entirely at high regularity. These high regularity fields have
*small* residuals (in low norms): we can see that geometrically from
the approximation error in the Einstein operator.

All this works with general inhomogeneous wave and gauge targets.
-/

namespace Station
open SmoothBranching.Extensions

variable (p : Station d P β)

variable {f k : U} {c : Ground X}

/-- Compatibility condition *before* restoring gauge for the forced pair. -/
def Compatible (f : U) (c : Ground X) (k : U) : Prop :=
  p.stress k = NE p.u f - p.scene.B p.u c

theorem compatible_vacuum (hk : dWeft .e p.u k = 0) : p.Compatible 0 0 k := by
  rw [Compatible, NE_zero, Scene.B_zero, sub_zero, p.stress_zero]; exact hk

section

variable [ClipAPI]

private theorem stress_sub {l : U} (hk : k.Class 2 univ) (hl : l.Class 2 univ) :
    p.stress (k - l) = p.stress k - p.stress l := by
  apply ext_field
  funext z
  change _ = (p.stress k).uncurry z - (p.stress l).uncurry z
  rw [p.uncurry_stress, p.uncurry_stress, p.uncurry_stress]
  exact dWeft_sub _ (cd p.background.regular 2 p.lo) (hk.at trivial) (hl.at trivial)

omit [ClipAPI] in
private theorem B_sub {a b : Ground X} (ha : a.Class 1 univ) (hb : b.Class 1 univ) :
    p.scene.B p.u (a - b) = p.scene.B p.u a - p.scene.B p.u b := by
  have hc := ha.sub hb
  have e : p.scene.B p.u (a - b + b) = p.scene.B p.u (a - b) + p.scene.B p.u b :=
    funext fun _ => funext fun _ => Scene.B_add (p.shape (k := 1) p.lo).smooth.setup
      ((hc.at trivial).differentiableAt (by decide)) ((hb.at trivial).differentiableAt (by decide))
      (fun _ _ _ => (hc.at trivial).continuousAt) (fun _ _ _ => (hb.at trivial).continuousAt)
  rw [sub_add_cancel] at e
  exact eq_sub_of_add_eq e.symm

variable [GeometryAPI]

theorem compatible_gauge {w} (hk : k.Class 2 univ) (hw : Supported outside 4 w)
    (h : p.Compatible f c k) : p.Compatible f c (k - pureGauge p.u w) := by
  have hw' := p.background.supported (k := 3) p.lo hw
  rw [Compatible, p.stress_sub hk (hw'.regular.of_le (by decide)),
    p.stress_zero.mpr (p.background.linVacuum p.lo hw), sub_zero]; exact h

variable [PanelAPI] [Taylor.API] [WardAPI]

theorem compatible_adjust {r} (hk : k.Class 2 univ) (hc : c.Class 1 univ)
    (h : p.Compatible f c k) (hr : Supported outside 3 r) :
    p.Compatible (f - p.dF r) (c - p.dC r) (k - r) := by
  rw [Compatible, p.stress_sub hk (hr.regular.of_le (by decide)), h,
    p.B_sub hc (p.gauge.support p.lo hr).regular,
    NE_sub, (p.first hr).eqn]
  abel

theorem compatible_jet {h} (i : p.Input h k) (hj : JetOK p.u h k) :
    p.Compatible (p.sourceF h) (p.sourceC h) k := by
  have e := (p.second i).2.mp hj
  have hk := i.second.of_le (by decide : 3 ≤ 5)
  rw [quadStress, quadF, quadC, NE_sub,
    p.B_sub (p.gauge.support p.lo hk).regular
      (p.gauge.source p.lo (i.total.of_le (by decide))).regular,
    (p.first hk).eqn] at e
  unfold Compatible
  linear_combination (norm := abel) e

private theorem difference {v : U} {w} (he : p.Compatible f c k)
    (hk : Supported outside 3 k) (hv : Supported outside 3 v)
    (hw : Supported outside 4 w)
    (hc : p.dC (v - pureGauge p.u w) = c) :
    NE p.u (p.dF (v - pureGauge p.u w) - f) = p.stress (v - k) := by
  have hw' := p.background.supported (k := 3) p.lo hw
  have h := hv.regular.of_le (by decide : 2 ≤ 3)
  rw [NE_sub, (p.first (hv.sub hw')).eqn, hc,
    p.stress_sub h (hk.regular.of_le (by decide)),
    p.stress_sub h (hw'.regular.of_le (by decide)),
    p.stress_zero.mpr (p.background.linVacuum p.lo hw), he]
  abel

end

section
variable {z : X} {v : ℕ → X → G} {v₀ : X → G} {n : ℕ∞ω}

private theorem pd_lim (h : TendsCAt (n+1) atTop v v₀ z) (a) :
    TendsCAt n atTop (fun i => pd a (v i)) (pd a v₀) z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const.tendsCAt

private theorem jet_lim (h : TendsCAt (n+1+1) atTop v v₀ z) :
    TendsCAt n atTop (fun i => WJ.j2 (v i)) (WJ.j2 v₀) z :=
  ((h.of_le (le_self_add.trans le_self_add)).prodMk
    (.pi fun a => (pd_lim h a).of_le le_self_add)).prodMk
    (.pi fun a => .pi fun b => pd_lim (pd_lim h b) a)

open scoped _root_.Matrix

private theorem mul_lim {M : X → Matrix SymIx SymIx ℝ}
    (h : TendsCAt n atTop v v₀ z) (hm : ContDiffAt ℝ n M z) :
    TendsCAt n atTop (fun i z => M z *ᵥ v i z) (fun z => M z *ᵥ v₀ z) z :=
  (hm.tendsCAt.prodMk h).post (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

end

variable [ClipAPI]

open Stabilization.Branching.EAlg.Reduced in
private theorem stress_lim {v : ℕ → U} {v₀ : U} {z}
    (h : TendsCAt 5 atTop (fun i => (v i).uncurry) v₀.uncurry z) :
    TendsCAt 3 atTop (fun i => (invNE p.u (p.stress (v i))).uncurry)
      (invNE p.u (p.stress v₀)).uncurry z := by
  have hu := cd p.background.regular 5 p.lo (z := z)
  have hg : TendsCAt 5 atTop (fun i => dGland .e p.u (v i)) (dGland .e p.u v₀) z := by
    unfold dGland
    exact (theta_cd (seam_cd .e) hu).exp.tendsCAt.smul (mul_lim h (lift_cd hu))
  have he : ContDiffAt ℝ 4 (ein 0) (WJ.j2 (gland .e p.u) z) :=
    ein_cd contDiffAt_const contDiffAt_id (gland_det _ (p.good z))
  have he' := (he.fderiv_right (m := 3) le_rfl).fun_comp z
    (WJ.j2_cd (gland_cd .e hu) le_rfl)
  have hw : TendsCAt 3 atTop (fun i => (p.stress (v i)).uncurry) (p.stress v₀).uncurry z := by
    simp only [p.uncurry_stress]
    unfold dWeft
    exact he'.tendsCAt.clm_apply (jet_lim hg)
  exact mul_lim hw ((normE_cd (cd p.background.regular 3 p.lo) (p.good z)).matrix_inv
    (p.good z).normE_det)

private theorem small {e v : ℕ → U} (he : ∀ i, Cycle P outside 3 (e i))
    (hv : TendsCOn 5 atTop (fun i => (v i).uncurry) 0 univ)
    (h : ∀ i, NE p.u (e i) = p.stress (v i)) :
    Faint (Iso 3 univ) atTop e := by
  refine iso_faint p.pos (fun i => (he i).regular) (fun i => (he i).periodic)
    (fun i => (he i).per) (fun z _ => ?_)
  have ht := p.stress_lim (v₀ := 0) (hv z trivial)
  have iz (f) : invNE p.u (NE p.u f) = f :=
    ext_field (funext fun _ => invNE_NE (p.good _) f)
  have hz : p.stress 0 = NE p.u 0 := by
    rw [NE_zero, p.stress_zero]
    exact funext fun _ => dWeft_zero ..
  simp only [← h, hz, iz] at ht
  exact ht

structure Trial (f k : U) where
  sol : ℕ → U
  gauge : ℕ → Ground X
  cycle i : Cycle P outside 100 (sol i)
  supp i : Cycle P outside 2 (gauge i)
  approx : TendsCOn 1 atTop
    (fun i => (sol i + pureGauge p.u (gauge i)).uncurry) k.uncurry univ
  faint : Faint (Iso 3 univ) atTop (fun i => p.dF (sol i) - f)

variable [PanelAPI] [Taylor.API] [WardAPI] [GeometryAPI]
variable [Micro.ParaPhysAPI] [RegAPI] [Green.Dichotomy] [StateAPI]
variable [RunAPI] [LabelAPI] [Machine.ThermalAPI]

theorem trials (hf : Cycle P outside 160 f) (hc : Cycle P outside 160 c)
    (hk : Cycle P outside 11 k) (he : p.Compatible f c k) :
    Nonempty (p.Trial f k) := by
  obtain ⟨_,hs⟩ := p.base.stencil
  obtain ⟨v,hv,ht⟩ := approximate (hs.inner 0) (n := 5) hk p.pos
  choose w hw ew using fun i => p.solve_cycle ((p.gauge.cycle p.lo (hv i 162)).sub hc)
  let l i := v i - pureGauge p.u (w i)
  have cw i := p.background.cycle (k := 127) p.lo (hw i)
  have cl i : Cycle P outside 100 (l i) :=
    (hv i _).sub ((cw i).of_le (by decide))
  have el i : p.dC (l i) = c :=
    (p.gauge.sub (hv i 2).regular ((cw i).regular.of_le (by decide))).trans
      (by rw [ew, sub_sub_cancel])
  refine ⟨l, w, cl, fun i => (hw i).of_le (by decide), ?_, ?_⟩
  · simp only [l, sub_add_cancel]
    intro z hz
    have ht' : TendsCAt 1 atTop (fun i => (v i - k).uncurry) 0 z :=
      (ht z hz).of_le (by decide)
    have ha : TendsCAt 1 atTop (fun i => (v i - k + k).uncurry) (0 + k.uncurry) z :=
      ht'.add (cd hk.regular 1 (by decide)).tendsCAt
    simpa only [sub_add_cancel, zero_add] using ha
  · exact p.small (fun i => (p.wave.cycle p.lo ((cl i).of_le (by decide))).sub
      (hf.of_le (by decide))) ht fun i =>
        p.difference he (hk.toSupported.of_le (by decide)) (hv i 3).toSupported
          ((hw i).toSupported.of_le (by decide)) (el i)

end Station

/-!
## Rough trials reduce to canonical finite-dimensional data

Gauge-fixed high trials already obey exact seam projection; the
residual tends to zero in the kick measured in low norm. Thus we get
the exact projected kick condition on the original rough jet.

In the linear mode case we need more: convergence modulo gauge
to canonical representatives. For the trials this holds modulo a
low-norm error by the faint period estimate; take limits using
closedness via the finite type (Korn) argument.
-/

namespace Station.Neutral

private theorem drift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : 0 < P) {k} {h : Ground E} (hh : Cycle P outside k h) :
    ∃ r, Supported outside k r ∧ advance P r = r + h := by
  refine ⟨fun t => (t/P) • h t, ⟨fun t _ x => ?_, fun t ht =>
    (hh.per t ht).const_smul _, fun t x hx => ?_⟩, ?_⟩
  · exact (((contDiff_apply ℝ ℝ 0).contDiffAt).div_const P).smul
      (hh.regular.at trivial)
  · rw [Pi.smul_apply, hh.vanish t hx, Pi.zero_apply, smul_zero]
  · funext t
    change ((t+P)/P) • h (t+P) = (t/P) • h t + h t
    rw [hh.periodic t, add_div, div_self hp.ne', add_smul, one_smul]

variable {p : Station d P β} (n : p.Neutral) {f k : U}

variable [ClipAPI] [PanelAPI] [Taylor.API] [RegAPI]

theorem weak (hf : Cycle P outside 160 f) (t : p.Trial f k) :
    Weak p.x atTop (fun i => p.dF (t.sol i) - f) :=
  weak_of rfl p.pos (fun i =>
    ((p.wave.cycle p.lo ((t.cycle i).of_le (by decide))).sub
      (hf.of_le (by decide))).toSupported) t.faint

variable [LabelAPI] [RunAPI] [Green.Dichotomy] [StateAPI] [Micro.ParaPhysAPI]

include n

omit [Taylor.API] in
theorem measure [Square.API] {y} (hk : Supported outside 40 k)
    (hs : advance P k = k + p.H y) :
    p.x.get p.R (p.x.kick (p.dF k)) = y :=
  n.facts.measure (hk.toGlobal rfl (by decide) (by norm_num)
    (p.dF_eq_op (hk.regular.of_le (by decide))).symm) hs

theorem projected [Square.API] (hf : Cycle P outside 160 f) (t : p.Trial f k) :
    p.x.get p.R (p.x.kick f) = 0 := by
  have h := tendsto_kick p.base p.split p.frame.reads (weak hf t)
  have hz i : p.x.get p.R (p.x.kick (p.dF (t.sol i))) = 0 :=
    n.measure ((t.cycle i).toSupported.of_le (by decide))
      (by rw [periodic_iff.mp (t.cycle i).periodic, map_zero, add_zero])
  simp only [map_sub, hz, zero_sub] at h
  exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)

variable [Machine.ThermalAPI]

theorem reduction (t : p.Trial 0 k) :
    ∃ a : ℕ → V d, TendsCOn 1 atTop
      (fun i => (p.H (a i) + pureGauge p.u (t.gauge i)).uncurry) k.uncurry univ := by
  let a i := p.x.get p.R ((t.sol i).pair 0)
  let v i := t.sol i - p.H (a i)
  have cv i : Cycle P outside 100 (v i) := (t.cycle i).sub (n.cycle p.lo _)
  have cv1 i := (cv i).of_le (by decide : 1 ≤ 100)
  have hz i : p.x.get p.R ((v i).pair 0) = 0 := by
    have h := (cv1 i).regular.pair_add (n.cycle p.lo (a i)).regular (mem_univ 0)
    rw [show v i + p.H (a i) = t.sol i from sub_add_cancel .., p.facts.mode_pair] at h
    rw [← sub_eq_iff_eq_add.mpr h, map_sub]
    exact sub_eq_zero.mpr (p.facts.frames.left (a i)).symm
  have hp i : (v i).pair p.x.P = (v i).pair 0 := by
    have h := pair_advance P (v i) 0
    rw [zero_add, periodic_iff.mp (cv i).periodic] at h
    exact h.symm
  have hu i : p.x.m.Sol p.x.c 32 p.x.slab (p.dF (t.sol i) - 0) (v i) := by
    apply (cv i).toSupported.toGlobal rfl (by decide) (by norm_num) _ _ _ p.pos
    rw [← p.dF_eq_op ((cv i).regular.of_le (by decide))]
    exact (p.wave.sub ((t.cycle i).regular.of_le (by decide)) (n.cycle p.lo _).regular).trans
      (by rw [p.mode_wave])
  have hr : p.x.rate < 0 := mul_neg_of_neg_of_pos n.rate p.pos
  have hl := faint_periodic p.base p.split p.frame.reads hr
    (weak Cycle.zero t) hu hp hz
  have ht := faint_tends (fun i => (cv1 i).regular)
    (faint_wave_iso (x := p.x) p.pos cv1 hl)
  refine ⟨a, fun z _ => ?_⟩
  have h : TendsCAt 1 atTop (fun i => (t.sol i + pureGauge p.u (t.gauge i) - v i).uncurry)
      (k.uncurry - 0) z := (t.approx z trivial).sub (ht z trivial)
  simpa only [v, (show ∀ b c d : U, b+c-(b-d) = d+c by intros; abel), sub_zero] using h

variable [WardAPI] [GeometryAPI]

theorem separate (x w) (hw : Supported outside 2 w) (he : p.H x = pureGauge p.u w) :
    x = 0 :=
  (p.disjoint x ((p.background.of_le p.lo).gauge_periodic outside_nonempty hw
    (by rw [← he]; exact (n.cycle (j := 1) p.lo x).periodic)) he).1

theorem repr_low (hk : Mode P outside p.u 11 k) :
    ∃ x w, Cycle P outside 2 w ∧ k = p.H x + pureGauge p.u w := by
  obtain ⟨t⟩ := p.trials Cycle.zero Cycle.zero hk.1
    (p.compatible_vacuum hk.2)
  obtain ⟨a,h⟩ := n.reduction t
  let H i := p.H (a i) + pureGauge p.u (t.gauge i)
  have b := p.background.of_le (k := 2) p.lo
  obtain ⟨x,w,hw,e,_⟩ := b.closed_repr outside_nonempty (H := H)
    (l := Ultrafilter.of atTop)
    (.of_forall fun _ => b) (fixed b.regular)
    (fun x => fixed (n.cycle p.lo x).regular) n.separate
    (fun z hz => (h z hz).filter_mono (Ultrafilter.of_le _))
    (f := a) (W := t.gauge) (.of_forall fun i => ⟨(t.supp i).toSupported, rfl⟩)
  refine ⟨x,w,b.gauge_periodic outside_nonempty hw ?_, e⟩
  rw [← add_sub_cancel_left (p.H x) (pureGauge _ _), ← e]
  exact hk.1.periodic.sub (n.cycle (j := 1) p.lo x).periodic

variable [Square.API]

theorem recover_square {x y v} (hk : Supported outside 11 k)
    (hj : JetOK p.u (p.H x) k) (hv : Cycle P outside 12 v)
    (hs : advance P k = k + (p.H y + pureGauge p.u v)) :
    p.Q x x = y := by
  obtain ⟨r,hr,hrs⟩ := drift p.pos (n.cycle (j := 162) p.lo y)
  obtain ⟨w,hw,hws⟩ := drift p.pos hv
  have hw' := p.background.supported (k := 11) p.lo hw
  have hl : Cycle P outside 11 (k - pureGauge p.u w - r) := by
    refine ⟨(hk.sub hw').sub (hr.of_le (by decide)), periodic_iff.mpr ?_⟩
    change advance P k - advance P (pureGauge p.u w) - advance P r = _
    rw [hs, hrs, advance_pureGauge p.frame.periodic, hws,
      pureGauge_add _ (hw.regular.of_le (by decide)) (hv.regular.of_le (by decide))]
    abel
  have hf := (p.wave.source (j := 160) p.lo (n.cycle p.lo x)).sub
    (p.wave.cycle_shift p.lo hr (n.cycle p.lo y).regular hrs (p.mode_wave _))
  have hc := p.gauge.source (j := 160) p.lo (n.cycle p.lo x)
  have hc' := hc.sub
    (p.gauge.cycle_shift p.lo hr (n.cycle p.lo y).regular hrs (p.mode_constraint _))
  have e := p.compatible_gauge (hk.regular.of_le (by decide)) (hw.of_le (by decide))
    (p.compatible_jet (n.input x (hk.of_le (by decide))) hj)
  obtain ⟨t⟩ := p.trials hf hc' hl
    (p.compatible_adjust ((hk.sub hw').regular.of_le (by decide))
      (hc.regular.of_le (by decide)) e (hr.of_le (by decide)))
  have h := n.projected hf t
  rw [map_sub, map_sub, n.measure (hr.of_le (by decide)) hrs] at h
  exact (p.square_eq x).trans (sub_eq_zero.mp h)

theorem necessary {x} (hk : Cycle P outside 11 k)
    (hj : JetOK p.u (p.H x) k) : p.Q x x = 0 := by
  have hz : pureGauge p.u 0 = 0 := by simpa using pureGauge_smul p.u 0 0
  exact n.recover_square hk.toSupported hj Cycle.zero
    (by rw [periodic_iff.mp hk.periodic, map_zero, hz, add_zero, add_zero])

end Station.Neutral

/-!
## Assembly of B

We obtain normal form at the station and powered stations with the
*same* canonical representatives and obstruction cone.
-/

section

variable [PanelAPI] [Green.Dichotomy] [StateAPI] [Machine.ThermalAPI]
variable [ClipAPI] [LabelAPI] [RunAPI]
variable [RegAPI] [Micro.ParaPhysAPI] [Taylor.API] [WardAPI] [GeometryAPI]

variable {p : Station d P β}

namespace Station.Neutral

variable (n : p.Neutral) {r : ℕ} (lo : 15 ≤ r) (hi : r+503 ≤ p.k)

include n lo hi

theorem repr {h} (hh : Mode P outside p.u r h) :
    ∃ x w, Cycle P outside (r+1) w ∧ h = p.H x + pureGauge p.u w := by
  obtain ⟨x,w,hw,e⟩ := n.repr_low ⟨hh.1.of_le (by omega), hh.2⟩
  exact ⟨x, w, ⟨⟨(p.background.of_le (by omega)).boot_gauge hw.regular
    (hh.1.sub (n.cycle (by omega) x)).regular (by rw [e, add_sub_cancel_left]),
      hw.per, hw.vanish⟩, hw.periodic⟩, e⟩

theorem mode (x) {w} (hw : Cycle P outside (r+1) w) :
    Mode P outside p.u r (p.H x + pureGauge p.u w) := by
  have c := n.cycle (j := r) (by omega) x
  have b := p.background.cycle (by omega) hw
  have vac := p.background.linVacuum p.lo (hw.toSupported.of_le (by omega))
  refine ⟨c.add b, funext fun z => ?_⟩
  rw [dWeft_add .e (cd p.background.regular 2 p.lo) (cd c.regular 2 (by omega))
    (cd b.regular 2 (by omega)), vac, p.mode_vacuum, Pi.zero_apply, add_zero]

variable [CovarianceAPI] [Square.API]

theorem extend (x) {w} (hw : Cycle P outside (r+1) w) :
    (∃ k, Cycle P outside r k ∧ JetOK p.u (p.H x + pureGauge p.u w) k) ↔ p.Q x x = 0 := by
  constructor
  · rintro ⟨k,hk,hj⟩
    have h := n.mode lo hi x hw
    obtain ⟨l,hl,e⟩ := (p.background.of_le p.lo).gauge_jet
      (by decide : 4 ≤ 11) (h.1.of_le (by omega))
      (hk.of_le (by omega)) hj ((hw.of_le (by omega)).neg)
    rw [pureGauge_neg, add_neg_cancel_right] at e
    exact n.necessary hl e
  · intro hq
    obtain ⟨k,hk,e⟩ := n.extends_mode hq
    exact (p.background.of_le (by omega)).gauge_jet (by omega) (n.cycle (by omega) x)
      (hk.of_le (by omega)) e hw

theorem normal {Q : V d →L[ℝ] V d →L[ℝ] V d}
    (hQ : ∀ x, p.Q x x = 0 ↔ Q x x = 0) :
    Normal P outside p.u Q p.H r where
  exists_repr := n.repr lo hi
  mode := n.mode lo hi
  extend x _ hw := (n.extend lo hi x hw).trans (hQ x)
  unique_repr {x y w v} hw hv he := by
    have h : p.H (x-y) = pureGauge p.u (v-w) := by
      rw [map_sub, pureGauge_sub _ (hv.regular.of_le (by omega)) (hw.regular.of_le (by omega)),
        sub_eq_sub_iff_add_eq_add, he, add_comm]
    obtain ⟨e,e'⟩ := p.disjoint _ ((hv.sub hw).of_le (by omega)) h
    exact ⟨sub_eq_zero.mp e, (sub_eq_zero.mp e').symm⟩

end Station.Neutral

variable [CovarianceAPI] [Square.API]

theorem Station.Neutral.property (n : p.Neutral)
    {top : ℝ} (lo : 15 ≤ top) (hi : top + 600 ≤ p.k) :
    Property P outside p.scene p.u (p.x.emb p.R) p.Q top := by
  refine ⟨lo, p.H, fun x => ?_, fun m hm r low high => ?_⟩
  · rw [← p.dF_eq, ← p.dC_eq]
    exact ⟨p.facts.mode_pair x, p.mode_wave x, p.mode_constraint x⟩
  have kr : r+503 ≤ p.k := by
    exact_mod_cast (by linarith : (r:ℝ) + 503 ≤ p.k)
  rw [← p.rep_mode hm]
  refine (n.rep hm).normal low kr (fun x => ?_)
  have h : (p.rep hm).Q = m • p.Q :=
    n.facts.reprise (n.rep hm).facts (p.rep_mode hm)
  rw [h, smul_apply, smul_apply, smul_eq_zero_iff_right (Nat.ne_of_gt hm)]

theorem makeAPI [BaseAPI] [Return.API] : API where
  spectral := spectral_of_frame
  property := by
    intro γ P k s u α β d R h hv hc hb hact top lo hi
    let p : Station d P β := ⟨_, _, _, _, _, _, h, hv, hc⟩
    have n : p.Neutral := ⟨hb,hact⟩
    exact ⟨p.Q, p.formula, n.property lo hi⟩
  intertwine h hv hc h' hv' hc' _ hn ht :=
    Station.transfer_rep (.ofFrame h hv hc) (.ofFrame h' hv' hc') hn ht

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Obstruction.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction
