module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Pad.Sharp.DifferenceEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpinPadding.PerturbedPassageLocality
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic

/-!
# Tools for pricing padding

Specialized to padding: speed $p=P q$. Relate both solvers
to the sharp passage analysis in padding normalization.
For the model runs we will also need to price masked sweeps.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set Filter HamiltonJacobi Packet
open scoped FastPack FastCache

variable [Scale]

/-!
## Running fast solver estimates on padding lanes

Here the normalization is by P (rather than p); we will have
p = P q.
-/

section
open ElasticDrive.Pad

lemma Pne : P ≠ 0 := (cpowN_pos _).ne'

def PadWind (u : Wind) := P⁻¹ • u.p = Q

namespace Slice

def run (z : Slice) : Run := (P⁻¹ • z.v.1, P⁻¹ • z.v.2, z.m)

variable (z : Slice)

lemma velocity : (P • z.run.u, P • z.run.v) = z.v :=
  Prod.ext (smul_inv_smul₀ Pne _) (smul_inv_smul₀ Pne _)

lemma along (f) : z.run.along f = P⁻¹ • HamiltonJacobi.along z.v f := by
  rw [← velocity, Sharp.Fast.along_P, inv_smul_smul₀ Pne]

lemma cont : Sharp.cont z.run = P⁻¹ • z.continuity := by
  change P⁻¹ • dt z.m + dz (z.m * (P⁻¹ • z.v.1)) + da (z.m * (P⁻¹ • z.v.2)) = _
  rw [mul_smul_comm, mul_smul_comm,
    LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower, ← smul_add, ← smul_add]
  rfl

lemma axial_vel : z.run.u = P⁻¹ • z.v.1 := rfl
lemma angular_vel : z.run.v = P⁻¹ • z.v.2 := rfl

lemma along_scale (f) : z.run.along (P⁻¹ • f) = (P⁻¹) ^ 2 • HamiltonJacobi.along z.v f := by
  rw [along, LinearMapClass.map_smul_of_tower, smul_smul, ← sq]

lemma rr : z.run.rr z.Y = (P⁻¹) ^ 2 • HamiltonJacobi.rr z.Y z.v := by
  rw [Run.rr, z.along z.Y, along_scale, smul_mul_assoc, smul_mul_assoc,
    angular_vel, smul_pow, smul_pow, ← smul_sub, ← smul_sub]
  rfl

variable {z}

lemma axial (hy : Near z.Y) : Sharp.axial z.Y z.run = (P⁻¹) ^ 2 • z.res.1 := by
  rw [Sharp.axial, axial_vel, along_scale, rr, smul_mul_assoc, ← smul_add,
    res, resid_eq hy (v := z.v) rfl]
  rfl

lemma angular (hy : Near z.Y) : Sharp.angular z.Y z.run = (P⁻¹) ^ 2 • z.res.2 := by
  rw [Sharp.angular, angular_vel, mul_smul_comm, along_scale, rr, smul_mul_assoc, ← smul_add,
    res, resid_eq hy (v := z.v) rfl]
  rfl

lemma motion (hy : Near z.Y) (hr : z.res = 0) (hc : z.continuity = 0) :
    z.run.Motion z.Y where
  axial := eq_neg_of_add_eq_zero_left (by rw [← Sharp.axial, axial hy, hr, Prod.fst_zero, smul_zero])
  angular := eq_neg_of_add_eq_zero_left (by
    rw [← Sharp.angular, angular hy, hr, Prod.snd_zero, smul_zero])
  cont := by rw [← Sharp.cont, cont, hc, smul_zero]

end Slice

variable {a : Seed} {u : Wind} {w : Width}

lemma disc_run {z : 𝓡 → Slice} (hz : Disc z) (hv : Disc (fun x => (z x).v)) :
    Disc (fun x => (z x).run) :=
  ((Disc.const _).smul (Disc.fst hv)).prodMk
    (((Disc.const _).smul (Disc.snd hv)).prodMk hz.snd.snd)

lemma PadWind.bound (hq : PadWind u) (hu : u.Fair) : Pale w Q 1 := by
  rw [← hq]
  exact (hu.p.widen.smul _).mono (by tfast)

lemma run_eq (hq : PadWind u) (hu : u.Fair) (a : Seed) (x : Vertex) :
    let r := (a.slice u x).run
    (r.u, r.v) = Q • a.v' u x.1 := by
  rw [Seed.v', ← hq, smul_assoc, hu.cancelV]
  rfl

lemma Paid.speed {c t m} (h : Paid a u w c t m)
    (hq : PadWind u) (hu : u.Fair) :
    let r := (a.state u c).run
    Pale w (r.u - Q * (1 + u.bias)) t ∧ Pale w r.v t := by
  let x := a.vertex u c
  have hp := (h.drift.mul (hq.bound hu)).mono (one_mul _).le
  rw [smul_sub, ← run_eq hq hu a x] at hp
  exact ⟨hp.1, by
    have := hp.2
    change Pale _ (_ - Q * 0) _ at this
    rwa [mul_zero, sub_zero] at this⟩

lemma Answers.v_silent {z R} (h : Answers a w R z) : Good w z.run.v := by
  have := h.v.2
  change Good _ (_ - 0) at this
  rw [sub_zero] at this
  exact this.smul _

abbrev padSlope := Real.exp (-0.235)

section

lemma PureRun.speed (h : PureRun a u) (hq : PadWind u) (hs : Drive a u padSlope) :
    let r := (a.base u).run
    Pale .narrow (r.u - Q * (1 + u.bias)) (hSize padSlope) ∧ Pale .narrow r.v (hSize padSlope) :=
  (h.regular h.fair (by tfast) (by tfast) hs).speed hq h.fair

lemma PureRun.outside (h : PureRun a u) :
    Agree {x | ‖B‖ < ‖Frame.z x‖} (a.base u).run.v 0 := by
  refine .of_ev fun x hx hz => ?_
  change P⁻¹ • ev x (a.orbit u).v.2 = _
  rw [h.swirl x hx hz, smul_zero, map_zero]

lemma PureRun.narrow (h : PureRun a u) (hq : PadWind u) (hs : Drive a u padSlope) :
    Sharp.Narrow a.Y (a.base u).run := by
  have u' := (h.envelope.v.1.smul P⁻¹).mono (l := 1) (by tfast)
  have v' := (h.speed hq hs).2
  exact
    { base := h.graph.error.bnd
      u := u'.bnd
      v := (v'.mono (by tfast)).bnd
      m := h.envelope.m.bnd
      silent := h.answers.v_silent.silent
      outside := fun _ hx hz => (h.outside.ev_eq hx hz).trans (map_zero _) }

lemma PureRun.sharp_fast (h : PureRun a u)
    (hq : PadWind u) (hs : Drive a u padSlope) (hb : u.bias = 0) : Sharp.Fast (a.base u).run where
  speed := by
    have := (h.speed hq hs).1
    rw [hb, add_zero, mul_one] at this
    exact (this.mono (by tfast)).bound
  chart := by rw [Slice.velocity]; exact h.charted

end

/-- Budget on the normalized change in force between worlds.
The field argument here is in physical units. -/
def ForceCost (f : V) (cost : ℝ) :=
  ∀ z, Sharp.Local f.1 z (‖P‖ ^ 2 * cost / Sharp.span z ^ 2) ∧
    Sharp.Local f.2 z (‖P‖ ^ 2 * cost / Sharp.span z ^ 2)

variable [Challenge]

def pack (u : Wind) (d : Duo Seed) : Duo Run :=
  fun i => (pair u d i).run

private lemma rough {f : Duo Qpkt} {c} (hf : Clear f c)
    (hg : Silent (f .wet - f .dry)) (hc : c ≤ Real.exp 1e30) :
    Sharp.Rough f :=
  ⟨hf.dbnd.diff.le hc, hg.smul _⟩

namespace Cable

variable {d : Duo Seed} {a₀ : Seed} (h : Cable u d a₀)
include h

lemma diff_Y :
    duoDiff (fun i => (d i).Y) = duoDiff (fun i => (d i).Z) := by
  rw [duoDiff, duoDiff, (h.perturb .wet).area_eq]

lemma near_Y (i) : Near (d i).Y := (h.bumped (h.perturb i)).near

lemma forces {cost} (hp : ForceCost (duoDiff (fun i => (d i).force)) cost) :
    Sharp.Forces (fun i => (d i).Y) (pack u d) cost := by
  have R (i) := (h.wet i _).res.eq
  have ax : (fun i => Sharp.axial (d i).Y (pack u d i)) =
      (P⁻¹) ^ 2 • (fun i => (d i).target.1) :=
    funext fun i => ((pair u d i).axial (h.near_Y i)).trans
      (congrArg (fun v => (P⁻¹) ^ 2 • v.1) (R i))
  have ay : (fun i => Sharp.angular (d i).Y (pack u d i)) =
      (P⁻¹) ^ 2 • (fun i => (d i).target.2) :=
    funext fun i => ((pair u d i).angular (h.near_Y i)).trans
      (congrArg (fun v => (P⁻¹) ^ 2 • v.2) (R i))
  have e : duoDiff (fun i => (d i).target) = duoDiff (fun i => (d i).force) := by
    rw [duoDiff, duoDiff, (h.perturb .wet).target_eq]
  have rule {f z} (hf : Sharp.Local f z (‖P‖ ^ 2 * cost / Sharp.span z ^ 2)) :
      Sharp.Local ((P⁻¹) ^ 2 • f) z (cost / Sharp.span z ^ 2) := by
    have e' : ‖(P⁻¹) ^ 2‖ * (‖P‖ ^ 2 * cost / Sharp.span z ^ 2) = cost / Sharp.span z ^ 2 := by
      rw [norm_pow, norm_inv, inv_pow, mul_div_assoc, inv_mul_cancel_left₀]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr Pne)
    rw [← e']
    exact hf.smul _
  intro z
  constructor
  · rw [ax, duoDiff_smul, duoDiff_fst, e]
    exact rule (hp z).1
  · rw [ay, duoDiff_smul, duoDiff_snd, e]
    exact rule (hp z).2

lemma admissible (hq : PadWind u) (hs : Drive (d .dry) u padSlope)
    (hy : Sharp.Bound (duoDiff (fun i => (d i).Z)) (Real.exp 5))
    (hp : ForceCost (duoDiff (fun i => (d i).force)) (Real.exp 13)) :
    Sharp.Admissible (fun i => (d i).Y) (pack u d) where
  dry := by rw [pack, h.dry]; exact h.narrow hq hs
  fast hd := by
    rw [pack, h.dry]
    have hw : Challenge.goal = .wide := by
      cases g : Challenge.goal with
      | wide => rfl
      | narrow => exact False.elim (hd (World.eq_dry g _).symm)
    exact h.sharp_fast hq hs (h.pass hw).1.unbiased
  Y_diff := by rw [h.diff_Y]; exact ⟨h.zFits.dbnd.diff.macro, hy⟩
  u := rough (h.clear_v.1.smul P⁻¹) (by
    change Silent (P⁻¹ • _ - P⁻¹ • _)
    rw [← smul_sub]
    exact (h.goodV .wet).1.silent.smul _) (by tfast)
  v := rough (h.clear_v.2.smul P⁻¹) (by
    change Silent (P⁻¹ • _ - P⁻¹ • _)
    rw [← smul_sub]
    exact (h.goodV .wet).2.silent.smul _) (by tfast)
  m := rough h.clear_m (h.goodM .wet).silent (by tfast)
  cont := by
    simp only [pack, Slice.cont]
    rw [eq_univ (h.wet _ _).continuity, eq_univ (h.wet _ _).continuity, h.fixed .wet]
  forces := h.forces hp

end Cable

end

/-!
## Costs up through the interaction window

For the ideal pressureless padding equations we also need a masked
solver (see `ElasticDrive.IdealElasticResponse`). Narrow or wide, but only using the region
up through the window. There we can estimate the Picard iteration
by **absolute** sweeping.

Here we give the bounds on the retarded sweeps in terms of a simple
upstream gain factor. Similar estimates on the slow side, but here
we must allow a long upstream region even by sweep-time standards
in order to close.
-/

/-- Effective length in an absolute sweep estimate. Here we truncate
at the fastest travel distance. -/
def reach (z : 𝓡) := min (‖emissionTimescale‖ * ‖P‖) ‖z‖

variable {u : Wind} {f : Qpkt} {m : ℝ}

lemma reach_nonneg (z) : 0 ≤ reach z := le_min (by positivity) (norm_nonneg _)

lemma Wind.Fair.price_at (hu : u.Fair) (hs : Silent f)
    {x} (hx : x ∈ qSlab.dom) (hm : 0 ≤ m)
    (h : ∀ y, Backward x y → ∃ a,
      WAt f (tWeight y) y (.const a) ∧
      min (‖emissionTimescale‖ * ‖u.profile x‖) ‖Frame.z y‖ * a ≤ m) :
    WAt (u.ret f) (tWeight x) x (.const (m / ‖u.profile x‖)) := by
  have hp := hu.fast x hx
  have hp' := zero_lt_one.trans_le hp
  intro i
  rw [Cost.eval_const, ← mul_div_assoc, le_div_iff₀' hp']
  have hw := (tWeight x).nonneg_eval i
  apply hu.speed.toFlat.weighted_ray (hs i).still hx hp (mul_nonneg hw hm)
  intro s hs
  have b := hu.ray hx hs
  obtain ⟨a, ha, ha'⟩ := h _ b
  have hi := ha.mono_weight (v := tWeight x) (rampWeight_mono b.time) i
  rw [Cost.eval_const] at hi
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left ha' hw))

variable {z z' : 𝓡} {w : Width}

namespace Window
open Classical

/-- Up through the taper of the mask. -/
def Lit (z : 𝓡) := ¬ ZRight ‖Bc‖ z

lemma Lit.back (h : Lit z) (he : z' ≤ z) : Lit z' := fun h' => h (h'.of_le he)

lemma Lit.near (h : Lit z) (he : ZNear .narrow z z') : Lit z' :=
  fun h' => h (h'.near (by tfast) he.symm)

structure Screen (w : Width) (c : Qpkt) : Prop where
  pale : Pale w c 1
  zero : Agree {x | ZRight ‖Bc‖ (Frame.z x)} c 0

variable {c : Qpkt}

lemma Screen.zero_patch (hc : Screen w c) (hz : ZRight ‖Bc‖ z) (f : Qpkt) :
    WOver (c * f) tWeight (ZPatch z) 0 := by
  have : Agree (ZPatch z) (c * f) (0 * f) :=
    (hc.zero.mono (fun _ hx => hz.near (w := .narrow) (by tfast) hx)).mul same
  rw [zero_mul] at this
  intro x hx hr i
  rw [this i x hx hr]
  exact WAt.zero i

lemma Screen.price (hc : Screen w c)
    (hu : u.Fair) (hf : Good w f) (hm : 0 ≤ m)
    (h : ∀ z₁, ZNear .narrow z z₁ → ∀ z₂, Lit z₂ → z₂ ≤ z₁ →
      ∃ a, On z₂ f a ∧ reach z₂ * a ≤ m) :
    VOn z (c • u.N f) (‖K‖ * m) := by
  by_cases hz : ZRight ‖Bc‖ z
  · exact ⟨(hc.zero_patch hz _).mono (by cost_le [hm]),
      (hc.zero_patch hz _).mono (by cost_le [hm])⟩
  have hh : On z (u.p * u.ret f) m := by
    intro x hx hr
    have p : WAt u.p (tWeight x) x (.onlyLow ‖u.profile x‖) := .embed le_rfl
    refine (p.mul (hu.price_at hf.silent hx hm ?_)).mono (by cost_le [hu.fast x hx, hm])
    intro y hy
    obtain ⟨a, ha, ha'⟩ := h _ hr _ ((Lit.near hz hr).back hy.left) hy.left
    have atY := ha y hy.mem (mem_zPatch_self _)
    have hp := (hu.norm_speed x).symm.trans_le (hu.speed_le x)
    refine ⟨a, atY, le_trans ?_ ha'⟩
    apply mul_le_mul_of_nonneg_right _ atY.nonneg.1
    exact min_le_min (mul_le_mul_of_nonneg_left hp (norm_nonneg emissionTimescale)) le_rfl
  have he : grad (u.p * u.ret f) = u.N f := hu.grad_pmul _
  rw [← he]
  have g := hu.p.widen.macro.mul (hu.ret_good hf).macro
  have hc' := on hc.pale z
  exact ⟨(hc'.mul (hh.dz g.z)).mono (by cost_le [hm]),
    (hc'.mul hh.da).mono (by cost_le [hm])⟩

/-! ### Upstream gain on axial (or rescaled temporal) graph derivative

Small even at the boundary. One gain pays for absolute sweeping as
if in the interaction window. -/

def factor (z : 𝓡) := if ZLeft ‖B‖ z then Real.exp (-3) / reach z else 1

lemma one_le (h : ZLeft ‖B‖ z) : 1 ≤ reach z :=
  le_min (by tfast) ((show 1 ≤ ‖B‖ by tfast).trans h.1.le)

lemma factor_le (z) : factor z ≤ 1 := by
  unfold factor
  split
  · rename_i h; cost_le [one_le h]
  · exact le_rfl

lemma factor_pos (z) : 0 < factor z := by
  unfold factor
  split
  · rename_i h; exact div_pos (Real.exp_pos _) (zero_lt_one.trans_le (one_le h))
  · exact zero_lt_one

lemma near_gain (h : ZNear .narrow z z') : factor z' = factor z := by
  have ht : Width.narrow.zMax⁻¹ ≤ ‖B‖ := by tfast
  simp only [factor, h.left_iff ht]
  split
  · rename_i hz
    rw [reach, reach, h.norm (ht.trans_lt hz.1)]
  · rfl

lemma mono_gain (h : z ≤ z') : factor z ≤ factor z' := by
  by_cases hz : ZLeft ‖B‖ z'
  · simp only [factor, ite_eq_left hz, ite_eq_left (hz.of_le h)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le
      (zero_lt_one.trans_le (one_le hz)) (min_le_min le_rfl (hz.norm_le h))
  · rw [show factor z' = 1 from ite_eq_right hz]
    exact factor_le _

lemma sweeps (h : Lit z) : reach z * factor z ≤ ‖Bc‖ := by
  unfold factor
  split
  · rename_i hz
    cost_le [one_le hz]
  · rename_i hz
    simp only [mul_one]
    rcases z_trichotomy (norm_nonneg Bc) z with g | g | g
    · exact (hz (g.mono (by tfast))).elim
    · exact (min_le_right ..).trans g
    · exact (h g).elim

abbrev slope := Real.exp (-0.429)
abbrev incr := Real.exp (-0.571)
abbrev density := Real.exp (-0.29)
abbrev angle := incr / slope
abbrev err (z : 𝓡) := slope * factor z * angle

scoped macro "gain_le " z:term:max : tactic =>
  `(tactic| cost_le [factor_pos $z, factor_le $z])

section

lemma Screen.price_energy (hc : Screen w c)
    (hu : u.Fair) (hf : Good w f)
    (h : ∀ z, On z f ((slope * factor z) ^ 2)) (z) :
    VOn z (c • u.N f) (‖shrink‖ * err z) := by
  have b : VOn z (c • u.N f) (‖K‖ * (‖Bc‖ * slope ^ 2 * factor z)) := by
    apply hc.price hu hf (by gain_le z)
    intro z₁ h₁ z₂ h₂ hle
    refine ⟨_, h z₂, le_trans ?_
      (mul_le_mul_of_nonneg_left ((mono_gain hle).trans_eq (near_gain h₁)) (by tfast))⟩
    cost_le [factor_pos z₂, reach_nonneg z₂, sweeps h₂]
  exact ⟨b.1.mono (by gain_le z), b.2.mono (by gain_le z)⟩

lemma Screen.price_flux (hc : Screen w c)
    (hu : u.Fair) {f} (hf : VGood w f)
    (h : ∀ z, VOn z f (err z)) (z) :
    On z (c * u.Ndiv f) (‖shrink‖ * density) := by
  have aux (g) (hg : Good w g) (h : ∀ z, On z g (err z)) :
      VOn z (c • u.N g) (‖K‖ * (‖Bc‖ * incr)) := by
    apply hc.price hu hg (by tfast)
    intro _ _ z₂ h₂ _
    refine ⟨_, h z₂, ?_⟩
    cost_le [factor_pos z₂, reach_nonneg z₂, sweeps h₂]
  rw [Wind.Ndiv, mul_add]
  exact ((aux _ hf.1 (fun z => (h z).1)).1.add
    (aux _ hf.2 (fun z => (h z).2)).2).mono (by cost_le)

end

/-! ### Paying for the gains with graph hypotheses -/

lemma rate_factor (hz : ZLeft ‖B‖ z) (w : Width) :
    zRate w z * Real.exp (-5) ≤ slope * factor z := by
  unfold factor reach zRate
  have h : w.zNum z = ‖B‖ := by
    cases w
    · rfl
    · exact ite_eq_left hz.2
  rw [h, ite_eq_left hz]
  cases w <;> cost_le [hz.1]

end Window

end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
