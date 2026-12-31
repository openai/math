module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Base
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Reach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Lens.Multiplier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI.FifthPurifyEnergy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Reconstruction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Backward propagation contradiction

At a maximal bad test (lens), we have a mollified cutoff decreasing
along the flow where there is significant field strength (`Reach`).
Together with the action on the sheet (`Multiplier`), we get a
suitable multiplier for the FBI energy identity. The maximality
properties bound its inputs, contradicting mass detected near the
center.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false
open scoped Accelerate FastAdditive EstAuto
open MeasureTheory Filter Topology

open FBI
open scoped Matrix Matrix.Norms.Elementwise

/-! ## The multiplier

We multiply the mollified cutoff with exponentials: decreasing in
time to gain a strict sign, increasing very fast in the cutoff to
address errors where derivatives fall on the cutoff.
-/

namespace Lens
open scoped Dominance Est Price VDom
variable {α ι : Type} [Fintype ι] [DecidableEq ι] (L : Lens α ι)

local notation "d" => L.m.d
local notation "x₀" => L.target.x
local notation "T" => L.target.x 0

def sharpness : ℋ ℝ := 1000 * L.M * Real.log L.K.val

def density : ℋ (Phase → ℝ) := fun z => Real.exp (L.sharpness * (L.mist z - 1))

def damping : ℋ (Phase → ℝ) := fun z => Real.exp (10 * (T - Route.clock z))

open Classical in
/-- Weight for energy error control: density on mist support only. -/
def weight : ℋ (Phase → ℝ) :=
  fun z => if L.mist =ᶠ[𝓝 z] 0 then 0 else L.density z

/-- Observing cutoff to multiply into signed action.
Control its derivatives with `weight`. -/
def observe : ℋ (Phase → ℝ) :=
  fun z => L.mist z * L.density z * L.damping z

abbrev γ : ℝ := d + 0.002
attribute [price_unfold] γ

variable {z : ℋ Phase}

theorem sharp : Ev (0 ≤ L.sharpness) ∧ L.K.Bd 0 L.sharpness := by
  have : Ev (0 < Real.log L.K.val) := L.K.log_tendsto.eventually (eventually_gt_atTop _)
  unfold sharpness
  constructor <;> vdom [this, L.K.log_mag, L.w.freq]

theorem weight_range (z : ℋ Phase) : Ev (L.weight z ∈ Set.Icc 0 1) := by
  evt [L.sharp.1, L.mist_range z] with hs hm
  unfold weight
  split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hm.2))⟩

theorem weight_nonneg (z : ℋ Phase) : Ev (0 ≤ L.weight z) :=
  (L.weight_range z).mono fun h => h.1

theorem weight_bound (z : ℋ Phase) : L.K.Bd 0 (L.weight z) := by
  vdom [L.weight_range z]

theorem observe_pos (z : ℋ Phase) : Ev (0 ≤ L.observe z) := by
  evt [L.mist_range z] with hm
  exact mul_nonneg (mul_nonneg hm.1 (Real.exp_pos _).le) (Real.exp_pos _).le

variable {L}

open scoped SymbolEst.Linear

theorem Well.damp (h : L.Well z) :
    Ev (L.damping z ∈ Set.Icc (L.K.val ^ (-0.0001 : ℝ)) (L.K.val ^ (0.0001 : ℝ))) := by
  evt [h.time] with ht
  change Real.exp (10 * (T - z.1 0)) ∈ _
  rw [Real.rpow_def_of_pos L.K.pos, Real.rpow_def_of_pos L.K.pos]
  constructor <;> apply Real.exp_le_exp.mpr <;>
    price only [ht, L.w.pos, L.w.small]

theorem Active.dense (ha : L.Active z) : Ev (L.weight z = L.density z) := by
  unfold Active at ha
  evt [ha]
  simp [weight, ha]

theorem Active.packet (ha : L.Active z) :
    L.K.g.Sym ⊤ L.observe z (fun _ => L.K.val ^ L.γ)
      (L.K.val ^ (0.0003 : ℝ) * L.weight z) := by
  obtain ⟨lo, hi⟩ := Ev.and_iff.mp ha.well.damp
  have he := ha.dense
  unfold observe damping density
  unfold damping at lo hi
  unfold density at he
  est [L.numbers.1, L.sharp.2.dom, L.mist_smooth z]

theorem disk_weight (L : Lens α ι) : Ev (∀ z ∈ L.disk, L.weight z = 1) := by
  refine Ev.forall_imp.mpr fun z hz => ?_
  evt [(disk_active hz).dense, disk_one hz] with he ho
  simp [he, density, ho]

/-- If weight isn't tiny we can absorb errors: mist must be
at least one half, so the observing cutoff is at least weight
times a factor coming essentially from damping. -/
theorem Active.lower (ha : L.Active z) (hs : L.K.Lo (-400*L.M) (L.weight z)) :
    Ev (L.K.val ^ (-0.0002 : ℝ) * L.weight z ≤ L.observe z) := by
  have hm : Ev (1/2 ≤ L.mist z) := by
    have h : Ev (L.K.val ^ (-500*L.M) < L.weight z) := by
      dominance only [hs, L.w.freq, L.weight_nonneg z]
    evt [h, ha.dense, L.sharp.1] with h he hp
    rw [Real.rpow_def_of_pos L.K.pos, he, density, Real.exp_lt_exp] at h
    unfold sharpness at h hp
    price only [h, hp]
  unfold observe
  dominance only [hm, (Ev.and_iff.mp ha.well.damp).1, ha.dense, L.weight_nonneg z]

theorem decay {m : Phase → ℝ} {s t : ℝ} {x v : Phase}
    (hm : DifferentiableAt ℝ m x) (hx : 0 ≤ m x) (hs : 0 ≤ s)
    (hd : fderiv ℝ m x v ≤ 0) (hv : Route.clock v = 1) :
    let a y := m y * Real.exp (s * (m y - 1)) * Real.exp (10 * (t - Route.clock y))
    fderiv ℝ a x v ≤ -10 * a x := by
  intro a
  have e (p q) : Moves Real.exp p q (Real.exp p) (q * Real.exp p) :=
    (Moves.id _ _).deriv (Real.hasDerivAt_exp p)
  have h := variation a x v (by unfold a; est)
  rw [h.velocity, hv]
  unfold a
  linear_combination
    Real.exp (10 * (t - Route.clock x)) * Real.exp (s * (m x - 1)) * (m x * s + 1) * hd

/-- Gain where bright, thanks to directional decay of the mist. -/
theorem Active.gain (ha : L.Active z)
    (hb : L.K.Lo L.bright (L.Tv z)) :
    Ev (∀ v, L.R.cform (L.weighted L.observe) z v ≤
      -(L.K.val ^ (-0.0002 : ℝ) * L.observe z * ‖v‖^2)) := by
  apply ha.well.thin.gain (ha.packet.uc.diff le_top) (L.observe_pos z)
  evt [sym_diff (L.mist_smooth z), L.mist_range z, L.sharp.1, mist_decay ha hb,
    ha.well.thin.sheet.time] with hm hx hs hd hv
  exact decay hm hx.1 hs hd hv

variable (L)

/-! ## Checking FBI energy hypotheses -/

/-- Full matrix multiplier. -/
abbrev A : ℋ (Phase → Matrix ι ι ℝ) := L.weighted L.observe

def energy : Energy 4 ι :=
  ⟨L.K, L.r, L.R, L.v, x₀, L.A, L.weight, L.γ⟩

variable {L}

theorem inactive (ha : ¬ L.Active z) :
    Ev (L.A =ᶠ[𝓝 z] 0 ∧ L.weight z = 0) := by
  unfold Active at ha
  rw [Ev.not_iff, not_not] at ha
  evt [ha]
  refine ⟨?_, by simp [weight, ha]⟩
  filter_upwards [ha] with y hy
  simp [A, weighted, observe, hy]

theorem Active.ball (ha : L.Active z) :
    Ev (z ∈ L.energy.ball) := by
  change Ev (z ∈ Metric.closedBall (x₀, 0) (L.K.val ^ (0.0001 : ℝ)))
  simp only [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right]
  vdom [ha.well.location, ha.well.hi]

variable (L)

theorem sound : L.energy.Sound := by
  have n := L.numbers
  have w : (0.002 : ℝ) ≤ 0.004 := by price
  refine {
    pos := L.r_pos
    modt := (L.K.pow_mag _).bd.modt
    lo := (L.K.pow_mag _).lo.mono (by dsimp only [energy]; price)
    gap := by dsimp only [energy]; price
    s_a := L.R_symmetric
    a i j x := (((L.global x).a i j).kcost w).kmono (by price [L.extra_zero])
    b i x := (((L.global x).b i).kcost w).kmono (by price)
    c x := (L.global x).c.kcost w
    uc := Ev.forall_iff.mpr fun x => (L.v_sym x).uc 2 le_top
    us := L.v_support
    ub := ⟨L.peak+1, Ev.forall_iff.mpr fun x => (L.v_sym x).kval _ (by price)⟩
    transpose := ?_
    range := Ev.forall_iff.mpr L.weight_range
    support := ?_
    A := ?_
  } <;> dsimp only [energy]
  · evt [L.transpose] with he
    intro z
    simp [A, weighted, he]
  · refine Ev.forall_imp.mpr fun z hz => Active.ball ?_
    by_contra ha
    exact Ev.not_iff.mp hz ((inactive ha).mono fun h => h.1.self_of_nhds)
  · intro z
    by_cases ha : L.Active z
    · unfold A weighted
      est [ha.packet, ha.well.thin.sheet.signed]
    · exact Gauge.Sym.zero.congr (Ev.and_iff.mp (inactive ha)).1

/-! ## Pointwise energy -/

abbrev massDensity : ℋ (Phase → ℝ) :=
  fun z => L.weight z * ‖L.Tv z‖^2

theorem mass_pos (z : ℋ Phase) : Ev (0 ≤ L.massDensity z) := by
  evt [L.weight_nonneg z] with hw
  exact mul_nonneg hw (sq_nonneg _)

variable {L}

/-- Where mass significant, gain is at the scale of that mass
(up to a small power). -/
theorem Active.strong (ha : L.Active z)
    (hm : L.K.Lo (2*L.b-300*L.M) (L.massDensity z)) :
    Ev (L.R.cform L.A z (L.Tv z) ≤
      -(L.K.val ^ (-0.0005 : ℝ) * L.massDensity z)) := by
  unfold massDensity at hm ⊢
  have hw := L.weight_bound z
  have hb : L.K.Lo L.bright (L.Tv z) := by unfold bright; dominance [L.w.freq]
  have hlo : L.K.Lo (-400*L.M) (L.weight z) := by dominance [ha.well.tv_bound, L.w.freq]
  have hg := Ev.forall_iff.mp (ha.gain hb) (L.Tv z)
  refine (hg.and ?_).mono fun h => h.1.trans (neg_le_neg h.2)
  dominance only [ha.lower hlo, L.weight_nonneg z]

variable (L)

/-- The expression in the energy balance is thus bounded above
by a favorable term with an acceptable error.

The Tv-output cross term is small (force bound). Where mass
significant use the strong gain, beating the error term since it
comes with the weight too. Otherwise the whole form is within
error budget. -/
theorem point (z : ℋ Phase) :
    Ev (L.R.cform L.A z (L.Tv z) +
        L.K.val ^ (-0.002 : ℝ) * L.weight z * ‖L.Tv z‖^2 +
        L.K.val ^ (0.002 : ℝ) * L.weight z * ‖L.Tv z‖ *
          ‖window L.r L.output z‖ ≤
      L.K.val ^ (2*L.b-100*L.M) - L.K.val ^ (-0.001 : ℝ) * L.massDensity z) := by
  -- Trivial off support.
  by_cases ha : L.Active z
  swap
  · evt [inactive ha] with h
    simpa [massDensity, h.2, Op.cform, Op.form, h.1.self_of_nhds, h.1.fderiv_eq]
      using Real.rpow_nonneg L.K.pos.le (2*L.b-100*L.M)
  simp only [mul_assoc _ _ ((_ : ℝ)^2)]
  -- Cross term.
  let cross : ℋ ℝ :=
    L.K.val ^ (0.002 : ℝ) * L.weight z * ‖L.Tv z‖ * ‖window L.r L.output z‖
  have n := L.w.freq
  have hc : L.K.Bd (2*L.b-200*L.M) cross := by
    unfold cross
    dominance only [n, L.weight_bound z, ha.well.tv_bound, ha.well.output_bound]
  change Ev (_ + _ * L.massDensity z + cross ≤ _)
  by_cases hm : L.K.Lo (2*L.b-300*L.M) (L.massDensity z)
  · vdom [n, hc, L.mass_pos z, ha.strong hm]
  -- Insignificant mass.
  have loss : L.K.g.Dom (L.R.cform L.A z (L.Tv z)) (L.K.val * L.massDensity z) := by
    unfold massDensity
    simp only [← mul_assoc]
    exact ha.well.thin.sheet.loss ha.packet _
  simp only [le_sub_iff_add_le]
  dominance only [n, hm, loss, hc]

/-! ## Integration and contradiction -/

theorem account {g f : Phase → ℝ} {D B : Set Phase} {ε c : ℝ}
    (sub : D ⊆ B) (hb : volume B < ⊤)
    (hg : Integrable g) (hs : Function.support g ⊆ B)
    (hp : ∀ z, c * f z ≤ ε - g z)
    (hf : ∀ z, 0 ≤ c * f z) :
    c * (∫ z in D, f z) ≤ volume.real B * ε - ∫ z, g z := by
  have hs' : ∀ z ∉ B, g z = 0 := fun _ hz => by_contra fun h => hz (hs h)
  have hc : IntegrableOn (fun _ => ε) B := integrableOn_const hb.ne
  have hi : IntegrableOn (fun z => ε - g z) B := hc.sub hg.integrableOn
  calc
    _ ≤ ∫ z in D, ε - g z := by
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (.of_forall hf) (hi.mono_set sub) (.of_forall hp)
    _ ≤ ∫ z in B, ε - g z :=
      setIntegral_mono_set hi (.of_forall fun z => (hf z).trans (hp z)) (.of_forall sub)
    _ = _ := by
      rw [integral_sub hc hg.integrableOn, setIntegral_const, smul_eq_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero hs']

theorem volume_bound : L.K.Bd 0.001 (volume.real L.energy.ball) := by
  have hd : Module.finrank ℝ Phase = 8 := by
    simp [Phase, Ray.Phase, Module.finrank_prod, X]
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  dsimp only [Energy.ball, energy]
  simp (disch := exact Real.rpow_nonneg L.K.pos.le _) only [Measure.addHaar_real_closedBall, hd]
  est

include L in
/-- Energy balance contradiction: g with tiny integral, yet
with significantly negative integral from disk mass. -/
theorem impossible : False := by
  obtain ⟨g, hg, hs, hb, he⟩ := Energy.balance L.energy L.sound (2*L.b-100*L.M)
  change L.K.Bd _ (∫ z, g z) at hb
  let ε : ℋ ℝ := L.K.val ^ (2*L.b-100*L.M)
  let c : ℋ ℝ := L.K.val ^ (-0.001 : ℝ)
  have hp : Ev (∀ z, c * L.massDensity z ≤ ε - g z) := by
    refine Ev.forall_iff.mpr fun z => ?_
    evt [he, L.point z] with he hp
    exact le_sub_comm.mp ((he z).trans hp)
  have hd : Ev (L.disk ⊆ L.energy.ball) :=
    Ev.forall_imp.mpr fun _ hz => (disk_active hz).ball
  have nn : Ev (∀ z, 0 ≤ L.massDensity z) := Ev.forall_iff.mpr L.mass_pos
  let m : ℋ ℝ := ∫ z in L.disk, L.massDensity z
  have hm : L.K.Lo (2*L.b-20*L.M) m := by
    refine L.mass.congr ?_
    evt [L.disk_weight] with hw
    exact setIntegral_congr_fun measurableSet_closedBall fun z hz => by simp [massDensity, hw z hz]
  have hpos : Ev (0 ≤ m) := nn.mono fun h => integral_nonneg h
  have h : Ev (c * m ≤ volume.real L.energy.ball * ε - ∫ z, g z) := by
    evt [hg, hs, hp, hd, nn]
    exact account hd measure_closedBall_lt_top hg hs hp
      fun z => mul_nonneg (Real.rpow_nonneg L.K.pos.le _) (nn z)
  dsimp only [c, ε] at h
  vdom [hm, hpos, h, hb, L.volume_bound, L.w.freq]

end Lens

/-- Purification theorem at a scale. -/
public theorem Frame.clear {α ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Frame α ι) (h : f.Sound) : f.Clear := by
  have located (m) (s : f.Pass m) : f.Located m := by
    by_contra hn
    obtain ⟨L⟩ := found s hn
    exact L.impossible
  have coarse := located .coarse ⟨h, by intro e; cases e⟩
  exact h.reconstruct coarse (located .fine ⟨h, fun _ => coarse⟩)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
