module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exponents
public import OAI.Analysis.AsymptoticField.Sequence
public import OAI.MathematicalPhysics.NavierStokes.Restart.IV.Age.Clock.ExistenceInterval
public import OAI.Analysis.VectorCalculus.Definition
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer
open Analysis.AsymptoticField

/-- Scale. For times we specialize `Restart.IV.Age.Clock` (definitions repeated
for convenience). -/
structure Regime where
  T : ℝ
  two : 2 ≤ T

/-- Requests: equation precision, derivative counts etc. -/
class Spec where
  /-- Internal precision exponent. -/
  a : ℝ
  /-- Derivative count for estimates. -/
  k : ℕ
  /-- Taylor order for return keys. -/
  L : ℕ

/-- Slot start. -/
abbrev aStar : ℝ := 0.013

namespace Regime
variable (u : Regime)

/-- Ratio between scales. `u.T` is the exponent base: `T=n^(1/10^100)`. -/
def n := u.T ^ Ex.N

/-- Right endpoint of slot. -/
def last := u.n ^ 2 / (u.n ^ 2 - 1)

def slot := Set.Icc aStar u.last

/-- Sending child slot time to parent time. -/
def phi (s : ℝ) := 1 + s / u.n ^ 2

def psi (s : ℝ) := (s - 1) * u.n ^ 2

def issue := u.phi aStar

/-- Internal precision. -/
def fine [Spec] := u.T ^ (-Spec.a)

/-- Terminal time unit in slot units. -/
def hStar := (u.n ^ 2 * u.T)⁻¹

variable [p : Params]

/-- Large power, at priority `j`. -/
def P (j : ℚ) := u.T ^ (p.B j)

/-- Small power, at priority `j`. -/
def e (j : ℚ) := u.T ^ (p.S j)

/-- Target matching accuracy. -/
def acc := (u.P 1000)⁻¹

def apTime := (u.e 185)⁻¹

/-- Side departure. -/
def tPlace := 0.30 + u.apTime + u.apTime + u.apTime

/-- End of placement trim window. -/
def tBack := u.tPlace + u.apTime

/-- Radius for regular harmonic port. -/
def Rc := u.T ^ Ex.Rc

/-- Terminal length unit in slot units. -/
def rStar := u.Rc / u.n

/-- A radius for reading singular coefficients. -/
def readRad := u.T ^ (Ex.N * p.S 1150)

def rSide := u.T ^ (Ex.N * (Ex.ap - Ex.side))

def pSide : R3 := EuclideanSpace.single 2 u.rSide

/-- Side coordinates (inverse map). -/
def ofSide (x : R3) := u.pSide + u.rSide • x

def vStar := u.rStar / u.hStar

/-- Constant translating velocity term in the change of frames. -/
def boost : R3 := (u.vStar * u.T ^ Ex.U) • unitVec 2

/-- Moving-frame center. -/
def center (s : ℝ) := (1 - s) • u.boost

/-- Onset of late corrections (`Slot.onset`). -/
def onset := 1 - 0.9 * (u.T ^ (0.14 + 0.7 * Ex.b) / u.vStar)

/-- Time scale for higher derivative estimates on late suffix. -/
def lag (s : ℝ) := max (u.last - s) (u.n ^ (2 * p.K 1090))⁻¹

end Regime

/-! ### Elementary lemmas -/

namespace Regime
open Set
open scoped ContDiff

variable (u : Regime)

lemma T_pos : 0 < u.T := zero_lt_two.trans_le u.two

lemma clock_good : IV.Age.Clock.Good u.n :=
  u.two.trans <| Real.self_le_rpow_of_one_le
    (one_le_two.trans u.two) (by norm_num [Ex.N])

lemma one_lt_n : 1 < u.n := u.clock_good.one_lt
lemma n_pos : 0 < u.n := u.clock_good.pos
lemma denom_pos : 0 < u.n ^ 2 - 1 := u.clock_good.denom_pos
lemma one_lt_last : 1 < u.last := u.clock_good.one_lt_last

@[simp] lemma psi_phi (s) : u.psi (u.phi s) = s := u.clock_good.up_dn _
@[simp] lemma phi_psi (s) : u.phi (u.psi s) = s := u.clock_good.dn_up _
@[simp] lemma psi_last : u.psi u.last = u.last := u.clock_good.up_last
@[simp] lemma phi_last : u.phi u.last = u.last := u.clock_good.dn_last
@[simp] lemma psi_issue : u.psi u.issue = aStar := u.psi_phi _

lemma phi_strictMono : StrictMono u.phi := u.clock_good.dn_strict
lemma psi_strictMono : StrictMono u.psi := u.clock_good.up_strict

lemma one_lt_issue : 1 < u.issue :=
  lt_add_of_pos_right _ (div_pos (by norm_num [aStar]) (pow_pos u.n_pos _))

lemma issue_lt_last : u.issue < u.last :=
  (u.phi_strictMono ((by norm_num [aStar] : aStar < 1).trans u.one_lt_last)).trans_eq u.phi_last

lemma phi_mem {s} (h : s ∈ u.slot) : u.phi s ∈ Icc u.issue u.last :=
  ⟨u.phi_strictMono.monotone h.1, (u.phi_strictMono.monotone h.2).trans_eq u.phi_last⟩

lemma psi_mem {s} (h : s ∈ Icc u.issue u.last) : u.psi s ∈ u.slot :=
  ⟨u.psi_issue ▸ u.psi_strictMono.monotone h.1, (u.psi_strictMono.monotone h.2).trans_eq u.psi_last⟩

lemma phi_cd : ContDiff ℝ ∞ u.phi := by unfold phi; fun_prop
lemma psi_cd : ContDiff ℝ ∞ u.psi := by unfold psi; fun_prop

lemma fine_pos [Spec] : 0 < u.fine := Real.rpow_pos_of_pos u.T_pos _

lemma hStar_pos : 0 < u.hStar := inv_pos.mpr (mul_pos (pow_pos u.n_pos _) u.T_pos)

variable [Params]

lemma P_pos (j) : 0 < u.P j := Real.rpow_pos_of_pos u.T_pos _

lemma e_pos (j) : 0 < u.e j := Real.rpow_pos_of_pos u.T_pos _

lemma acc_pos : 0 < u.acc := inv_pos.mpr (u.P_pos _)

lemma apTime_pos : 0 < u.apTime := inv_pos.mpr (u.e_pos _)

lemma reset_lt_place : 0.30 < u.tPlace := by unfold tPlace; linarith [u.apTime_pos]

lemma place_lt_back : u.tPlace < u.tBack := lt_add_of_pos_right _ u.apTime_pos

lemma Rc_pos : 0 < u.Rc := Real.rpow_pos_of_pos u.T_pos _

lemma rStar_pos : 0 < u.rStar := div_pos u.Rc_pos u.n_pos

lemma readRad_pos : 0 < u.readRad := Real.rpow_pos_of_pos u.T_pos _

lemma rSide_pos : 0 < u.rSide := Real.rpow_pos_of_pos u.T_pos _

lemma lag_pos (s) : 0 < u.lag s :=
  lt_max_of_lt_right (inv_pos.mpr (pow_pos u.n_pos _))

lemma center_cd : ContDiff ℝ ∞ u.center := by unfold center; fun_prop

lemma ofSide_cd : ContDiff ℝ ∞ u.ofSide := by unfold ofSide; fun_prop

end Regime

/-! ### Sequences (for the proof) -/

/-- Sequence of regimes for the proof; not used in the statement. -/
def tempos [Scale] (i : ℕ) : Regime := ⟨Scale.n i, Scale.two i⟩

namespace Regime
open Filter

/-- As the integer slot ratio tends to infinity, so can the regime. -/
private theorem realize :
    ∀ m : ℝ, ∀ᶠ n : ℕ in atTop, ∃ u : Regime, u.n = n ∧ m ≤ u.T := by
  intro m
  have N_pos : 0 < Ex.N := by norm_num [Ex.N]
  have r : Tendsto (fun n : ℕ => (n : ℝ) ^ Ex.N⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr N_pos)).comp tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually (eventually_ge_atTop m), r.eventually (eventually_ge_atTop 2)]
    with n hm h
  refine ⟨⟨_, h⟩, ?_, hm⟩
  change ((n : ℝ) ^ Ex.N⁻¹) ^ Ex.N = _
  rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ N_pos.ne', Real.rpow_one]

/-- Transfer theorems with some finite bound held fixed across all
sufficiently large regimes. -/
theorem extract (P : ℕ → Regime → ℝ → Prop)
    (h : ∀ [Scale], Ev i, P i (tempos i) (Scale.bonus i)) :
    ∃ i, ∀ᶠ n : ℕ in atTop, ∃ u : Regime, u.n = n ∧ ∀ b, P i u b := by
  suffices ∃ i : ℕ, ∀ u : Regime, i ≤ u.T → ∀ n : ℕ, u.n = n → ∀ b, P i u b by
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    filter_upwards [realize i] with n ⟨u, e, big⟩
    exact ⟨u, e, hi u big n e⟩
  by_contra! bad
  choose u le n eq bonus fail using bad
  let s : Scale := {
    n := fun i => (u i).T
    two := fun i => (u i).two
    huge := fun m => Nat.hyperfilter_le_atTop <|
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop m)).mono fun i hi =>
        hi.trans (le i)
    integral := fun i => ⟨n i, (eq i).symm⟩
    bonus := bonus }
  obtain ⟨i, hi⟩ := (@h s).exists
  exact fail i hi

end Regime

end HarmonicTransfer.PhysicalTransfer

end

end OAI.MathematicalPhysics.NavierStokes
