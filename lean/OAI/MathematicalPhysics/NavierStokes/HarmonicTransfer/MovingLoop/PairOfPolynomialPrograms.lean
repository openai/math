module

public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Disk.PolynomialRealization
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Neck.Statement
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic

/-!
# Pair of polynomial programs with a common guard

Paper II A3.3–A3.5 and A18.5. Both programs are recorded in **outward**
time from the join, as for the loop geometry. Disk is played *backwards*.
Thus its top command is negative, and its barrier sign is positive.

Here are the choices prior to slot exponents:
* `Score`: a common top degree
* a uniform bound for command coefficients other than degree one
* at a given scale, a pair of programs (`Session`) and compatible
  meridian geometry (`Base` and `Pool`).
`../Basics.lean` makes these choices.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField Set Meridian Filter

/-- Highest velocity degree of the harmonic commands. -/
class Score where
  voice : ℕ

export Score (voice)

/-- Requirement on slot exponents for the score. -/
class Ready [Score] [p : Params] : Prop where
  bound : voice ≤ p.K 1

theorem Ready.bound_real [Score] [p : Params] [Ready] : (voice : ℝ) ≤ p.K 1 := by
  exact_mod_cast Ready.bound

theorem eventually_ready [Score] : ∀ᶠ _ : Params in separated, Ready :=
  have h : Earlier 1 (fun _ => voice) := fun _ _ _ => rfl
  h.eventually_lt_K.mono fun _ h => ⟨h.le⟩

section
variable [Scale]

/-- Frequency of the fast axial strain. -/
def ticks : 𝓡 := cceil (crpow clogN (5 / 6))

lemma ticks_int : ticks ∈ cInt := cceil_mem _

private lemma ticks_ge : crpow clogN (5 / 6) ≤ ticks := le_cceil _

lemma ticks_pos : 0 < ticks := by ctrop [ticks_ge]

lemma ticks_high : ticks ≼ₐ crpow clogN (5 / 6) := by
  ctrop [ticks_pos, show ticks < crpow clogN (5 / 6) + 1 from cceil_lt_add_one _]

lemma ticks_low : clogN ^ 5 ≼ₐ ticks ^ 6 := by ctrop [ticks_ge]

lemma ticks_poly : ticks ≼ₚ 1 := by ctrop [ticks_high]

lemma ticks_squared : clogN ≼ₐ ticks ^ 2 := by ctrop [ticks_low]

variable [Score]

/-- One program. Parameters: sign, cone ray, height, amplitude, strain tolerance,
program, mean target, target linear stretch index.

At limited radii we use a sign of the prescribed target on a cone. For going
to infinity we also have a sign for the strained top term on the limiting ray. -/
structure Side (s c Z β : 𝓡) (tol : ℝ) (p : Avg.Program voice)
    (M : 𝓡 → PolyB voice 𝓡) (σ : 𝓡) : Prop where
  target : Avg.Target M σ
  works : Avg.Works p ticks σ M
  small (t) : |p.d t - 1| ≤ fixed tol
  top (t) : p.cmd t (Fin.last voice) = s * β
  seam : ∀ i ≠ Fin.last voice, p.cmd 0 i = 0
  cone (t) {a z : 𝓡} (ha : 0 ≤ a) (hla : Limited a) (hz : 0 < z)
      (he : z ^ 2 = Z ^ 2 + a / c) :
    Disk.Fat (-s * dirDerivWithin univ (1, (2 * c * z)⁻¹) (M t).stream (a, z))
  ray (t) :
    Disk.Fat (-(zon 𝓡 voice).eval (c / p.d t, p.d t))

/-- Programs and mean targets, for disk and neck respectively. -/
class Session where
  dp : Avg.Program voice
  np : Avg.Program voice
  dm : 𝓡 → PolyB voice 𝓡
  nm : 𝓡 → PolyB voice 𝓡
  beta : 𝓡
  cone : 𝓡
  high : 𝓡
  error : ℝ
  even : Even voice
  big : 200 ≤ voice
  beta_ok : Disk.Fat beta
  cone_ok : Disk.Fat cone
  cone_le : cone ≤ 1
  high_ok : Disk.Fat high
  high_ge : 10000000 ≤ high
  dw : Side (-1) cone high beta error dp dm 0
  nw : Side 1 cone high beta error np nm 1

/-- Command bound excluding the linear command; also, a lower bound for
the unsigned top command. -/
structure SessionPrice [Session] (K : ℝ) : Prop where
  one : 1 ≤ K
  beta : Session.beta⁻¹ ≤ fixed K
  dp (t) (i : Fin (voice + 1)) : i.val ≠ 1 → |Session.dp.cmd t i| ≤ fixed K
  np (t) (i : Fin (voice + 1)) : i.val ≠ 1 → |Session.np.cmd t i| ≤ fixed K

/-- Fixed placement of the disk program. -/
class Base where
  atlas : Long.Atlas
  good : atlas.Good

/-- Supply of winding loops for arbitrary matching (admissible) short loop;
and of armed necks at arbitrary small target radius in the meridian chart. -/
class Pool [Session] [Base] : Prop where
  ok : ∃ radius,
    (∀ {short}, Long.Admissible radius short →
      ∃ d, Long.Geometry Session.dp short d ∧ d.atlas = Base.atlas) ∧
    (∀ a, 0 < a → a ≺ₚ 1 →
      ∃ T s₀ y, Neck.Armed Session.np radius a T s₀ y)

end

/-- Availability of geometry and programs at given strain tolerance and price. -/
def Tuned [Score] (tol K : ℝ) [Scale] :=
  ∃ _ : Base, ∃ _ : Session, Session.error ≤ tol ∧ SessionPrice K ∧ Pool

end HarmonicTransfer.MovingLoop

end

end OAI.MathematicalPhysics.NavierStokes
