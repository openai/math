module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Garden
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.Analysis.AsymptoticField.Vector


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Transfer

open Analysis.AsymptoticField TwoRegionControl Program Slot Set Event
open scoped FastNormed FastCol

/-! ## Further specifications -/

/-!
### Tension excursions (Paper II, §§A17 and A19)

During excursions the stress multiplier `gamma` varies together with
a prearranged signal `dip`. We specify its work directly in terms of
leading string tangents along parcels; no need to expose the individual
pairs of ramps in the conclusion.
-/

section Excursion

variable [Scale] [p : Params] [Capacity] [Nominal]

/-- Regular dip signal and its relationship to the prescribed fraction. -/
class DipLaw [Percent] : Prop where
  reg : Regular Nominal.dip
  jet t : JetBound (Metric.closedBall 0 (e 211)⁻¹) Nominal.dip t 1
  supp {t} : Nominal.dip t ≠ 0 → t ∈ Ioo (tReset + (power 210)⁻¹) (0.37 - (power 210)⁻¹)
  range t : Nominal.dip t ∈ Icc 0 1
  peak : ∃ t, Nominal.dip t = 1
  gamma t : Nominal.gamma t = 1 - Nominal.dip t * Percent.frac

variable [Event]

/-- Cumulative gain (before scaling by the fraction and string weight). -/
def profit (y : 𝓡 → AsymptoticVector3) (t : 𝓡) : 𝓡 :=
  intervalIntegral Nominal.launch t fun s => dirDerivWithin univ 1 Nominal.dip s *
    clen ((body s).W (y s))

/-- Useful positive gain along every trajectory with nonzero weight. -/
class Work : Prop where
  work (y : 𝓡 → AsymptoticVector3) :
    CTraj (fun t => (body t).vel (ambient t) 1) y (Icc Nominal.launch last) →
    (∀ t ∈ Icc Nominal.launch last, (body t).a (y t) ≠ 0) →
    ∀ t ∈ Icc Nominal.launch last, 0 ≤ profit y t ∧
      (0.4 ≤ t → (cpowN (p.B 980))⁻¹ < profit y t)

end Excursion


section Material
open Material Function

variable [Scale] [p : Params] [Capacity] [Nominal] [Event]

/-- Laws of physical material torus at an instant. -/
structure Robin (A : ℝ) (d : Thread) (f : Raw) (g : AsymptoticVector3 → AsymptoticVector3)
    (Z : AsymptoticVector3 → AsymptoticVector3) : Prop extends Wrap A d Z where
  tangent : ∀ q ∈ d.slab, f.W (Z q) = dirDerivWithin univ (asymptoticUnitVec 1) Z q
  core : ∀ q ∈ d.below 4, f.a (Z q) = 1
  a_range (x) : f.a x ∈ Icc 0 1
  weight : support f.a ⊆ Z '' d.below 6
  var : support g ⊆ Z '' d.below 6
  vort : support f.ω ⊆ Z '' d.below 1

/-- Material torus over an interval. -/
structure Flock (A : ℝ) (d : Thread) (I : Set 𝓡)
    (F : 𝓡 → Raw) (g v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (Z : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  regular : RegularOn (uncurry Z) (I ×ˢ d.slab)
  speed : ∀ s ∈ I, ∀ q ∈ d.slab,
    dirDerivWithin univ (1, 0) (uncurry Z) (s, q) = (F s).vel (v s) 1 (Z s q)
  bird : ∀ s ∈ I, Robin A d (F s) (g s) (Z s)
  stripes : ∀ s ∈ I, ∀ t ∈ I, ∀ q ∈ d.slab, ∀ q' ∈ d.slab, q 2 = q' 2 →
    (F s).a (Z s q) = (F t).a (Z t q')
  jac : ∀ s ∈ I, ∀ t ∈ I, ∀ q ∈ d.slab,
    (jacobianWithin univ (Z s) q).det = (jacobianWithin univ (Z t) q).det
  cost : ∀ s ∈ I, ∀ q ∈ d.slab, Bill A (spanWidth s) (uncurry Z) s q
  local_fee : ∀ s ∈ I, ∀ q ∈ d.slab, Bill A (spanWidth s) (uncurry v) s (Z s q)

abbrev Eulerian (A : ℝ) (s : 𝓡) :=
  Statements A (spanWidth s) body omega1 b1 s

/-- Material torus, Eulerian rates and cold start. -/
class Fields : Prop where
  torus : ∃ d Z, Flock (Real.exp (p.B 910)) d domain body omega1 ambient Z
  bills : ∃ A ∈ Icc 1 (Real.exp (p.B 910)), ∀ s ∈ domain, Eulerian A s
  cold : ∀ x, ‖(body Nominal.launch).ω x‖ ≤ Real.exp (-p.B 249)

end Material

/-- Temporal bounds on the side reading. -/
class Gentle [Scale] [Params] [Capacity] [Event] : Prop where
  calm : ∀ t ∈ swTime, ∀ x ∈ deck,
    JetBound (Metric.closedBall 0 (Real.exp (-1))) (Event.wind · x) t mist

/-! ## Result -/

open Filter

section Statement
variable [Scale] [Params]

/-- For given commission and stress, satisfactory solution data exist. -/
def Matchable [Capacity] [Nominal] [Commission] [Stress] : Prop :=
  ∃ _ : Event, Foundation ∧ Fields ∧ Echo ∧ Gentle ∧ NearField ∧ Returns ∧ Work

/-- For given nominal data: solve for all allowed rules (at any stress
coefficient of sufficiently small magnitude). -/
def Compliant [Capacity] [Nominal] : Prop :=
  ∀ [Commission], Ready → ∀ [Stress], Matchable

/-- Two-way transfer at given exponents, scale and dip fraction. -/
class GoalAt [Percent] : Prop where
  statement : ∃ _ : Capacity, Capacity.PortLaw ∧
    ∃ _ : Nominal, Proper ∧ DipLaw ∧ (∃ _ : Commission, Ready) ∧ Compliant

end Statement

/-- Two-way harmonic transfer (Col version). -/
def HasTwoWayTransfer : Prop :=
  ∀ᶠ p in separated, ∀ [Scale] [Percent], @GoalAt _ p _

/-! ### Proof -/

/-- Commission chosen so that success with this one implies success
for all commissions. -/
class Test [Scale] [Params] [Capacity] [Nominal] [Commission] [Stress] : Prop where
  enough : Matchable → Compliant

theorem respond [Availability] :
    WStep (FarApart Capacity.PortLaw Proper) (Commission Stress Ready : Test) := by
  filter_upwards with p
  intros
  by_cases h : Compliant
  · -- Just need any allowed commission.
    obtain ⟨r, hr, hr'⟩ := Availability.get fits_degree Proper.shore Proper.active
    let c : Commission := ⟨r⟩
    let t : Stress := ⟨0, by rw [norm_zero]; exact (Real.exp_pos _).le⟩
    refine ⟨c, t, ⟨hr.operational, ?_⟩, ⟨fun _ => h⟩⟩
    exact fun _ _ hb ha s hs => hr' hb ha s ⟨Proper.launch.1.le.trans hs.1, hs.2⟩
  -- Else use a counterexample.
  unfold Compliant at h
  push Not at h
  obtain ⟨c, hc, t, hf⟩ := h
  exact ⟨c, t, hc, ⟨fun hs => (hf hs).elim⟩⟩

theorem conclude :
    WStep
      (Capacity.PortLaw Proper DipLaw Ready Test
        Foundation Fields Echo Gentle NearField Returns Work)
      (: GoalAt) := by
  filter_upwards with p
  intros
  have solved : Matchable :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance,
     inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, inferInstance⟩, Test.enough solved⟩

class Goal : Prop where
  achieve : WStep (Percent) (: GoalAt)

theorem twoWay [Goal] : HasTwoWayTransfer := Goal.achieve

end HarmonicTransfer.Transfer

end

end OAI.MathematicalPhysics.NavierStokes
