module

public import OAI.NumberTheory.Beal.Calibration.StateIdentities
public import OAI.NumberTheory.Beal.WindowPrice.TestPrice

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}

namespace State

variable {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- System-normalized cost. -/
def cost (C : TestPrice K) (T : Test K S.P.env) : ℝ :=
  C.cost T / S.denom

theorem cost_aff (T : Test K S.P.env) : TestPrice.Aff (fun C => S.cost C T) :=
  (TestPrice.Aff.cost T).div_const _

/-- Pure move on X only, with both sets of markers. -/
def pureTest (U t : ℝ) : Test K S.P.env :=
  S.marks + S.taps (.pure s U t)

/-- Mixed move with both sets of markers. -/
def mixTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.marks + S.taps (.mix s U t v)

/--
Good snapshot for common cipher depth increment U and flag depth increment
t, with accuracy ε. Two comparisons use the pure move as an anchor,
the other two crudely show the markers are contributing close to their
nominal price (used for recession). Finally the basal state is supplied a
sharp reserve.
-/
structure Good (C : TestPrice K) (U t : ℝ) (small : Finset (FinPlace K))
    (g : Rate) (ε : ℝ) (m : ℕ) : Prop extends S.Regular g ε where
  pure :
    S.cost C (S.pureTest U (t - s.band.width)) ≤
      S.cost C (S.pureTest U t) -
        s.band.width * (2 * S.b - Module.finrank ℚ K * (s.j + 2 * s.band.len)) + ε
  mixed (v) : v ∈ small →
    S.cost C (S.mixTest U t v) ≤
      S.cost C (S.pureTest U t) +
        Module.finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v) + ε
  pureBare :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  mixedBare (v) : v ∈ small →
    S.cost C (S.taps (.mix s U t v)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  sharp :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle m (g.r 500000)) + ε

end State

/--
Entropy calibration at input s. This is all we'll need about the
packet construction in the last step of spectral synthesis.
-/
def Calibrated (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (U t : ℝ), s.band.width < t → t < U →
  (∀ v, (s.flag v).w / 2 < t) →
  (∀ v, t + (s.flag v).w / 2 < U) →
  ∀ (small : Finset (FinPlace K)) (M : ℕ), 0 < M →
  ∀ᶠ r : Rate in atTop, ∀ᶠ g : Rate in atTop,
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (m : ℕ),
      0 < m ∧ M ∣ m ∧ S.Good C U t small g (r.r (-500)) m

end OAI.NumberTheory.Beal.Calibration
