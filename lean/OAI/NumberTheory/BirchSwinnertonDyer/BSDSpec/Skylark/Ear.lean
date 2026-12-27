module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Stamp

/-!
# On the user's geometry

A saturation with matched realizations. `Echoes` gives
calibration and exactness on **all** block sensors. `Tunes`
tells which fields one is seeing in the Laurent and Ports results:
those at sensors on distinguished axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark

open CategoryTheory Limits SAC Laurent Patterns
open scoped ENNReal

attribute [local instance 2000] Preorder.smallCategory

/-- We match even the plaza, site, quiet field, notion of labels
and all sensor fields across results. -/
structure Ear (R : Type) where
  P : Plaza
  L : Alphabet P
  hear : R → L.S.Signal

namespace Ear

variable {R : Type} [SemilatticeInf R] [OrderBot R] (E : Ear R)

/-- A cost of quieting, on a solution of U (a raw label on a test). -/
def forces (U : Pattern R) (q : ℝ≥0∞) : Prop :=
  ∃ T, ∃ (x : E.L.S.L T U.Letter),
    (∀ t ∈ U.tests, (E.hear t.reader).read (x.map t.f)) ∧
    q = E.L.S.cost (fun a => E.L.q.read (E.L.S.pull a x))

/-- Calibration by v on each reader, exact coefficient functor,
and the price formula for every pattern (d). -/
structure Echoes (v : R → ℝ) (d : Pattern R → ℝ) : Prop where
  quiet : E.hear ⊥ = E.L.q
  meet (s t) : (E.hear s).Intersect (E.hear t) (E.hear (s ⊓ t))
  info (s) (Z : Type) [Finite Z] [Nonempty Z] :
    (E.hear s).info E.L.q Z = ENNReal.ofReal (v s * Real.log (Nat.card Z))
  integral (s) :
    ∃ (W : Laurent.Ab ⥤ E.P.Δ) (j : W ⟶ E.L.ambient),
      PreservesFiniteLimits W ∧ PreservesFiniteColimits W ∧
      (∀ M, Mono (j.app M) ∧ imageSubobject (j.app M) = E.L.group (E.hear s) M)
  price (U) : IsGreatest {q | E.forces U q} (ENNReal.ofReal (d U))

/-- Site and fields specified by pattern geometry and d. -/
def Stamped (d : Pattern R → ℝ) : Prop :=
  ∃ m : Stamp d E.L.S, ∀ s, m.Bears s (E.hear s)

end Ear

variable {w : Weights} {A : Stock w} (K : Kit A)

/-- Scope with axes labeled by τ: fields exactly the ones heard
at the distinguished sensor placements. -/
def Tunes (E : Ear K.Reader) {P b} (G : Scope A P b) (τ : ℝ ↪ ℝ) : Prop :=
  ∃ h : K.Reader → G.S.Signal, Ear.mk P G.toAlphabet h = E ∧
    ∀ (I : Finset ℝ) (m : K.P.Plan I), (∀ i : I, m.axis i = K.P.starAxis (τ i)) →
      ∀ d x, Sensor A.jets d x → G.field I d x = h (K.put m d x)

/-- Stock, assembled sensors and ear. For comparison by equality. -/
structure Song where
  w : Weights
  A : Stock w
  K : Kit A
  E : Ear K.Reader

/-- All distinguished axes simultaneously in the engine. -/
def AllAxes (b : ℝ) (E : Ear K.Reader) : Prop :=
  ∃ Y : Engine A b, Y.axes = Set.univ ∧ Y.Delivers ∧
    Tunes K E Y.scope (.refl _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark
