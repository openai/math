module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marker
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Cached

/-!
# Marker cache interface

The criterion is designed so that the finite-stage tape proof of the
charge estimate sees only a coin and compatibility of the hooks
with the seam for a finite list of test pins, not how to choose,
pair or count the hooks. Here all contexts are on the geometric
towers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Join Filter

section
variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

namespace BigPole

/-- Pin coordinates for Script. -/
def piers : Piers (BigPole K) where
  mass := (width (K := K)).toAddMonoidHom
  pin := (pin K).toAddMonoidHom
  mono_mass := width_mono (K := K)
  pin_inf := pin_inf
  mass_pin := poles_width_pin (K := K)

lemma piers_mass (p) : (piers K).mass p = Poles.width p := rfl
lemma piers_pin (g) : (piers K).pin g = pin K g := rfl

end BigPole

variable {K}

/-- Hook compatibly tests at seam profile `f`. -/
def SeamHook (q : LieQuotient K) (f : Profile q.G) (p : BigPole K × Shutters K) :=
  ∃ (a : Anchor K) (ha : 0 ≤ a),
    OnLevel q a ∧ p.1 = Pole.large (Pole.anchor a) ∧
    OnLevel q (Shutters.depth p.2) ∧
    f.Rect (drop q (Anchor.profile ha)) (drop q (Anchor.profile (Shutters.nonneg p.2)))

end

variable {B : Base} [B.Valid] (T : Tower B)
def ProbeBudget (k : Join.Beacon (BigPole T.K) (Shutters T.K)) (n : k.I) (g : Pin) (r : ℝ) :=
  ∀ {I : Type} {U : UFrame I} {d : I → Desire T}, Desire.Rises U.f d →
    ∀ {y : ∀ i, Deck (d i).q} {x : ∀ i, Deck (d i).markerLevel},
      (∀ i, (y i).w = Pole.width (d i).M) →
      (∀ i, (x i).w = Pin.width (d i).pin) →
      ∀ᶠ i in U.f, (k.probe (BigPole.piers T.K) ((d i).raw (y i))
        ((d i).rawMarker (x i)) n g).cost ≤ r

structure BeaconCriterion : Prop where
  finite (s : Finset Pin) : (∀ g ∈ s, 0 < Pin.width g) →
    ∀ ε > (0 : ℝ),
      ∃ (E : GField) (f : Profile (LieQuotient.artin T.K E).G) (e : Pin),
        Continuous f ∧ 0 < Pin.width e ∧ Pin.width e < f.mass ∧ Pin.width e < f.moment ∧
        ∀ (k : Join.Beacon (BigPole T.K) (Shutters T.K)) (n : k.I),
          k.coin n = e →
          (∀ p ∈ k.hooks n, SeamHook (LieQuotient.artin T.K E) f p) →
          ∀ g ∈ s, ProbeBudget T k n g (Pin.width e * (Pin.width g + ε))
  rough (k : Join.Beacon (BigPole T.K) (Shutters T.K)) (n : k.I) :
    0 < k.δ n → ∀ g, 0 < Pin.width g →
      ProbeBudget T k n g (2 * k.δ n * Pin.width g)

def BeaconLaw : Prop :=
  ∀ {I : Type} {U : UFrame I} {d : I → Desire T}, Desire.Rises U.f d →
    ∀ {y : ∀ i, Deck (d i).q}, (∀ i, (y i).w = Pole.width (d i).M) →
      Cached U.f (BigPole.piers T.K) (fun i ↦ (d i).raw (y i))

def ForgeBeacon : Prop :=
  MarkerTorque →
  ∀ {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] [SecondCountableTopology T.K],
    BeaconCriterion T → BeaconLaw T

end OAI.NumberTheory.Langlands.BlochKato.TP
