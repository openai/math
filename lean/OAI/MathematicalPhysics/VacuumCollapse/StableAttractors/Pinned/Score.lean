module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ride

/-!
# Input to WKB on a short passage

Geometry supplies this “score” for the launch — a version of
the outer expansion localized and supplemented with the conormal
and transversality information we use. We can then expand
the actual linear operator. The zero-image case is also used
for launches directly on a fixed wedge deck.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
@[expose] public section
noncomputable section

open ER Set Filter Topology

/-- Background data for a launch, including `f` (outer fast image). -/
structure Score extends Book where
  dark : ℋ (Set Base)
  ψ : ℋ (Base → ℝ)
  /-- Fixed background. -/
  g₀ : TenF
  f : ℋ Focus.Image
  ice : ℋ Frozen
  /-- A patched background phase. -/
  Φ : ℋ (X 4 → ℝ)
  /-- Localization to where this is the actual phase. -/
  χ : ℋ (X 4 → ℝ)

namespace Score

variable (B : Score)

def ride : Ride := ⟨B.toBand, B.dark, B.ψ⟩

def principal (x : X 4) := (wp (B.g₀ x)).ell

def fee [Cur] (y : Base) (i : Fin 4) := B.rad y ^ (-B.wt i)
def fees [Cur] (y : Base) := Sum.elim (B.fee y) (fun _ : Unit => 1)

/-- Interface between the outer background geometry and the two-phase
algebra. In particular `hinge` pays for a derivative (cf. M3.3);
`beam` captures the mixed-symbol gap (one radius power of gain on
inversion), and local background eikonal and defect estimates.

Don't confuse `B.dark` (where launch amplitude should vanish) with
`B.f.dark` (no background oscillation; related to `B.still`). -/
structure Good (area : Set (X 4)) (L : ℋ (Wave.LinearEq IdS)) (r : Burst)
    (tr : Bool) (k : ℕ∞) : Prop where
  geom : B.ride.Geometry B.K B.principal r B.level area
  diag : Ev (B.diag ⊆ start ⁻¹' B.still)
  flat : tr = true → B.Flat
  level : B.Flat ∨ ∃ n : ℕ, k ≤ n ∧ (n : ℝ)+3 ≤ B.level
  eqn : Ev (L = B.ice.eWave (B.f.wave B.K.val 0))
  temporal (y : ℋ Base) : Ev (y ∈ B.core) →
    ∃ g, Cv (B.g₀ y.2) g ∧ Temporal (unpack g)
  base : B.Split ordinary 1 (B.level+4) (B.g₀ ∘ Prod.snd)
  slow : B.Split ordinary (B.ε (1/8)) (B.level+4) ((B.f.slow - B.g₀) ∘ Prod.snd)
  ice : B.Split ordinary 1 (B.level+4) (B.ice.data ∘ Prod.snd)
  hinge (y : ℋ Base) : Ev (y ∈ B.tail) → ∀ i j,
    ordinary.Sym ⊤ (fun x => (wp (B.f.slow x)).ell i j) y.2 (B.fee y)
      (B.rad y ^ (B.wt i+B.wt j-1))
  periodic : Ev (∀ x θ, B.f.V (x, θ+2*Real.pi) = B.f.V (x, θ))
  still : Ev (∀ y ∈ B.core, y ∈ B.still ↔ y.2 ∈ B.f.dark)
  low : Ev (∀ y ∈ B.core ∩ B.low, y ∈ B.still ∧ B.Φ y.2 = 0 ∧ B.χ y.2 = 0)
  one : Ev (∀ y ∈ B.core, y ∉ B.still → B.χ y.2 = 1)
  fast (y : ℋ Base) : Ev (y ∈ B.tail) → ∀ θ : ℋ ℝ,
    ordinary.Sym ⊤ B.f.V (y.2, θ) (B.fees y)
      (B.ε (1/8) * B.rad y ^ (B.level+4))
  phase (y : ℋ Base) : Ev (y ∈ B.tail) →
    ordinary.Sym ⊤ B.Φ y.2 (B.fee y) 1 ∧
    ordinary.Sym ⊤ B.χ y.2 (B.fee y) 1
  beam (y : ℋ Base) : Ev (y ∈ B.tail ∧ y.2 ∈ tsupport B.χ) →
    Ev (B.Φ =ᶠ[𝓝 y.2] B.f.Φ) ∧
    ordinary.Dom (1 : ℋ ℝ)
      (B.rad y * (B.principal y.2).bil (grad4 B.Φ y.2) (B.ride.dψ y)) ∧
    ordinary.Sym ⊤ B.f.eik y.2 (B.fee y) (B.ε 1 / B.rad y) ∧
    ∀ θ : ℋ ℝ, ordinary.Sym ⊤ (B.f.defect B.K.val B.ice)
      (y.2, θ) (B.fees y) (B.ε 2 * B.rad y ^ B.level)

end Score

/-- Background hypotheses for launch, including geometry. -/
def Ride.Scored (R : Ride) (K : Scale) (area : Set (X 4))
    (calm : ℋ (Set Base)) (L : ℋ (Wave.LinearEq IdS))
    (r : Burst) (tr : Bool) (k : ℕ∞) : Prop :=
  ∃ B : Score, B.ride = R ∧ B.K = K ∧ (∀ _ : Cur, B.still = calm) ∧
    B.Good area L r tr k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
