module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Binding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Lifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Classical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Merlin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Terminal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Lengths

/-!
# Laurent comparison results

Specification in terms of a Stock as in SAC. In the standalone
theorem we'll assert this for the same stock as witnesses the
SAC results.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent


open SAC Impact

/-- Actual and formal wiring on all positive rectangles,
realized by labels via `Certifies` below. -/
structure Loom (P : Plaza) (w : Weights) (I : Finset ℝ) where
  rig : Rig P w I
  wire (d : Chart w I) : Wire P
  warp (d : Chart w I) : Warp (wire d) (rig.W d)

/-- Laurent mechanism for one width calibration. -/
structure Engine {w} (A : Stock w) (b : ℝ) where
  plaza : Plaza
  scope : Scope A plaza b
  axes : Set ℝ
  many : axes.Infinite
  loom (I : Finset ℝ) (live : ↑I ⊆ axes) : Loom plaza w I
  certify (I live) : scope.Certifies (loom I live).rig

variable {S : Finset Nat.Primes} {w} {A : Stock w} {b : ℝ}
    (E : Engine A b)

/-- Laurent mechanism at S: geography at rational places;
for every finite block of axes, the meromorphic and Laurent
sections (specified in Merlin) over that geography. -/
structure Carpet (S : Finset Nat.Primes) where
  world : World S
  merlin (I live) : Merlin (E.loom I live).rig world


variable {E}

namespace Score

variable {K : Type} [Field K] [NumberField K] {W : World S} (N : Nation W K)

/-- Detecting real places. -/
def Conducts (χ : N.Q →ₜ* Duplex) : Prop :=
  ∀ v : N.V, Arch (base (N.place v).val) →
    Function.Injective (χ.comp ((arena N).loc v))

/-- Derived recovery on at least two axes. -/
def Replays {P : Plaza} {B : Wire P} {Y : Source (arena N)}
    (X : Expansion B Y) (axes : ℕ) : Prop :=
  ∃ w : Winds (arena N), (∃ χ, Conducts N χ) ∧
    (2 ≤ axes → ∀ χ, Conducts N χ → Derived X χ w)

end Score

/-- For a given rational mechanism: over all number fields K
unramified outside S, with embeddings and prolongations of choice,
we have (i) the Galois geography and cochain side, (ii) for any
finite block of axes I, positive rectangle d there and nonempty
active subset J of I, the geometric sections complexes and evaluation
via `Recipe`; we have (iii) comparison in terms of the number of
**active** axes, see `Comparison`; and recovery. -/
def Carpet.Proper (F : Carpet E S) : Prop :=
  (∀ I live d, ExactFaces ((F.merlin I live).spell d)) ∧
  ∀ (K : Type) [Field K] [NumberField K], Unram S K →
    Nonempty (Survey S K) ∧
    ∀ s : Survey S K, ∃ N : Nation F.world K, N.survey = s ∧
      ∃ (p : Pointers N) (Y : Source (arena N)) (t : _), ClassicalSelmer N Y ∧
        Layers.Calibrated N t ∧
        ∀ (I : Finset ℝ) (live : ↑I ⊆ E.axes) (d : Chart w I) (J : Finset ℝ),
          J ⊆ I → J.Nonempty →
          ∃ X : Expansion ((E.loom I live).wire d) Y,
            Nonempty (Recipe ((F.merlin I live).spell d)
              ((E.loom I live).warp d) J p X) ∧
            Comparison X J.card ∧ Summit E.scope.toAlphabet N X J.card ∧
            Score.Replays N X J.card ∧ Score.Lengths X J.card ∧
            Layers.Layered t X J.card

def Engine.Delivers (E : Engine A b) : Prop :=
  ∀ S, (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ S → ∃ F : Carpet E S, F.Proper

def Result (A : Stock w) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ E : Engine A b, E.Delivers

end BSDSpec.Laurent

end OAI.NumberTheory.BirchSwinnertonDyer
