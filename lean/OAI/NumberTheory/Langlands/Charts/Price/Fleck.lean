module

public import OAI.NumberTheory.Langlands.SeamRecovery
public import OAI.NumberTheory.Langlands.BLine.Harm

/-! # Moving charts

Criteria in the raw projection argument toward P1 H1.6–7 (joint Jensen).
We use an ultrafilter to pass from finite prices to a priced seam.

* A `Fleck` prescribes, for classical parameters `z`, charts `x z` of the
  seam. It also specifies charts allowed above families of parameters
  (e.g. through small but varying blur at finite level).
* `Light` asks for harmonic rank, bounds, and a local classical
  continuity condition in terms of joint enlargements of charts.
* `Reflects` asks that finite-level prices against any static chart
  can be traced by weakly subharmonic functions.

Conclusion (in projection modules): rank of a projection is weakly
subharmonic. This uses second-order recovery against probes at negative
depth. There's no hypothesis of uniform convergence in the recovery
parameter, nor any exact-price formula against origins, nor any
estimate at finite level of the effects of changing a literal matrix on
a space of small rank. Instead we exploit increasing differences **at
the seam level** against origins shifted in full or in part.
 -/

@[expose] public section

noncomputable section
open Filter Topology Set

namespace OAI.NumberTheory.Langlands.Charts.Price


open scoped Ac
open BLine

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C}
variable {A B : Row C}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {ι : Type*}

/-- Bounds for both prices against the origin. -/
def Mild (P : H.Price) (M : ℝ → ℝ) (x : H A) : Prop :=
  ∀ J, 0 < J → P.Q x (H.origin A) J ≤ M J ∧ P.Q (H.origin A) x J ≤ M J

variable {P : H.Price}

namespace Recovery
variable (L : P.Recovery)

def r (x : H A) := rk (L.map x)

/-- Joint enlargement at low cost. -/
def Joint (M : ℝ → ℝ) (δ : ℝ) (x y : H A) : Prop :=
  ∃ z, P.Mild M z ∧
    P.Left x (aid _) z ∧ P.Left y (aid _) z ∧
    L.r z ≤ L.r x + δ ∧ L.r z ≤ L.r y + δ

end Recovery

/-- Classical chart choices and possible chart choices over parameter arrays. -/
structure Fleck (ι K : Type*) (H : Charts C) (A : Row C) where
  x : K → H A
  over : (ι → K) → Set (H A)

namespace Fleck

variable (L : P.Recovery) (F : Ultrafilter ι) (U : Set (BLine K)) (l : Fleck ι K H A)

structure Soft (M : ℝ → ℝ) : Prop where
  mild_x {z} : pt z ∈ U → P.Mild M (l.x z)
  mild {v : ι → K} : (∀ᶠ i in F, pt (v i) ∈ U) → ∀ y ∈ l.over v, P.Mild M y
  joint {z} : pt z ∈ U → ∀ δ > 0, ∃ D ∈ 𝓝 z,
    ∀ v : ι → K, (∀ᶠ i in F, v i ∈ D ∧ pt (v i) ∈ U) →
      ∀ y ∈ l.over v, L.Joint M δ (l.x z) y

structure Light : Prop where
  harm : HarmOn U (fun z => L.r (l.x z))
  rank {v : ι → K} : (∀ᶠ i in F, pt (v i) ∈ U) →
    ∀ y ∈ l.over v, Tendsto (fun i => L.r (l.x (v i))) F (𝓝 (L.r y))
  soft : ∃ M, l.Soft L F U M

end Fleck

def Fleck.Reflects (P : H.Price) (F : Ultrafilter ι) (U : Set (BLine K)) (l : Fleck ι K H A) :
    Prop :=
  ∀ J, 0 < J → ∀ y : H A, ∃ q : ι → K → ℝ, (∀ᶠ i in F, WPSHOn U (q i)) ∧
    ∀ v : ι → K, (∀ᶠ i in F, pt (v i) ∈ U) →
      ∃ x ∈ l.over v, Tendsto (fun i => q i (v i)) F (𝓝 (P.Q x y J))

end OAI.NumberTheory.Langlands.Charts.Price
