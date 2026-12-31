module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.TPPoles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Mixed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.MTest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# Point pair realization

Output for a pair of axes of a plate: seam bounds
(`Catalog.Sharp`, at the literal test cuts `Catalog.z`) and mixed image
bounds (`Edges.mmActor` matrix from marked points; limits from `Catalog.MixedRate`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open ED

variable {D P V R : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData]

/-- Matrix map as in `Edges.Box.mixed`. -/
def mmFn (x y : Mark R) (neg : Bool) (u : R × R) : R × R :=
  let m := Edges.mmActor x y neg
  (m false false * u.1 + m false true * u.2, m true false * u.1 + m true true * u.2)

/-- Mixed length with given source wire W and target slot Z. -/
def through (E : Point) [Module E.R R] (x y : Mark R) (neg : Bool)
    (W Z : AddSubgroup R) :=
  E.h (mmFn x y neg '' ((W : Set R) ×ˢ (W : Set R))) ((Z : Set R) ×ˢ (Z : Set R))

variable [Preorder P] [AddCommGroup P] [Module ℝ P]

/-- Pair seam law and costs of the mixed images modulo target slots.
The factor f typically accounts for passive axes and band mass. -/
structure Realized (c : Catalog D P) (μ : MixedRate D V)
    (E : Point) [Module E.R R]
    (H : P) (h : V → ℝ) (m : Bool → V → Mark R)
    (W : (Bool → P) → AddSubgroup R) (f : ℝ) : Prop where
  sharp : c.Sharp W (c.z W) (fun A => (E.h (A : Set R) {0}).toReal) f
  upper {d p q v w neg L} : c.Good d →
    q false = p false + (4 * h v) • H →
    q true = p true + (4 * h w) • H →
    μ d v w neg (c.width (q false)) (c.width (q true)) L →
    ∃ r : ℝ, 0 ≤ r ∧ through E (m false v) (m true w) neg (W p) (c.z W d q) = ENNReal.ofReal r ∧
      r ≤ L * f

variable {B : Type} [Lattice B] [AddCommGroup B] [Module ℝ B] [Poles B]

/-- A pair plate over a large pole domain B, without letters. -/
structure Plate (E : Point) [Module E.R R]
    (W : (Bool → B) → AddSubgroup R) (f : ℝ) : Prop where
  nonneg : 0 ≤ f
  meet (p q) : W (p ⊓ q) = W p ⊓ W q
  compact (p) : E.Compact (W p : Set R)
  size (p) : E.h (W p : Set R) {0} = ENNReal.ofReal (Poles.vol p * f)

/-- Promise about every pair plate compatible with the allowable multipliers.
Computes seam bounds on its restriction to a smaller pole domain P. -/
def Post (c : Catalog D P) (μ : MixedRate D V) (j : P → B)
    (E : Point) [Module E.R R]
    (H : P) (h : V → ℝ) (m : Bool → V → Mark R)
    (ok : (Bool → B) → Set R) : Prop :=
  ∀ ⦃W f⦄, Plate E W f →
    (∀ p q, ∀ x ∈ ok p, ∀ y ∈ W q, x * y ∈ W (p + q)) →
    c.Realized μ E H h m (fun p => W (j ∘ p)) f

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
