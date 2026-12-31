module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailBasic

/-!
# Energy via triangles in the stabilized system

In `transfer:height` we get energy as intercept of active height.
Here is the additional characterization as the triangle-rank formula
of `stabilization:affine` in that **same** system (where we witness
“yields a stabilized system” by `Book` of `Imprint`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint

open Langlands

open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable (G) in
/-- Chart given by quotient by base slot, on a packet. Use for `width > 0`, base placed on fresh epochs
for reading the height but possibly arbitrary for reading ranks. -/
structure Page where
  p : PacketName
  base : MP G ℝ

def Page.width (P : Page G) := P.p.width - P.base.mass

namespace Book

variable (B : Book G) (P Q : Page G)

def denominator : B.carrier.pred (Mat.prod P.p.shape Q.p.shape) :=
  B.carrier.rect (B.slot P.p P.base) ⊤ ⊔ B.carrier.rect ⊤ (B.slot Q.p Q.base)

def plate (i : ℝ) (X Y : Profile G) :=
  B.carrier.rect
    (B.slot P.p (P.base + .single i X))
    (B.slot Q.p (Q.base + .single i Y)) ⊔ B.denominator P Q

def amount {κ : Type} [Fintype κ] (i : κ → ℝ) (X Y : κ → Profile G) : ℝ :=
  B.carrier.len (B.denominator P Q ⊔
    Finset.univ.sup fun k => B.plate P Q (i k) (X k) (Y k))
  - B.carrier.len (B.denominator P Q)

/-- Profiles (including arbitrary measurable strips) passing the
triangle test with the indicated ages. -/
def Edge (f X Y : Profile G) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧
    (∀ r, X r ≤ a) ∧ (∀ v, Y v ≤ b) ∧
    ∀ r ∈ tsupport X, ∀ v ∈ tsupport Y,
      b + a / TimeGroup.scale (v * r⁻¹) < f (v * r⁻¹)

/-- Rank supremum over triangle rectangles. To accommodate different
definitions of generators: upper bound for arbitrary patches, sharp
already for elementary strips (over open Jordan cells). -/
structure TriangleNumber (f : Profile G) (n : ℝ) : Prop where
  upper {κ : Type} [Fintype κ] (i : κ → ℝ) (X Y : κ → Profile G)
      (pass : ∀ k, Edge f (X k) (Y k)) :
    B.amount P Q i X Y ≤ n
  sharp (E : Set ℝ) (infinite : E.Infinite) (x : ℝ) (lt : x < n) :
    ∃ (κ : Type) (_ : Fintype κ) (i : κ → ℝ) (s t : κ → Strip G),
      (∀ k, i k ∈ E) ∧ (∀ k, Test f (s k) (t k)) ∧ x < B.amount P Q i (fun k => (s k).profile)
        (fun k => (t k).profile)

/-- Stabilized system with active height, energy and number formula.
Use triangle equality on lsc representative; value on Jordan profiles
does not depend on this choice (`market.congr`). -/
structure Reads (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞)
    (N : Profile G → ℝ → ℝ → ℝ) : Prop where
  price (j : ℝ) (p : PacketName) (b : MP G ℝ) (_ : ∀ i ∈ b.support, i < j)
      (f : Profile G) :
    B.gauge j (B.slot p (b + Finsupp.single j f)) = h (p.width - b.mass) f
  triangle (P Q : Page G) (ne : P.p.wire ≠ Q.p.wire) (f : Profile G)
      (lsc : LowerSemicontinuous f) :
    B.TriangleNumber P Q f (N f P.width Q.width)
  market : Market N
  energy (f : Profile G) (j : f.Jordan) : E f.signal = intercept N f

end Book

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint
