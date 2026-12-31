module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Tube
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Mooring

/-!
Local projections, and comparison via projection.

Definitions for a single depth.
See `Genuine` for depth towers of projections.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP FIN Marquetry

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

open Palace
open scoped NNReal

variable {E : Point} {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    {T : Point.Transfer (fun _ => E) u s κ}
    {J : Finset ℕ}

namespace Tube
variable (b : Tube T J)

/-- Low slot, with maps to both nominal and test input (root). -/
abbrev Low (i : ↥J) := b.Cell .base i
abbrev Nom (i : ↥J) := b.Cell .glass i
abbrev Leaf (i : ↥J) := T.Obj fun n => (b.seat n).leaf i

def fall (i) : b.Low i →ₗ[T.target.R] b.Nom i :=
  T.lin fun n => (b.seat n).fall i

def rise (i) : b.Low i →ₗ[T.target.R] b.Root i :=
  T.lin fun n => (b.seat n).rise i

def peel (i) : b.Twig i →ₗ[T.target.R] b.Leaf i :=
  T.lin fun n => (b.seat n).peel i

abbrev Leaves := T.Obj fun n => ∀ i, (b.seat n).leaf i

variable (f : b.Stamps)

/-- Peel the test output. -/
def trim : b.test f →ₗ[T.target.R] b.Leaves :=
  (T.lin fun n => (b.seat n).shave) ∘ₗ (b.test f).subtype

/-- Lengths of test, peeled test, split kernel. -/
structure Measure (q r : ℕ) : Prop where
  stone : T.target.Stone (b.test f)
  test : T.target.length (b.test f) = q + r
  peeled : T.target.length (b.trim f).range = q
  split : T.target.length (b.trim f).ker = r

end Tube

variable {L X : Type} [AddCommGroup X] [Module T.target.R X]

/-- Projection on ports. The source amplified by Δ, the target
by Δ and Bool. -/
structure Link (m : Mooring T.target L X) (b : Tube T J) (Δ : Type) where
  via (i : ↥J) : (Δ → m.cabin i) →ₗ[T.target.R] Δ → Bool → b.Low i

namespace Link
variable {m : Mooring T.target L X} {b : Tube T J} {Δ : Type} (g : Link m b Δ)

def project (i : ↥J) (x : Δ → m.cabin i) (j : Δ) (k : Bool) : b.Root i :=
  b.rise i (g.via i x j k)

/-- Single-edge property of projection. -/
def Respects (label : Edge J → L) (f : b.Stamps) : Prop :=
  ∀ (e : Edge J) x y, (∀ j, m.tie e.x e.y (label e) (x j) (y j)) →
    ∀ j k, b.Pass f e (g.project e.x x j k) (g.project e.y y j k)

/-- Comparison by projection.

Gives the arrow comparing solution and test. Isomorphism to peeled,
and splitting. -/
def Compares (f : b.Stamps) : Prop :=
  ∃ α : (Δ → X) →ₗ[T.target.R] Δ → Bool → b.test f,
    Cleaves (b.trim f) α ∧
    ∀ z j k i, b.proj .wood i (α z j k) =
      b.out i (g.project i (fun t => m.tag i (z t)) j k)

def nominal (i : ↥J) : (Δ → m.cabin i) →ₗ[T.target.R] Δ → Bool → b.Nom i :=
  (LinearMap.piMap fun _ => LinearMap.piMap fun _ => b.fall i) ∘ₗ g.via i

/-- Projection to nominal is a prefix isomorphism. -/
structure Prefix (i : ↥J) (d : ℝ≥0) (a : ℝ≥0∞) : Prop where
  through : Surjective (m.through i d)
  stone : T.target.Stone (b.Nom i)
  length : T.target.length (b.Nom i) = a
  iso : ∃ e : (Δ → m.box i d) ≃ₗ[T.target.R] (Δ → Bool → b.Nom i),
    ∀ x, e (fun t => m.through i d (x t)) = g.nominal i x

/-- Peeled projection zero at this vertex. -/
def Dark (i : ↥J) (z : Δ → X) : Prop :=
  ∀ j k, b.peel i (b.out i (g.project i (fun t => m.tag i (z t)) j k)) = 0

/-- A solution "projects" to zero at this vertex.

In a specific, multivalued sense, through nominal prefix identification
and then correspondence at the vertices. This uses only the
port-to-nominal projection; doesn't depend on which low lifts are used
by the actual projection. -/
def Ghost (i : ↥J) (z : Δ → X) : Prop :=
  ∀ j k, ∃ w, b.fall i w = g.nominal i (fun t => m.tag i (z t)) j k ∧
    b.peel i (b.out i (b.rise i w)) = 0

end Link

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
