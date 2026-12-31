module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Stamp

/-!
Transfer of the finite comparison test slots.

At a fixed depth. We have slots at each level; here `n` indexes
samples (the projection statement will use levels given by p and n).
Includes the **incidence** criterion for the test (`Tube.IncK`).
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP FIN Marquetry

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {E : Point} {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    (T : Point.Transfer (fun _ => E) u s κ)

structure Tube (T : Point.Transfer (fun _ => E) u s κ) (J : Finset ℕ) where
  -- T-indexed
  seat : ℕ → Seat E.R J

namespace Tube
variable {T} {J : Finset ℕ} (b : Tube T J)

abbrev Stamps := ∀ n, Stamp (b.seat n)

/-- A slot. -/
abbrev Cell (l : Layer) (i : ↥J) := T.Obj fun n => (b.seat n).cold l i
abbrev Root (i : ↥J) := b.Cell .brick i
abbrev Twig (i : ↥J) := b.Cell .wood i

/-- Vertex data. -/
abbrev Line (l : Layer) := T.Obj fun n => ∀ i, (b.seat n).cold l i

def proj (l) (i : ↥J) : b.Line l →ₗ[T.target.R] b.Cell l i :=
  T.lin fun _ => LinearMap.proj i

def out (i) : b.Root i →ₗ[T.target.R] b.Twig i :=
  T.lin fun n => (b.seat n).restore i

def restore : b.Line .brick →ₗ[T.target.R] b.Line .wood :=
  T.lin fun n => LinearMap.piMap (b.seat n).restore

variable (f : b.Stamps)

/-- Test output. -/
def test : Submodule T.target.R (b.Line .wood) :=
  T.submodule fun n => (f n).result

/-- Single-edge incidence. -/
def Pass (e : Edge J) (v : b.Root e.x) (w : b.Root e.y) : Prop :=
  ∀ᶠ ω in T.env, (T.rep v ω, T.rep w ω) ∈ (f (T.idx ω)).edge e

/-- The incidence criterion.

So, on inputs (`brick`) modulo some vertex blur, we really have an
incidence kernel realizing the test, with the incidences obtained by
pushing down each edge. This is used in a context where every test
output already comes from some input satisfying all incidences. -/
def IncK : Prop :=
  ∃ N : ∀ i, Submodule T.target.R (b.Root i),
    (∀ i, T.target.Compact (N i : Set (b.Root i))) ∧
    (∀ i, N i ≤ (b.out i).ker) ∧
    ∀ a : b.Line .brick,
      (∀ e : Edge J, ∃ v ∈ N e.x, ∃ w ∈ N e.y,
        b.Pass f e (b.proj .brick e.x a + v) (b.proj .brick e.y a + w)) →
      b.restore a ∈ b.test f ∧
      (b.restore a = 0 → ∀ i, b.proj .brick i a ∈ N i)

end Tube

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
