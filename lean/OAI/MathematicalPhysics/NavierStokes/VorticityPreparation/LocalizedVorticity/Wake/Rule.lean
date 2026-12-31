module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.Geometry
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.WashStatement

/-!
# Recipient wash API

Additional reach guarantee for a centered wash with a wake-friendly
aperture. All the geometry (`N, L, B`, radii, dirt) in cell units;
the reach refers to uncut probes on the very score.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity

open scoped FastNormed FastVector

namespace Wake

open Wash

/-! ## Chart in wash (cell) coordinates -/

def Box (r : ℝ) : Set R3 := {x | ∀ i, |x i| ≤ r}

def harbor (L : ℝ) : R3 := (L / 8) • unitVec 1

theorem harbor_norm {L : ℝ} (hL : 0 ≤ L) : ‖harbor L‖ = L / 8 := by
  rw [harbor, norm_smul, norm_unitVec, mul_one, Real.norm_of_nonneg (by pay [hL])]

/-- Location of possible dirt inside the retained box. Only the
upper bounds matter for cleaning. -/
def Span (L : ℝ) (x : R3) : Prop :=
  ∀ i, x i ≤ (3 / 100) * L

def Dirty (R : ℝ) (f : VF) (b : ℝ) : Set R3 := {x ∈ Box R | b < ‖f x‖}

structure Touch (N : ℝ) (A : Set R3) (v : R3) : Prop where
  lat : LatticePoint N v
  hit : ∃ x ∈ Cube N v, x ∈ A

/-- Only certain lattice cubes contain possible dirt; require that
next-door lanes in `y` or `z` remain untouched. -/
structure Thin (N L : ℝ) (A : Set R3) : Prop where
  span : ∀ x ∈ A, Span L x
  sparse : ∀ {v w}, Touch N A v → Touch N A w →
    ∀ i, i ≠ 0 → v i ≠ w i → 2 * N ≤ |v i - w i|

abbrev loss (N : ℝ) := N ^ 6

theorem Box.mono {r s : ℝ} (hrs : r ≤ s) : Box r ⊆ Box s :=
  fun _ hx i => (hx i).trans hrs

theorem Box.norm {x R} (hx : x ∈ Box R) : ‖x‖ ≤ 3 * R := norm_le_three_mul R hx

/-- Endpoint rule of one wash, cell units. `M` bounds the probe input. -/
structure Clean (N L B : ℝ) (f g : VF) (M : ℝ) : Prop where
  bound : SupLe g (N ^ 60 * M)
  shield {R b} :
    dust N * (N ^ 60 * M) ≤ b → R ≤ (1 / 50) * L →
    (∀ x, ‖x - harbor L‖ ≤ R → ‖f x‖ ≤ b) →
    ∀ x, ‖x - harbor L‖ ≤ R - loss N → ‖g x‖ ≤ b + N ^ (-100 : ℝ) * b
  survives {R b} :
    dust N * (N ^ 60 * M) ≤ b → R ∈ Icc ((19 / 100) * L) ((1 / 5) * L) →
    Thin N L (Dirty R f b) →
    ∀ x ∈ Dirty (R - loss N) g (L ^ 200 * b),
      ∃ v, WashSink N v ∧ ‖v‖ ≤ B ∧ Touch N (Dirty R f b) v ∧ ‖x - v‖ < 4 * D N

def glass (p : Cell) (f : VF) : VF := fun x => f (p.h • x)

def Rule (p : Cell) (L B : ℝ) (f g : VF) : Prop :=
  ∀ ⦃M⦄, SupLe f M → Clean p.N L B (glass p f) (glass p g) M

open Lens

structure Rinse {ι : Type} [Fintype ι] (p : Cell) (r : Rig) (L B : ℝ)
    (k : WashKit) (c : ι → R3) (a b : ℝ) (M : Cable ι ι) : Prop where
  left : M.score.a = a
  right : M.score.b = b
  works : M.Works p r.pay r.work p.groupBudget (p.port ∘ c) (p.port ∘ c) (Valid p)
  output {e v} : Env.Allowed p M.score.I e → Valid p v →
    WashResult p k id (fun _ => .center) v (M.out e v) ∧
    ∀ {f}, WellField p.L f →
      Rule p L B f (probe p.toRoom M.score e
        (v.mass p.toRoom (p.port ∘ c) false) f M.score.b)

abbrev seat (p : Cell) (B : ℝ) := p.h * B / 100

def Supply (p : Cell) (r : Rig) (L B : ℝ) : Prop :=
  ∃ k : WashKit, k.Good p.N ∧
    ∀ {ι : Type} [Fintype ι] {c : ι → R3}, Seated p (seat p B) c →
      (∀ i, WashSink p.N (p.h⁻¹ • c i)) →
      ∀ {a b}, b - a ∈ Icc (p.tick r) 1 →
      ∃ M, Rinse p r L B k c a b M

class WakeAPI : Prop where
  supply : ForPockets fun p r R =>
    ∀ {L B}, 0 < B → 1000 ≤ p.h * B → 1000 * B ≤ L → L ≤ p.N * B →
      p.h * L ≤ R → Supply p r L B

end Wake
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
