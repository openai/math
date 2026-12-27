module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal

/-!
# Radial data for the regulator

`Wind`: raw radial-unfolding hypothesis for a table/primitive/Dirichlet
coefficients. Suitable also for character-weighted calculations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



open scoped Real

def ray (θ r : ℝ) : ℂ := r * Complex.exp (θ * Complex.I)

abbrev Heap (d : ℕ) := {A : Mat ℤ // A.det = d}

/-- Right action on integral matrices of determinant d. -/
def swing {d} (A : Heap d) (γ : Mob) : Heap d :=
  ⟨A.val * ↑γ, by simp [A.property]⟩

/-- Complete set of reps (including trivial-stabilizer assertion). -/
def Covers {d} {ι : Type} (R : ι → Heap d) : Prop :=
  Function.Bijective fun p : ι × Mob => swing (R p.1) p.2

def Jump {E : Type*} [Add E] [TopologicalSpace E] (f : ℝ → E) (a : E) : Prop :=
  ∃ b, Tendsto f (𝓝[>] 0) (𝓝 b) ∧ Tendsto f atTop (𝓝 (b + a))

abbrev ChartTable (D : ℕ) := Label D → Tile D → Tile D → ℂ

def fleck {D} (C : ChartTable D) (M : Label D) (A : Mat ℤ) :=
  C M (tile D (A 0)) (tile D (A 1))

/-- A chart table of parity `(-1)^(n+1)` suitable for unfolding. -/
structure Blows {D} (n : ℕ) (C : ChartTable D) : Prop where
  cov (M : Label D) (g : Step D) (P Q : Tile D) :
    C (M * incl D g) (display (incl D g) P) (display (incl D g) Q) = C M P Q
  neg_left (M P Q) : C M (-P) Q = (-1)^(n+1) * C M P Q
  neg_right (M P Q) : C M P (-Q) = (-1)^(n+1) * C M P Q
  support (M P Q) : box P Q = 0 → C M P Q = 0

/-- Radial condition giving Dirichlet coefficient `a d` on unfolding. -/
def Swell {D} [NeZero D] (C : ChartTable D) (K : Label D → ℂ → ℂ)
    (a : ℕ → ℂ) (d : ℕ) : Prop :=
  ((∀ M (A : Heap d), fleck C M A.val = 0) ∧ a d = 0)
  ∨ ∃ (ι : Type) (_ : Fintype ι) (R : ι → Heap d),
    Covers R ∧
    ∀ θ ∈ Set.Ioo 0 π,
      Jump (fun r => ∑ i, ∑ M, fleck C M (R i).val *
            K M (mz (R i).val.adjugate (ray θ r))) (a d)

/-- Raw data; primitives, table, radial condition. Covariance
of `dK` will be imposed / derived later from geometry. -/
structure Wind {D} [NeZero D] (n : ℕ) (C : ChartTable D)
    (K : Label D → ℂ → ℂ) (a : ℕ → ℂ) : Prop
    extends Blows n C where
  radial (d : ℕ) : 0 < d → Swell C K a d

lemma Jump.cast {f : ℝ → ℝ} {a} (h : Jump f a) : Jump (fun r => (f r : ℂ)) a :=
  let ⟨b,h₁,h₂⟩ := h
  ⟨b, h₁.ofReal, by simpa using h₂.ofReal⟩

lemma Jump.const_mul {f : ℝ → ℂ} {a} (h : Jump f a) (z : ℂ) :
    Jump (fun r => z * f r) (z * a) :=
  let ⟨b,h₁,h₂⟩ := h
  ⟨z*b, h₁.const_mul _, by rw [← mul_add]; exact h₂.const_mul _⟩

lemma Jump.sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℂ} {a : ι → ℂ} (h : ∀ i, Jump (f i) (a i)) :
    Jump (fun r => ∑ i, f i r) (∑ i, a i) := by
  choose b h₁ h₂ using h
  refine ⟨∑ i, b i, tendsto_finsetSum _ (fun i _ => h₁ i), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact tendsto_finsetSum _ (fun i _ => h₂ i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
