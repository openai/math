module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Root charts

A root chart over selected coordinates (unramified on a principal open).
Costs only charge its defining integer polynomials.
Represent a closed irreducible variety as closure of a component of such a chart;
complexity via minimal chart cost.

Using *Arithmetic estimates*, e.g. its actual `Equations`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Set MvPolynomial OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds

structure Root (ι : Type) where
  σ : Groups.FI
  idx : σ → ι
  inj : Function.Injective idx
  e : ReturnBounds.Equations idx
  fresh : e.Fresh

variable {ι : Type}

namespace Root

variable (r : Root ι)

/-- Defining polynomial costs. -/
def Size (d h : ℝ) : Prop :=
  ∀ i, Arith.IntMvSize d h (r.e.P i)

/-- Integer polynomial equation on ambient space. Zero on selected coordinates. -/
def raw (i : ι) : MvPolynomial ι ℤ :=
  rename (fun j ↦ Option.elim j i r.idx) (r.e.P i)

theorem raw_idx (j : r.σ) : r.raw (r.idx j) = 0 := by
  rw [raw, r.e.selected, map_sub, rename_X, rename_X]
  exact sub_self _

theorem aeval_raw {R : Type} [CommRing R] (x : ι → R) (i : ι) :
    aeval x (r.raw i) = r.e.value i (x ∘ r.idx) (x i) := by
  rw [raw, aeval_rename, ReturnBounds.Equations.value]
  have h : x ∘ (fun j ↦ Option.elim j i r.idx) =
      fun j ↦ Option.elim j (x i) (x ∘ r.idx) := by
    funext j
    cases j <;> rfl
  rw [h]

variable [Fintype ι]

/-- Inequation. -/
def denom : MvPolynomial ι ℤ :=
  rename r.idx r.e.D

/-- Solution set. -/
def base : Set (ι → ℂ) :=
  {x | r.e.Solves (x ∘ r.idx) x}

theorem mem_base {x : ι → ℂ} :
    x ∈ r.base ↔ (∀ i, aeval x (r.raw i) = 0) ∧ aeval x r.denom ≠ 0 := by
  simp only [aeval_raw, denom, aeval_rename, ← isUnit_iff_ne_zero]
  exact ⟨fun h ↦ ⟨h.value, h.good⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- Closure of component at x (analytic topology). -/
def hull (x : ι → ℂ) : Set (ι → ℂ) :=
  closure (connectedComponentIn r.base x)

/-- Representing Z as closure of a component.
The component itself will then be `Z ∩ r.base`. -/
def Represents (Z : Set (ι → ℂ)) : Prop :=
  ∃ x ∈ r.base, r.hull x = Z

end Root

variable [Fintype ι]

/-- Minimum chart size. Used only on closed irreducible varieties defined
over algebraic numbers, which we'll show have such representations. -/
def complexity (Z : Set (ι → ℂ)) : ℕ :=
  sInf {n : ℕ | ∃ r : Root ι, r.Represents Z ∧ r.Size n n}

theorem Root.Represents.complexity_le {r : Root ι} {Z : Set (ι → ℂ)}
    (hz : r.Represents Z) {n : ℕ} (h : r.Size n n) : complexity Z ≤ n :=
  Nat.sInf_le ⟨r, hz, h⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
