module

public import OAI.NumberTheory.Langlands.FramedDefs
public import OAI.NumberTheory.Langlands.Digit.Physical

/-!
Digit path associated to frames. We keep the ambient lattice calculation
inside the rational frame space: bracket kernels are plain ideals there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

/-- Columns as linear map. -/
def cols [Fintype κ] (m : Matrix ι κ R) : (κ → A) →ₗ[A] (ι → R) :=
  (Matrix.mulVecLin m).restrictScalars A ∘ₗ LinearMap.compLeft (Algebra.linearMap A R) κ

/-- Vectors zero to depth d. -/
def deep (p : ℕ) [Fact p.Prime] (ι : Type) (d : ℝ) :
    Submodule (AinfC p) (ι → FrameC p) :=
  Submodule.pi Set.univ (fun _ => (ideal p d).restrictScalars _)

variable [Fintype ι] [DecidableEq ι]

/-- Framed lattice at depth d. -/
def span (d : ℝ) (x : Fr p ι) : Submodule A (ι → R) :=
  LinearMap.range (cols x.val) ⊔ deep p ι d

variable (g b : GL ι ℚ_[p])

def ratCol (i : ι) : lat g :=
  ⟨lin g (Pi.single i 1), by rw [mem_lat, LinearEquiv.symm_apply_apply]; simp [Pi.norm_single]⟩

/-- Use the rational columns to present the digit module. -/
def present : (ι → A) →ₗ[A] DA p (Rel g b) :=
  (Pi.basisFun A ι).constr A (fun i => DA.ι p (digit g b (ratCol g i)))


/-- Digit columns map. -/
def dp : (ι → A) →ₗ[A] Loc p (DA p (Rel g b)) :=
  inc p _ ∘ₗ present g b

/-- Shape of an intermediate lattice on the digit window g/b. -/
def shape (X : Submodule A (ι → R)) : Raw p (DA p (Rel g b)) :=
  (X.comap (cols (rat g).val)).map (dp g b)

/-- Raw representative of a framed lattice at given depth. -/
def raw (x : Fr p ι) (d : ℝ) : Raw p (DA p (Rel g b)) :=
  shape g b (span d x)

/-- The digit path. -/
def path (M : ℝ → Fr p ι) (t : ℝ) : DShell p (Rel g b) :=
  fun u => raw g b (M u) (t * Real.exp (-u))

end OAI.NumberTheory.Langlands.Fr
