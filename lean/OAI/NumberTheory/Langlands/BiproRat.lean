module

public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.BiproConcrete
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Scalar matrices on copies of an object

`bipro.scalar X M` applies the rational matrix `M` to a column indexed by its
source. This construction respects composition, is natural in `X`, and is
preserved by all additive functors between rational-linear categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [QLinear C] {X Y : C}
variable {ι : Type*} {κ : Type*} {μ : Type*}

namespace bipro

section

variable [Finite ι] [Finite κ]

@[simp] theorem entry_qsmul {A : ι → C} {B : κ → C} (q : ℚ)
    (f : Mor (bipro A) (bipro B)) (j i) :
    entry (q • f) j i = q • entry f j i := by simp [entry]

/-- Apply a scalar matrix. -/
def scalar (X : C) (M : Matrix κ ι ℚ) : Mor (bipro (fun _ : ι => X)) (bipro (fun _ : κ => X)) :=
  matrix (fun j i => M j i • aid X)

@[simp] theorem entry_scalar (X : C) (M : Matrix κ ι ℚ) (j i) :
    entry (scalar X M) j i = M j i • aid X := entry_matrix ..

@[simp] theorem scalar_add (X : C) (M N : Matrix κ ι ℚ) :
    scalar X (M + N) = scalar X M + scalar X N :=
  ext fun _ _ => by simp [add_smul]

@[simp] theorem scalar_zero (X : C) :
    scalar X (0 : Matrix κ ι ℚ) = 0 :=
  ext fun _ _ => by simp

@[simp] theorem scalar_qsmul (X : C) (q : ℚ) (M : Matrix κ ι ℚ) :
    scalar X (q • M) = q • scalar X M :=
  ext fun _ _ => by simp [mul_smul]

def scalarLinear (X : C) :
    Matrix κ ι ℚ →ₗ[ℚ] Mor (bipro (fun _ : ι => X)) (bipro (fun _ : κ => X)) where
  toFun := scalar X
  map_add' := scalar_add X
  map_smul' := scalar_qsmul X

@[simp] theorem scalar_neg (X : C) (M : Matrix κ ι ℚ) :
    scalar X (-M) = -scalar X M := map_neg (scalarLinear X) _

@[simp] theorem scalar_sub (X : C) (M N : Matrix κ ι ℚ) :
    scalar X (M - N) = scalar X M - scalar X N := map_sub (scalarLinear X) ..

theorem scalar_sum (X : C) (s : Finset μ) (f : μ → Matrix κ ι ℚ) :
    scalar X (∑ i ∈ s, f i) = ∑ i ∈ s, scalar X (f i) := map_sum (scalarLinear X) ..

@[simp] theorem scalar_one [DecidableEq ι] (X : C) :
    scalar X (1 : Matrix ι ι ℚ) = aid (bipro (fun _ : ι => X)) := by
  apply ext
  intro j i
  by_cases h : j = i
  · subst j; simp
  · simp [entry_aid_ne _ h, h]

theorem scalar_mul [Fintype μ] (X : C) (M : Matrix κ μ ℚ) (N : Matrix μ ι ℚ) :
    scalar X (M * N) = scalar X N ≫ₐ scalar X M := by
  apply ext
  intro j i
  rw [entry_seq, entry_scalar, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by
    rw [entry_scalar, entry_scalar, Mor.seq_qsmul, Mor.seq_aid, mul_smul]

theorem scalar_natural (f : Mor X Y) (M : Matrix κ ι ℚ) :
    map (fun _ : ι => f) ≫ₐ scalar Y M = scalar X M ≫ₐ map (fun _ : κ => f) :=
  ext fun _ _ => by simp

theorem scalar_injective (X : C) (h : ¬ IsZeroA X) :
    Function.Injective (scalar X (ι := ι) (κ := κ)) := by
  intro M N e
  apply Matrix.ext
  intro j i
  have he : M j i • aid X = N j i • aid X := by rw [← entry_scalar, ← entry_scalar, e]
  exact smul_left_injective ℚ h he

theorem scalar_sends [Abel C] (M : Matrix κ ι ℚ) (S : Sb X) :
    (scalar X M).Sends (Sb.prodPi (fun _ => S)) (Sb.prodPi (fun _ => S)) := by
  rw [sends_iff_entry]
  intro j i x hx
  rw [entry_scalar, Mor.qsmul_apply, Mor.aid_apply]
  exact S.qsmul_mem _ hx

end

section

variable [Fintype ι] [Finite κ]

theorem lift_scalar (f : ι → Mor X Y) (M : Matrix κ ι ℚ) :
    lift f ≫ₐ scalar Y M = lift (fun j => ∑ i, M j i • f i) := by
  apply ext_in
  intro j
  rw [Mor.seq_assoc, scalar, matrix_proj, lift_desc, lift_proj]
  simp

theorem scalar_desc (M : Matrix ι κ ℚ) (f : ι → Mor X Y) :
    scalar X M ≫ₐ desc f = desc (fun j => ∑ i, M i j • f i) := by
  apply ext_out
  intro j
  rw [← Mor.seq_assoc, scalar, incl_matrix, lift_desc, incl_desc]
  simp

theorem scalar_apply [Abel C] (X : C) (M : Matrix κ ι ℚ) (x : El (bipro (fun _ : ι => X))) :
    scalar X M x = tuple (fun j => ∑ i, M j i • proj (fun _ : ι => X) i x) := by
  simp [scalar, matrix_apply]

theorem scalar_tuple [Abel C] (X : C) (M : Matrix κ ι ℚ) (x : ι → El X) :
    scalar X M (tuple x) = tuple (fun j => ∑ i, M j i • x i) := by
  simp [scalar_apply]

variable [DecidableEq ι]

theorem scalar_diagonal (X : C) (d : ι → ℚ) :
    scalar X (Matrix.diagonal d) = map (fun i => d i • aid X) := by
  apply ext
  intro j i
  by_cases h : j = i
  · subst j; simp
  · simp [entry_map_ne _ h, h]

def scalarAlgHom (X : C) :
    Matrix ι ι ℚ →ₐ[ℚ] Mor (bipro (fun _ : ι => X)) (bipro (fun _ : ι => X)) where
  toFun := scalar X
  map_mul' := scalar_mul X
  map_one' := scalar_one X
  map_add' := scalar_add X
  map_zero' := scalar_zero X
  commutes' q := by
    rw [Algebra.algebraMap_eq_smul_one, scalar_qsmul, scalar_one, Mor.algebraMap_eq]

end

end bipro

open bipro

theorem AF.biproIso_scalar [Finite ι] [Finite κ] {D : Ac} [QLinear D]
    (F : AF C D) (X : C) (M : Matrix κ ι ℚ) :
    F.map (scalar X M) ≫ₐ (F.biproIso _).hom =
      (F.biproIso _).hom ≫ₐ scalar (F X) M := by
  simp [scalar, F.biproIso_matrix]

end OAI.NumberTheory.Langlands
