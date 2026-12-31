module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.PrincipalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI

-- internal

/-!
# Row symbols on fields

Some helpers for `PrincipalAPI`, shared between high-frequency
solver and para comparison. An array gives any matrix coefficient linear
operation from a two-jet to real matrices. Collect its degree-one and
degree-two symbols before and after multiplying by the factor i to that
degree, respectively.

Here we also put field versions of:

* the first coefficient identity (formal symmetry),
* chain rule for the principal symbol,
* periodicity/reality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

public section
noncomputable section

open Tay
open scoped Accelerate FastAdditive Matrix.Norms.Elementwise

/-- Extract one coefficient as an operator on (complexified) matrices. -/
@[expose] def rowCLM (w : Dr) : (Slot → Mat 4) →L[ℝ] Staff :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => row f w
      map_add' := by intros; ext; simp [row]
      map_smul' := by intros; ext; simp [row] }

/-- Degree one (omitting the factor i). -/
@[expose] def rowOne (a : Slot → Mat 4) (ξ : X 4) : Staff :=
  ∑ i, ξ i • row a (.one i)

/-- Degree two (including the factor i²). -/
@[expose] def rowTwo (a : Slot → Mat 4) (ξ : X 4) : Staff :=
  -(∑ i, ∑ j, (ξ i * ξ j) • row a (.two i j))

theorem principal_row (a g : Jt ℝ) (h : (met g).det ≠ 0) (ξ : X 4) :
    principal (met g) ξ = rowTwo (l a g) ξ := /-impl-/ by
  have e (i j) : row (l a g) (.two i j) = row (l 0 (base (met g))) (.two i j) := by
    ext
    simp only [row, Matrix.of_apply]
    rw [l_top h _ (by rfl)]
  simp only [principal, rowTwo, e]

@[expose] def piField (g : Met) (z : Loc) := principal (g z.1) z.2

/-- Differential of the pointwise expression, in both metric and frequency. -/
@[expose] def dpiField (g : Mat 4) (ξ : X 4) : Mat 4 × X 4 →L[ℝ] Staff :=
  fderiv ℝ (Function.uncurry principal) (g, ξ)

section
open ContinuousLinearMap
variable {g : Met} {z : Loc} (ht : Temporal (g z.1)) (hg : DifferentiableAt ℝ g z.1)
include ht hg

theorem piField_der :
    HasFDerivAt (piField g)
      ((dpiField (g z.1) z.2).comp
        (((fderiv ℝ g z.1).comp (fst ℝ _ _)).prod (snd ℝ _ _))) z := /-impl-/
  ((principal_smooth _ ht).differentiableAt (by simp)).hasFDerivAt.comp z
    (f := fun w : Loc => (g w.1, w.2))
    ((hg.hasFDerivAt.comp z hasFDerivAt_fst).prodMk hasFDerivAt_snd)

theorem piField_fderiv (v : Loc) :
    fderiv ℝ (piField g) z v = dpiField (g z.1) z.2 (fderiv ℝ g z.1 v.1, v.2) := /-impl-/
  DFunLike.congr_fun (piField_der ht hg).fderiv v

theorem piField_nk (i) :
    nk i (piField g) z = dpiField (g z.1) z.2 (0, axis (X 4) i) := /-impl-/ by
  change fderiv ℝ (piField g) z (0, axis (X 4) i) = _
  simp only [piField_fderiv ht hg, map_zero]

end

/-- Formal symmetry in field notation. -/
theorem first_coeff_at {g : Met} {x : X 4} (ht : Temporal (g x)) (ξ : X 4) :
    rowOne (d (atx g x)) ξ + star (rowOne (d (atx g x)) ξ) =
      -∑ i, pd i (fun ζ => dpiField (g x) ζ (len x • pd i g x, 0)) ξ := /-impl-/ by
  have e : mat (atx g x) .val = g x := mat_jet_val ..
  have e₁ (i) : mat (atx g x) (.one i) = len x • pd i g x := by
    simp [atx, mat_jet, Dr.word, pds]
  have e₂ (ζ) (v) :
      fderiv ℝ (fun h => principal h ζ) (g x) v = dpiField (g x) ζ (v, 0) :=
    DFunLike.congr_fun (((principal_smooth ζ ht).differentiableAt (by simp)).hasFDerivAt.comp (g x)
      (f := fun b => (b, ζ)) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const ζ _))).fderiv v
  have h := first_coeff_core ξ (atx g x) (e.symm ▸ ht)
  simpa only [rowOne, e, e₁, e₂] using h

variable {k : ℕ} {a g : Met}

theorem piField_reality (hp : DSS.Per k g) : Reality k (piField g) := /-impl-/ by
  intro i j
  constructor
  · intro x _ ξ
    dsimp only [PDO.entry, piField]
    rewrite [← neg_one_smul ℝ ξ, principal_homo, neg_sq, one_pow, one_smul]
    exact (principal_real (g x) ξ i j).symm
  · intro ξ x
    dsimp only [PDO.entry, piField]
    rw [hp x]

theorem leftSub_reality (ha : DSS.Per k (atx a)) (hg : DSS.Per k (atx g)) :
    Reality k (leftSub a g) := /-impl-/ by
  intro i j
  constructor
  · intro x _ ξ
    simp only [PDO.entry, leftSub, Matrix.smul_apply, Matrix.sum_apply]
    simp [row]
  · intro ξ x
    dsimp only [PDO.entry, leftSub]
    rw [ha x, hg x]

theorem row_reality {f : X 4 → Slot → Mat 4} (hf : DSS.Per k f) (w : Dr) :
    Reality k (fun z => row (f z.1) w) := /-impl-/ by
  intro i j
  constructor
  · intro x _ ξ
    simp [PDO.entry, row]
  · intro ξ x
    dsimp only [PDO.entry]
    rw [hf x]

theorem leftZero_reality (ha : DSS.Per k (atx a)) (hg : DSS.Per k (atx g)) :
    Reality k (leftZero a g) := /-impl-/
  row_reality (f := fun x => l (atx a x) (atx g x))
    (fun x => by dsimp only; rw [ha x, hg x]) _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
