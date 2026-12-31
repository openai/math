module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Spin two Weyl complex in the right frame

ADS qecho, spin two equation; qres, free system. Core algebraic operators.

The cylinder is signature `-+++`, orientation time then spatial frame. Unit
sphere radius. Use the **right** spatial frame of `Common.Empty.Base`, so the
frame commutator has coefficients `−2 ε`. Curvature convention of EE, as a
covariant four-tensor in this frame. `W` has Weyl symmetries (`IsW`).
Space-time axes `Fin 4`, time at `0`, spatial `Fin 3` at `i.succ`.

For a chosen chirality `χ` (a square root of `−1`), the chiral field
`C = electric W − χ • magnetic W` is a symmetric trace-free spatial tensor.
We encode it as a 3×3 matrix. The chiral equation and compatibility equation
are

```
(dirac C)              = (∂ₜ C + χ symcurl C, div C)
(compat (b, v))        = div b − ∂ₜ v − (χ/2) curl v.
```

All inputs here are **pointwise** (first order jets) and all derivative inputs
are *bare* frame derivatives, not covariant derivatives: just differentiate
the components as scalars along the frame vectors.

* `R4`, `IsW`, `electric`, `magnetic`, `pack`, `chiral`, `both`
* `symcurl`, `div`, `curl`, `dirac`, `compat`
* `Match`, `FluxMatch`; `pullC`, `pullB` and corresponding jet pullbacks
* Contract `DiracTheory`: encoding Weyl tensors and transforming the
  operators under spatial isometries including reflections.

No analysis assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix

abbrev V3 (E : Type) := Fin 3 → E
abbrev M3 (E : Type) := Matrix (Fin 3) (Fin 3) E
abbrev RHS (E : Type) := M3 E × V3 E
abbrev R4 (E : Type) := Fin 4 → Fin 4 → Fin 4 → Fin 4 → E

def fstC (i : Fin 3) : Fin 3 :=
  if i.val == 0 then 1 else if i.val == 1 then 2 else 0

def sndC (i : Fin 3) : Fin 3 :=
  if i.val == 0 then 2 else if i.val == 1 then 0 else 1

@[simp] theorem fstC_zero : fstC 0 = 1 := rfl
@[simp] theorem fstC_one : fstC 1 = 2 := rfl
@[simp] theorem fstC_two : fstC 2 = 0 := rfl
@[simp] theorem sndC_zero : sndC 0 = 2 := rfl
@[simp] theorem sndC_one : sndC 1 = 0 := rfl
@[simp] theorem sndC_two : sndC 2 = 1 := rfl

variable {E : Type} [Field E]

/-! ## Curvature components -/

/-- Algebraic Weyl condition, in the orthonormal frame. -/
structure IsW (W : R4 E) : Prop where
  skew₁ i j k l : W i j k l = -W j i k l
  skew₂ i j k l : W i j k l = -W i j l k
  swap i j k l : W i j k l = W k l i j
  cyclic i j k l : W i j k l + W i k l j + W i l j k = 0
  trace j l : -W 0 j 0 l + ∑ i : Fin 3, W i.succ j i.succ l = 0

def electric (W : R4 E) : M3 E := of fun i j => W 0 i.succ 0 j.succ

def magnetic (W : R4 E) : M3 E := of fun i j =>
  W (fstC i).succ (sndC i).succ 0 j.succ

/-- Antisymmetric tensor with temporal pairs `a`, spatial pairs `b`. -/
def biv (a b : V3 E) : Fin 4 → Fin 4 → E :=
  Fin.cases (Fin.cases 0 a) (fun i =>
    Fin.cases (-a i) (fun j =>
      if j = fstC i then b (sndC i) else if j = sndC i then -b (fstC i) else 0))

/-- Reconstitute from electric and magnetic components. -/
def pack (e b : M3 E) : R4 E :=
  fun i j k l => biv (fun p => biv (e p) (b p) k l) (fun p => biv (b p) (-e p) k l) i j

def chiral (χ : E) (W : R4 E) : M3 E :=
  electric W - χ • magnetic W

/-- Reconstitute from chiral components (`C` for `χ`; `C'` for `−χ`). -/
def both (χ : E) (C C' : M3 E) : R4 E :=
  pack ((2 : E)⁻¹ • (C + C')) ((χ / 2) • (C - C'))

/-! ## Differential operators -/

/-- Curl of a spatial vector (or one-form). Uses bare spatial derivatives. -/
def curl (v : V3 E) (dv : Fin 3 → V3 E) : V3 E := fun i =>
  dv (fstC i) (sndC i) - dv (sndC i) (fstC i) + 2 * v i

/-- Symmetrized curl for a symmetric trace-free spatial tensor. -/
def symcurl (C : M3 E) (dC : Fin 3 → M3 E) : M3 E := of fun i j =>
  (dC (fstC i) (sndC i) j - dC (sndC i) (fstC i) j +
    (dC (fstC j) (sndC j) i - dC (sndC j) (fstC j) i)) / 2 + 3 * C i j

/-- Divergence for a symmetric spatial tensor. -/
def div (dC : Fin 3 → M3 E) : V3 E := fun j =>
  ∑ i : Fin 3, dC i i j

/-- Spin two equations. -/
def dirac (χ : E) (C : M3 E) (dC : Fin 4 → M3 E) : RHS E :=
  (dC 0 + χ • symcurl C (dC ∘ Fin.succ), div (dC ∘ Fin.succ))

/-- Source compatibility operator. -/
def compat (χ : E) (b : RHS E) (db : Fin 4 → RHS E) : V3 E :=
  div (fun i => (db i.succ).1) - (db 0).2 - (χ / 2) • curl b.2 (fun i => (db i.succ).2)

/-! ## Elementary pair identities -/

theorem biv_time (a b : V3 E) (i : Fin 3) :
    biv a b 0 i.succ = a i := by
  fin_cases i <;> rfl

theorem biv_space (a b : V3 E) (i : Fin 3) :
    biv a b (fstC i).succ (sndC i).succ = b i := by
  fin_cases i <;> rfl

@[simp] theorem electric_pack (e b : M3 E) : electric (pack e b) = e := by
  ext i j
  simp only [electric, pack, of_apply, biv_time]

@[simp] theorem magnetic_pack (e b : M3 E) : magnetic (pack e b) = b := by
  ext i j
  simp only [magnetic, pack, of_apply, biv_space, biv_time]

section
variable [CharZero E] {χ : E}

theorem chiral_both (hχ : χ ^ 2 = -1) (C C' : M3 E) :
    chiral χ (both χ C C') = C := by
  rw [chiral, both, electric_pack, magnetic_pack]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -((C i j - C' i j) / 2) * hχ

theorem neg_chiral_both (hχ : χ ^ 2 = -1) (C C' : M3 E) :
    chiral (-χ) (both χ C C') = C' := by
  rw [chiral, both, electric_pack, magnetic_pack]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((C i j - C' i j) / 2) * hχ

theorem both_chiral_eq_pack (hχ : χ ^ 2 = -1) (W : R4 E) :
    both χ (chiral χ W) (chiral (-χ) W) = pack (electric W) (magnetic W) := by
  rw [both, chiral, chiral]
  refine congrArg₂ pack ?_ ?_
  · ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination
  · ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(magnetic W i j) * hχ

end

/-! ## Reflection and frame changes -/

/-- Symmetric trace-free. -/
abbrev Stf (C : M3 E) : Prop := Cᵀ = C ∧ C.trace = 0

/-- Frame pullback under a spatial isometry whose Jacobian
(in the frames) is `O`. -/
def pullC (O C : M3 E) : M3 E :=
  Oᵀ * C * O

def pullB (O : M3 E) (b : RHS E) : RHS E :=
  (pullC O b.1, Oᵀ *ᵥ b.2)

/-- Matrix reflecting the spatial unit vector `n`. -/
def refM (n : V3 E) : M3 E :=
  1 - (2 : E) • vecMulVec n n

/-- Principal normal symbol of `compat`. -/
def compatSym (χ : E) (n : V3 E) (b : RHS E) : V3 E :=
  compat χ 0 (Fin.cases 0 fun i => n i • b)

/-- Trace of each chirality matches the mirror-reflected opposite chirality.
For unit spatial normal `n`. -/
def Match (n : V3 E) (C C' : M3 E) : Prop :=
  C = pullC (refM n) C'

/-- Flux through the mirror jump matches for the compatibility equation.
Here χ is the chirality of b; −χ for b'. -/
def FluxMatch (χ : E) (n : V3 E) (b b' : RHS E) : Prop :=
  compatSym χ n b = compatSym χ n (pullB (refM n) b')

/-- Matrix rotating about axis `i`, positive infinitesimal generator. -/
def xGen (i : Fin 3) : M3 E :=
  of fun j k =>
    if j = sndC i ∧ k = fstC i then 1
    else if j = fstC i ∧ k = sndC i then -1 else 0

/-- Derivative of `O` itself in spatial axis `i`. -/
def pullO (O : M3 E) (i : Fin 3) : M3 E :=
  (O.det - 1) • (O * xGen i)

def pullDC (O C : M3 E) (dC : Fin 4 → M3 E) : Fin 4 → M3 E :=
  Fin.cases (pullC O (dC 0)) fun i =>
    (pullO O i)ᵀ * C * O +
    Oᵀ * (∑ j : Fin 3, O j i • dC j.succ) * O +
    Oᵀ * C * pullO O i

def pullDV (O : M3 E) (v : V3 E) (dv : Fin 4 → V3 E) : Fin 4 → V3 E :=
  Fin.cases (Oᵀ *ᵥ dv 0) fun i =>
    (pullO O i)ᵀ *ᵥ v + Oᵀ *ᵥ (∑ j : Fin 3, O j i • dv j.succ)

def pullDB (O : M3 E) (b : RHS E) (db : Fin 4 → RHS E) : Fin 4 → RHS E := fun i =>
  (pullDC O b.1 (fun j => (db j).1) i, pullDV O b.2 (fun j => (db j).2) i)

/-! ## Contract -/

class DiracTheory : Prop where
  isW_pack {E : Type} [Field E] [CharZero E] {e b : M3 E} :
    Stf e → Stf b → IsW (pack e b)
  electric_stf {E : Type} [Field E] [CharZero E] {W : R4 E} :
    IsW W → Stf (electric W)
  magnetic_stf {E : Type} [Field E] [CharZero E] {W : R4 E} :
    IsW W → Stf (magnetic W)
  pack_eq {E : Type} [Field E] [CharZero E] {W : R4 E} :
    IsW W → pack (electric W) (magnetic W) = W
  chiral_stf {E : Type} [Field E] [CharZero E] {W : R4 E} :
    IsW W → ∀ χ, Stf (chiral χ W)
  isW_both {E : Type} [Field E] [CharZero E] {C C' : M3 E} :
    Stf C → Stf C' → ∀ χ, IsW (both χ C C')
  pullC_stf {E : Type} [Field E] [CharZero E] {O C : M3 E} :
    Oᵀ * O = 1 → Stf C → Stf (pullC O C)
  dirac_pull {E : Type} [Field E] [CharZero E] {O C : M3 E} :
    Oᵀ * O = 1 → Stf C → ∀ χ dC,
    dirac χ (pullC O C) (pullDC O C dC) = pullB O (dirac (χ * O.det) C dC)
  compat_pull {E : Type} [Field E] [CharZero E] {O : M3 E} {b : RHS E} :
    Oᵀ * O = 1 → Stf b.1 → ∀ χ db,
    compat χ (pullB O b) (pullDB O b db) = Oᵀ *ᵥ compat (χ * O.det) b db

export DiracTheory (isW_pack electric_stf magnetic_stf pack_eq chiral_stf isW_both
                    pullC_stf dirac_pull compat_pull)

theorem both_chiral [DiracTheory] [CharZero E] {χ : E} {W : R4 E}
    (hχ : χ ^ 2 = -1) (hW : IsW W) :
    both χ (chiral χ W) (chiral (-χ) W) = W := by
  rw [both_chiral_eq_pack hχ, pack_eq hW]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart
