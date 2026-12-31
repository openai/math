module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs

/-!
# Quasilinear wave convention

The equations are always in acceleration form, i.e., the pure second time derivative
has coefficient one and is the output of the RHS, not among its inputs. The principal
coefficients depend on the value, not on the derivatives, of the unknown.

`QEq ι` packages a local quasilinear equation in spacetime. `QSym ι P` generalizes the base
`X 4` to allow auxiliary inputs (e.g., the settings of [V] E1). The field is indexed by `ι`.

* `WP.vel`, `QSym.vel`: velocity RHS on a pair displacement/velocity.
* `WP.acc`, `QSym.acc`: acceleration RHS on a spacetime field.
* `Slot ι`: flat input index set for jet components, including all second derivatives
  except tt (mixed xt derivative stored with spatial index outside only).
* `QSym.rhs`, `QSym.coeff`: formula on slots, linearization freezing P.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
@[expose] public section
noncomputable section

/-- Quasilinear wave symbol (general base). On `Option (Fin 4)`, `none` selects
the value, `some i` the coordinate derivative. -/
structure QSym (ι P : Type) where
  wp : P × (ι → ℝ) → WP
  low : P × (Option (Fin 4) → ι → ℝ) → (ι → ℝ)

/-- Local quasilinear equation in spacetime. -/
abbrev QEq (ι : Type) := QSym ι (X 4)

variable {ι P R : Type}

def QSym.rebase (Q : QSym ι P) (f : R → P) : QSym ι R where
  wp p := Q.wp (f p.1, p.2)
  low p := Q.low (f p.1, p.2)

/-- Flat jet slots: value/first derivative, spatial derivative of a first derivative. -/
abbrev Slot (ι : Type) := (Option (Fin 4) ⊕ (Fin 3 × Fin 4)) × ι

def Slot.lower (u : Slot ι → R) (k : Option (Fin 4)) (a : ι) : R :=
  u (.inl k, a)

def Slot.hess (u : Slot ι → R) (i : Fin 3) (j : Fin 4) (a : ι) : R :=
  u (.inr (i, j), a)

def Slot.make (lo : Option (Fin 4) → ι → R) (hi : Fin 3 → Fin 4 → ι → R) :
    Slot ι → R :=
  fun k => k.1.elim (fun i => lo i k.2) (fun ij => hi ij.1 ij.2 k.2)

def WP.rhs (p : WP) (u : Slot ι → ℝ) : ι → ℝ :=
  (∑ i, ∑ j, p.c i j • Slot.hess u i j.succ) + ∑ i, (2 * p.d i) • Slot.hess u i 0

def QSym.rhs (Q : QSym ι P) (x : P) (u : Slot ι → ℝ) : ι → ℝ :=
  (Q.wp (x, Slot.lower u none)).rhs u + Q.low (x, Slot.lower u)

variable [Fintype ι]

def Coeff.rhs (A : Coeff ι) (u : Slot ι → ℝ) : ι → ℝ :=
  A.p.rhs u + A.lower (Slot.lower u)

/-- Linearization on jets at `u`, with base frozen at `x`. -/
def QSym.coeff (Q : QSym ι P) (x : P) (u : Slot ι → ℝ) : Coeff ι := by
  classical
  exact (Q.wp (x, Slot.lower u none),
    fun k i j => pd ((.inl k, j) : Slot ι) (Q.rhs x) u i)

/-- Flatten all slot inputs for a displacement and independent velocity.
Uses no time derivatives.
To fill the slots of a spacetime displacement `u`, pass `pd 0 u` for `v`. -/
def slots (u v : X 4 → ι → ℝ) (x : X 4) : Slot ι → ℝ :=
  Slot.make (jet u v x) fun i j =>
    Fin.cases (pd i.succ v x) (fun k => pds [i.succ, k.succ] u x) j

def QSym.vel (Q : QEq ι) (u v : X 4 → ι → ℝ) (x : X 4) : ι → ℝ :=
  (Q.wp (x, u x)).vel u v x + Q.low (x, jet u v x)

def QSym.acc (Q : QEq ι) (u : X 4 → ι → ℝ) (x : X 4) : ι → ℝ :=
  Q.vel u (pd 0 u) x

/-- Local linearization about the spacetime field `u`. -/
def QSym.linear (Q : QEq ι) (u : X 4 → ι → ℝ) : LinearEq ι :=
  fun x => Q.coeff x (slots u (pd 0 u) x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
