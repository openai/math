module

public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.NF
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowCut
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowSpec

/-! # Global jet rows: data

Choices satisfying the specification of RowSpec (under that
hypothesis). See RowAPI for usage. Even independently of the
specification, we enforce field/integrality and invertibility.

Light data API to save imports in downstream statements.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
set_option autoImplicit false

variable (E : Curve) (F : NF) (P : E.Point KB) (S : Finset Nat.Primes) (n : ℕ)

private def pick {α : Type*} {p : α → Prop} (inh : ∃ x, p x) (q : α → Prop) :
    {x // p x} :=
  have : Nonempty {x // p x} := inh.elim fun x h => ⟨⟨x,h⟩⟩
  Classical.epsilon (fun x => q x.1)

private theorem pick_spec {α : Type*} {p q : α → Prop}
    (inh : ∃ x, p x) (h : ∃ x, p x ∧ q x) : q (pick inh q).1 :=
  Classical.epsilon_spec (p := fun x : {x // p x} => q x.1) (by
    obtain ⟨x,hp,hq⟩ := h
    exact ⟨⟨x,hp⟩, hq⟩)

private theorem inh : ∃ x : ℝ, 0 ≤ x := ⟨0, le_rfl⟩

/-- Cost constant for jet error. -/
public def jetC : ℝ := (pick inh E.JetCOK).1

public theorem jetC_nonneg : 0 ≤ E.jetC := (pick inh E.JetCOK).2

private theorem chosenC [JetRowThm] : E.JetCOK E.jetC :=
  pick_spec inh (JetRowThm.exists_jetRows E)

/-- Cost constant for lower-order term. -/
public def jetD : ℝ :=
  (pick inh (fun x => E.JetDOK E.jetC x F S)).1

public theorem jetD_nonneg : 0 ≤ E.jetD F S :=
  (pick inh (fun x => E.JetDOK E.jetC x F S)).2

private theorem chosenD [JetRowThm] : E.JetDOK E.jetC (E.jetD F S) F S :=
  pick_spec (q := fun x => E.JetDOK E.jetC x F S) inh (E.chosenC F S)

private def picked :
    {J : Matrix (Fin n) (Fin n) KB // E.JetRowsInt F S J} :=
  pick ⟨1, .one ..⟩ (fun J => E.JetRowsFlag P J ∧ E.JetRowsArch P E.jetC (E.jetD F S) J)

/-- Adapted rows at P when rational over F. S prescribes where determinant
should be a unit (good primes only). -/
public def jetRows : Matrix (Fin n) (Fin n) KB := (E.picked F P S n).1

theorem picked_int : E.JetRowsInt F S (E.jetRows F P S n) := (E.picked ..).2

theorem picked_spec [JetRowThm] (hp : P ∈ E.rational F) :
    E.JetRowsFlag P (E.jetRows F P S n) ∧
    E.JetRowsArch P E.jetC (E.jetD F S) (E.jetRows F P S n) :=
  pick_spec _ (E.chosenD F S P hp n)

public section

theorem jetRows_unit : IsUnit (E.jetRows F P S n) :=
  (E.picked_int ..).unit

theorem jetRows_unit_det : IsUnit (E.jetRows F P S n).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (E.jetRows_unit ..)

theorem jetRows_integral (i j) : IsIntegral ℤ (E.jetRows F P S n i j) :=
  (E.picked_int ..).integral i j

theorem jetRows_field (i j) : E.jetRows F P S n i j ∈ F :=
  (E.picked_int ..).field i j

/-- Default choice of adapted rows, over field of definition.
Arch lower-order error may depend on P. -/
def adapt (n : ℕ) (P : E.Point KB) : Matrix (Fin n) (Fin n) KB :=
  E.jetRows (E.pointField P) P ∅ n

theorem adapt_unit (n : ℕ) (P : E.Point KB) : IsUnit (E.adapt n P) :=
  E.jetRows_unit ..

theorem adapt_unit_det (n : ℕ) (P : E.Point KB) : IsUnit (E.adapt n P).det :=
  E.jetRows_unit_det ..

theorem adapt_integral (n : ℕ) (P : E.Point KB) (i j) : IsIntegral ℤ (E.adapt n P i j) :=
  E.jetRows_integral ..

end
end OAI.NumberTheory.BSD.RADCOM.Curve
