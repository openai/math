module

public import Mathlib.NumberTheory.Padics.RingHoms
public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.NumberTheory.Langlands.QpBar

/-!
# Integral matrices for a representation

Common notation for using the *same* integral matrices modulo a power of p and
over ℚp (or over QpBar). This is useful in Paper 8 (winding estimates,
interpolation of literal readings) and its applications to Papers 7-9.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands
noncomputable section

/-- An integral matrix representation. -/
abbrev ZpMatRep (p : ℕ) [Fact p.Prime] (G : Type*) (ι : Type) [Group G] [Fintype ι] [DecidableEq ι] :=
  G →* Matrix ι ι ℤ_[p]

namespace ZpMatRep

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime] {G : Type*} {ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  (M : ZpMatRep p G ι)

/-- Read the matrix modulo p^m. -/
def red (m : ℕ) : G →* Matrix ι ι (ZMod (p ^ m)) :=
  (PadicInt.toZModPow m).mapMatrix.toMonoidHom.comp M

theorem red_apply (m : ℕ) (g : G) : M.red m g = (M g).map (PadicInt.toZModPow m) := rfl

/-- The matrix over ℚp. -/
def qp : G →* Matrix ι ι ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp M

theorem qp_apply (g : G) :
    M.qp g = (M g).map (fun z => (z : ℚ_[p])) :=
  rfl

/-- The matrix over `QpBar p`. -/
def bar : G →* Matrix ι ι (QpBar p) :=
  (algebraMap ℚ_[p] (QpBar p)).mapMatrix.toMonoidHom.comp M.qp

theorem bar_apply (g : G) :
    M.bar g = (M g).map (fun z => algebraMap ℚ_[p] (QpBar p) z) :=
  rfl

/-- Representation on ℚp column vectors. -/
abbrev qpRep : FRep ℚ_[p] G := .ofMatrix M.qp

/-- Representation on QpBar column vectors. -/
abbrev barRep : FRep (QpBar p) G := .ofMatrix M.bar

theorem baseChange_qpRep_iso : (M.qpRep.baseChange (QpBar p)).Iso M.barRep :=
  FRep.baseChange_ofMatrix_iso M.qp (QpBar p)
