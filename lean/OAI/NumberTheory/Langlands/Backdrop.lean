module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Minor
public import OAI.NumberTheory.Langlands.TeichmullerDigits
public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField

/-!
# Meromorphic background presentations

A tempered rational framed string over an open curve, with actual
presentation over each perfected local ring. On the open, compatibility
is as presented; at boundary places just the generic string agrees.
(Each "string" here a tuple of slots.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AlgebraicGeometry.Langlands

open AG _root_.OAI.NumberTheory.Langlands.Witt

section

variable {n p : ℕ} {E : Type} {k : Type} [Field k] [IsAlgClosed k]
  [Fact p.Prime] [CharP k p]
  (D : CFF.FunctionField k)

/-- Uniform bound on poles of all digits, at each place. -/
def _root_.OAI.NumberTheory.Langlands.Witt.Laurent.Temper (x : Laurent p D.Generic) : Prop :=
  ∀ w : D.Places, ∃ c : ℚ, ∀ i, c ≤ D.ord w (x.digit i)

def _root_.OAI.NumberTheory.Langlands.Witt.Laurent.NoPole (x : Laurent p D.Generic) : Prop :=
  ∀ (w : D.Places) i, 0 ≤ D.ord w (x.digit i)

namespace Gauge

def Temper (x : Gauge n E (Laurent p D.Generic)) : Prop :=
  (∀ e i j, (matrix x e i j).Temper D) ∧ (∀ e i j, (matrix x⁻¹ e i j).Temper D)

/-- Determinant and inverse determinant have no poles. -/
def DetNoPole (x : Gauge n E (Laurent p D.Generic)) : Prop :=
  (∀ e, (matrix x e).det.NoPole D) ∧ (∀ e, (matrix x⁻¹ e).det.NoPole D)

end Gauge
end

namespace Wall

open Shape

variable {R : Roster}

namespace Shape.Score

variable {S : Shape R} (D : CFF.FunctionField R.k)

structure Temper (x : S.Score D.Generic) : Prop where
  before (i j) : (Gauge.laurent ((x i).data.before j)).Temper D
  last (i) : (Gauge.laurent (x i).data.last).Temper D
  close (i) : (x.close i).Temper D

def Balanced (x : S.Score D.Generic) : Prop := ∀ i j, ((x i).post j).DetNoPole D

end Shape.Score

structure Backdrop (S : Shape R) (D : CFF.FunctionField R.k) (T : Finset D.Places) where
  main : S.Score (D.reg T)
  sat (w : D.Places) : S.Score (D.localRing w)
  compat (w) :
    ((sat w).map (D.localRing w).val.toRingHom).strings =
    (main.map (D.reg T).val.toRingHom).strings
  off (w) (h : w ∉ T) :
    (sat w).map (D.localRing w).val.toRingHom = main.map (D.reg T).val.toRingHom
  temper : (main.map (D.reg T).val.toRingHom).Temper D
  balanced : (main.map (D.reg T).val.toRingHom).Balanced D

namespace Backdrop

variable {S : Shape R} {D : CFF.FunctionField R.k} {T : Finset D.Places}
  (b : Backdrop S D T)

def generic : S.Score D.Generic := b.main.map (D.reg T).val.toRingHom
def satGen (w : D.Places) : S.Score D.Generic := (b.sat w).map (D.localRing w).val.toRingHom

def Bounded (m : ℤ) : Prop := ∀ i, (b.generic.close i).Bounded m

variable (i : S.Panel) (w : D.Places)

lemma exists_adapter :
    ∃ g, (b.satGen w i.1).post i.2 * Gauge.laurent g = (b.generic i.1).post i.2 := by
  have h : (b.satGen w i.1).string = (b.generic i.1).string := congrFun (b.compat w) i.1
  exact Coset.mk_eq_mk.mp (by rw [← Tags.Framed.string_post, ← Tags.Framed.string_post, h])

/-- Post adapter from local to generic main presentation. -/
def adapter : Gauge ((S.profile i.1).size i.2) ((S.profile i.1).Factors i.2)
    (WittVector R.p D.Generic) :=
  (b.exists_adapter i w).choose

lemma adapter_spec :
    (b.satGen w i.1).post i.2 * Gauge.laurent (b.adapter i w) = (b.generic i.1).post i.2 :=
  (b.exists_adapter i w).choose_spec

/-- Voltage slope, reading change of basis at a place. -/
def order : ℚ :=
  D.ord w (WittVector.constantCoeff (((S.profile i.1).step i.2).lowMinor (b.adapter i w)))

end Backdrop
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
