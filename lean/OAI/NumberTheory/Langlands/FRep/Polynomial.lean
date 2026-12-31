module

public import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs

import OAI.NumberTheory.Langlands.FRep.FRepExact
import OAI.NumberTheory.Langlands.FRep.DetDual
import OAI.NumberTheory.Langlands.FRep.ExteriorBasic
import OAI.NumberTheory.Langlands.FRep.Det
import OAI.NumberTheory.Langlands.WedgeByVector
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.TwistMore

/-!
# Clearing duals

After twisting by high enough powers of the determinant,
a tensor-generated object is a subquotient of a positive tensor polynomial.
See e.g. paper 7 `prop:labels-comparison`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

/-- Formal tensor polynomials (positive coefficients, nonempty). -/
inductive TensorPolynomial where
  | gen
  | one
  | add (p q : TensorPolynomial)
  | mul (p q : TensorPolynomial)

variable {k : Type} [Field k] {G : Type*} [Group G] {X Y Z : FRep k G}

namespace TensorPolynomial

/-- Evaluate a tensor polynomial. -/
def eval (p : TensorPolynomial) (X : FRep k G) : FRep k G :=
  p.rec X 1 (fun _ _ => prod) (fun _ _ => tensor)

theorem tensorGenerated_eval (p : TensorPolynomial) (X : FRep k G) :
    X.TensorGenerated (p.eval X) := by
  induction p with
  | gen => exact .self
  | one => exact .one
  | add _ _ h i => exact h.prod i
  | mul _ _ h i => exact h.tensor i

end TensorPolynomial

/-- Is a subquotient of a positive tensor polynomial. -/
def PolynomialGenerated (X Y : FRep k G) : Prop :=
  ∃ p : TensorPolynomial, Y.IsSubquotient (p.eval X)

namespace PolynomialGenerated

theorem self : X.PolynomialGenerated X :=
  ⟨.gen, .refl X⟩

theorem one : X.PolynomialGenerated 1 :=
  ⟨.one, .refl 1⟩

theorem prod : X.PolynomialGenerated Y → X.PolynomialGenerated Z →
    X.PolynomialGenerated (Y.prod Z)
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨.add p q, hp.prod hq⟩

theorem tensor : X.PolynomialGenerated Y → X.PolynomialGenerated Z →
    X.PolynomialGenerated (Y.tensor Z)
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨.mul p q, hp.tensor hq⟩

theorem isSubquotient : X.PolynomialGenerated Y → Z.IsSubquotient Y →
    X.PolynomialGenerated Z
  | ⟨p, hp⟩, h => ⟨p, h.trans hp⟩

theorem iso (h : X.PolynomialGenerated Y) (e : Y.Iso Z) : X.PolynomialGenerated Z :=
  h.isSubquotient e.symm.isSubquotient

theorem zero : X.PolynomialGenerated 0 :=
  self.isSubquotient (Embeds.isSubquotient ⟨0, fun _ _ _ => rfl⟩)

theorem tensorGenerated : X.PolynomialGenerated Y → X.TensorGenerated Y
  | ⟨p, hp⟩ => (p.tensorGenerated_eval X).isSubquotient hp

theorem exterior (h : X.PolynomialGenerated Y) (n : ℕ) : X.PolynomialGenerated (Y.exterior n) := by
  induction n with
  | zero => exact one.iso Y.exterior_zero.symm
  | succ n ih =>
    exact (h.tensor ih).isSubquotient ((Y.wedge n).isSubquotient (Y.wedge_surjective n))

theorem det (h : X.PolynomialGenerated Y) : X.PolynomialGenerated (line Y.det) :=
  (h.exterior _).iso Y.exterior_dim

theorem mono_twist {m n : ℕ} (h : X.PolynomialGenerated (Y.twist (X.det ^ m))) (hn : m ≤ n) :
    X.PolynomialGenerated (Y.twist (X.det ^ n)) := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih =>
    rw [pow_succ', ← twist_twist]
    exact (ih.tensor self.det).iso (tensor_line ..)

end PolynomialGenerated

private def Cleared (X Y : FRep k G) :=
  ∃ n : ℕ, X.PolynomialGenerated (Y.twist (X.det ^ n))

private theorem PolynomialGenerated.cleared (h : X.PolynomialGenerated Y) : Cleared X Y :=
  ⟨0, by rwa [pow_zero, twist_one]⟩

namespace Cleared

private theorem prod : Cleared X Y → Cleared X Z → Cleared X (Y.prod Z)
  | ⟨m, hm⟩, ⟨n, hn⟩ => ⟨max m n, by
      rw [twist_prod]
      exact (hm.mono_twist (le_max_left ..)).prod (hn.mono_twist (le_max_right ..))⟩

private theorem tensor : Cleared X Y → Cleared X Z → Cleared X (Y.tensor Z)
  | ⟨m, hm⟩, ⟨n, hn⟩ => ⟨m + n, by
      rw [pow_add, ← tensor_twist_twist]
      exact hm.tensor hn⟩

private theorem isSubquotient : Cleared X Y → Z.IsSubquotient Y → Cleared X Z
  | ⟨m, hm⟩, h => ⟨m, hm.isSubquotient (h.twist _)⟩

private theorem iso (h : Cleared X Y) (e : Y.Iso Z) : Cleared X Z :=
  h.isSubquotient e.symm.isSubquotient

end Cleared

private theorem cleared_pair (h : X.TensorGenerated Y) : Cleared X Y ∧ Cleared X Y.dual := by
  induction h with
  | self =>
    refine ⟨PolynomialGenerated.self.cleared, ?_⟩
    rcases X.dim.eq_zero_or_pos with h | h
    · have e : X.dual.Iso 0 := by simpa
      exact PolynomialGenerated.zero.cleared.iso e.symm
    · exact ⟨1, by simpa using (PolynomialGenerated.self.exterior _).iso (X.dual_twist_det h).symm⟩
  | one => exact ⟨PolynomialGenerated.one.cleared,
      PolynomialGenerated.one.cleared.iso dual_one.symm⟩
  | prod _ _ i j => exact ⟨i.1.prod j.1, (i.2.prod j.2).iso (dual_prod ..).symm⟩
  | tensor _ _ i j => exact ⟨i.1.tensor j.1, (i.2.tensor j.2).iso (dual_tensor ..).symm⟩
  | dual _ i => exact ⟨i.2, i.1.iso (dual_dual ..).symm⟩
  | sub _ e i => exact ⟨i.1.isSubquotient e.isSubquotient, i.2.isSubquotient e.isSubquotient.dual⟩

namespace TensorGenerated

theorem exterior (h : X.TensorGenerated Y) (n : ℕ) : X.TensorGenerated (Y.exterior n) :=
  h.trans (PolynomialGenerated.self.exterior n).tensorGenerated

theorem det (h : X.TensorGenerated Y) : X.TensorGenerated (line Y.det) :=
  h.trans PolynomialGenerated.self.det.tensorGenerated

/-- Clearing duals by a determinant twist; the exponent can then be
further increased by `PolynomialGenerated.mono_twist`. -/
theorem clear (h : X.TensorGenerated Y) :
    ∃ n : ℕ, X.PolynomialGenerated (Y.twist (X.det ^ n)) :=
  (cleared_pair h).1

end TensorGenerated

theorem tensorGenerated_iff_exists_polynomialGenerated_twist :
    X.TensorGenerated Y ↔ ∃ n : ℕ, X.PolynomialGenerated (Y.twist (X.det ^ n)) :=
  ⟨TensorGenerated.clear, fun ⟨n, h⟩ =>
    ((TensorGenerated.self.det.pow n).twist_iff).mp h.tensorGenerated⟩

end OAI.NumberTheory.Langlands.FRep
