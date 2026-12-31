module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

/-! Reversal of an arithmetic base. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open CategoryTheory.Langlands

open scoped Ac

variable {R S : Arith} (r : Reversal R S)

/-- Reversal of an endomorphism of the generic tensor unit. -/
def revEnd (a : Mor (tUnit R.G) (tUnit R.G)) : Mor (tUnit S.G) (tUnit S.G) :=
  r.unit.hom ≫ₐ r.g.map a ≫ₐ r.unit.inv

lemma symm_revEnd (a) : r.symm.revEnd (r.revEnd a) = a := by
  let b := r.bounce (tUnit R.G)
  have e₁ : r.symm.unit.hom ≫ₐ r.symm.g.map r.unit.inv = b.hom := r.ret.respects.unit
  have e₂ : r.symm.g.map r.unit.hom ≫ₐ r.symm.unit.inv = b.inv := by
    have : r.symm.unit.trans (r.symm.g.iso r.unit.symm) = b := IsoA.ext e₁
    exact congrArg IsoA.inv this
  rw [revEnd, revEnd, Contra.map_seq, Contra.map_seq, Mor.seq_assoc, Mor.seq_assoc,
    ← Mor.seq_assoc, e₂, e₁, ← Mor.seq_assoc, ← r.natural]
  change (a ≫ₐ b.hom) ≫ₐ b.inv = _
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

def scalarEnd (B : Base) (x : AlgClosure ℚ) : Mor (tUnit B.R.G) (tUnit B.R.G) :=
  B.R.unit.map B.R.unit (B.scalar x)

/-- Designations correspond under a reversal. -/
structure Dual (B E : Base) (r : Reversal B.R E.R) : Prop where
  place (F v) : r.Reflects (B.place F v) (E.place F v)
  scalar (x) : r.revEnd (B.scalarEnd x) = E.scalarEnd x

variable {B E : Base} {r : Reversal B.R E.R}

lemma Dual.symm (h : B.Dual E r) : E.Dual B r.symm where
  place F v := (h.place F v).symm
  scalar x := by rw [← h.scalar, r.symm_revEnd]

lemma Dual.prime (h : B.Dual E r) (p) : r.Reflects (B.prime p) (E.prime p) :=
  h.place _ _

class HaveDual : Prop where
  dual {B : Base} {D} : B.Good D → ∃ E : Base, E.Good D ∧ ∃ r, B.Dual E r

variable [HaveDual]

theorem Good.exists_dual {D} (h : B.Good D) : ∃ E : Base, E.Good D ∧ ∃ r, B.Dual E r :=
  HaveDual.dual h

theorem exists_dual (B : Base) [B.Valid] : ∃ E : Base, E.Valid ∧ ∃ r, B.Dual E r := by
  obtain ⟨_, h⟩ := Valid.exists_good (B := B)
  obtain ⟨E,hE,r⟩ := h.exists_dual
  exact ⟨E,hE.valid,r⟩

end OAI.NumberTheory.Langlands.Base
