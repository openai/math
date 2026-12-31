module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Corresponding places under arithmetic reversal

Use a relation so later API on windows etc. does not involve casts along equalities
of places.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal

open scoped Ac

variable {R S : Arith}

/-- The two places correspond. -/
structure Reflects (r : Reversal R S) (v : Place R) (w : Place S) : Prop where
  weight : w.weight = v.weight
  fits : ∀ ⦃a b⦄, a + b = 0 →
    (w.lineBundle b).Fits (r.bundle (v.lineBundle a)) r.unit

namespace Reflects

open CategoryTheory.Langlands

variable {r : Reversal R S} {v : Place R} {w : Place S}

theorem fits_neg (h : r.Reflects v w) (a : ℝ) :
    (w.lineBundle (-a)).Fits (r.bundle (v.lineBundle a)) r.unit :=
  h.fits (add_neg_cancel _)

theorem symm (h : r.Reflects v w) : r.symm.Reflects w v where
  weight := h.weight.symm
  fits := by
    intro b a hab
    have h₁ := h.fits ((add_comm a b).trans hab)
    have h₂ := (r.fits_bounce (v.lineBundle a)).trans (r.symm.fits _ _ _ h₁)
    have e₁ : r.symm.unit.hom ≫ₐ r.symm.g.map r.unit.inv = (r.bounce (v.lineBundle a).gen).hom :=
      r.ret.respects.unit
    have e₂ : (r.bounce (v.lineBundle a).gen).trans (r.symm.g.iso r.unit) = r.symm.unit := by
      apply IsoA.ext
      rw [IsoA.trans_hom, ← e₁, Mor.seq_assoc, Contra.iso_hom, ← Contra.map_seq]
      simp
    rw [e₂] at h₂
    exact h₂

end Reflects
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal
