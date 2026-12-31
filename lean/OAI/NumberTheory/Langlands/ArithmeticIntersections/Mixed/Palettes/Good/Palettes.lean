module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.GroupsSpec
public import OAI.NumberTheory.Langlands.PaletteGood

/-!
# Coherence predicate for a family of palettes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Palettes

variable {R : Arith}

/-- Each palette in use is good; specialization respects grouping from
fine places to coarser ones (in particular to rational primes). -/
structure Good (A : Palettes R) (K : Set GField) : Prop where
  bot : ⊥ ∈ K
  good {F} : F ∈ K → (A F).Good
  groups {F E} : F ∈ K → E ∈ K → ∀ (h : F ≤ E) (v : FinPlace F),
    ((A F).spec v).Groups
      (fun w : {w : FinPlace E // w.restrict (LField.incl h) = v} => (A E).spec w)
  prime {F} : F ∈ K → ∀ p,
    (A.P.spec p).Groups (fun v : {v : FinPlace F // v.p = p} => (A F).spec v)

namespace Good

variable {A : Palettes R} {K : Set GField} (h : A.Good K)
include h

theorem spec {F} (hF : F ∈ K) (v) : ((A F).spec v).Good := (h.good hF).spec v

theorem mono {L} (h₁ : L ⊆ K) (h₂ : ⊥ ∈ L) : A.Good L :=
  ⟨h₂, fun hF => h.good (h₁ hF), fun hF hE => h.groups (h₁ hF) (h₁ hE),
    fun hF => h.prime (h₁ hF)⟩

end Good
end Palettes

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
