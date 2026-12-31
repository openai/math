module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bill

/-! Uniform low-frequency estimates with band length and age fixed. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith

variable {L : ℝ} {R : Arith} (W : Box L → ℝ → Prop)
  (A : Box L → ℝ → R.Bundle)

def Thrifty (U : ∀ I w, (A I w).Cut) :=
  ∀ (w h ℓ : ℝ), ∃ C, ∀ I, I.age = h → I.band.len = ℓ → W I w →
    Bill (A I w) (U I w) (I.band.upper * C)

def Careful := ∀ I w, W I w → Debit (A I w)

namespace Thrifty

lemma bot : Thrifty W A (fun _ _ => ⊥) := fun _ _ _ =>
  ⟨0,fun _ _ _ _ => by rw [mul_zero]; exact bill_bot _⟩

variable {W A} {U V : ∀ I w, (A I w).Cut}

lemma rat (u : Thrifty W A U) {I w} (k : W I w) : (A I w).Rational (U I w) :=
  ((u _ _ _).choose_spec I rfl rfl k).rat

lemma inf (c : Careful W A) (u : Thrifty W A U) (v : Thrifty W A V) :
    Thrifty W A (fun I w => U I w ⊓ V I w) := by
  intro w h ℓ
  obtain ⟨m,g⟩ := u w h ℓ
  obtain ⟨n,t⟩ := v w h ℓ
  exact ⟨m+n,fun I a b k => by rw [mul_add]; exact bill_inf (c I w k) (g I a b k) (t I a b k)⟩

lemma sup (c : Careful W A) (u : Thrifty W A U) (v : Thrifty W A V) :
    Thrifty W A (fun I w => U I w ⊔ V I w) := by
  intro w h ℓ
  obtain ⟨m,g⟩ := u w h ℓ
  obtain ⟨n,t⟩ := v w h ℓ
  exact ⟨m+n,fun I a b k => by rw [mul_add]; exact bill_sup (c I w k) (g I a b k) (t I a b k)⟩

variable [Coherent R] {ι : Type*} [Finite ι] (c : Careful W A)
  {X : ι → ∀ I w, (A I w).Cut}
include c

lemma iInf (top : Thrifty W A (fun _ _ => ⊤)) (u : ∀ j, Thrifty W A (X j)) :
    Thrifty W A (fun I w => ⨅ j, X j I w) := by
  classical
  let := Fintype.ofFinite ι
  simp only [← Finset.inf_univ_eq_iInf]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simpa
  | insert j _ _ ih => simp only [Finset.inf_insert]; exact inf c (u j) ih

lemma iSup (u : ∀ j, Thrifty W A (X j)) :
    Thrifty W A (fun I w => ⨆ j, X j I w) := by
  classical
  let := Fintype.ofFinite ι
  simp only [← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp only [Finset.sup_empty]; exact bot _ _
  | insert j _ _ ih => simp only [Finset.sup_insert]; exact sup c (u j) ih

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Thrifty
