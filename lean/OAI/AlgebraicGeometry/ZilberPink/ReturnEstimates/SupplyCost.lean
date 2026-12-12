module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnBound
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Request
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ModelExistence
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts

/-!
# Buying a ticket

Component and cost over the requested number field.
Uses ReturnBounds Heights CostsProof (its private lemma paid).
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period OAI.NumberTheory.Transcendence Groups IntermediateField

private theorem buy {ι : Type} [Fintype ι] {i : FI} {X : AffineSystem i}
    {π : i → ι} {j : X.patch} {r : Root ι} {x : ι → ℂ}
    (good : X.Good) (zone : InArea X π j r x)
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {d : ℝ} (cost : r.Size d d) (ten : 10 ≤ d) (hi : Fintype.card ι ≤ d)
    (he : Module.finrank ℚ E ≤ d)
    (hx : Module.finrank ℚ X.H.E ≤ d)
    (him : Module.finrank ℚ ℚ⟮Complex.I⟯ ≤ d) :
    ∃ D : RootModel ι X, E ≤ D.Y.E ∧
      Ticket D π j r x (d^3 * (2*d)^(8+Fintype.card ι)) := by
  have bill : r.e.Costs ((2*d)^(8+Fintype.card ι)) := by
    have hs := Fintype.card_le_of_injective _ r.inj
    rw [← Nat.card_eq_fintype_card]
    refine PeriodBounds.ReturnBounds.Equations.paid
      (fun a => PeriodBounds.ReturnBounds.size_of_intMv (cost a)) (by linarith) ?_ ?_
    · rw [Nat.card_eq_fintype_card]
      exact (Nat.cast_le.mpr hs).trans (by linarith)
    · rw [Nat.card_eq_fintype_card]; linarith
  let L := E ⊔ X.H.E ⊔ ℚ⟮Complex.I⟯
  have : FiniteDimensional ℚ ℚ⟮Complex.I⟯ := adjoin.finiteDimensional
    (IsIntegral.of_pow (by decide : 0 < 2) (by rw [Complex.I_sq]; exact isIntegral_one.neg))
  have : (Module.finrank ℚ L : ℝ) ≤ d^3 := by
    rw [pow_succ,sq]
    refine (Nat.cast_le.mpr (finrank_sup_le _ _)).trans ?_
    rw [Nat.cast_mul]
    refine mul_le_mul ((Nat.cast_le.mpr (finrank_sup_le _ _)).trans ?_) him
      (by positivity) (by positivity)
    rw [Nat.cast_mul]
    exact mul_le_mul he hx (by positivity) (by positivity)
  obtain ⟨D,le,field,F,al⟩ := zone.dock good
    (show X.H.E ≤ L from le_sup_of_le_left le_sup_right)
  refine ⟨D,(le_sup_of_le_left le_sup_left).trans le,al,F,
    le ((le_sup_right : ℚ⟮Complex.I⟯ ≤ L) (mem_adjoin_simple_self ℚ Complex.I)),
    bill.weaken (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))),
    (Nat.cast_le.mpr field).trans ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul this bill.degree (by positivity) (by positivity)

open Nonstandard

theorem boarding :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {A : InternalSystem}, ReadyArea A →
      ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
        ☆(InArea A.X π j r x) → RootPay (.low u) r →
      ∀ E : ★ (IntermediateField ℚ ℂ), ☆(FiniteDimensional ℚ E) →
        Subpower u ☆(Module.finrank ℚ E : ℝ) →
        ∃ (q : ★ ℝ), Subpower u q ∧ ∃ D : ★ (RootModel i.α A.X),
          ☆(E ≤ D.Y.E) ∧ ☆(Ticket D π j r x q) := by
  eventually M =>
  intro i hi u hu A ready π j r x zone pay E fd hE
  have good := ready.good
  have gl := strongLow hu
  have g := gl.wide
  have him := g.standard (‡(standard_fixed (Module.finrank ℚ ℚ⟮Complex.I⟯)))
  have b := g.max (g.ofNat 10) (g.max (g.standard hi) (g.max hE
    (g.max (g.standard (‡LimitedSize.finrank ready.size)) him)))
  obtain ⟨d,hd,cost,bound⟩ := ((‡RootPay.request pay).and
    (Request.degree gl.toSound b)).uniform g
  have ten := (max_le_iff.mp bound).1
  have bill := gl.raise (gl.mul (g.ofNat 2) hd (by positivity)) (by positivity)
    ((standard_ofNat 8).add hi)
  refine ⟨_,gl.mul (gl.pow hd (by positivity) 3) bill (by positivity),?_⟩
  transfer [good,zone,fd,cost,bound]
  simp only [max_le_iff,Nat.cast_ofNat] at bound ⊢
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := bound
  exact buy good zone cost h₁ h₂ h₃ h₄ h₅

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
