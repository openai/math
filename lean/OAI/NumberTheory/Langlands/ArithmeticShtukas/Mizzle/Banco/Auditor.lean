module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Reservoir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Basin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Charter

/-!
# Auditing remasked grants
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Stereo Mountain

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {t : Twin}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

/-- A grant at one mask, with authorization and mask nullity. -/
structure Checked (void : M → Prop) (o : Thermo t) (h : Perch x U t.fx t.fy m)
    (p : x.Buttons) (s : ℕ → ℕ) (g : Grant M x U m) (τ : Mountain.Task M) : Prop where
  charter : o.Charter p s g τ
  unlock : o.Unlocked h g τ
  null : ∃ fee, Recipe.Good (m.station U t.face) g.recipe (o.strait τ.a).Wide fee ∧
    ∀ ℓ, (o.strait τ.a).Wide ℓ → ∀ d ≤ τ.mask, void d → fee ℓ d = 0

structure Auditor (void P : M → Prop) (o : Thermo t) (h : Perch x U t.fx t.fy m)
    (p : x.Buttons) (s : ℕ → ℕ) (g : Grant M x U m) (τ : Mountain.Task M) : Prop where
  valid : h.Valid U
  skirt : Skirt void P
  checked (Ω) : P Ω → ∃ g', Checked void o h p s g' {τ with mask := Ω} ∧
    g'.recipe = g.recipe

class AuditorLaw : Prop where
  rack {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {t : Twin}
    [Serre.Available.{0}] [RoofLaw]
    {M : Type} [GeneralizedBooleanAlgebra M] {o : Thermo t}
    {h : Perch x U t.fx t.fy m} {p s void P}
    {g : Grant M x U m} {τ} :
    Auditor void P o h p s g τ →
    ∀ {l}, o.Satellite h τ l → RackCuts P (o.trolley h g τ l)
  basin {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {t : Twin}
    [Serre.Available.{0}] [MintLaw] [RoofLaw]
    {M : Type} [GeneralizedBooleanAlgebra M] {o : Thermo t}
    {h : Perch x U t.fx t.fy m} {p s void P}
    {mass : M → ℝ} {g : M → Grant M x U m} {a label} :
    h.Valid U → Skirt void P →
    (∀ Ω, P Ω → Checked void o h p s (g Ω) ⟨a,label,Ω⟩) →
    (∀ Ω, P Ω → ∀ ω, P ω → (g Ω).recipe = (g ω).recipe) →
    (∃ c, ∀ Ω, P Ω → (g Ω).rate = (mass Ω)⁻¹ * c) →
    Basin P mass (fun Ω => o.gift h (g Ω) ⟨a,label,Ω⟩) (label + o.card.bar*a)

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

