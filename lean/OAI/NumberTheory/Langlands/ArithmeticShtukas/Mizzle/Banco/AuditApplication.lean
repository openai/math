module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Auditor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Afterglow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Water
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Bread

/-!
# Auditor applications
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

open Supply PIT Emission Cuisine Stereo Mountain

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {m : S.Records} {t : Twin}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

section Jordan
omit [Serre.Available]

open _root_.MeasureTheory

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ]

lemma skirt_thick (V : Set G) :
    Skirt (fun c : Jordan μ => μ.real c = 0) (Thick V) :=
  fun _ h _ le n _ sub => h.void le n sub

lemma skirt_under (Ω : Jordan μ) :
    Skirt (fun c : Jordan μ => μ.real c = 0) (fun d => d ≤ Ω ∧ 0 < μ.real d) := by
  have e : (fun d => d ≤ Ω ∧ 0 < μ.real d) = Thick (μ:=μ) (Ω : Set G) :=
    funext (fun _ => propext and_comm)
  rw [e]
  exact skirt_thick _

end Jordan

variable {o : Thermo t} {h : Perch x U t.fx t.fy m} {p : x.Buttons} {s : ℕ → ℕ}
variable [RoofLaw] [AuditorLaw]

lemma Auditor.spotlit {void P : M → Prop} {g : Grant M x U m} {τ}
    (a : Auditor void P o h p s g τ)
    {l} (sat : o.Satellite h τ l) (k) :
    Spotlit P (fun Ω => (o.trolley h g {τ with mask := Ω} l).rack.SAt k) :=
  (AuditorLaw.rack a sat).SAt k

variable [MintLaw]

variable {F : Type} [Field F] [NumberField F] {Z : FieldSetup F}
    {V : Set (Offset Z.n F)}

lemma watered (v : h.Valid U) {g : Mountain.Task (Puddle Z) → Grant (Puddle Z) x U m} {label}
    (good : ∀ a ∈ Set.Ioc 0 1, ∀ Ω, Thick V Ω →
      Checked (fun c => liters c = 0) o h p s (g ⟨a,label,Ω⟩) ⟨a,label,Ω⟩)
    (recipe : ∀ a ∈ Set.Ioc 0 1, ∀ Ω, Thick V Ω → ∀ ω, Thick V ω →
      (g ⟨a,label,Ω⟩).recipe = (g ⟨a,label,ω⟩).recipe)
    (rate : ∀ a ∈ Set.Ioc 0 1, ∃ c, ∀ Ω, Thick V Ω →
      (g ⟨a,label,Ω⟩).rate = (liters Ω)⁻¹ * c) :
    Watered V (fun τ => o.gift h (g τ) τ) label :=
  ⟨o.card.bar, fun a ha =>
    AuditorLaw.basin v (skirt_thick V) (good a ha) (recipe a ha) (rate a ha)⟩

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
