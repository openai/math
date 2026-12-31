module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Reservoir
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Season
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Banco.Cure

/-!
# Reservoir proof
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open _root_.CategoryTheory LatticeModifications Cache DG

section

open Supply PIT Emission Cuisine Cache.Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type} [GeneralizedBooleanAlgebra M]

namespace Banco

variable {h : Perch x U F G m} {t : Trolley h M}

variable {void P : M → Prop}

private lemma paid (a : Rainbow void P t) (root : ∃ Ω, P Ω) :
    Funds P t := by
  have := (a.quiet root.choose_spec).complete
  intro v p q u w
  apply stock (K := t.recipe.k (t.label v p q) (t.joint v p q))
  intro Ω e
  obtain ⟨μ,h,z⟩ := (a.quiet e).funds v p q u w
  exact ⟨μ,h,fun d l n c i => z c (i.trans l) (a.skirt Ω e d l n c i)⟩

private lemma raw [MoritaLaw] (a : Rainbow void P t) : RawCuts P t := by
  by_cases h : ∃ Ω, P Ω
  · exact daily a.day (paid a h)
  · exact ⟨⟨fun m p => (h ⟨m,p⟩).elim⟩, fun _ _ => ⟨fun m p => (h ⟨m,p⟩).elim⟩⟩

end Banco

end

namespace Banco

theorem reservoir_impl [RoofLaw] : ReservoirLaw where
  drain := fun a => ⟨raw a,fun s => burn a.day s.fire s.safe (raw a)⟩

end Banco
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
