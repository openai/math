module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CommonProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.CategoryTheory.Langlands.Witness.Sample

/-! Tail systems and sampling in scope of descent. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open MeasureTheory

variable {R : Arith} [R.NeutralTensor] [LimitsAPI] [DiagonalAPI]

theorem EC.tails {Λ} (ec : R.EC Λ) : Transverse.Tails (len R.N) := by
  intro A h
  obtain ⟨z, hz, hr, e⟩ := ec.neutralTails (fun n => R.ofN (A n))
    (fun _ => R.neutral_ofN _) h
  refine ⟨fun n => (hz n).inN, hr, fun n => ?_⟩
  let i := (e n).some.symm
  exact ⟨⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩⟩

theorem DescentScope.sample {S : WireSys R.N} [S.Complete] [S.Independent]
    (s : R.DescentScope) (mass : ∀ X, S.mass X = len R.N X)
    {G : Type*} [MeasurableSpace G] [StandardBorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] :
    ∃ X, S.mass X = 1 ∧ ∃ m : S.Label X G, m.law = ν := by
  obtain ⟨_, ec⟩ := s.1
  obtain ⟨A, h, ha⟩ := s.2.2 (1/2) (by norm_num)
  obtain ⟨X, hx, m, hm⟩ := Witness.sample (S := S)
    (by rw [funext mass]; exact ec.tails)
    ⟨h.inN, (mass _).trans ha⟩ ν
  exact ⟨X, hx, m, by simp [Meter.law, hm]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
