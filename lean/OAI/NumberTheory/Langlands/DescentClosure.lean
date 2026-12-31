module

public import OAI.NumberTheory.Langlands.BaseDescent
public import OAI.NumberTheory.Langlands.OCRealization
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.OC.WireClosure

/-! Scope of descent includes EC reduced arithmetics, hence valid bases. -/

public section

namespace OAI.NumberTheory.Langlands

theorem Base.descentScope_of_ordinary (B : Base) [B.Regular]
    (h : B.Ordinary) (e : ∃ Λ, B.R.EC Λ) :
    B.R.DescentScope := by
  have := OC.wireAPI
  refine ⟨e, ?_, ?_⟩
  · exact ⟨fun n => B.prime (Infinite.natEmbedding _ n),
      fun _ _ h => B.coprime_prime (fun e => h ((Infinite.natEmbedding _).injective e))⟩
  · obtain ⟨_, ⟨r⟩⟩ := h
    exact fun x hx => (r.good ⊥).all_ranks x hx.le

theorem BaseDescentAPI.proved : BaseDescentAPI where
  scope B _ := B.descentScope_of_ordinary B.ordinary B.exists_ec

end OAI.NumberTheory.Langlands
