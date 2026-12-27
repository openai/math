module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Frame.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatRed

/-!
# Flat reduction via frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Log.Raw Log.Raw.Frame

variable {C : Type*} [Category* C] [Abelian C] {W W' : C}
variable {R : Type*} [Ring R] {ρ : R →+* End W} {ρ' : R →+* End W'} {X : Log.Raw R}
variable {q k : ℕ} {π : W ⟶ W'}

private lemma compatible (ρ : R →+* End W) (X : Log.Raw R) (q : ℕ) :
    Compatible ρ ρ X (q • 𝟙 W) := by
  intro _ _
  rw [nsmul_comp, comp_nsmul, id_comp, comp_id]

lemma IsReduction.transport (h : IsReduction q π) (S : Frame ρ X) (T : Frame ρ' X)
    (hc : Compatible ρ ρ' X π) : IsReduction q (S.transport T π) := by
  have := h.epi
  refine ⟨S.transport_epi T hc, ?_⟩
  have ep := (transport_exact S S T (compatible _ _ _) hc h.pair.exact).pair
  simpa only [Frame.transport_nsmul, Frame.transport_id] using ep


lemma FlatRed.transport (h : FlatRed q k π) (S : Frame ρ X) (T : Frame ρ' X)
    (hc : Compatible ρ ρ' X π) : FlatRed q k (S.transport T π) := by
  have hi : Compatible ρ' ρ X h.inc := fun i j => (h.inc_comm h (hc i j)).symm
  refine ⟨h.toIsReduction.transport S T hc, T.transport S h.inc, ?_, T.transport_mono S hi, ?_⟩
  · rw [← transport_comp _ _ _ _ _ hi, h.fac, Frame.transport_nsmul, Frame.transport_id]
  · have ep := (transport_exact T S S hi (compatible _ _ _) h.inc_pair.exact).pair
    simpa only [Frame.transport_nsmul, Frame.transport_id] using ep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
