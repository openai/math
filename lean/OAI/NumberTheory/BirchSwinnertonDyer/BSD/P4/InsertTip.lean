module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SharpPays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EdgeWalk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.EdgeCAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic

/-!
# Single-end fees
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Common
variable {A : Primary} {E : Seam} {P : Pole}

lemma calm {p q : Nat.Primes} (hne : p ≠ q) {u : ℝ} (h : A.edgeC q - 2 ≤ u)
    {g} (hg : g ∈ localUpper ℚ_[q] u) :
    (A.obj.atPrime q p).act g = 1 := by
  by_cases he : A.obj.GoodAt q
  · exact he.unram hne (localUpper_le_inertia _ _ hg)
  have hc : Primary.Impl.ramCut A q ≤ A.edgeC q - 2 := by
    rw [Primary.edgeC,ite_eq_right he,add_sub_cancel_left,Primary.edgeExtra_eq]
    exact le_trans (le_max_right ..) (le_max_right ..)
  exact Classical.epsilon_spec (Coeff.ramBounded_iff.mp (A.ramBounded q)) p hne g
    (antitone_localUpper _ (hc.trans h) hg)

public lemma Pays.tip (p : Nat.Primes) (h : Pays A E true P) :
    SharpPays p A.obj E P 0 := by
  obtain ⟨s,b,h⟩ := h
  refine ⟨h.nonneg,le_rfl,h.pin,?_,Or.inl (h.arch.imp_right
    (fun le => ⟨_,_,h.s_nonneg,h.b_nonneg,h.span,h.height,le⟩)),Or.inl ?_,fun q hq => Or.inl ?_⟩
  · exact .zero
  · rcases h.finite p with ⟨hg,hw⟩|le
    · exact ⟨1,b,h.b_nonneg,winding_one_iff.mpr hw,h.height,by
        simpa [diskCharge,hg.isCris.fee_eq_zero] using h.nonneg⟩
    exact ⟨_,_,h.b_nonneg,h.span.winding p,h.height,le_trans
      (smul_le_smul_of_nonneg_right ((diskCharge_le_basic _ _ _ h.b_nonneg).trans
        (priced_le_span p h.s_nonneg h.b_nonneg le_rfl
          (by linarith [A.edgeC_ge p]))) (Pole.atBase_nonneg _)) le⟩
  · rcases h.finite q with ⟨hg,hw⟩|le
    · exact Or.inl ⟨hw,fun _ => hg.unram hq⟩
    exact Or.inr ⟨_,_,_,h.b_nonneg,h.span.winding q,h.height,
      sub_nonneg.mpr (A.two_le_edgeC q),fun _ hu _ => calm hq hu.le,
      le_trans (smul_le_smul_of_nonneg_right
        (priced_le_span q h.s_nonneg h.b_nonneg le_rfl (by linarith))
        (Pole.atBase_nonneg _)) le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
