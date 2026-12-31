module
import OAI.NumberTheory.Langlands.AbelOp

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SepAPI
import OAI.NumberTheory.Langlands.SeparationOp
import OAI.NumberTheory.Langlands.SeparationScale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.Probability.Langlands.Limit

import OAI.CategoryTheory.Langlands.ContraOp
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.ReversalNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Probability.Langlands

variable {R S : Arith} {D : ℝ → ℕ}

private theorem revN (r : Reversal R S) : ∃ f : AF R.N.op S.N, f.Scales 1 := by
  refine ⟨_, r.nAnti.fromOp.exact, fun X => ?_, zero_le_one⟩
  rw [one_mul]
  exact r.len_nAnti X.unop

private theorem forward (h : R.SeparatesAbove D) [Coherent S]
    (f : AF R.N S.N) (hf : f.Exact) (hl : ∀ X, len S.N (f X) = len R.N X) :
    S.SeparatesAbove D := by
  obtain ⟨_,h⟩ := h
  have s : f.Scales 1 := ⟨hf, fun X => by rw [hl, one_mul], zero_le_one⟩
  exact separatesAbove_iff.mpr fun e he n hn => (h e he n hn).map s


public theorem separationTransport : SeparationTransport where
  along h hm := forward h hm.neutralAF hm.exact_neutralAF hm.len_neutralAF
  scale {R} _ _ h c := by
    let f : AF R.N (R.scale c).N := {
      obj X := ((Bundle.scale_neutral c _).mpr (R.neutral_ofN X)).inN
      map g := g
      map_add _ _ := rfl
      map_seq _ _ := rfl
      map_aid _ := rfl
    }
    have hf : f.Exact := by
      apply AF.Exact.of_seq _ (R.scale c).faithful_nObj
      exact R.exact_nObj
    exact forward h f hf (fun _ => rfl)
  reversal {R S} _ _ _ h r := by
    obtain ⟨_,h⟩ := h
    obtain ⟨_,hf⟩ := revN r
    exact separatesAbove_iff.mpr fun e he n hn => (h e he n hn).op.map hf
  pass {_ U} _ {R S D} p h := by
    have := p.coherent
    have := p.coherent_src
    refine separatesAbove_iff.mpr fun e he n hn => ?_
    exact sepAt_limit p.neutralAF p.neutral_exact p.tendsto_len_neutral
      (Filter.Eventually.of_forall (fun i => separatesAbove_iff.mp (h i) e he n hn))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

