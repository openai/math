module

public import OAI.NumberTheory.Langlands.ED.Code.Infinite
import OAI.NumberTheory.Langlands.ED.Code.UnaryProof.Pair
import OAI.NumberTheory.Langlands.ED.Code.UnaryProof.Interp.Split

/-!
# Proof of infinite-level unary code laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open UnaryProof

variable [Phases] [Division] [TorsionData] [PhaseLaws] [TorsionLaws] [Compatible]

theorem infiniteLaws : InfiniteLaws where
  unary_span := tower_span
  unary_neg := tower_neg
  unary_mul_ne := tower_mul_ne
  thetaBar_mem := bar_mem
  thetaBar_generate := generate
  unary_mul_span := tower_mul_span
  pair_iff := ⟨Pair.pair_forward,fun ⟨_,h⟩ => Pair.pair_back h⟩
  evaluates_unique := Pair.eval_unique
  interpolate_mem := Interp.entry_mem
  interpolate_deck := Interp.deck_eq
  interpolate_det hd _ _ _ b _ ht := Interp.determinant hd b ht
  interpolate_split hd _ _ _ ht := Interp.splitting hd ht

end OAI.NumberTheory.Langlands.ED.Code
