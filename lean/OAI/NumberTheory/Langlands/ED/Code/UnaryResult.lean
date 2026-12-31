module

public import OAI.NumberTheory.Langlands.ED.Code.Unary
import OAI.NumberTheory.Langlands.ED.Code.UnaryProof.Residue
import OAI.NumberTheory.Langlands.ED.Code.UnaryProof.Decompose

/-!
# Proof of unary code laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

variable [Phases] [Division] [TorsionData] [PhaseLaws] [TorsionLaws] [Compatible]

theorem unaryLaws : UnaryLaws where
  phase_detect := UnaryProof.detect
  finite := UnaryProof.finite
  finrank hd u := (UnaryProof.full hd u).finrank
  code_zero := UnaryProof.zero
  code_zero_of_not := UnaryProof.zero_not
  code_neg := UnaryProof.neg
  code_no_twist := UnaryProof.no_twist
  theta_shift := UnaryProof.theta_shift
  code_add_mul := UnaryProof.mul
  code_shift := UnaryProof.shift
  code_scale := UnaryProof.scale
  code_descend := UnaryProof.descend
  code_phase := UnaryProof.mul_phase
  code_prod := UnaryProof.prod_mem
  code_div hf _ _ _ ht hv := UnaryProof.divide hf ht hv
  eval_injective u _ _ _ ht h := UnaryProof.eval_inj u ht h
  eval_surjective u _ _ _ ht h := UnaryProof.eval_surj u ht h
  eval_injective_iff u _ _ _ ht h := UnaryProof.eval_iff u ht h
  exists_residue := UnaryProof.residue
  code_span := UnaryProof.span
  code_deck hn _ _ _ hi hc hp _ hf := UnaryProof.decomposition hn hi hc hp hf

end OAI.NumberTheory.Langlands.ED.Code
