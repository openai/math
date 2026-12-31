module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Quotient by the saturation (data)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A : R.Bundle)

theorem bundle_sat_quot (U : A.Cut) : IsBundle (A.sat U).quot := by
  unfold sat
  split
  · rename_i h
    exact h.choose_spec.2
  · have h : (⊥ : Sb A.obj).proj.Monic := Mor.monic_iff_ker.mpr (Sb.ker_proj _)
    let e := (h.isIso (Sb.proj_epic _)).iso
    constructor
    intro _ f hf
    have hh : f ≫ₐ e.inv = 0 := IsBundle.detect (by rw [AF.map_seq, hf, Mor.zero_seq])
    rw [← Mor.seq_aid f, ← e.inv_hom, ← Mor.seq_assoc, hh, Mor.zero_seq]

/-- Quotient by the saturation, with canonical generic frame (`R.η`). -/
@[instance_reducible] def drop (U : A.Cut) : R.Bundle :=
  @of R (A.sat U).quot (bundle_sat_quot ..)

abbrev dropProj (U : A.Cut) : Mor A.obj (A.drop U).obj :=
  (A.sat U).proj

abbrev dropGen (U : A.Cut) : Mor A.gen (A.drop U).gen :=
  A.map _ (A.dropProj U)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
