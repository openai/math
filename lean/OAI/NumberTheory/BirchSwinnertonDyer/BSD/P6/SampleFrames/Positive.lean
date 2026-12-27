module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge

/-!
# The positive-weight horizontal projection

In strictly positive weights the full object D maps isomorphically onto J.
In fact, integrally: the filtration part vanishes by any finite jet test.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P6.SampleFrames
open P4 Log

variable {C : Context} (P : Pool C) (V : Primary) {d : ℤ}

lemma incF_zero (h : V.obj.DRWeights 1 d) : P.incF V = 0 := by
  obtain ⟨p⟩ := (⟨⟨2, Nat.prime_two⟩⟩ : Nonempty Nat.Primes)
  have bot : V.fil p = ⊥ :=
    ((MatRep.drWeights_iff _ 1 d).mp (h.localRep p)).2.2
  have := Raw.faithful_baseChange _ C.R.W.aAQ_injective
  have := Raw.faithful_baseChange _ (C.R.af_injective p)
  apply (Raw.baseChange C.R.W.aAQ).map_injective
  apply (Raw.baseChange (C.R.af p)).map_injective
  apply (P.jetF V p).col_ext
  intro x
  have : x = 0 := Subtype.ext (Submodule.mem_bot _ |>.mp (bot.le x.property))
  rw [this, Columns.col_zero, zero_comp, zero_comp]

lemma proj_inc (h : V.obj.DRWeights 1 d) : P.projJ V ≫ P.incJ V = 𝟙 _ := by
  have t := P.total V
  rwa [incF_zero P V h, comp_zero, zero_add] at t

lemma proj_iso (h : V.obj.DRWeights 1 d) : IsIso (P.projJ V) :=
  ⟨_, proj_inc P V h, P.incJ_projJ V⟩

end BSD.P6.SampleFrames

end OAI.NumberTheory.BirchSwinnertonDyer
