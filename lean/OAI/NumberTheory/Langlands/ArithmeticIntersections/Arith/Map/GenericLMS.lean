module

public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.BundleRowSeq
public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.FlagsEmbedding

/-!
# Map on generic LMS
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S T : Arith} (m : Map R S)

theorem genericScale : m.g.Scales 1 where
  exact := m.exactG
  len_mul X := (m.rank_eq X).trans (one_mul _).symm
  nonneg := zero_le_one

variable [LengthComplete R.G] [LengthComplete S.G] [LengthComplete T.G]

/-- Embedding of generic systems induced by extension. -/
def generic : R.generic.Embedding (S.generic.pull m.bundleR) :=
  R.genT.flagsEmbedding S.genT R.gen_len_row S.gen_len_row
    m.bundleR m.gT m.genericScale m.bundleGenTI.symm

variable {A : Row R.B}

theorem generic_toScore (x : R.generic A) :
    ((m.bundleR.row A).toScore (m.generic x)).toScore =
      m.genericScale.score (A.toScore x).toScore := by
  exact IsoA.refl_score (m.genericScale.score (A.toScore x).toScore)

theorem id_generic (x : R.generic A) :
    R.generic.act (idBundleRow A) ((id R).generic x) = x := by
  apply A.toScore.injective
  apply Score2.toScore_injective
  rw [Row.toScore_act, generic_toScore, idBundleRow_gen]
  refine (IsoA.refl_score _).trans ?_
  ext t : 2
  exact AF.id_sub ((A.toScore x).toScore.ge t)

theorem seq_generic (n : Map S T) (x : R.generic A) :
    T.generic.act (m.seqBundleRow n A) ((m.seq n).generic x) =
      n.generic (A := m.bundleR.row A) (m.generic x) := by
  apply (n.bundleR.row (m.bundleR.row A)).toScore.injective
  apply Score2.toScore_injective
  rw [Row.toScore_act, generic_toScore, seqBundleRow_gen, generic_toScore, generic_toScore]
  refine (IsoA.refl_score _).trans ?_
  ext t : 2
  exact m.genericScale.exact.seq_sub n.g ((A.toScore x).toScore.ge t)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
