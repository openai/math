module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Answer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Model
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Reading a local cohomology answer as a quasi-isomorphism

Because the two-term Model differential is mono,
or more precisely because both complexes are
concentrated in one degree up to quasi-isomorphism, specifying the
cokernel presentation of H² suffices. We give an explicit zigzag via
good truncation; respects any compatible operators.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
variable {X : C}

namespace Answer

open Model

variable {d : X ⟶ X} {K : CochainComplex C ℤ} (A : Answer d (Coh K))

section
variable [K.IsStrictlyGE 2]

local instance πiso : IsIso (K.homologyπ 2) :=
  K.isIso_homologyπ 1 2 (by simp) ((K.isZero_of_isStrictlyGE 2 1).eq_of_src _ _)

def read : Model d ⟶ K :=
  Model.desc d 0
    (A.q ≫ inv (K.homologyπ 2) ≫ K.iCycles 2)
    (by rw [zero_comp, ← Category.assoc, A.ses.zero, zero_comp])
    (by simp)

lemma read_two :
    A.read.f 2 = A.q ≫ inv (K.homologyπ 2) ≫ K.iCycles 2 := by
  rfl

lemma proj_read : Model.q d ≫ homologyMap A.read 2 = A.q := by
  rw [← cancel_mono (K.homologyι 2), Category.assoc,homologyι_naturality,q_ι_assoc,p_opcyclesMap,read_two]
  simp [← homology_π_ι]

instance : QuasiIso A.read := by
  have := Model.epi_q d
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases e : n = 2
  · subst n
    refine ⟨⟨A.ses.desc (Model.q d) ((Model.exact d).zero), ?_, ?_⟩⟩
    · rw [← cancel_epi (Model.q d), ← Category.assoc, A.proj_read, A.ses.g_desc, Category.comp_id]
    · rw [← cancel_epi A.q, ← Category.assoc, A.ses.g_desc, A.proj_read, Category.comp_id]
  · exact (Model.vanishing d A.ses.mono n e).isIso (A.vanish n e) _

lemma read_action {f : X ⟶ X} {g : K ⟶ K}
    (h : A.Compatible f (onH g)) (w : f ≫ d = d ≫ f) :
    Model.map d d f f w ≫ A.read = A.read ≫ g := by
  have e : homologyMap g 2 ≫ inv (K.homologyπ 2) = inv (K.homologyπ 2) ≫ cyclesMap g 2 := by
    rw [← cancel_epi (K.homologyπ 2), homologyπ_naturality_assoc]
    simp
  apply Model.ext
  · exact (K.isZero_of_isStrictlyGE 2 1).eq_of_tgt _ _
  rw [comp_f, comp_f, map_two, A.read_two, ← Category.assoc f, h]
  simp [onH, reassoc_of% e]

end

include A

/-- Reading the answer by the zigzag
`Model d → τ≥2 K ← K`. Both arrows are quasi-isomorphisms; on H² this is
the given identification via the cokernel. Compatible actions on both
sides intertwine along both arrows (for the last arrow, see also
`CochainComplex.πTruncGE_naturality`). -/
theorem concentrated_model :
    QuasiIso (K.πTruncGE 2) ∧
    ∃ u : Model d ⟶ K.truncGE 2,
      QuasiIso u ∧
      Model.q d ≫ homologyMap u 2 = A.q ≫ homologyMap (K.πTruncGE 2) 2 ∧
      ∀ (f : X ⟶ X) (w : f ≫ d = d ≫ f) (g : K ⟶ K), A.Compatible f (onH g) →
        Model.map d d f f w ≫ u = u ≫ CochainComplex.truncGEMap g 2 := by
  have : K.IsGE 2 := (K.isGE_iff 2).mpr fun i hi =>
    (K.exactAt_iff_isZero_homology i).mpr (A.vanish i hi.ne)
  let B := A.transport (Transport.qi (K.πTruncGE 2))
  exact ⟨inferInstance, B.read, inferInstance, B.proj_read,
    fun f w g h => B.read_action (h.transport (Transport.qi_comm _
      (CochainComplex.πTruncGE_naturality g 2).symm)) w⟩

end Answer

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
