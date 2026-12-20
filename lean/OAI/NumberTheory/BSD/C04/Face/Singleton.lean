module

public import OAI.NumberTheory.BSD.C04.Face.Basic
import OAI.NumberTheory.BSD.C04.ColRat

/-! # Singleton faces -/

public section

namespace OAI.NumberTheory.BSD.Face
variable {ι R : Type*} [Zero R] [LinearOrder R] {s : R}

lemma support_bot_add (w : Wall ι) (hs : 0 < s) :
    ((⊥ : Face ι R).add w s).support = {w} := by
  classical
  rw [(bottom_free w).support_add hs, support_bot]
  simp

lemma span_bot_add (w : Wall ι) (hs : 0 < s) :
    ((⊥ : Face ι R).add w s).span = ℚ ∙ w.col.vec ℚ := by
  rw [span, support_bot_add _ hs, Finset.coe_singleton, Set.image_singleton]

lemma transverse_bot_add (w : Wall ι) (hs : 0 < s) (c : Col ι) :
    ((⊥ : Face ι R).add w s).Transverse c ↔ ¬ c.Parallel w.col := by
  rw [Transverse, span_bot_add _ hs, Col.mem_span_vec_iff_parallel]

lemma free_bot_add (w : Wall ι) (hs : 0 < s) (w' : Wall ι) :
    ((⊥ : Face ι R).add w s).Free w' ↔ ¬ w'.col.Parallel w.col :=
  transverse_bot_add _ hs _

end OAI.NumberTheory.BSD.Face
