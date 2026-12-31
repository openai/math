module

public import OAI.NumberTheory.Langlands.HilbRep.KFinite
public import OAI.NumberTheory.Langlands.AutoApprox
import OAI.NumberTheory.Langlands.AutLevel
import OAI.NumberTheory.Langlands.LevelProj
import OAI.NumberTheory.Langlands.HilbRep.SmoothPW

/-!
# Density of smooth K-finite vectors
-/

public section

namespace OAI.NumberTheory.Langlands.AEB.Rapid
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (π : HilbRep (MGL n (Adele F))) (K : Subgroup (ArchGL n F)) [CompactSpace K]

theorem dense_level {m : ℕ} (hm : 0 < m) :
    Dense {v : π.aLevel m | π.arch.KFinite K (π.aVal v.1)} := by
  have surj : Function.Surjective (π.toLevel hm) :=
    fun v => ⟨v.val.val, Subtype.ext (π.toLevel_id hm v.property)⟩
  apply (surj.denseRange.dense_image (π.toLevel hm).continuous
    (π.arch.dense_smooth_kFinite K)).mono
  rintro _ ⟨v, h, rfl⟩
  rw [Set.mem_ofPred_eq, π.aVal_toLevel]
  exact (π.levelProj_intertwines m).kFinite h

theorem dense_smooth : Dense {v : π.ASmooth | π.arch.KFinite K (π.aVal v)} := by
  intro v
  obtain ⟨m, hm, hv⟩ := π.exists_level v
  have h : Set.MapsTo Subtype.val {v : π.aLevel m | π.arch.KFinite K (π.aVal v.1)}
      {v | π.arch.KFinite K (π.aVal v)} := fun _ => id
  exact h.closure continuous_subtype_val (dense_level π K hm ⟨v, hv⟩)

theorem dense [HaveAutoApprox] :
    Dense (π.aVal '' {v | π.arch.KFinite K (π.aVal v)}) :=
  π.denseRange_aVal.dense_image π.aVal.continuous (dense_smooth π K)

end OAI.NumberTheory.Langlands.AEB.Rapid
