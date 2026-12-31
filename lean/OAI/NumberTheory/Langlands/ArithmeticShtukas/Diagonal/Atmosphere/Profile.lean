module

public import OAI.NumberTheory.Langlands.Length.ProfileDefs
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Profile identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

variable {C : Ac} [Abel C] [Depths C] (ℓ : Length C ℝ)
  {X Y : C}

private theorem invariant (e : IsoA X Y) (t) : ℓ.profile X t = ℓ.profile Y t := by
  rw [Length.profile, Length.profile, show ℓ.h X = ℓ.h Y from funext (ℓ.h_iso e)]

theorem profile_push (e : IsoA X Y) (p : Sb X) (t) :
    ℓ.profile (e.hom.push p).obj t = ℓ.profile p.obj t := by
  exact invariant ℓ
    ((e.hom.push p).incl_monic.iso (p.incl_monic.seq e.hom_monic)
      (by rw [Sb.range_incl, Mor.range_seq, Sb.range_incl])) t

theorem profile_pull (e : IsoA X Y) (p : Sb Y) (t) :
    ℓ.profile (e.hom.pull p).quot t = ℓ.profile p.quot t := by
  exact invariant ℓ
    ((e.hom.pull p).proj_epic.iso (e.hom_epic.seq p.proj_epic)
      (by rw [Sb.ker_proj, Mor.ker_seq, Sb.ker_proj])) t

theorem profile_push_quot (e : IsoA X Y) (p : Sb X) (t) :
    ℓ.profile (e.hom.push p).quot t = ℓ.profile p.quot t := by
  rw [e.push_eq_pull]
  exact profile_pull ℓ e.symm p t

theorem profile_proj (f : Mor X Y) (p : Sb Y) (t) :
    ℓ.profile (f ≫ₐ p.proj).range.obj t = ℓ.profile (f.pull p).quot t := by
  rw [← invariant ℓ (Mor.quotKerIsoRange _), Mor.ker_seq, Sb.ker_proj]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
