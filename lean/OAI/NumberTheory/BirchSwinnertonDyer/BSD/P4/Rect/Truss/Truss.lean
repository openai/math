module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.TrussDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Truss.TrussProof


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v

namespace Truss

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
variable {D : Type*} [Category* D] [Abelian D]
variable {s t : Scene} {F G H : p.Crew s ⥤ C}

lemma Rich.preserves (h : Rich F) (φ : C ⥤ D)
    [φ.Additive] [PreservesFiniteLimits φ] : PreservesLimit F φ := by
  exact h.preserves_impl φ

variable [HasLimitsOfSize.{0,0} C]

lemma Rich.trim_epi (h : Rich F) (k : Trim s t) :
    Epi (limit.pre F (trim k)) := by
  exact h.trim_epi_impl k

/-- Pointwise SES is lifted through the hoist. The indexing category of
this limit need not be cofiltered. -/
lemma Rich.ses (hF : Rich F) (hG : Rich G) (hH : Rich H)
    (f : F ⟶ G) (g : G ⟶ H) (ses : ∀ i, IsSES (f.app i) (g.app i)) :
    IsSES (limMap f) (limMap g) := by
  exact hF.ses_impl hG.toSubdivision hH.toSubdivision f g ses

section

variable (φ : D ⥤ C) [PreservesFiniteLimits φ] [φ.Full] [φ.Faithful]

lemma ess (h : Subdivision F) (hh : ∀ i, φ.essImage (F.obj i)) :
    φ.essImage (limit F) := by
  exact ess_impl φ h hh

lemma cok_ess (hF : Rich F) (hG : Rich G)
    (f : F ⟶ G) (mono : ∀ i, Mono (f.app i)) (hh : ∀ i, φ.essImage (cokernel (f.app i))) :
    φ.essImage (cokernel (limMap f)) := by
  exact cok_ess_impl φ hF hG f mono hh

end

variable {X : p.Plays ⥤ C} (F : FaceLimit X) {i : Finset ℝ}

lemma project_epi [AB5StarOfSize.{0,0} C] (r : Regular X base) (s) (h : i = s.face) :
    Epi (project F s h.le) := by
  exact project_epi_impl F r s h

lemma project_refine (r : Regular X base) (h : i ⊆ s.face) (st : s ≤ t) :
    ∃ k, project F s h ≫ k = project F t (h.trans st.1) := by
  exact project_refine_impl F r h st

end Truss
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
