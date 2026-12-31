module

public import OAI.NumberTheory.Langlands.Derived.Presentation

/-! Test for killing total objects. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C D : TriCat.{0}}

lemma kills {i : A ⥤ C} {F : C ⥤ D} (q : TriCat.Exact F)
    (ses : ExactShort (i ⋙ F))
    (neg : ∀ X, Orth (i ⋙ F) (D.shift ((i ⋙ F).obj X) (-1))) :
    ∀ T, Tot i T → IsZero (F.obj T) := by
  rintro T ⟨X, Y, Z, u, p, W, v, r, w, s, t, e, t'⟩
  have t₂ : D.tri (F.map (arr i u)) (F.map (arr i p)) := ses s
  obtain ⟨a, ha⟩ := (q t).cone_iso t₂
  have uniq : F.map r = a.hom := by
    obtain ⟨_, t₃⟩ := (q t).rot (D.shift_one _)
    apply t₃.desc_ext (((D.shift_one _).hom_zero (D.shift_neg_one (F.obj (i.obj Z)))).mpr (neg Z X))
    rw [← Functor.map_comp, e, ha]
  exact (q t').iso₁_iff.mp (uniq.symm ▸ a.isIso_hom)

end OAI.NumberTheory.Langlands.Derived
