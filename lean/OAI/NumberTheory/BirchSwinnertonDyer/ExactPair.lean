module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
In an abelian category the wide SES coincides with `IsSES`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace BSD.P4.Wide

lemma SES.isSES (h : SES f g) : IsSES f g := by
  refine ⟨.of_isKernel h.zero ?_, h.mono, h.epi⟩

  have := h.mono
  exact KernelFork.IsLimit.ofι' _ _ (fun k hk => ⟨_, (h.kernel k hk).choose_spec⟩)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.wideSES (h : IsSES f g) : SES f g :=
  ⟨h.zero, h.mono, h.epi, fun k hk => ⟨_, h.lift_f k hk⟩, fun k hk => ⟨_, h.g_desc k hk⟩⟩

lemma ses_iff_isSES : SES f g ↔ IsSES f g := ⟨SES.isSES, IsSES.wideSES⟩

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
