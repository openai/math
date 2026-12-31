module

public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-! # Rescaling operations -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C]
  {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}

lemma smul_base (r : ℚ) (α : Op f)
    {T U : C} {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T} (s : IsPullback v p f u) :
    (r • α).base s = r • α.base s := map_smul (baseₗ s) _ _

variable [Limits.HasPullbacks C]

lemma thenAs_smul (α : Op f) (r : ℚ) (β : Op g) (e : g ≫ f = h) :
    α.thenAs (r • β) e = r • α.thenAs β e := map_smul (thenAsₗ e α) _ _

lemma smul_thenAs (r : ℚ) (α : Op f) (β : Op g) (e : g ≫ f = h) :
    (r • α).thenAs β e = r • α.thenAs β e := map_smul ((thenAsₗ e).flip β) _ _

variable {α : Op f} {d : ℤ} {r : ℚ}

lemma Strong.smul_ne_zero (ha : α.Strong d) (hr : r ≠ 0) : (r • α).Strong d := by
  refine ⟨ha.rep, (graded f d).smul_mem _ ha.degree, ?_⟩
  intro _ _ _ _ _ s k e
  obtain ⟨δ,g,h⟩ := ha.section_split s e
  refine ⟨r⁻¹ • δ,(graded k _).smul_mem _ g, ?_⟩

  rw [smul_base, smul_thenAs, thenAs_smul, smul_smul, mul_inv_cancel₀ hr, one_smul, h]

lemma Homotopy.smul_ne_zero (ha : α.Homotopy d) (hr : r ≠ 0) : (r • α).Homotopy d := by
  refine ⟨ha.toStrong.smul_ne_zero hr, ?_⟩
  intro T U _ _ _ _ s
  rw [smul_act]
  have hh : Function.Bijective (r • · : CH U → CH U) :=
    Function.bijective_iff_has_inverse.mpr ⟨(r⁻¹ • ·),fun _ => inv_smul_smul₀ hr _,fun _ => smul_inv_smul₀ hr _⟩
  exact hh.comp (ha.bijective s)

/-- If a class spans the operation group, it is a rescaling of
any Strong class. -/
lemma Strong.normalize (ha : α.Strong d) (θ : Op f) (h : ∃ q : ℚ, α = q • θ) :
    ∃ q : ℚ, q ≠ 0 ∧ q • α = θ := by
  obtain ⟨q,rfl⟩ := h
  by_cases h : q = 0
  · subst q
    obtain ⟨β,eβ⟩ := (ha.bijective (.id _) (Category.id_comp _)).2 θ
    simp only [smul_thenAs] at eβ
    exact ⟨1,one_ne_zero,by simpa using eβ⟩
  · exact ⟨q⁻¹,inv_ne_zero h,by rw [smul_smul, inv_mul_cancel₀ h, one_smul]⟩

end OAI.NumberTheory.Langlands.AG.Op
