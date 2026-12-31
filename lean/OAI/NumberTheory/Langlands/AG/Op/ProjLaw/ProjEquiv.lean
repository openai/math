module

public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw

/-! Projective laws compose on the source with a bivariant equivalence. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Op

open CategoryTheory CategoryTheory.Limits

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
  {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y}

lemma ProjLaw.comp_equiv {o : Op f} {ξ : A Y} {r : ℕ} (hf : ProjLaw o ξ r)
    (hg : BEquiv g) {k : Z ⟶ X} (e : g ≫ f = k) :
    ProjLaw (o.thenAs hg.op e) (A.pull g ξ) r := by
  subst k
  refine ⟨hg.proper.comp hf.proper,?_⟩
  intro T U _ _ u v p s
  obtain ⟨V,w,a,t⟩ := obtain_pb f u
  obtain ⟨b,l,rfl⟩ := split_pb s t
  have := hf.proper.rep t
  have cap (j : ℕ) (x : CH U) :
      push b (A.cap v (A.pull g ξ ^ j) x) = A.cap w (ξ ^ j) (push b x) := by
    rw [A.cap_push (hg.proper.base l),← l.w,← A.cap_pull,map_pow (A.pull g)]
  have get (j x) : projGet (A.pull g ξ) s j x = projGet ξ t j (push b x) := by
    simp only [projGet,LinearMap.comp_apply,push_comp (hg.proper.base l) (hf.proper.base t),cap]
  refine Triangular.basis_of_detect ⟨?_⟩ ?_
  · intro i j hij x
    rw [get,projPut,LinearMap.comp_apply,cap,
      thenAs_act _ _ hf.proper.rep hg.proper.rep t l rfl,hg.push_op]
    exact (hf.basis t).pair hij x
  · intro x y h
    exact (hg.bijective l).1 ((hf.basis t).detect (fun i hi => by
      rw [← get,← get,h i hi]))

end OAI.NumberTheory.Langlands.AG.Op
