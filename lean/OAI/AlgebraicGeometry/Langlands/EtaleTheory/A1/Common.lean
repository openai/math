module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.A1.Const

/-! # A compatible family of affine values is constant -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.A1

open CategoryTheory NumberTheory.Langlands.AG Space Polynomial

variable {U V : Space ℤ}

lemma ext {f g : U ⟶ V} (h : ∀ {A : Type} [CommRing A] (x : spec A ⟶ U), x ≫ f = x ≫ g) :
    f = g := by
  apply hom_ext
  intro A
  cases A using affCases
  intro x
  have := h (ofPoint x)
  rw [ofPoint_comp,ofPoint_comp] at this
  exact (pointEquiv _ _).injective this

lemma yoneda (F : ∀ {A : Type} [CommRing A], (spec A ⟶ U) → (spec A ⟶ V))
    (h : ∀ {A B : Type} [CommRing A] [CommRing B] (g : spec B ⟶ spec A) x,
      g ≫ F x = F (g ≫ x)) :
    ∃ f : U ⟶ V, ∀ {A : Type} [CommRing A] (x : spec A ⟶ U), x ≫ f = F x := by
  have aim (R : CommAlgCat ℤ) (x : U R) :
      ∃ y : V R, ∀ {A : Type} [CommRing A] (g : spec A ⟶ Spec R),
        g ≫ ofPoint y = F (g ≫ ofPoint x) := by
    cases R using affCases
    refine ⟨(F (ofPoint x)).app (𝟙 _), ?_⟩
    intro _ _ g
    rw [ofPoint_app_id]
    exact h ..
  choose y w using aim
  let f : U ⟶ V := {
    app := y _
    naturality := by
      intro A B φ x
      apply (pointEquiv _ _).injective
      simp only [pointEquiv_apply, ofPoint_map]
      apply ext
      intro _ _ g
      rw [w,← Category.assoc,w,Category.assoc,ofPoint_map]
  }
  refine ⟨f,?_⟩
  intro A _ x
  let z := x.app (𝟙 (aff A))
  obtain e : ofPoint z = x := ofPoint_app_id x
  rw [← e, ofPoint_comp]
  simpa using w _ z (𝟙 (spec A))

variable {K : Type} [Field K] [IsAlgClosed K]

public lemma common [ConnectedSpace U.Pt] (hr : Reduced U) {u : U ⟶ spec K}
    (hu : UniversallyClosed u) (v : ∀ {A : Type} [CommRing A], (spec A ⟶ U) → A)
    (h : ∀ {A B : Type} [CommRing A] [CommRing B] (g : spec B ⟶ spec A) x,
      ringOfSpec g (v x) = v (g ≫ x)) :
    ∃ a : K, ∀ {A : Type} [CommRing A] (x : spec A ⟶ U),
      v x = ringOfSpec (x ≫ u) a := by
  obtain ⟨f,w⟩ := yoneda (fun x => sp (eval₂RingHom (ringOfSpec (x ≫ u)) (v x))) (by
    intro _ _ _ _ g x
    rw [← sp_ringOfSpec g, ← sp_comp, sp_ringOfSpec, Category.assoc, ringOfSpec_comp, ← h]
    congr 1
    exact Polynomial.ringHom_ext (by simp) (by simp))
  have e : f ≫ sp C = u := by
    apply ext
    intro _ _ x
    rw [← Category.assoc,w,← sp_comp]
    exact (congrArg sp (RingHom.ext (by simp))).trans (sp_ringOfSpec (x ≫ u))
  obtain ⟨a,k⟩ := constant hr f (by rwa [e])
  rw [← Category.assoc,e] at k
  refine ⟨a,?_⟩
  intro _ _ x
  have eq := congrArg ringOfSpec (w x).symm
  rw [ringOfSpec_sp,k,← Category.assoc, ringOfSpec_comp,ringOfSpec_sp] at eq
  simpa using DFunLike.congr_fun eq X

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.A1
