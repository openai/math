module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ETBundles
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Auxiliary geometry of modifications -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R) {d n : ℕ}
variable {X Y Z : Over (spec K)}


lemma base_square {p : Y ⟶ X} (hp : Proper p.left) (f : Z ⟶ X)
    (hz : Proper Z.hom) :
    ∃ (W : Over (spec K)) (i : W ⟶ Y) (q : W ⟶ Z),
      Proper W.hom ∧ i ≫ p = q ≫ f ∧ IsPullback i.left q.left p.left f.left := by
  have e : pb.fst p.left f.left ≫ Y.hom = pb.snd p.left f.left ≫ Z.hom := by
    rw [← Over.w p, ← Category.assoc, pb.condition, Category.assoc, Over.w]
  exact ⟨Over.mk _, Over.homMk _ e, Over.homMk _ rfl,
    (hp.pb_snd _).comp hz, Over.OverMorphism.ext (pb.condition ..), pb.isPullback ..⟩

namespace IsoOver

variable {W X Y Z : Space ℤ} {p : Y ⟶ X} {s : Set X.Pt}

lemma id (s : Set X.Pt) : IsoOver (𝟙 X) s :=
  fun _ g _ => ⟨g, Category.comp_id _, fun a h => (Category.comp_id a).symm.trans h⟩

lemma mono (hp : IsoOver p s) {t : Set X.Pt} (ht : t ⊆ s) : IsoOver p t :=
  fun _ g h => hp g (h.trans ht)

lemma comp {q : Z ⟶ Y} (hp : IsoOver p s)
    (hq : IsoOver q (ptMap p ⁻¹' s)) : IsoOver (q ≫ p) s := by
  intro W g hg
  obtain ⟨i, hi, hui⟩ := hp g hg
  have h : Set.range (ptMap i) ⊆ ptMap p ⁻¹' s := by
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, ← ptMap_comp, hi]
    exact hg ⟨x, rfl⟩
  obtain ⟨j, hj, huj⟩ := hq i h
  change i ≫ p = g at hi
  change j ≫ q = i at hj
  exact ⟨j, by dsimp only; rw [← Category.assoc, hj, hi],
    fun k hk => huj k (hui (k ≫ q) ((Category.assoc ..).trans hk))⟩

lemma base (hp : IsoOver p s) {f : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (sq : IsPullback i q p f) : IsoOver q (ptMap f ⁻¹' s) := by
  intro U g hg
  have h : Set.range (ptMap (g ≫ f)) ⊆ s := by
    rintro _ ⟨x, rfl⟩
    rw [ptMap_comp]
    exact hg ⟨x, rfl⟩
  obtain ⟨j, hj, hu⟩ := hp (g ≫ f) h
  refine ⟨sq.lift j g hj, sq.lift_snd .., fun k hk => sq.hom_ext ?_ ?_⟩
  · change k ≫ q = g at hk
    rw [IsPullback.lift_fst]
    exact hu (k ≫ i) (by dsimp only; rw [Category.assoc, sq.w, ← Category.assoc, hk])
  · rw [IsPullback.lift_snd]
    exact hk

lemma over_square (hp : IsoOver p s) (f : Z ⟶ X) (hf : Set.range (ptMap f) ⊆ s) :
    ∃ i, IsPullback i (𝟙 Z) p f := by
  obtain ⟨i, hi, -⟩ := hp f hf
  change i ≫ p = f at hi
  refine ⟨i, IsPullback.mk' (by rwa [Category.id_comp]) ?_ ?_⟩
  · intro _ _ _ _ h
    simpa using h
  · intro W a b h
    have hb : Set.range (ptMap (b ≫ f)) ⊆ s := by
      rintro _ ⟨x, rfl⟩
      rw [ptMap_comp]
      exact hf ⟨_, rfl⟩
    exact ⟨b, (hp _ hb).unique (by rw [Category.assoc, hi]) h, Category.comp_id b⟩

end IsoOver
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
