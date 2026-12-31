module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Lens
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Fibers of a projective bundle -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K R : Type} [Field K] [Field R]
variable {X Y : Over (spec K)} {i n : ℕ}


variable {d : ℕ} {f : X ⟶ Y} {m : Pic X.left}

lemma IsPB.fibers (h : IsPB d f m) : HasFibers d f m := by
  intro y
  let z : spec K ⟶ Y.left := y.left
  have hz : z ≫ Y.hom = 𝟙 _ := Over.w y
  have u : Unique (spec K).Pt :=
    (show (spec K).Pt ≃ PrimeSpectrum K from (ptSpec _).toEquiv).unique
  obtain ⟨U, V, i, p, j, q, ho, hy, hf, hp, hm⟩ := h (ptMap z default)
  obtain ⟨v, hv⟩ := ho.exists_lift z (by
    rintro _ ⟨x, rfl⟩; rwa [u.uniq x])
  have eh : v ≫ j ≫ Y.hom = 𝟙 _ := by rw [← Category.assoc, hv]; exact hz
  let w := hp.lift (𝟙 _) ((proj K d).hom ≫ v) (by rw [Category.assoc, eh]; simp)
  have ew : w ≫ q = 𝟙 _ := hp.lift_fst ..
  have hw : IsPullback w (proj K d).hom p v := by
    refine IsPullback.of_right ?_ (hp.lift_snd ..) hp
    rw [ew, eh]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have sq := hw.paste_horiz hf
  rw [hv] at sq
  have e : (w ≫ i) ≫ X.hom = (proj K d).hom := by
    rw [← Over.w f, ← Category.assoc, sq.w, Category.assoc, hz, Category.comp_id]
  refine ⟨Over.homMk _ e, sq, ?_⟩
  change Pic.pull (w ≫ i) m = _
  rw [Pic.pull_comp, hm, ← Pic.pull_comp, ew, Pic.pull_id]

lemma HasFibers.factor (h : HasFibers d f m) {W : Over (spec K)}
    {a : W ⟶ X} {y : basePt K ⟶ Y}
    (sq : IsPullback a.left W.hom f.left y.left) :
    ∃ (e : W ≅ proj K d) (k : proj K d ⟶ X),
      e.hom ≫ k = a ∧ Pic.pull k.left m = projO K d := by
  let z : spec K ⟶ Y.left := y.left
  obtain ⟨k, hk, e⟩ := h y
  change IsPullback a.left W.hom f.left z at sq
  change IsPullback k.left (proj K d).hom f.left z at hk
  exact ⟨Over.isoMk (sq.isoIsPullback _ _ hk) (sq.isoIsPullback_hom_snd _ _ hk), k,
    Over.OverMorphism.ext (sq.isoIsPullback_hom_fst _ _ hk), e⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
