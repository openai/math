module

public import OAI.NumberTheory.Langlands.AG.InvSystem.Approx

/-! # Composition and pullback of approximation -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.InvSystem

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable {L X Y Z U : Space k}
  {s : InvSystem k ι} {π : (i : ι) → L ⟶ s.obj i}

lemma Approx.comp (h : s.IsLimit π) {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : s.Approx π f) (hg : s.Approx π g) : s.Approx π (f ≫ g) where
  lift x z e := by
    obtain ⟨j, a, y, hy, hy'⟩ := hg.lift (x ≫ f) z (by rw [Category.assoc, e])
    obtain ⟨l, b, w, hw, hw'⟩ := hf.lift x y hy.symm
    refine ⟨l, a.trans b, w, hw, ?_⟩
    rw [← Category.assoc, hw', Category.assoc, hy', ← Category.assoc, s.map_trans]
  uniq x x' e hx := by
    obtain ⟨j, a, ha⟩ := hg.uniq (x ≫ f) (x' ≫ f) (by simpa) (by
      rw [← Category.assoc, hx, Category.assoc])
    obtain ⟨l, b, hb⟩ := hf.uniq (s.map a ≫ x) (s.map a ≫ x') (by simpa)
      (by simp only [← Category.assoc, h.comm, hx])
    exact ⟨l, a.trans b, by rw [← s.map_trans, Category.assoc, hb, Category.assoc]⟩

lemma AffineApprox.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : AffineApprox f) (hg : AffineApprox g) : AffineApprox (f ≫ g) :=
  fun h a => Approx.comp h (hf h a) (hg h a)

lemma AffineApprox.of_isIso (f : X ⟶ Y) [IsIso f] : AffineApprox f :=
  fun _ _ => {
    lift := fun {i} x y e =>
      ⟨i, le_rfl, y ≫ inv f, by rw [← Category.assoc, ← e]; simp, by simp⟩
    uniq := fun {i} x x' e _ =>
      ⟨i, le_rfl, by rw [(cancel_mono f).mp e]⟩
  }

lemma Approx.pullback (h : s.IsLimit π) {f : X ⟶ Y}
    (hf : s.Approx π f) {r : U ⟶ X} {g : U ⟶ Z} {t : Z ⟶ Y}
    (sq : IsPullback r g f t) : s.Approx π g where
  lift u z e := by
    obtain ⟨j, a, x, hx, hx'⟩ := hf.lift (u ≫ r) (z ≫ t) (by
      rw [Category.assoc, sq.w, ← Category.assoc, e, Category.assoc])
    have w : x ≫ f = (s.map a ≫ z) ≫ t := by rw [Category.assoc, hx']
    refine ⟨j, a, sq.lift _ _ w, sq.hom_ext ?_ ?_, sq.lift_snd ..⟩
    · rw [Category.assoc, sq.lift_fst, hx]
    · rw [Category.assoc, sq.lift_snd, ← Category.assoc, h.comm, e]
  uniq u u' e hu := by
    obtain ⟨j, a, ha⟩ := hf.uniq (u ≫ r) (u' ≫ r) (by
      simp only [Category.assoc, sq.w]; rw [← Category.assoc, e, Category.assoc])
      (by rw [← Category.assoc, hu, Category.assoc])
    exact ⟨j, a, sq.hom_ext (by simpa) (by simp only [Category.assoc, e])⟩

lemma AffineApprox.pullback {f : X ⟶ Y}
    (hf : AffineApprox f) {r : U ⟶ X} {g : U ⟶ Z} {t : Z ⟶ Y}
    (sq : IsPullback r g f t) : AffineApprox g :=
  fun h a => (hf h a).pullback h sq

lemma approx_toPt_iff [Nonempty ι] [IsDirectedOrder ι] (h : s.IsLimit π) :
    s.Approx π X.toPt ↔
      (∀ x : L ⟶ X, ∃ (i : ι) (y : s.obj i ⟶ X), π i ≫ y = x) ∧
      (∀ (i : ι) (y z : s.obj i ⟶ X), π i ≫ y = π i ≫ z →
        ∃ (j : ι) (a : i ≤ j), s.map a ≫ y = s.map a ≫ z) := by
  constructor
  · intro hx
    refine ⟨fun x => ?_, fun i y z => hx.uniq y z rfl⟩
    obtain ⟨i, _, y, hy, _⟩ := hx.lift x (s.obj (Classical.arbitrary ι)).toPt rfl
    exact ⟨i, y, hy⟩
  · rintro ⟨lift, uniq⟩
    refine ⟨fun {i} x _ _ => ?_, fun _ _ _ => uniq _ _ _⟩
    obtain ⟨j, y, hy⟩ := lift x
    obtain ⟨l, hi, hj⟩ := exists_ge_ge i j
    exact ⟨l, hi, s.map hj ≫ y, by rw [← Category.assoc, h.comm, hy], rfl⟩

end OAI.NumberTheory.Langlands.AG.InvSystem
