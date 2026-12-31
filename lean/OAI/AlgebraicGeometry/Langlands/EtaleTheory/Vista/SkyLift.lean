module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista.Sky
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Lifting a morphism of the limits -/

public section
open CategoryTheory Filter

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista
open NumberTheory.Langlands.AG Space

variable {ι : Type} [Preorder ι] {X Y Z : Vista ι}

variable (x : Cart X Z) (y : Cart Y Z)

lemma cartesian {i j : WithTop ι} (e : i ≤ j)
    {s : X.obj i ⟶ Y.obj i} (hs : s ≫ y.f i = x.f i)
    {t : X.obj j ⟶ Y.obj j} (ht : t ≫ y.f j = x.f j)
    (w : X.map e ≫ s = t ≫ Y.map e) :
    IsPullback (X.map e) t s (Y.map e) :=
  .of_bot (by rw [hs,ht]; exact x.sq e) w (y.sq e)

lemma promote {i j : WithTop ι} (e : i ≤ j)
    {s : X.obj i ⟶ Y.obj i} (hs : s ≫ y.f i = x.f i) :
    ∃ (t : X.obj j ⟶ Y.obj j), t ≫ y.f j = x.f j ∧
      IsPullback (X.map e) t s (Y.map e) := by
  have b : (X.map e ≫ s) ≫ y.f i = x.f j ≫ Z.map e := by
    rw [Category.assoc,hs]; exact (x.sq e).w
  have h := y.sq e
  have ht := h.lift_snd _ _ b
  exact ⟨_, ht, cartesian x y e hs ht (h.lift_fst ..).symm⟩

variable [OrderBot ι] [IsDirectedOrder ι]

lemma lift_limit [AffineLimitLaw] (hz : Good Z)
    {t : X.obj ⊤ ⟶ Y.obj ⊤} (ht : t ≫ y.f ⊤ = x.f ⊤) :
    ∀ᶠ j : ι in atTop, ∃ (s : X.obj j ⟶ Y.obj j), s ≫ y.f j = x.f j ∧
      IsPullback (X.map le_top) t s (Y.map le_top) := by
  let k : ι := ⊥
  have := hz.noeth ↑k
  have h := (fp (y.ft ↑k)).locallyFinitePresentation
  obtain ⟨i,e,r,wr,br⟩ := ((x.good hz).lim.law.approx_lfp h).lift (i := k)
    (t ≫ Y.map le_top) (x.f k) (by
      rw [Category.assoc,(y.sq le_top).w, ← Category.assoc, ht]
      exact (x.sq le_top).w.symm)
  filter_upwards [eventually_ge_atTop i] with j ej
  have m := WithTop.coe_le_coe.mpr (e.trans ej)
  let u := X.map (WithTop.coe_le_coe.mpr ej) ≫ r
  have bu : u ≫ y.f k = x.f j ≫ Z.map m := by
    change _ ≫ _ = X.map _ ≫ _ at br
    erw [Category.assoc, br, ← Category.assoc, X.map_trans]; exact (x.sq m).w
  have p := y.sq m
  let s := p.lift _ _ bu
  have hs : s ≫ y.f j = _ := p.lift_snd ..
  refine ⟨s,hs,cartesian x y _ hs ht (p.hom_ext ?_ ?_)⟩
  · unfold s
    rw [Category.assoc,Category.assoc,p.lift_fst,Y.map_trans]
    unfold u
    erw [← Category.assoc,X.map_trans]
    exact wr
  · rw [Category.assoc,Category.assoc,hs,(x.sq _).w,(y.sq _).w, ← ht, Category.assoc]

lemma lift_iso [AffineSpreadLaw] (hz : Good Z) {t : X.obj ⊤ ⟶ Y.obj ⊤}
    (hit : IsIso t) (ht : t ≫ y.f ⊤ = x.f ⊤) :
    ∀ᶠ j : ι in atTop, ∃ (s : X.obj j ⟶ Y.obj j), s ≫ y.f j = x.f j ∧ IsIso s := by
  obtain ⟨i,s,hs,p⟩ := (lift_limit x y hz ht).exists
  have hy := y.good hz
  have := hz.noeth i
  have := hy.noeth i
  have ft := y.ft i
  have fp := fp (f := s) (FiniteType.of_comp (by rw [hs]; exact x.ft _)
    ft.representable (fp ft).quasiSeparated)
  filter_upwards [eventually_ge_atTop i, AffineSpreadLaw.isIso hy.lim (i := i) fp p inferInstance]
    with j e h
  obtain ⟨s', hs', q⟩ := promote x y (WithTop.coe_le_coe.mpr e) hs
  exact ⟨s', hs', h e q⟩

private lemma pre {A B C D E : Space ℤ} {a : D ⟶ A} {b : D ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (h : IsPullback a b f g) (s : E ⟶ D) (hs : IsIso s) :
    IsPullback (s ≫ a) (s ≫ b) f g :=
  h.of_iso (asIso s).symm (.refl _) (.refl _) (.refl _)
    (by simp) (by simp) (by simp) (by simp)

lemma lift_anchor [AffineSpreadLaw] (hz : Good Z)
    {A B : Space ℤ} {g : A ⟶ B} (hg : FiniteType g) (b : Anchor Z B)
    {k : X.obj ⊤ ⟶ A} (hk : IsPullback k (x.f ⊤) g (b.f ⊤)) :
    ∀ᶠ i : ι in atTop, ∃ a, IsPullback a (x.f i) g (b.f i) := by
  let p := Boxes.ofTop (constant ι hg).arr b.arr ⟨_,_,_,hk⟩
  filter_upwards [lift_iso x p.cartB hz (t := 𝟙 _) (inferInstanceAs (IsIso (𝟙 (X.obj ⊤))))
      (Category.id_comp _)]
    with i ⟨s, hs, h⟩
  refine ⟨s ≫ (p i).a, ?_⟩
  rw [← hs]
  exact pre (p i).sq s h

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Vista
