module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.RenDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.UnaryAPI
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.BlockLA
import OAI.NumberTheory.BSD.RADCOM.QMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin

/-!
# Horizontal renaming API

For injective color-preserving renamings of axes.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet

variable {s t : Finset ℕ} {A B : HMat ℕ} {P Q : QMat ℕ ℕ} {f g : ℕ → ℕ}

/-- Injective and color-preserving on a set of axes. -/
structure CanRen (s : Finset ℕ) (f : ℕ → ℕ) : Prop where
  color : ∀ i ∈ s, OAI.NumberTheory.BSD.RADCOM.color (f i) = OAI.NumberTheory.BSD.RADCOM.color i
  inj : Set.InjOn f s

namespace CanRen

lemma pd (hf : CanRen s f) (ha : A.PD s) : (A.ren f).PD (s.image f) :=
  ha.ren hf.color hf.inj

lemma card (hf : CanRen s f) : (s.image f).card = s.card :=
  Finset.card_image_iff.mpr hf.inj

lemma mono (hf : CanRen s f) (h : t ⊆ s) : CanRen t f :=
  ⟨fun i hi => hf.color i (h hi), hf.inj.mono h⟩

lemma comp (hg : CanRen (s.image f) g) (hf : CanRen s f) :
    CanRen s (g ∘ f) where
  color _ hi := (hg.color _ (Finset.mem_image_of_mem _ hi)).trans (hf.color _ hi)
  inj := hg.inj.comp hf.inj (fun _ hi => Finset.mem_image_of_mem _ hi)

lemma id (s) : CanRen s id := ⟨fun _ _ => rfl, fun _ _ _ _ h => h⟩

private lemma rightInv (h : Set.LeftInvOn g f s) :
    Set.LeftInvOn f g (s.image f) := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  rw [h hi]

lemma inv (hf : CanRen s f) (h : Set.LeftInvOn g f s) :
    CanRen (s.image f) g where
  color j hj := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [h hi, hf.color i hi]
  inj := (rightInv h).injOn

lemma integral (hf : CanRen s f) :
    (QMat.selectOn s f).Integral True OAI.NumberTheory.BSD.RADCOM.color OAI.NumberTheory.BSD.RADCOM.color :=
  QMat.Graded.selectOn hf.color

lemma pull_of_subset (hf : CanRen t f) (ha : A.PD s) (h : s ⊆ t) :
    CanPull A (.selectOn t f) where
  integral := hf.integral
  pd := ⟨_, s.image f, ha,
    (ha.on.mono h).ren_eq f ▸ (hf.mono h).pd ha, (hf.mono h).card.symm⟩

lemma pull (hf : CanRen s f) (ha : A.PD s) :
    CanPull A (.selectOn s f) :=
  hf.pull_of_subset ha (Finset.Subset.refl s)

lemma disjoint (hf : CanRen (s ∪ t) f) (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hi'
  have e := hf.inj (Finset.mem_union_right _ hk) (Finset.mem_union_left _ hj) he
  exact Finset.disjoint_left.mp h hj (e ▸ hk)

end CanRen

lemma CanPull.diagId (ha : A.PD s) : CanPull A (.diagId s) where
  integral := QMat.Graded.diagId s
  pd := ⟨_, s, ha, by rw [ha.on.pull_diagId]; exact ha, rfl⟩

variable (W : Coh) [W.Coords] (E : Curve)

lemma hren_congr (ha : A.PD s) (he : Set.EqOn f g s) :
    W.hren E A f = W.hren E A g := by
  rw [hren, hren, ha.epsilon, ha.on.ren_congr he, QMat.selectOn_congr he]

variable [MarkerAPI]

lemma hpull_cut (ha : A.PD s) (hp : CanPull A P) :
    W.hpull E A (QMat.diagId s * P) = W.hpull E A P := by
  rw [← W.hpull_comp E (CanPull.diagId ha) (by rw [ha.on.pull_diagId]; exact hp),
    W.hpull_diagId E ha, ha.on.pull_diagId, Arr.comp_id (W.hpull_on ..).src]

lemma hpull_congr (ha : A.PD s) (hp : CanPull A P) (hq : CanPull A Q)
    (he : QMat.diagId s * P = QMat.diagId s * Q) :
    W.hpull E A P = W.hpull E A Q := by
  rw [← W.hpull_cut E ha hp, ← W.hpull_cut E ha hq, he]

lemma hren_eq (ha : A.PD s) (hf : CanRen s f) :
    W.hren E A f = W.hpull E A (.selectOn s f) := by
  rw [hren, ha.epsilon]
  apply W.lift_eta (W.neutral_horiz E ha).bundle (W.neutral_horiz E (hf.pd ha)).bundle
  rw [ha.on.ren_eq]
  exact W.hpull_on ..

lemma hren_eq_of_subset (ha : A.PD s) (hf : CanRen t f) (h : s ⊆ t) :
    W.hren E A f = W.hpull E A (.selectOn t f) := by
  rw [W.hren_eq E ha (hf.mono h),
    ← W.hpull_cut E ha (hf.pull_of_subset ha h), QMat.diagId_mul_selectOn,
    Finset.inter_eq_left.mpr h]

lemma hren_id (ha : A.PD s) :
    W.hren E A id = (W.horiz E A).id := by
  rw [W.hren_eq E ha (.id s), QMat.selectOn_id, W.hpull_diagId E ha]

lemma hren_comp (ha : A.PD s) (hf : CanRen s f) (hg : CanRen (s.image f) g) :
    W.hren E (A.ren f) g ⊚ W.hren E A f = W.hren E A (g ∘ f) := by
  have hm : Set.MapsTo f s (s.image f) := fun _ hi => Finset.mem_image_of_mem _ hi
  have hg' := hg.pull (hf.pd ha)
  rw [W.hren_eq E ha hf, W.hren_eq E (hf.pd ha) hg, W.hren_eq E ha (hg.comp hf)]
  rw [ha.on.ren_eq] at hg' ⊢
  rw [W.hpull_comp E (hf.pull ha) hg', QMat.selectOn_mul hm]

lemma hren_inv (ha : A.PD s) (hf : CanRen s f) (h : Set.LeftInvOn g f s) :
    W.hren E (A.ren f) g ⊚ W.hren E A f = (W.horiz E A).id := by
  rw [W.hren_comp E ha hf (hf.inv h), W.hren_congr E ha (f := g ∘ f) (g := id) h,
    W.hren_id E ha]

lemma hren_iso (ha : A.PD s) (hf : CanRen s f) : (W.hren E A f).Iso := by
  let g := Function.invFunOn f (s : Set ℕ)
  have h : Set.LeftInvOn g f s := hf.inj.leftInvOn_invFunOn
  refine ⟨Arr.mono_of_left_inv (g := W.hren E (A.ren f) g) ?_,
    Arr.epi_of_right_inv (g := W.hren E (A.ren f) g) ?_⟩
  · rw [W.hren_inv E ha hf h, src_hren]
  · have h' := W.hren_inv E (hf.pd ha) (hf.inv h) (CanRen.rightInv h)
    rw [HMat.ren_ren, ha.on.ren_congr (f := g ∘ f) (g := id) h, HMat.ren_id] at h'
    rw [h', tgt_hren]

lemma hren_tensor (ha : A.PD s) (hb : B.PD t) (hd : Disjoint s t)
    (hf : CanRen (s ∪ t) f) :
    W.hren E (A+B) f = W.hren E A f * W.hren E B f := by
  rw [W.hren_eq E (ha.add_union hb) hf, W.hren_eq_of_subset E ha hf Finset.subset_union_left,
    W.hren_eq_of_subset E hb hf Finset.subset_union_right]
  have hs := hf.mono Finset.subset_union_left
  have ht := hf.mono Finset.subset_union_right
  refine W.hpull_tensor E ha hb hd hf.integral ?_ ?_ (hf.disjoint hd) hs.card.symm ht.card.symm
  · rw [← (ha.on.mono Finset.subset_union_left).ren_eq]; exact hs.pd ha
  · rw [← (hb.on.mono Finset.subset_union_right).ren_eq]; exact ht.pd hb

lemma Map.arr_hren {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
    (E : Curve) (ha : A.PD s) (hf : CanRen s f) :
    F.c.arr (W.hren E A f) = V.hren E A f := by
  rw [W.hren_eq E ha hf, V.hren_eq E ha hf, F.arr_hpull E (hf.pull ha)]

lemma hren_mark (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge] {x}
    (ha : A.PD s) (hb : B.PD s) (hx : x ∈ T.H (B-A)) (hf : CanRen s f) :
    W.hren T.E B f ⊚ W.mark T A B x =
      W.mark T (A.ren f) (B.ren f) (T.ren f x) ⊚ W.hren T.E A f := by
  rw [W.hren_eq _ ha hf, W.hren_eq _ hb hf, ha.on.ren_eq, hb.on.ren_eq,
    T.ren_eq hx (hb.on.sub ha.on) hf.color]
  refine W.hpull_mark T ha hb hx hf.integral hf.card.symm ?_ ?_
  · rw [← ha.on.ren_eq]; exact hf.pd ha
  · rw [← hb.on.ren_eq]; exact hf.pd hb

open CategoryTheory AG.Space

lemma deck_hren (ha : A.PD s) (hf : CanRen s f)
    {x : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) :
    W.deck E (A.ren f) x ⊚ W.hren E A f =
      W.hren E A f ⊚ W.deck E A (x ≫ E.lin kbI color color (.selectOn s f)) := by
  rw [W.hren_eq E ha hf, ha.on.ren_eq]
  exact W.deck_hpull E (hf.pull ha) hx

lemma deck_cut (ha : A.PD s)
    {x : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) :
    W.deck E A x = W.deck E A (x ≫ E.lin kbI color color (.diagId s)) := by
  have h := W.deck_hpull E (CanPull.diagId ha) hx
  rwa [W.hpull_diagId E ha, ha.on.pull_diagId, Arr.comp_id (W.deck_on ..).src,
    Arr.id_comp (W.deck_on ..).tgt] at h

lemma deck_congr (ha : A.PD s)
    {x y : pt KB ⟶ E.world} (hx : IsOfFinAddOrder x) (hy : IsOfFinAddOrder y)
    (he : ∀ i ∈ s, x ≫ E.axis KB color i = y ≫ E.axis KB color i) :
    W.deck E A x = W.deck E A y := by
  rw [W.deck_cut E ha hx, W.deck_cut E ha hy]
  apply congrArg (W.deck E A)
  apply Curve.axes_ext
  intro i
  rw [Category.assoc, Category.assoc, E.lin_axis_diagId]
  split
  · exact he i (by assumption)
  · rw [Hom.comp_zero, Hom.comp_zero]

end OAI.NumberTheory.BSD.RADCOM.Coh

namespace OAI.NumberTheory.BSD.RADCOM.Coh

class HRenTagAPI : Prop where
  hren_axis (W : Coh) [W.Coords] (E : Curve) {i : ℕ} {f : ℕ → ℕ} {q : ℚ} :
    color (f i) = color i → 0 < q →
    W.hren E (q • HMat.diagId {i}) f = W.unaryTag i (f i) q

export HRenTagAPI (hren_axis)

end OAI.NumberTheory.BSD.RADCOM.Coh
