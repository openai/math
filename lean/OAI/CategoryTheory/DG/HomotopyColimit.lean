import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Sums.Products
import OAI.CategoryTheory.DG.CofibrantReplacement

/-!
A change of index induces an equivalence on homotopy colimits when pullback of derived cocones is
bijective.
-/

/-! ## Calculus of total maps -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

section

variable {X : I ⥤ C} {Y : J ⥤ C} {Z : K ⥤ C}

namespace HocolimEquiv
/-- Pull back a cocone along a change-of-index morphism. -/
def pull (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) {A : C} (p : DerivedHom Y ((const J).obj A)) :
    DerivedHom X ((const I).obj A) := f ≫ res u p

theorem pull_trans (u : I ⥤ J) (v : J ⥤ K)
    (f : DerivedHom X (u ⋙ Y)) (g : DerivedHom Y (v ⋙ Z))
    {A : C} (p : DerivedHom Z ((const K).obj A)) :
    pull (u ⋙ v) (f ≫ res u g) p = pull u f (pull v g p) := by
  simp only [pull, HoAction.comp, assoc, res_comp]

theorem pull_natural (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y))
    {A B : C} (p : DerivedHom Y ((const J).obj A)) (g : DerivedHom A B) :
    pull u f (p ≫ hoConst J g) =
      pull u f p ≫ hoConst I g := by
  simp only [pull, HoAction.comp, res_hoConst, assoc]

end HocolimEquiv

/-- A change-of-index morphism **matches** when it induces equivalence on colimits. -/
def HocolimEquiv (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) : Prop :=
  ∀ A, Function.Bijective (HocolimEquiv.pull (A := A) u f)

def PreservesHocolim (u : I ⥤ J) (Y : J ⥤ C) : Prop :=
  HocolimEquiv u (𝟙 (Ho.of (u ⋙ Y)))

namespace HocolimEquiv
variable {u : I ⥤ J} {v : J ⥤ K} {f : DerivedHom X (u ⋙ Y)} {g : DerivedHom Y (v ⋙ Z)}

theorem test (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y))
    {A : C} {p : DerivedHom Y ((const J).obj A)} (hp : IsHocolim p) :
    HocolimEquiv u f ↔ IsHocolim (pull u f p) := by
  constructor
  · intro h
    constructor
    · intro B q
      obtain ⟨q, rfl⟩ := (h B).2 q
      obtain ⟨k, rfl⟩ := hp.exists_desc q
      exact ⟨k, (pull_natural u f p k).symm⟩
    · intro B a b e
      exact hp.ext ((h B).1 (by simpa only [pull_natural] using! e))
  · intro h B
    constructor
    · intro q r e
      obtain ⟨a, rfl⟩ := hp.exists_desc q
      obtain ⟨b, rfl⟩ := hp.exists_desc r
      obtain rfl : a = b := h.ext (by simpa only [pull_natural] using! e)
      rfl
    · intro q
      obtain ⟨a, rfl⟩ := h.exists_desc q
      exact ⟨_, pull_natural u f p a⟩

theorem cocone_iff (hf : HocolimEquiv u f)
    {A : C} (p : DerivedHom Y ((const J).obj A)) :
    IsHocolim (f ≫ res u p) ↔ IsHocolim p := by
  refine ⟨?_, fun hp => (test _ _ hp).mp hf⟩
  change IsHocolim (pull u f p) → _
  intro h
  constructor
  · intro B q
    obtain ⟨k, hk⟩ := h.exists_desc (pull u f q)
    exact ⟨k, (hf B).1 (by rwa [pull_natural])⟩
  · intro B a b e
    exact h.ext (by rw [← pull_natural, ← pull_natural, e])

theorem cocone (hf : HocolimEquiv u f)
    {A : C} {p : DerivedHom Y ((const J).obj A)} (hp : IsHocolim p) :
    IsHocolim (f ≫ res u p) :=
  (test _ _ hp).mp hf

private theorem composite (u : I ⥤ J) (v : J ⥤ K) (f : DerivedHom X (u ⋙ Y))
    (g : DerivedHom Y (v ⋙ Z)) :
    HocolimEquiv (u ⋙ v) (f ≫ res u g) ↔
      ∀ A, Function.Bijective (pull (A := A) u f ∘ pull v g) := by
  simp only [Function.comp_def, ← pull_trans]
  rfl

theorem then_iff (hf : HocolimEquiv u f) (v : J ⥤ K) (g : DerivedHom Y (v ⋙ Z)) :
    HocolimEquiv (u ⋙ v) (f ≫ res u g) ↔ HocolimEquiv v g :=
  (composite ..).trans (forall_congr' fun A => (hf A).of_comp_iff' _)

theorem before_iff (hg : HocolimEquiv v g) (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) :
    HocolimEquiv (u ⋙ v) (f ≫ res u g) ↔ HocolimEquiv u f :=
  (composite ..).trans (forall_congr' fun A => (hg A).of_comp_iff _)

variable {u' : I ⥤ J}

theorem pull_mate (α : u ⟶ u')
    (f : DerivedHom X (u ⋙ Y)) {A : C} (p : DerivedHom Y ((const J).obj A)) :
    pull u' (f ≫ ho (whiskerRight α Y)) p =
      pull u f p := by
  have h : whiskerRight α ((const J).obj A) = 𝟙 ((const I).obj A) := rfl
  erw [pull, pull, assoc, ← res_natural, h, ho_id, comp_id]

theorem mate_iff (α : u ⟶ u') (f : DerivedHom X (u ⋙ Y)) :
    HocolimEquiv u' (f ≫ ho (whiskerRight α Y)) ↔
      HocolimEquiv u f := by
  apply forall_congr'; intro A
  rw [funext (pull_mate α f (A := A))]

theorem mate (hf : HocolimEquiv u f) (α : u ⟶ u') :
    HocolimEquiv u' (f ≫ ho (whiskerRight α Y)) :=
  (mate_iff α f).mpr hf

end HocolimEquiv

theorem IsLan.hocolimEquiv {u : I ⥤ J} {f : DerivedHom X (u ⋙ Y)}
    (hf : IsLan u f) : HocolimEquiv u f :=
  fun A => ⟨fun _ _ => hf.ext, hf.exists_desc (z := (const J).obj A)⟩

theorem isLan_id {Y : I ⥤ C} (f : DerivedHom X Y) [IsIso f] :
    IsLan (𝟭 I) f where
  exists_desc g := ⟨inv f ≫ g, by rw [res_id, IsIso.hom_inv_id_assoc]⟩
  ext e := by rwa [res_id, res_id, cancel_epi] at e

theorem HocolimEquiv.id_of_iso {Y : I ⥤ C} (f : DerivedHom X Y) [IsIso f] :
    HocolimEquiv (𝟭 I) f :=
  (isLan_id f).hocolimEquiv

namespace HocolimEquiv

theorem pre_iff {W : I ⥤ C} (u : I ⥤ J)
    (f : DerivedHom X (u ⋙ Y)) (a : DerivedHom W X) [IsIso a] :
    HocolimEquiv u (a ≫ f) ↔ HocolimEquiv u f := by
  simpa only [res_id] using! (id_of_iso a).then_iff u f

theorem post_iff {W : J ⥤ C} (u : I ⥤ J)
    (f : DerivedHom X (u ⋙ Y)) (a : DerivedHom Y W) [IsIso a] :
    HocolimEquiv u (f ≫ res u a) ↔ HocolimEquiv u f :=
  (id_of_iso a).before_iff u f

theorem iff_preservesHocolim (u : I ⥤ J) (f : DerivedHom X (u ⋙ Y)) [IsIso f] :
    HocolimEquiv u f ↔ PreservesHocolim u Y := by
  simpa only [comp_id, PreservesHocolim] using! pre_iff u (𝟙 (Ho.of (u ⋙ Y))) f

end HocolimEquiv

namespace PreservesHocolim
variable {u : I ⥤ J}

theorem cocone_iff (h : PreservesHocolim u Y)
    {A : C} (p : DerivedHom Y ((const J).obj A)) :
    IsHocolim (res u p) ↔ IsHocolim p := by
  simpa only [id_comp] using! HocolimEquiv.cocone_iff h p

theorem cocone (h : PreservesHocolim u Y)
    {A : C} {p : DerivedHom Y ((const J).obj A)} (hp : IsHocolim p) :
    IsHocolim (res u p) :=
  (h.cocone_iff p).mpr hp

theorem hocolimEquiv (h : PreservesHocolim u Y) (f : DerivedHom X (u ⋙ Y)) [IsIso f] :
    HocolimEquiv u f :=
  (HocolimEquiv.iff_preservesHocolim u f).mpr h

theorem iso_iff (u : I ⥤ J) {W : J ⥤ C} (a : DerivedHom Y W) [IsIso a] :
    PreservesHocolim u Y ↔ PreservesHocolim u W := by
  rw [← HocolimEquiv.iff_preservesHocolim u (res u a)]
  simpa only [id_comp] using!
    (HocolimEquiv.post_iff u (𝟙 (Ho.of (u ⋙ Y))) a).symm

theorem id (X : I ⥤ C) : PreservesHocolim (𝟭 I) X :=
  HocolimEquiv.id_of_iso (𝟙 (Ho.of X))

theorem before_iff {v : J ⥤ K} (h : PreservesHocolim v Z) (u : I ⥤ J) :
    PreservesHocolim (u ⋙ v) Z ↔ PreservesHocolim u (v ⋙ Z) := by
  have p := HocolimEquiv.before_iff h u (𝟙 (Ho.of (u ⋙ v ⋙ Z)))
  erw [HoAction.id, id_comp] at p
  exact p

theorem paste_iff (h : PreservesHocolim u Y) (v : J ⥤ K) (f : DerivedHom Y (v ⋙ Z)) :
    HocolimEquiv (u ⋙ v) (res u f) ↔ HocolimEquiv v f := by
  simpa only [id_comp] using! HocolimEquiv.then_iff h v f

theorem prefix_iff (h : PreservesHocolim u Y) {W : K ⥤ C} (v : K ⥤ I)
    (f : DerivedHom W (v ⋙ u ⋙ Y)) :
    HocolimEquiv (v ⋙ u) (Y := Y) f ↔ HocolimEquiv v (Y := u ⋙ Y) f := by
  have p := HocolimEquiv.before_iff h v f
  erw [HoAction.id, comp_id] at p
  exact p

end PreservesHocolim

theorem HocolimEquiv.inv (u : I ⥤ J) (v : J ⥤ I)
    (f : DerivedHom X (u ⋙ Y)) (g : DerivedHom Y (v ⋙ X))
    (h : HocolimEquiv (u ⋙ v) (f ≫ res u g))
    (k : HocolimEquiv (v ⋙ u) (g ≫ res v f)) :
    HocolimEquiv u f := by
  rw [HocolimEquiv.composite] at h k
  intro A
  exact ⟨(k A).1.of_comp, (h A).2.of_comp⟩

theorem PreservesHocolim.inv (u : I ⥤ J) (v : J ⥤ I) (Y : J ⥤ C)
    (g : DerivedHom Y (v ⋙ u ⋙ Y))
    (h : HocolimEquiv (u ⋙ v) (Y := u ⋙ Y) (res u g))
    (k : HocolimEquiv (v ⋙ u) (Y := Y) g) : PreservesHocolim u Y := by
  refine HocolimEquiv.inv u v (𝟙 _) g ?_ ?_
  · rwa [id_comp]
  · erw [HoAction.id, comp_id]
    exact k

theorem PreservesHocolim.of_adjunction {u : I ⥤ J} {v : J ⥤ I}
    (hadj : v ⊣ u) (Y : J ⥤ C) :
    PreservesHocolim u Y := by
  let α := hadj.unit
  let β := hadj.counit
  let g := whiskerRight α Y
  apply PreservesHocolim.inv u v Y (ho g)
  · rw [← HocolimEquiv.mate_iff β, res_ho, ← ho_comp]
    have e : whiskerLeft u g ≫ whiskerRight β (u ⋙ Y) =
        𝟙 (u ⋙ Y) := by
      ext i
      change Y.map (hadj.unit.app _) ≫ Y.map (u.map (hadj.counit.app _)) = 𝟙 _
      erw [← Y.map_comp, Adjunction.right_triangle_components,
        Y.map_id]
    erw [e, ho_id]
    exact PreservesHocolim.id _
  · simpa only [id_comp] using!
      HocolimEquiv.mate (PreservesHocolim.id Y) α

variable {i : I} (ti : IsTerminal i)

def tipLeg (ti : IsTerminal i) (X : I ⥤ C) :
    X ⟶ (const I).obj (X.obj i) where
  app j := X.map (ti.from j)
  naturality j k f := by
    erw [const_obj_map, comp_id, ← X.map_comp]
    congr 1
    exact ti.hom_ext _ _

include ti

theorem tipLeg_natural {W : I ⥤ C} (p : DerivedHom X W) :
    p ≫ ho (tipLeg ti W) =
    ho (tipLeg ti X) ≫ hoConst I (hoEval i p) := by
  refine HoAction.natural .refl ((hoEval i).trans (hoConst I)) (fun X => ho (tipLeg ti X)) ?_ p
  intro _ _ f
  rw [HoAction.refl_apply, HoAction.trans_apply, hoEval_ho, hoConst_ho, ← ho_comp, ← ho_comp]
  congr 1
  ext j
  exact (f.naturality (ti.from j)).symm

theorem tipLeg_fac {y : C} (p : DerivedHom X ((const I).obj y)) :
    ho (tipLeg ti X) ≫ hoConst I (hoEval i p) = p := by
  have h : tipLeg ti ((const I).obj y) = 𝟙 ((const I).obj y) := rfl
  erw [← tipLeg_natural, h, ho_id, comp_id]

theorem tipLeg_self (X : I ⥤ C) :
    hoEval i (ho (tipLeg ti X)) = 𝟙 (Ho.of (X.obj i)) := by
  rw [hoEval_ho]
  change ho (X.map (ti.from i)) = _
  rw [ti.hom_ext (ti.from i) (𝟙 i), X.map_id, ho_id]

theorem isHocolim_tip (X : I ⥤ C) : IsHocolim (ho (tipLeg ti X)) where
  exists_desc p := ⟨hoEval i p, tipLeg_fac ti p⟩
  ext h := by
    have e := congrArg (hoEval i).map h
    erw [HoAction.comp, HoAction.comp, tipLeg_self, hoEval_hoConst, hoEval_hoConst,
      id_comp, id_comp] at e
    exact e

theorem isHocolim_tip_iff {y : C} (p : DerivedHom X ((const I).obj y)) :
    IsHocolim p ↔ IsIso (hoEval i p) := by
  have h := (isHocolim_tip ti X).post_iff (hoEval i p)
  rw [tipLeg_fac] at h
  exact h

end

variable {X : I ⥤ C} {Y : J ⥤ C} {Z : K ⥤ C}

namespace HolimEquiv
/-- Pull back a cone along a change-of-index morphism. -/
def pull (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) {A : C} (p : DerivedHom ((const J).obj A) Y) :
    DerivedHom ((const I).obj A) X := res u p ≫ f

theorem pull_trans (u : I ⥤ J) (v : J ⥤ K)
    (f : DerivedHom (u ⋙ Y) X) (g : DerivedHom (v ⋙ Z) Y)
    {A : C} (p : DerivedHom ((const K).obj A) Z) :
    pull (u ⋙ v) (res u g ≫ f) p = pull u f (pull v g p) := by
  simp only [pull, HoAction.comp, assoc, res_comp]

theorem pull_natural (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X)
    {A B : C} (p : DerivedHom ((const J).obj A) Y) (g : DerivedHom B A) :
    pull u f (hoConst J g ≫ p) =
      hoConst I g ≫ pull u f p := by
  simp only [pull, HoAction.comp, res_hoConst, assoc]

end HolimEquiv

/-- A change-of-index morphism **matches** when it induces equivalence on limits. -/
def HolimEquiv (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) : Prop :=
  ∀ A, Function.Bijective (HolimEquiv.pull (A := A) u f)

def PreservesHolim (u : I ⥤ J) (Y : J ⥤ C) : Prop :=
  HolimEquiv u (𝟙 (Ho.of (u ⋙ Y)))

namespace HolimEquiv
variable {u : I ⥤ J} {v : J ⥤ K} {f : DerivedHom (u ⋙ Y) X} {g : DerivedHom (v ⋙ Z) Y}

theorem test (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X)
    {A : C} {p : DerivedHom ((const J).obj A) Y} (hp : IsHolim p) :
    HolimEquiv u f ↔ IsHolim (pull u f p) := by
  constructor
  · intro h
    constructor
    · intro B q
      obtain ⟨q, rfl⟩ := (h B).2 q
      obtain ⟨k, rfl⟩ := hp.exists_lift q
      exact ⟨k, (pull_natural u f p k).symm⟩
    · intro B a b e
      exact hp.ext ((h B).1 (by simpa only [pull_natural] using! e))
  · intro h B
    constructor
    · intro q r e
      obtain ⟨a, rfl⟩ := hp.exists_lift q
      obtain ⟨b, rfl⟩ := hp.exists_lift r
      obtain rfl : a = b := h.ext (by simpa only [pull_natural] using! e)
      rfl
    · intro q
      obtain ⟨a, rfl⟩ := h.exists_lift q
      exact ⟨_, pull_natural u f p a⟩

theorem cone_iff (hf : HolimEquiv u f)
    {A : C} (p : DerivedHom ((const J).obj A) Y) :
    IsHolim (res u p ≫ f) ↔ IsHolim p := by
  refine ⟨?_, fun hp => (test _ _ hp).mp hf⟩
  change IsHolim (pull u f p) → _
  intro h
  constructor
  · intro B q
    obtain ⟨k, hk⟩ := h.exists_lift (pull u f q)
    exact ⟨k, (hf B).1 (by rwa [pull_natural])⟩
  · intro B a b e
    exact h.ext (by rw [← pull_natural, ← pull_natural, e])

theorem cone (hf : HolimEquiv u f)
    {A : C} {p : DerivedHom ((const J).obj A) Y} (hp : IsHolim p) :
    IsHolim (res u p ≫ f) :=
  (test _ _ hp).mp hf

private theorem composite (u : I ⥤ J) (v : J ⥤ K) (f : DerivedHom (u ⋙ Y) X)
    (g : DerivedHom (v ⋙ Z) Y) :
    HolimEquiv (u ⋙ v) (res u g ≫ f) ↔
      ∀ A, Function.Bijective (pull (A := A) u f ∘ pull v g) := by
  simp only [Function.comp_def, ← pull_trans]
  rfl

theorem then_iff (hf : HolimEquiv u f) (v : J ⥤ K) (g : DerivedHom (v ⋙ Z) Y) :
    HolimEquiv (u ⋙ v) (res u g ≫ f) ↔ HolimEquiv v g :=
  (composite ..).trans (forall_congr' fun A => (hf A).of_comp_iff' _)

theorem before_iff (hg : HolimEquiv v g) (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) :
    HolimEquiv (u ⋙ v) (res u g ≫ f) ↔ HolimEquiv u f :=
  (composite ..).trans (forall_congr' fun A => (hg A).of_comp_iff _)

variable {u' : I ⥤ J}

theorem pull_mate (α : u' ⟶ u)
    (f : DerivedHom (u ⋙ Y) X) {A : C} (p : DerivedHom ((const J).obj A) Y) :
    pull u' (ho (whiskerRight α Y) ≫ f) p =
      pull u f p := by
  have h : whiskerRight α ((const J).obj A) = 𝟙 ((const I).obj A) := rfl
  erw [pull, pull, ← assoc, res_natural, h, ho_id, id_comp]

theorem mate_iff (α : u' ⟶ u) (f : DerivedHom (u ⋙ Y) X) :
    HolimEquiv u' (ho (whiskerRight α Y) ≫ f) ↔
      HolimEquiv u f := by
  apply forall_congr'; intro A
  rw [funext (pull_mate α f (A := A))]

theorem mate (hf : HolimEquiv u f) (α : u' ⟶ u) :
    HolimEquiv u' (ho (whiskerRight α Y) ≫ f) :=
  (mate_iff α f).mpr hf

end HolimEquiv

theorem IsRan.hocolimEquiv {u : I ⥤ J} {f : DerivedHom (u ⋙ Y) X}
    (hf : IsRan u f) : HolimEquiv u f :=
  fun A => ⟨fun _ _ => hf.ext, hf.exists_lift (z := (const J).obj A)⟩

theorem isRan_id {Y : I ⥤ C} (f : DerivedHom Y X) [IsIso f] :
    IsRan (𝟭 I) f where
  exists_lift g := ⟨g ≫ inv f, by rw [res_id, assoc, IsIso.inv_hom_id, comp_id]⟩
  ext e := by rwa [res_id, res_id, cancel_mono] at e

theorem HolimEquiv.id_of_iso {Y : I ⥤ C} (f : DerivedHom Y X) [IsIso f] :
    HolimEquiv (𝟭 I) f :=
  (isRan_id f).hocolimEquiv

namespace HolimEquiv

theorem pre_iff {W : I ⥤ C} (u : I ⥤ J)
    (f : DerivedHom (u ⋙ Y) X) (a : DerivedHom X W) [IsIso a] :
    HolimEquiv u (f ≫ a) ↔ HolimEquiv u f := by
  simpa only [res_id] using! (id_of_iso a).then_iff u f

theorem iff_preservesHocolim (u : I ⥤ J) (f : DerivedHom (u ⋙ Y) X) [IsIso f] :
    HolimEquiv u f ↔ PreservesHolim u Y := by
  simpa only [id_comp, PreservesHolim] using! pre_iff u (𝟙 (Ho.of (u ⋙ Y))) f

end HolimEquiv

namespace PreservesHolim
variable {u : I ⥤ J}

theorem cone_iff (h : PreservesHolim u Y)
    {A : C} (p : DerivedHom ((const J).obj A) Y) :
    IsHolim (res u p) ↔ IsHolim p := by
  simpa only [comp_id] using! HolimEquiv.cone_iff h p

theorem cone (h : PreservesHolim u Y)
    {A : C} {p : DerivedHom ((const J).obj A) Y} (hp : IsHolim p) :
    IsHolim (res u p) :=
  (h.cone_iff p).mpr hp

theorem hocolimEquiv (h : PreservesHolim u Y) (f : DerivedHom (u ⋙ Y) X) [IsIso f] :
    HolimEquiv u f :=
  (HolimEquiv.iff_preservesHocolim u f).mpr h

theorem id (X : I ⥤ C) : PreservesHolim (𝟭 I) X :=
  HolimEquiv.id_of_iso (𝟙 (Ho.of X))

theorem then_iff {v : J ⥤ K} (h : PreservesHolim u (v ⋙ Z)) :
    PreservesHolim (u ⋙ v) Z ↔ PreservesHolim v Z := by
  have p := HolimEquiv.then_iff h v (𝟙 (Ho.of (v ⋙ Z)))
  erw [HoAction.id, id_comp] at p
  exact p

theorem before_iff {v : J ⥤ K} (h : PreservesHolim v Z) (u : I ⥤ J) :
    PreservesHolim (u ⋙ v) Z ↔ PreservesHolim u (v ⋙ Z) := by
  have p := HolimEquiv.before_iff h u (𝟙 (Ho.of (u ⋙ v ⋙ Z)))
  erw [HoAction.id, id_comp] at p
  exact p

theorem trans {v : J ⥤ K} (h : PreservesHolim u (v ⋙ Z)) (k : PreservesHolim v Z) :
    PreservesHolim (u ⋙ v) Z :=
  h.then_iff.mpr k

theorem mate_iff {u u' : I ⥤ J} (α : u ⟶ u') (Y : J ⥤ C)
    [IsIso (ho (whiskerRight α Y))] :
    PreservesHolim u Y ↔ PreservesHolim u' Y := by
  rw [← HolimEquiv.iff_preservesHocolim _ (ho (whiskerRight α Y))]
  simpa only [comp_id] using!
    HolimEquiv.mate_iff α (𝟙 (Ho.of (u' ⋙ Y)))

end PreservesHolim

theorem HolimEquiv.inv (u : I ⥤ J) (v : J ⥤ I)
    (f : DerivedHom (u ⋙ Y) X) (g : DerivedHom (v ⋙ X) Y)
    (h : HolimEquiv (u ⋙ v) (res u g ≫ f))
    (k : HolimEquiv (v ⋙ u) (res v f ≫ g)) :
    HolimEquiv u f := by
  rw [HolimEquiv.composite] at h k
  intro A
  exact ⟨(k A).1.of_comp, (h A).2.of_comp⟩

theorem PreservesHolim.inv (u : I ⥤ J) (v : J ⥤ I) (Y : J ⥤ C)
    (g : DerivedHom (v ⋙ u ⋙ Y) Y)
    (h : HolimEquiv (u ⋙ v) (Y := u ⋙ Y) (res u g))
    (k : HolimEquiv (v ⋙ u) (Y := Y) g) : PreservesHolim u Y := by
  refine HolimEquiv.inv u v (𝟙 _) g ?_ ?_
  · rwa [comp_id]
  · erw [HoAction.id, id_comp]
    exact k

theorem PreservesHolim.of_adjunction {u : I ⥤ J} {v : J ⥤ I}
    (hadj : u ⊣ v) (Y : J ⥤ C) :
    PreservesHolim u Y := by
  let α := hadj.counit
  let β := hadj.unit
  let g := whiskerRight α Y
  apply PreservesHolim.inv u v Y (ho g)
  · rw [← HolimEquiv.mate_iff β, res_ho, ← ho_comp]
    have e : whiskerRight β (u ⋙ Y) ≫ whiskerLeft u g =
        𝟙 (u ⋙ Y) := by
      ext i
      change Y.map (u.map (hadj.unit.app _)) ≫ Y.map (hadj.counit.app _) = 𝟙 _
      erw [← Y.map_comp, Adjunction.left_triangle_components,
        Y.map_id]
    erw [e, ho_id]
    exact PreservesHolim.id _
  · simpa only [comp_id] using!
      HolimEquiv.mate (PreservesHolim.id Y) α

variable {i : I} (ti : IsInitial i)

def rootLeg (ti : IsInitial i) (X : I ⥤ C) :
    (const I).obj (X.obj i) ⟶ X where
  app j := X.map (ti.to j)
  naturality j k f := by
    erw [const_obj_map, id_comp, ← X.map_comp]
    congr 1
    exact ti.hom_ext _ _

include ti

theorem rootLeg_natural {W : I ⥤ C} (p : DerivedHom W X) :
    ho (rootLeg ti W) ≫ p =
    hoConst I (hoEval i p) ≫ ho (rootLeg ti X) := by
  symm
  refine HoAction.natural ((hoEval i).trans (hoConst I)) .refl (fun X => ho (rootLeg ti X)) ?_ p
  intro _ _ f
  rw [HoAction.refl_apply, HoAction.trans_apply, hoEval_ho, hoConst_ho, ← ho_comp, ← ho_comp]
  congr 1
  ext j
  exact (f.naturality (ti.to j)).symm

theorem rootLeg_fac {y : C} (p : DerivedHom ((const I).obj y) X) :
    hoConst I (hoEval i p) ≫ ho (rootLeg ti X) = p := by
  have h : rootLeg ti ((const I).obj y) = 𝟙 ((const I).obj y) := rfl
  erw [← rootLeg_natural, h, ho_id, id_comp]

theorem rootLeg_self (X : I ⥤ C) :
    hoEval i (ho (rootLeg ti X)) = 𝟙 (Ho.of (X.obj i)) := by
  rw [hoEval_ho]
  change ho (X.map (ti.to i)) = _
  rw [ti.hom_ext (ti.to i) (𝟙 i), X.map_id, ho_id]

theorem isHolim_root (X : I ⥤ C) : IsHolim (ho (rootLeg ti X)) where
  exists_lift p := ⟨hoEval i p, rootLeg_fac ti p⟩
  ext h := by
    have e := congrArg (hoEval i).map h
    erw [HoAction.comp, HoAction.comp, rootLeg_self, hoEval_hoConst, hoEval_hoConst,
      comp_id, comp_id] at e
    exact e

theorem isHolim_root_iff {y : C} (p : DerivedHom ((const I).obj y) X) :
    IsHolim p ↔ IsIso (hoEval i p) := by
  have h := (isHolim_root ti X).pre_iff (hoEval i p)
  rw [rootLeg_fac] at h
  exact h

end

end OAI.CategoryTheory.DG

/-!
## Joint cocones, or two diagrams adding to a total

`IsSumHocolim` is the two-input form of `IsHocolim` for derived cocones. Its arguments are
each a leg of a cocone on the sum of the two shapes. Invariant when either leg is pulled
back along a match.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category
open _root_.CategoryTheory.Sum (inl_ inr_)

set_option backward.isDefEq.respectTransparency false

universe v u

variable {C : Type u} [Category.{v} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

section
variable (I J C)

/-- Coproduct-to-product for diagram categories. -/
def hoDiagramSum : HoDiagram (I ⊕ J) C ⥤ HoDiagram I C × HoDiagram J C :=
  (res (inl_ _ _)).functor.prod' (res (inr_ _ _)).functor

instance : (hoDiagramSum C I J).IsEquivalence := by
  have : (localizationFunctor _ ⋙ hoDiagramSum C I J).IsLocalization (equivs _) := by
    refine IsLocalization.of_equivalence_source
      ((localizationFunctor (I ⥤ C)).prod (localizationFunctor (J ⥤ C)))
      ((equivs _).prod (equivs _)) _ _
      (Sum.functorEquiv I J C).symm ?_ ?_ ?_
    · intro _ _ f hf
      refine (equivs _).le_isoClosure _ ?_
      rintro (i|j)
      · exact hf.1 i
      · exact hf.2 j
    · intro _ _ f hf
      have : IsIso ((localizationFunctor _).map f) := WeakEq.isIso hf
      rw [Functor.comp_map]
      infer_instance
    · refine eqToIso (CategoryTheory.Functor.ext (fun _ => rfl) ?_)
      intro A B f
      erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]
      apply Prod.ext
      · exact res_ho (inl_ _ _) _
      · exact res_ho (inr_ _ _) _
  exact isEquivalence_of_iso (Localization.isoUniqFunctor (localizationFunctor _)
    (localizationFunctor _ ⋙ hoDiagramSum C I J) (equivs _) (hoDiagramSum C I J) (Iso.refl _)).symm

end

theorem res_sum_bijective (X Y : I ⊕ J ⥤ C) :
    Function.Bijective
      (fun a : DerivedHom X Y => (res (inl_ I J) a, res (inr_ I J) a)) :=
  ⟨(hoDiagramSum C I J).map_injective, (hoDiagramSum C I J).map_surjective⟩

variable {X : I ⥤ C} {Y : J ⥤ C} {A B : C}

/-- A jointly universal pair of cocones. -/
def IsSumHocolim (p : DerivedHom X ((const I).obj A)) (q : DerivedHom Y ((const J).obj A)) : Prop :=
  ∀ B : C, Function.Bijective
    (fun a : DerivedHom A B => (p ≫ hoConst I a, q ≫ hoConst J a))

namespace IsSumHocolim

theorem symm {p : DerivedHom X ((const I).obj A)} {q : DerivedHom Y ((const J).obj A)}
    (h : IsSumHocolim p q) : IsSumHocolim q p :=
  fun B => (Equiv.prodComm _ _).bijective.comp (h B)

theorem post {p : DerivedHom X ((const I).obj A)} {q : DerivedHom Y ((const J).obj A)}
    (h : IsSumHocolim p q) (f : DerivedHom A B) [IsIso f] :
    IsSumHocolim (p ≫ hoConst I f) (q ≫ hoConst J f) := by
  intro D
  have k : Function.Bijective (fun g : DerivedHom B D => f ≫ g) :=
    ⟨fun _ _ => (cancel_epi f).mp, fun a => ⟨inv f ≫ a, by simp⟩⟩
  simpa [Function.comp_def] using (h D).comp k

theorem pull_iff {Z : K ⥤ C} {u : K ⥤ I} {f : DerivedHom Z (u ⋙ X)}
    (hf : HocolimEquiv u f)
    (p : DerivedHom X ((const I).obj A)) (q : DerivedHom Y ((const J).obj A)) :
    IsSumHocolim (f ≫ res u p) q ↔ IsSumHocolim p q := by
  refine forall_congr' fun B => ?_
  let k := (@id (DerivedHom Y ((const J).obj B)))
  have hk : Function.Bijective k := Function.bijective_id
  simpa only [Function.comp_def, Prod.map_apply, HocolimEquiv.pull_natural] using!
    ((hf B).prodMap hk).of_comp_iff'
      (fun a : DerivedHom A B => (p ≫ hoConst I a, q ≫ hoConst J a))

theorem res_iff {u : K ⥤ I} (h : PreservesHocolim u X)
    (p : DerivedHom X ((const I).obj A)) (q : DerivedHom Y ((const J).obj A)) :
    IsSumHocolim (res u p) q ↔ IsSumHocolim p q := by
  simpa only [id_comp] using! pull_iff h p q

theorem pre_iff {Z : I ⥤ C} (f : DerivedHom Z X) [IsIso f]
    (p : DerivedHom X ((const I).obj A)) (q : DerivedHom Y ((const J).obj A)) :
    IsSumHocolim (f ≫ p) q ↔ IsSumHocolim p q := by
  simpa only [res_id] using! pull_iff (HocolimEquiv.id_of_iso f) p q

theorem iff_isCocone {Z : I ⊕ J ⥤ C}
    (p : DerivedHom Z ((const (I ⊕ J)).obj A)) :
    IsSumHocolim (res (inl_ I J) p) (res (inr_ I J) p) ↔ IsHocolim p := by
  let R := ∀ B : C, Function.Bijective
    (fun a : DerivedHom A B => p ≫ hoConst (I ⊕ J) a)
  have h : R ↔ IsHocolim p :=
    ⟨fun k => UniversalArrow.of_bijective k,
      fun k _ => ⟨fun _ _ => k.ext, k.exists_desc⟩⟩
  rw [← h]
  refine forall_congr' fun B => ?_
  simpa only [Function.comp_def, HoAction.comp, res_hoConst] using!
    (res_sum_bijective _ _).of_comp_iff'
      (fun a : DerivedHom A B => p ≫ hoConst (I ⊕ J) a)

/-- Glue two natural transformations to a natural transformation over a sum. -/
def reglue {Z T : I ⊕ J ⥤ C}
    (l : inl_ I J ⋙ Z ⟶ inl_ I J ⋙ T)
    (r : inr_ I J ⋙ Z ⟶ inr_ I J ⋙ T) :
    Z ⟶ T where
  app
    | .inl i => l.app i
    | .inr j => r.app j
  naturality _ _ f := by
    cases f with
    | inl _ _ f => exact l.naturality f
    | inr _ _ f => exact r.naturality f

def glue (p : X ⟶ (const I).obj A) (q : Y ⟶ (const J).obj A) :
    X.sum' Y ⟶ (const (I ⊕ J)).obj A :=
  reglue p q

theorem glue_isCocone {p : X ⟶ (const I).obj A} {q : Y ⟶ (const J).obj A}
    (h : IsSumHocolim (ho p) (ho q)) :
    IsHocolim (ho (glue p q)) := by
  rw [← iff_isCocone, res_ho, res_ho]
  exact h

end IsSumHocolim

open Limits

theorem IsHocolim.collapses {f : DerivedHom X ((const I).obj A)} (hf : IsHocolim f)
    {k : K} (t : IsTerminal k) (u : I ⥤ K) :
    HocolimEquiv u (Y := (const K).obj A) f := by
  have i : IsHocolim (𝟙 (Ho.of ((const K).obj A))) :=
    (isHocolim_tip_iff t _).mpr (by rw [HoAction.id]; infer_instance)
  apply (HocolimEquiv.test u f i).mpr
  simpa only [HocolimEquiv.pull, HoAction.id, comp_id] using! hf

namespace IsSumHocolim

/-- Collapse one branch over `f`. -/
theorem collapse_iff {D : C} {f : DerivedHom X ((const I).obj D)} (hf : IsHocolim f)
    {k : K} (t : IsTerminal k)
    (a : DerivedHom D A) (q : DerivedHom Y ((const J).obj A)) :
    IsSumHocolim (f ≫ hoConst I a) q ↔ IsSumHocolim (hoConst K a) q := by
  simpa only [res_hoConst] using!
    pull_iff (hf.collapses t ((const I).obj k)) (hoConst K a) q

variable [ExtendsLeft C] [HasInitial C] [HasPushouts C]

/-- Collapse one branch to a single object with strict outgoing map. One may have to adjust the
common target by a weak equivalence. -/
theorem replaceSummand {p : DerivedHom X ((const I).obj A)} {q : DerivedHom Y ((const J).obj A)}
    (h : IsSumHocolim p q)
    {M : MorphismProperty C} (L : CofibrationAxioms M) {k : K} (t : IsTerminal k) :
    ∃ (D : C) (f : DerivedHom X ((const I).obj D)) (B : C) (i : A ⟶ B) (g : D ⟶ B),
    WeakEq i ∧ IsHocolim f ∧
    f ≫ hoConst I (ho g) = p ≫ hoConst I (ho i) ∧
    IsSumHocolim (ho ((const K).map g)) (q ≫ hoConst J (ho i)) := by
  obtain ⟨E, r, hr⟩ := ExtendsLeft.cone X
  obtain ⟨D, j, B, g, i, wj, wi, e⟩ := L.zig (hr.desc p)
  have := wj.isIso
  have := wi.isIso
  let f := r ≫ hoConst I (inv (ho j))
  have hf : IsHocolim f := hr.post _
  have a : f ≫ hoConst I (ho g) = p ≫ hoConst I (ho i) := by
    unfold f
    rw [← e, assoc, ← HoAction.comp, IsIso.inv_hom_id_assoc,
      HoAction.comp, UniversalArrow.fac_assoc]
  exact ⟨D, f, B, i, g, wi, hf, a, by
    rw [← hoConst_ho, ← collapse_iff hf t, a]
    exact h.post _⟩

end IsSumHocolim

end

end OAI.CategoryTheory.DG
