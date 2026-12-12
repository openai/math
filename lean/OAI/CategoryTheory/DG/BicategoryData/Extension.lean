import OAI.CategoryTheory.DG.BicategoryData.DerivedComposition

/-!
Lax functors and icons extend along the resolutions used to derive horizontal composition.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

universe w v u

namespace BicategoryData

variable {I J : Type*}
variable {C : BicategoryData I} [∀ i j, Relative (C.hom i j)]
  {D : BicategoryStruct J} {f : I → J}

namespace LaxFunctor

/-- Inverts weak equivalences in every hom category. -/
def Inverts (F : LaxFunctor C D f) : Prop :=
  ∀ ⦃i j⦄ ⦃x y : C.hom i j⦄ ⦃a : x ⟶ y⦄, WeakEq a → IsIso (F.map a)

/-- Action on localized 2-cells. -/
structure DerivedAction (F : LaxFunctor C D f) where
  map {i j} {x y : C.hom i j} : DerivedHom x y → (F.obj x ⟶ F.obj y)
  map_id {i j} (x : C.hom i j) : map (𝟙 (Ho.of x)) = 𝟙 _
  map_comp {i j} {x y z : C.hom i j} (a : DerivedHom x y) (b : DerivedHom y z) :
    map (a ≫ b) = map a ≫ map b
  map_ho {i j} {x y : C.hom i j} (a : x ⟶ y) : map (ho a) = F.map a

variable {F : LaxFunctor C D f}

def Inverts.functor (h : F.Inverts) (i j : I) : Ho (C.hom i j) ⥤ D.hom (f i) (f j) :=
  Ho.ext (F.functor i j) (fun _ _ _ w => h w)

def Inverts.action (h : F.Inverts) : F.DerivedAction where
  map := (h.functor _ _).map
  map_id x := (h.functor _ _).map_id (.of x)
  map_comp := (h.functor _ _).map_comp
  map_ho a := Ho.ext_map_ho _ _ a

namespace DerivedAction

variable (H : F.DerivedAction)

attribute [reassoc] map_comp

def functor (i j : I) : Ho (C.hom i j) ⥤ D.hom (f i) (f j) where
  obj x := F.obj x.obj
  map := H.map
  map_id x := H.map_id x.obj
  map_comp := H.map_comp

instance {i j} {x y : C.hom i j} (a : DerivedHom x y) [IsIso a] : IsIso (H.map a) :=
  inferInstanceAs (IsIso ((H.functor _ _).map a))

include H in
lemma inverts : F.Inverts := by
  intro _ _ _ _ _ w
  rw [← H.map_ho]
  have := w.isIso
  infer_instance

end DerivedAction
end LaxFunctor

namespace Resolution

variable (S : Resolution C) {F : LaxFunctor C D f} (H : F.DerivedAction)
  {i j k l : I}
  {x x' : C.hom i j} {y y' : C.hom j k}

/-- Inverse image along the resolution. -/
def invAug (x : C.hom i j) : F.obj x ⟶ F.obj (S.R.obj x) :=
  have := H.inverts (S.augmentation_weakEq x)
  inv (F.map (S.augmentation x))

instance (x : C.hom i j) : IsIso (S.invAug H x) := by
  have := H.inverts (S.augmentation_weakEq x)
  exact inferInstanceAs (IsIso (inv (F.map (S.augmentation x))))

lemma invAug_augmentation (x : C.hom i j) : S.invAug H x ≫ F.map (S.augmentation x) = 𝟙 _ :=
  have := H.inverts (S.augmentation_weakEq x)
  IsIso.inv_hom_id _

lemma invAug_nat (a : x ⟶ x') :
    F.map a ≫ S.invAug H x' = S.invAug H x ≫ F.map (S.R.map a) := by
  have := H.inverts (S.augmentation_weakEq x')
  rw [← cancel_mono (F.map (S.augmentation x')), Category.assoc, S.invAug_augmentation,
    Category.assoc, ← F.map_comp, S.eps_nat, F.map_comp,
    ← Category.assoc, S.invAug_augmentation, Category.id_comp, Category.comp_id]

def liftedCmp (x : C.hom i j) (y : C.hom j k) :
    D.compose (F.obj x) (F.obj y) ⟶ F.obj (S.compose x y) :=
  F.join (S.invAug H x) (S.invAug H y)

lemma liftedCmp_natural (a : x ⟶ x') (b : y ⟶ y') :
    D.map (F.map a) (F.map b) ≫ S.liftedCmp H x' y' =
      S.liftedCmp H x y ≫ F.map (S.tensor a b) := by
  unfold liftedCmp tensor compose
  rw [F.map_join, F.join_map, S.invAug_nat, S.invAug_nat]

@[reassoc]
lemma liftedCmp_aug (x : C.hom i j) (y : C.hom j k) :
    S.liftedCmp H x y ≫ F.map (S.aug x y) = F.cmp x y := by
  unfold liftedCmp aug compose
  rw [F.join_map, S.invAug_augmentation, S.invAug_augmentation, LaxFunctor.join, D.map_id,
      Category.id_comp]

open DerivedProduct in
lemma liftedCmp_naturality (a : DerivedHom x x') (b : DerivedHom y y') :
    D.map (H.map a) (H.map b) ≫ S.liftedCmp H x' y' =
      S.liftedCmp H x y ≫ H.map (S.map a b) := by
  let U : Ho (C.hom i j × C.hom j k) ⥤ D.hom (f i) (f k) := {
    obj p := D.compose (F.obj p.obj.1) (F.obj p.obj.2)
    map t := D.map (H.map (fst t)) (H.map (snd t))
    map_id p := by cases p; simp only [HoAction.id, H.map_id, D.map_id]
    map_comp _ _ := by simp only [HoAction.comp, H.map_comp, D.map_comp] }
  let V : Ho (C.hom i j × C.hom j k) ⥤ D.hom (f i) (f k) := {
    obj p := F.obj (S.compose p.obj.1 p.obj.2)
    map t := H.map (S.map (fst t) (snd t))
    map_id p := by cases p; simp only [HoAction.id, S.map_id, H.map_id]
    map_comp _ _ := by simp only [HoAction.comp, S.map_comp, H.map_comp] }
  have h := Ho.naturality U V (fun p => S.liftedCmp H p.1 p.2) (by
    intro p p' t
    dsimp only [U, V]
    rw [fst_ho, snd_ho, S.map_ho, H.map_ho, H.map_ho, H.map_ho]
    exact S.liftedCmp_natural H t.1 t.2) (DerivedHom.pair a b)
  simpa only [U, V, DerivedHom.fst_pair, DerivedHom.snd_pair] using h

lemma liftedCmp_assoc (x : C.hom i j) (y : C.hom j k) (z : C.hom k l) :
    D.map (S.liftedCmp H x y) (𝟙 (F.obj z)) ≫ S.liftedCmp H (S.compose x y) z ≫
      H.map (S.assoc x y z).hom =
    (D.assoc (F.obj x) (F.obj y) (F.obj z)).hom ≫
      D.map (𝟙 (F.obj x)) (S.liftedCmp H y z) ≫ S.liftedCmp H x (S.compose y z) := by
  have := (S.augRight_weakEq x y z).isIso
  rw [← cancel_mono (H.map (ho (S.augRight x y z)))]
  simp only [Category.assoc]
  rw [← H.map_comp, S.assoc_augRight, H.map_ho, H.map_ho]
  unfold liftedCmp augLeft augRight compose
  rw [F.map_comp, F.join_map_assoc, F.join_map, S.invAug_augmentation, S.invAug_augmentation,
    F.map_id, F.map_id, Category.comp_id, Category.comp_id,
    F.map_join_assoc, F.map_join,
    Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp,
    F.join_assoc]

lemma liftedCmp_left (x : C.hom i j) :
    D.map (F.unit i) (𝟙 (F.obj x)) ≫ S.liftedCmp H (C.unit i) x ≫
      H.map (ho (S.leftMap x)) = (D.left (F.obj x)).hom := by
  rw [H.map_ho, leftMap, F.map_comp, S.liftedCmp_aug_assoc, F.left]

lemma liftedCmp_right (x : C.hom i j) :
    D.map (𝟙 (F.obj x)) (F.unit j) ≫ S.liftedCmp H x (C.unit j) ≫
      H.map (ho (S.rightMap x)) = (D.right (F.obj x)).hom := by
  rw [H.map_ho, rightMap, F.map_comp, S.liftedCmp_aug_assoc, F.right]

/-- Extension through derivation, specifying the action on localized hom categories. -/
def extendWith : LaxFunctor S.derive D f where
  obj x := F.obj (show Ho _ from x).obj
  map := H.map
  map_id _ := H.map_id _
  map_comp := H.map_comp
  unit := F.unit
  cmp _ _ := S.liftedCmp H _ _
  naturality := S.liftedCmp_naturality H
  assoc _ _ _ := S.liftedCmp_assoc H _ _ _
  left _ := S.liftedCmp_left H _
  right _ := S.liftedCmp_right H _

lemma extendWith_map_ho (a : x ⟶ x') : (S.extendWith H).map (ho a) = F.map a :=
  H.map_ho a

lemma extendWith_cmp (x : C.hom i j) (y : C.hom j k) :
    (S.extendWith H).cmp (Ho.of x) (Ho.of y) ≫ F.map (S.aug x y) = F.cmp x y :=
  S.liftedCmp_aug H x y

lemma extendWith_iso_iff (x : C.hom i j) (y : C.hom j k) :
    IsIso ((S.extendWith H).cmp (Ho.of x) (Ho.of y)) ↔
      IsIso (F.cmp (S.R.obj x) (S.R.obj y)) := by
  change IsIso (D.map (S.invAug H x) (S.invAug H y) ≫ F.cmp _ _) ↔ _
  rw [isIso_comp_left_iff]

lemma extendWith_strong_iff : (S.extendWith H).Strong ↔
    (∀ i, IsIso (F.unit i)) ∧
    (∀ ⦃i j k⦄ ⦃x : C.hom i j⦄ ⦃y : C.hom j k⦄, S.Admissible x → S.Admissible y →
        IsIso (F.cmp x y)) := by
  constructor
  · intro h
    refine ⟨h.unit, fun _ _ _ x y hx hy => ?_⟩
    rw [← S.extendWith_cmp H]
    have := H.inverts (S.aug_weakEq hx hy)
    have := h.cmp (Ho.of x) (Ho.of y)
    infer_instance
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    intro i j k x y
    change Ho (C.hom i j) at x
    change Ho (C.hom j k) at y
    exact (S.extendWith_iso_iff H x.obj y.obj).mpr (h₂ (S.admissible_R _) (S.admissible_R _))

/-- Extension through derivation. -/
def extend (F : LaxFunctor C D f) (h : F.Inverts) : LaxFunctor S.derive D f :=
  S.extendWith h.action

variable (F) (h : F.Inverts)

lemma extend_strong_iff : (S.extend F h).Strong ↔
    (∀ i, IsIso (F.unit i)) ∧
    (∀ ⦃i j k⦄ ⦃x : C.hom i j⦄ ⦃y : C.hom j k⦄, S.Admissible x → S.Admissible y →
        IsIso (F.cmp x y)) :=
  S.extendWith_strong_iff h.action

lemma map_congr {a a' : x ⟶ x'} {b b' : y ⟶ y'} (hx : S.Admissible x) (hy : S.Admissible y)
    (ha : ho a = ho a') (hb : ho b = ho b') :
    ho (C.map a b) = ho (C.map a' b') := by
  have := (S.aug_weakEq hx hy).isIso
  rw [← cancel_epi (ho (S.aug x y)), ← ho_comp, ← ho_comp,
    ← S.aug_nat, ← S.aug_nat, ho_comp, ho_comp,
    ← S.map_ho, ← S.map_ho, ha, hb]

local instance (x : C.hom i j) : IsIso (ho (S.augmentation x)) := (S.augmentation_weakEq x).isIso

lemma augmentation_augmentation (x : C.hom i j) :
    ho (S.R.map (S.augmentation x)) = ho (S.augmentation (S.R.obj x)) := by
  rw [← cancel_mono (ho (S.augmentation x)), ← ho_comp, ← ho_comp, S.eps_nat]

lemma map_augmentation (x : C.hom i j) (y : C.hom j k) :
    S.map (ho (S.augmentation x)) (ho (S.augmentation y)) =
      ho (S.aug (S.R.obj x) (S.R.obj y)) := by
  rw [S.map_ho]
  exact S.map_congr (S.admissible_R _) (S.admissible_R _) (S.augmentation_augmentation x)
    (S.augmentation_augmentation y)

variable (A : LaxFunctor S.derive D f)

def compositeCmp (x : C.hom i j) (y : C.hom j k) :
    D.compose (A.obj (Ho.of x)) (A.obj (Ho.of y)) ⟶ A.obj (Ho.of (C.compose x y)) :=
  A.cmp _ _ ≫ A.map (ho (S.aug x y))

@[reassoc]
lemma recover (x : C.hom i j) (y : C.hom j k) :
    D.map (A.map (ho (S.augmentation x))) (A.map (ho (S.augmentation y))) ≫
      A.cmp (Ho.of x) (Ho.of y) =
      S.compositeCmp A (S.R.obj x) (S.R.obj y) := by
  erw [A.naturality]
  change _ ≫ A.map (S.map (ho (S.augmentation x)) (ho (S.augmentation y))) = _
  erw [S.map_augmentation]
  rfl

lemma compositeCmp_comp {K : Type*} {E : BicategoryStruct K} {g : J → K} (G : LaxFunctor D E g)
    (x : C.hom i j) (y : C.hom j k) :
    S.compositeCmp (A.comp G) x y = G.cmp _ _ ≫ G.map (S.compositeCmp A x y) :=
  (Category.assoc ..).trans (congrArg (_ ≫ ·) (G.map_comp _ _).symm)

lemma compositeCmp_extendWith (x : C.hom i j) (y : C.hom j k) :
    S.compositeCmp (S.extendWith H) x y = F.cmp x y := by
  unfold compositeCmp
  erw [S.extendWith_map_ho, S.extendWith_cmp]

lemma compositeCmp_extend (x : C.hom i j) (y : C.hom j k) :
    S.compositeCmp (S.extend F h) x y = F.cmp x y :=
  S.compositeCmp_extendWith F h.action x y

variable (B : LaxFunctor S.derive D f)

def icon
    (app : ∀ {i j} (x : C.hom i j), A.obj (Ho.of x) ⟶ B.obj (Ho.of x))
    (nat : ∀ {i j} {x y : C.hom i j} (a : x ⟶ y),
      A.map (ho a) ≫ app y = app x ≫ B.map (ho a))
    (unit : ∀ i, A.unit i ≫ app (C.unit i) = B.unit i)
    (cmp : ∀ {i j k} (x : C.hom i j) (y : C.hom j k), S.Admissible x → S.Admissible y →
      S.compositeCmp A x y ≫ app (C.compose x y) = D.map (app x) (app y) ≫ S.compositeCmp B x y) :
    Icon A B where
  app x := app (show Ho _ from x).obj
  naturality {i j} {x y} a :=
    Ho.naturality (A.functor i j) (B.functor i j) app (fun u => nat u) a
  unit := unit
  cmp {i j k} X Y := by
    change Ho (C.hom i j) at X
    change Ho (C.hom j k) at Y
    obtain ⟨x⟩ := X
    obtain ⟨y⟩ := Y
    change A.cmp (Ho.of x) (Ho.of y) ≫ app (C.compose (S.R.obj x) (S.R.obj y)) =
      D.map (app x) (app y) ≫ B.cmp (Ho.of x) (Ho.of y)

    have ix : IsIso (A.map (ho (S.augmentation x))) :=
      ((A.functor i j).mapIso (S.augmentation_weakEq x).isoHo).isIso_hom
    have iy : IsIso (A.map (ho (S.augmentation y))) :=
      ((A.functor j k).mapIso (S.augmentation_weakEq y).isoHo).isIso_hom
    erw [← cancel_epi (D.map (A.map (ho (S.augmentation x))) (A.map (ho (S.augmentation y)))),
      S.recover_assoc, ← D.map_comp_assoc, nat, nat, D.map_comp_assoc, S.recover]
    exact cmp _ _ (S.admissible_R x) (S.admissible_R y)

end Resolution

namespace LaxFunctor

variable {E : BicategoryData J} [∀ i j, Relative (E.hom i j)]

def Preserves (F : LaxFunctor C E f) : Prop :=
  ∀ i j, Homotopical (F.functor i j)

variable (F : LaxFunctor C E f) (S : Resolution C) (T : Resolution E)
  (h : F.Preserves)
  {i j k : I} {x x' : C.hom i j}

lemma Preserves.inverts (h : F.Preserves) : (F.comp T.localize).Inverts :=
  fun _ _ _ _ _ w => (h _ _ w).isIso

/-- Derive a lax functor preserving weak equivalences. -/
def derive (h : F.Preserves) : LaxFunctor S.derive T.derive f :=
  S.extend _ (Preserves.inverts F T h)

lemma derive_map_ho (a : x ⟶ x') :
    (F.derive S T h).map (ho a) = ho (F.map a) :=
  (h _ _).map_ho a

lemma derive_unit (i : I) : (F.derive S T h).unit i = ho (F.unit i) :=
  Category.id_comp _

lemma derive_through (x : C.hom i j) (y : C.hom j k) :
    S.compositeCmp (F.derive S T h) x y =
      ho (T.aug (F.obj x) (F.obj y)) ≫ ho (F.cmp x y) :=
  S.compositeCmp_extend (F.comp T.localize) (Preserves.inverts F T h) x y

lemma derive_strong
    (u : ∀ i, WeakEq (F.unit i))
    (c : ∀ ⦃i j k⦄ (x : C.hom i j) (y : C.hom j k),
      S.Admissible x → S.Admissible y → WeakEq (T.aug _ _ ≫ F.cmp x y)) :
    (F.derive S T h).Strong := by
  unfold derive
  rw [S.extend_strong_iff]
  constructor
  · intro i
    change IsIso (𝟙 _ ≫ ho (F.unit i))
    rw [Category.id_comp]
    exact (u i).isIso
  · intro i j k x y hx hy
    change IsIso (ho (T.aug (F.obj x) (F.obj y)) ≫ ho (F.cmp x y))
    rw [← ho_comp]
    exact (c x y hx hy).isIso

lemma strong_derive (g : F.Strong)
    (r : ∀ ⦃i j⦄ ⦃x : C.hom i j⦄, S.Admissible x → T.Admissible (F.obj x)) :
    (F.derive S T h).Strong := by
  apply derive_strong
  · intro i
    have := g.unit i
    exact WeakEq.iso _
  · intro i j k x y hx hy
    have := g.cmp x y
    exact WeakEq.comp (T.aug_weakEq (r hx) (r hy)) (WeakEq.iso _)

end LaxFunctor

end BicategoryData

end

end OAI.CategoryTheory.DG

/-! A lax span with one strong leg. -/

namespace OAI.CategoryTheory.DG.BicategoryData

noncomputable section

set_option backward.isDefEq.respectTransparency false
open _root_.CategoryTheory

variable {I J K L : Type*}

/-! ## Square comparisons through derivation -/

namespace Icon

variable {C : BicategoryData I} {D : BicategoryData J} [∀ i j, Relative (C.hom i j)]
  [∀ i j, Relative (D.hom i j)]
  {f : I → J} {F : LaxFunctor C D f}
  (S : Resolution C) (T : Resolution D)
  (h : F.Preserves)
  {M : BicategoryStruct K} {g : J → K} {Z : LaxFunctor D M g}
  (A : Z.DerivedAction)

lemma pre_unit (i : I) :
    ((F.derive S T h).comp (T.extendWith A)).unit i = (F.comp Z).unit i := by
  erw [LaxFunctor.comp_unit, F.derive_unit, T.extendWith_map_ho]
  rfl

lemma pre_map {i j : I} {x y : C.hom i j} (a : x ⟶ y) :
    ((F.derive S T h).comp (T.extendWith A)).map (ho a) = (F.comp Z).map a := by
  erw [LaxFunctor.comp_map, F.derive_map_ho, T.extendWith_map_ho]
  rfl

lemma pre_through {i j k : I} (x : C.hom i j) (y : C.hom j k) :
    S.compositeCmp ((F.derive S T h).comp (T.extendWith A)) x y =
      (F.comp Z).cmp x y := by
  erw [S.compositeCmp_comp, F.derive_through, LaxFunctor.map_comp, T.extendWith_map_ho,
    T.extendWith_map_ho, ← Category.assoc, T.extendWith_cmp]
  rfl

def source {U : LaxFunctor C M (fun i => g (f i))} (B : U.DerivedAction)
    (e : Icon U (F.comp Z)) :
    Icon (S.extendWith B) ((F.derive S T h).comp (T.extendWith A)) :=
  S.icon _ _ e.app
    (by intro _ _ _ _ a; erw [pre_map, S.extendWith_map_ho]; exact e.naturality a)
    (by intro i; erw [pre_unit]; exact e.unit i)
    (by intro _ _ _ x y _ _; erw [pre_through, S.compositeCmp_extendWith]; exact e.cmp x y)

def target {N : BicategoryStruct I} {V : LaxFunctor C N (fun i => i)}
    {R : LaxFunctor N M (fun i => g (f i))} (B : V.DerivedAction)
    (d : Icon (F.comp Z) (V.comp R)) :
    Icon ((F.derive S T h).comp (T.extendWith A)) (without_expected_type (S.extendWith B).comp R) :=
  S.icon _ _ d.app
    (by intro _ _ _ _ a; erw [pre_map, (S.extendWith B).comp_map, S.extendWith_map_ho]; exact d.naturality a)
    (by intro i; erw [pre_unit]; exact d.unit i)
    (by
      intro _ _ _ x y _ _
      erw [pre_through, S.compositeCmp_comp, S.compositeCmp_extendWith]
      exact d.cmp x y)

end Icon

/-! ## Cells between lax functors -/

namespace IconComposition

variable {C : BicategoryStruct I} {D : BicategoryStruct I} {E : BicategoryStruct J} {f : I → J}
  {i j k l : I}
  {F : LaxFunctor C E f} (s : F.Strong)
  (G : LaxFunctor D E f)

variable {x x' : C.hom i j} {y y' : C.hom j k} {z : C.hom k l}
  {X X' : D.hom i j} {Y Y' : D.hom j k} {Z : D.hom k l}
  (a : F.obj x ⟶ G.obj X)
  (b : F.obj y ⟶ G.obj Y)
  (c : F.obj z ⟶ G.obj Z)

def join : F.obj (C.compose x y) ⟶ G.obj (D.compose X Y) :=
  have := s.cmp x y
  inv (F.cmp x y) ≫ G.join a b

@[reassoc]
lemma to_join : F.cmp x y ≫ join s G a b = G.join a b := by
  have := s.cmp x y; exact IsIso.hom_inv_id_assoc ..

variable {G}
  {M : BicategoryStruct K} {g : J → K}
  {H : LaxFunctor E M g}
  {U : LaxFunctor C M (fun i => g (f i))} {W : LaxFunctor D M (fun i => g (f i))}
  (u : Icon U (F.comp H))
  (w : Icon (G.comp H) W)

/-- Route the cell through two comparisons. -/
def route (a : F.obj x ⟶ G.obj X) : U.obj x ⟶ W.obj X :=
  u.app x ≫ H.map a ≫ w.app X

lemma route_join :
    U.cmp x y ≫ route u w (join s G a b) = W.join (route u w a) (route u w b) := by
  rw [route, u.cmp_assoc, F.comp_cmp, Category.assoc, ← H.map_comp_assoc,
    to_join, LaxFunctor.join, H.map_comp_assoc, ← H.naturality_assoc]

  rw [← Category.assoc (H.cmp _ _) (H.map _), ← G.comp_cmp, w.cmp]
  simp only [route, LaxFunctor.join, M.map_comp, Category.assoc]

variable {N : BicategoryStruct I} {V : LaxFunctor D N (fun i => i)}
  {R : LaxFunctor N M (fun i => g (f i))}
  (d : Icon (G.comp H) (without_expected_type V.comp R))

lemma diagram
    {p : U.obj x ⟶ R.obj (V.obj X)} {q : U.obj y ⟶ R.obj (V.obj Y)}
    {r : U.obj (C.compose x y) ⟶ R.obj (V.obj (D.compose X Y))}
    (hp : route u d a = p) (hq : route u d b = q) (hr : route u d (join s G a b) = r) :
    U.cmp x y ≫ r = R.join p q ≫ R.map (V.cmp X Y) := by
  subst p q r
  rw [route_join]
  exact (Category.assoc ..).symm

end IconComposition

end

end OAI.CategoryTheory.DG.BicategoryData
