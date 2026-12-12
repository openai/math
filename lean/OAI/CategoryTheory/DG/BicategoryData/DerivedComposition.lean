import OAI.CategoryTheory.DG.BicategoryData.LaxFunctor
import OAI.CategoryTheory.DG.DerivedDiagrams

/-!
Resolving the arrows of each hom category gives horizontal composition after localization.
-/

/-! Deriving horizontal composition by a resolution on each hom category. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

universe w v u

namespace BicategoryData

variable {I : Type*}

structure Resolution (C : BicategoryData I) [∀ i j, Relative (C.hom i j)] where
  Admissible {i j} : C.hom i j → Prop
  admissible_unit (i : I) : Admissible (C.unit i)
  admissible_compose {i j k} {x : C.hom i j} {y : C.hom j k} :
    Admissible x → Admissible y → Admissible (C.compose x y)
  map_weakEq {i j k} {x x' : C.hom i j} {y y' : C.hom j k} {a : x ⟶ x'} {b : y ⟶ y'} :
    Admissible x → Admissible x' → Admissible y → Admissible y' → WeakEq a → WeakEq b → WeakEq (C.map a b)
  R {i j} : C.hom i j ⥤ C.hom i j
  eps {i j} : R ⟶ 𝟭 (C.hom i j)
  admissible_R {i j} (x : C.hom i j) : Admissible (R.obj x)
  eps_weakEq {i j} (x : C.hom i j) : WeakEq (eps.app x)

namespace Resolution

variable {C : BicategoryData I} [∀ i j, Relative (C.hom i j)] (S : Resolution C)
  {i j k l : I}
  {x x' x'' : C.hom i j} {y y' y'' : C.hom j k} {z z' : C.hom k l}

abbrev augmentation (x : C.hom i j) : S.R.obj x ⟶ x := S.eps.app x

lemma augmentation_weakEq (x : C.hom i j) : WeakEq (S.augmentation x) := S.eps_weakEq x

@[reassoc]
lemma eps_nat (a : x ⟶ x') : S.R.map a ≫ S.augmentation x' = S.augmentation x ≫ a :=
  S.eps.naturality a

lemma homotopical_R : Homotopical (S.R (i := i) (j := j)) := by
  intro x x' a w
  rw [← WeakEq.left (S.augmentation_weakEq x'), S.eps_nat]
  exact WeakEq.comp (S.augmentation_weakEq x) w

def compose (x : C.hom i j) (y : C.hom j k) := C.compose (S.R.obj x) (S.R.obj y)

lemma admissible (x : C.hom i j) (y : C.hom j k) : S.Admissible (S.compose x y) :=
  S.admissible_compose (S.admissible_R x) (S.admissible_R y)

def tensor (a : x ⟶ x') (b : y ⟶ y') : S.compose x y ⟶ S.compose x' y' :=
  C.map (S.R.map a) (S.R.map b)

lemma tensor_weakEq {a : x ⟶ x'} {b : y ⟶ y'} (wa : WeakEq a) (wb : WeakEq b) :
    WeakEq (S.tensor a b) :=
  S.map_weakEq (S.admissible_R x) (S.admissible_R x') (S.admissible_R y) (S.admissible_R y')
    (S.homotopical_R wa) (S.homotopical_R wb)

def bifunctor : C.hom i j × C.hom j k ⥤ C.hom i k where
  obj p := S.compose p.1 p.2
  map a := S.tensor a.1 a.2
  map_id x := by
    change C.map (S.R.map (𝟙 x.1)) (S.R.map (𝟙 x.2)) = 𝟙 _
    rw [S.R.map_id, S.R.map_id, C.map_id]
  map_comp a b := by
    change C.map (S.R.map (a.1 ≫ b.1)) (S.R.map (a.2 ≫ b.2)) = _
    rw [S.R.map_comp, S.R.map_comp, C.map_comp]
    rfl

lemma homotopical : Homotopical (S.bifunctor (i := i) (j := j) (k := k)) :=
  fun _ _ _ w => S.tensor_weakEq w.1 w.2

def map (a : DerivedHom x x') (b : DerivedHom y y') :
    DerivedHom (S.compose x y) (S.compose x' y') :=
  S.homotopical.map (DerivedHom.pair a b)

lemma map_id (x : C.hom i j) (y : C.hom j k) :
    S.map (𝟙 (Ho.of x)) (𝟙 (Ho.of y)) = 𝟙 _ := by
  rw [map, DerivedHom.pair_id, Homotopical.map_id]; rfl

@[reassoc]
lemma map_comp (a : DerivedHom x x') (a' : DerivedHom x' x'') (b : DerivedHom y y')
    (b' : DerivedHom y' y'') :
    S.map (a ≫ a') (b ≫ b') = S.map a b ≫ S.map a' b' := by
  rw [map, DerivedHom.pair_comp, Homotopical.map_comp]; rfl

lemma map_ho (a : x ⟶ x') (b : y ⟶ y') :
    S.map (ho a) (ho b) = ho (S.tensor a b) := by
  rw [map, DerivedHom.pair_ho, Homotopical.map_ho]; rfl

def aug (x : C.hom i j) (y : C.hom j k) : S.compose x y ⟶ C.compose x y :=
  C.map (S.augmentation x) (S.augmentation y)

lemma aug_weakEq (hx : S.Admissible x) (hy : S.Admissible y) : WeakEq (S.aug x y) :=
  S.map_weakEq (S.admissible_R x) hx (S.admissible_R y) hy (S.augmentation_weakEq x)
    (S.augmentation_weakEq y)

@[reassoc]
lemma aug_nat (a : x ⟶ x') (b : y ⟶ y') :
    S.tensor a b ≫ S.aug x' y' = S.aug x y ≫ C.map a b := by
  unfold tensor aug compose
  rw [← C.map_comp, S.eps_nat, S.eps_nat, C.map_comp]

/-! ## Unitors -/

def leftMap (x : C.hom i j) : S.compose (C.unit i) x ⟶ x :=
  S.aug _ _ ≫ (C.left x).hom

lemma leftMap_weakEq (x : C.hom i j) : WeakEq (S.leftMap x) := by
  -- Reduce by naturality from R x.
  have w : WeakEq (S.leftMap (S.R.obj x)) :=
    WeakEq.comp (S.aug_weakEq (S.admissible_unit i) (S.admissible_R x)) (WeakEq.iso _)
  rw [← WeakEq.right (S.tensor_weakEq (WeakEq.id (C.unit i)) (S.augmentation_weakEq x))]
  rw [leftMap, S.aug_nat_assoc, C.left_naturality, ← Category.assoc]
  exact WeakEq.comp w (S.augmentation_weakEq x)

def rightMap (x : C.hom i j) : S.compose x (C.unit j) ⟶ x :=
  S.aug _ _ ≫ (C.right x).hom

lemma rightMap_weakEq (x : C.hom i j) : WeakEq (S.rightMap x) := by
  have w : WeakEq (S.rightMap (S.R.obj x)) :=
    WeakEq.comp (S.aug_weakEq (S.admissible_R x) (S.admissible_unit j)) (WeakEq.iso _)
  rw [← WeakEq.right (S.tensor_weakEq (S.augmentation_weakEq x) (WeakEq.id (C.unit j)))]
  rw [rightMap, S.aug_nat_assoc, C.right_naturality, ← Category.assoc]
  exact WeakEq.comp w (S.augmentation_weakEq x)

lemma left_nat (a : DerivedHom x x') :
    S.map (𝟙 (Ho.of (C.unit i))) a ≫ ho (S.leftMap x') = ho (S.leftMap x) ≫ a := by
  let F : Ho (C.hom i j) ⥤ Ho (C.hom i j) := {
    obj x := .of (S.compose (C.unit i) x.obj)
    map f := S.map (𝟙 (Ho.of (C.unit i))) f
    map_id _ := S.map_id _ _
    map_comp _ _ := by rw [← S.map_comp, Category.id_comp] }
  refine Ho.naturality F (𝟭 _) (fun x => ho (S.leftMap x)) ?_ a
  intro x x' u
  change S.map (𝟙 (Ho.of (C.unit i))) (ho u) ≫ ho _ = ho _ ≫ ho u
  rw [← ho_id, S.map_ho, ← ho_comp, ← ho_comp]
  unfold leftMap
  rw [S.aug_nat_assoc, C.left_naturality, Category.assoc]

lemma right_nat (a : DerivedHom x x') :
    S.map a (𝟙 (Ho.of (C.unit j))) ≫ ho (S.rightMap x') = ho (S.rightMap x) ≫ a := by
  let F : Ho (C.hom i j) ⥤ Ho (C.hom i j) := {
    obj x := .of (S.compose x.obj (C.unit j))
    map f := S.map f (𝟙 (Ho.of (C.unit j)))
    map_id _ := S.map_id _ _
    map_comp _ _ := by rw [← S.map_comp, Category.id_comp] }
  refine Ho.naturality F (𝟭 _) (fun x => ho (S.rightMap x)) ?_ a
  intro x x' u
  change S.map (ho u) (𝟙 (Ho.of (C.unit j))) ≫ ho _ = ho _ ≫ ho u
  rw [← ho_id, S.map_ho, ← ho_comp, ← ho_comp]
  unfold rightMap
  rw [S.aug_nat_assoc, C.right_naturality, Category.assoc]

/-! ## Associator -/

section
variable (x y z)

def augLeft : S.compose (S.compose x y) z ⟶ C.compose (S.R.obj x) (S.compose y z) :=
  C.map (S.augmentation (S.compose x y)) (𝟙 (S.R.obj z)) ≫
    (C.assoc (S.R.obj x) (S.R.obj y) (S.R.obj z)).hom

def augRight : S.compose x (S.compose y z) ⟶ C.compose (S.R.obj x) (S.compose y z) :=
  C.map (𝟙 (S.R.obj x)) (S.augmentation (S.compose y z))

lemma augLeft_weakEq : WeakEq (S.augLeft x y z) :=
  WeakEq.comp
    (S.map_weakEq (S.admissible_R _) (S.admissible _ _) (S.admissible_R _) (S.admissible_R _)
      (S.augmentation_weakEq _) (WeakEq.id _)) (WeakEq.iso _)

lemma augRight_weakEq : WeakEq (S.augRight x y z) :=
  S.map_weakEq (S.admissible_R _) (S.admissible_R _) (S.admissible_R _) (S.admissible _ _)
    (WeakEq.id _) (S.augmentation_weakEq _)

def assoc : Ho.of (S.compose (S.compose x y) z) ≅ Ho.of (S.compose x (S.compose y z)) :=
  (S.augLeft_weakEq x y z).isoHo ≪≫ (S.augRight_weakEq x y z).isoHo.symm

@[reassoc]
lemma assoc_augRight :
    (S.assoc x y z).hom ≫ ho (S.augRight x y z) = ho (S.augLeft x y z) := by
  change (ho (S.augLeft x y z) ≫ (S.augRight_weakEq x y z).isoHo.inv) ≫
    (S.augRight_weakEq x y z).isoHo.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

lemma augRight_nat (a : x ⟶ x') (b : y ⟶ y') (c : z ⟶ z') :
    S.tensor a (S.tensor b c) ≫ S.augRight x' y' z' =
      S.augRight x y z ≫ C.map (S.R.map a) (S.tensor b c) := by
  unfold tensor augRight compose
  rw [← C.map_comp, ← C.map_comp, S.eps_nat, Category.id_comp, Category.comp_id]

lemma augLeft_nat (a : x ⟶ x') (b : y ⟶ y') (c : z ⟶ z') :
    S.tensor (S.tensor a b) c ≫ S.augLeft x' y' z' =
      S.augLeft x y z ≫ C.map (S.R.map a) (S.tensor b c) := by
  unfold tensor augLeft compose
  rw [Category.assoc, ← C.assoc_naturality, ← C.map_comp_assoc, ← C.map_comp_assoc,
    S.eps_nat, Category.id_comp, Category.comp_id]

lemma assoc_nat_ho (a : x ⟶ x') (b : y ⟶ y') (c : z ⟶ z') :
    S.map (S.map (ho a) (ho b)) (ho c) ≫ (S.assoc x' y' z').hom =
      (S.assoc x y z).hom ≫ S.map (ho a) (S.map (ho b) (ho c)) := by
  simp only [map_ho]
  have := (S.augRight_weakEq x' y' z').isIso
  rw [← cancel_mono (ho (S.augRight x' y' z')), Category.assoc, S.assoc_augRight,
    Category.assoc, ← ho_comp, ← ho_comp, S.augRight_nat, S.augLeft_nat]
  rw [ho_comp, ho_comp, S.assoc_augRight_assoc]

open DerivedProduct in
lemma assoc_nat (a : DerivedHom x x') (b : DerivedHom y y') (c : DerivedHom z z') :
    S.map (S.map a b) c ≫ (S.assoc x' y' z').hom =
      (S.assoc x y z).hom ≫ S.map a (S.map b c) := by
  let F : Ho (C.hom i j × C.hom j k × C.hom k l) ⥤ Ho (C.hom i l) := {
    obj p := .of (S.compose (S.compose p.obj.1 p.obj.2.1) p.obj.2.2)
    map f := S.map (S.map (fst f) (fst (snd f))) (snd (snd f))
    map_id p := by cases p; simp only [HoAction.id, map_id]
    map_comp _ _ := by simp only [HoAction.comp, map_comp] }

  let G : Ho (C.hom i j × C.hom j k × C.hom k l) ⥤ Ho (C.hom i l) := {
    obj p := .of (S.compose p.obj.1 (S.compose p.obj.2.1 p.obj.2.2))
    map f := S.map (fst f) (S.map (fst (snd f)) (snd (snd f)))
    map_id p := by cases p; simp only [HoAction.id, map_id]
    map_comp _ _ := by simp only [HoAction.comp, map_comp] }
  have h := Ho.naturality F G (fun p => (S.assoc p.1 p.2.1 p.2.2).hom) (by
    intro p p' u
    dsimp only [F, G]
    rw [fst_ho, snd_ho, fst_ho, snd_ho]
    exact S.assoc_nat_ho u.1 u.2.1 u.2.2) (DerivedHom.pair a (DerivedHom.pair b c))
  simpa only [F, G, DerivedHom.fst_pair, DerivedHom.snd_pair] using h

/-! ## Lax localization -/

lemma augLeft_compat (x : C.hom i j) (y : C.hom j k) (z : C.hom k l) :
    S.tensor (S.aug x y) (𝟙 z) ≫ S.aug _ _ ≫ (C.assoc x y z).hom =
      S.augLeft x y z ≫ C.map (S.augmentation x) (S.aug y z) := by
  rw [S.aug_nat_assoc]
  unfold augLeft aug compose
  rw [Category.assoc, ← C.assoc_naturality, ← C.map_comp_assoc, ← C.map_comp_assoc,
    Category.id_comp, Category.comp_id]

lemma augRight_compat (x : C.hom i j) (y : C.hom j k) (z : C.hom k l) :
    S.tensor (𝟙 x) (S.aug y z) ≫ S.aug _ _ =
      S.augRight x y z ≫ C.map (S.augmentation x) (S.aug y z) := by
  rw [S.aug_nat]
  unfold augRight aug compose
  rw [← C.map_comp, ← C.map_comp, Category.id_comp, Category.comp_id]

lemma assoc_compat (x : C.hom i j) (y : C.hom j k) (z : C.hom k l) :
    S.map (ho (S.aug x y)) (𝟙 (Ho.of z)) ≫ ho (S.aug _ _) ≫ ho (C.assoc x y z).hom =
      (S.assoc x y z).hom ≫
        S.map (𝟙 (Ho.of x)) (ho (S.aug y z)) ≫ ho (S.aug _ _) := by
  rw [← ho_id, ← ho_id, S.map_ho, S.map_ho]
  simp only [← ho_comp]
  rw [S.augLeft_compat, S.augRight_compat, ho_comp, ho_comp, S.assoc_augRight_assoc]

def frame : BicategoryStruct I where
  hom i j := Ho (C.hom i j)
  unit i := .of (C.unit i)
  compose x y := .of (S.compose x.obj y.obj)
  map := S.map
  map_id x y := S.map_id x.obj y.obj
  map_comp := S.map_comp
  assoc x y z := S.assoc x.obj y.obj z.obj
  left x := (S.leftMap_weakEq x.obj).isoHo
  right x := (S.rightMap_weakEq x.obj).isoHo
  assoc_naturality := S.assoc_nat
  left_naturality := S.left_nat
  right_naturality := S.right_nat

def toFrame : LaxFunctor C S.frame (fun i => i) where
  obj := Ho.of
  map := ho
  map_id := ho_id
  map_comp := ho_comp
  unit i := 𝟙 (Ho.of (C.unit i))
  cmp x y := ho (S.aug x y)
  naturality a b := by
    change S.map (ho a) (ho b) ≫ ho (S.aug _ _) = ho (S.aug _ _) ≫ ho _
    rw [S.map_ho, ← ho_comp, ← ho_comp, S.aug_nat]
  assoc := S.assoc_compat
  left x := by
    change S.map (𝟙 (Ho.of (C.unit _))) (𝟙 (Ho.of x)) ≫
      ho (S.aug _ _) ≫ ho (C.left x).hom = ho (S.leftMap x)
    rw [S.map_id, Category.id_comp, leftMap, ho_comp]
  right x := by
    change S.map (𝟙 (Ho.of x)) (𝟙 (Ho.of (C.unit _))) ≫
      ho (S.aug _ _) ≫ ho (C.right x).hom = ho (S.rightMap x)
    rw [S.map_id, Category.id_comp, rightMap, ho_comp]

def coherenceLift : S.toFrame.CoherenceLift where
  admissible := S.Admissible
  unit := S.admissible_unit
  compose := S.admissible_compose
  unit_iso i := inferInstanceAs (IsIso (𝟙 (Ho.of (C.unit i))))
  cmp_iso hx hy := (S.aug_weakEq hx hy).isIso
  lift X :=
    let x := (show Ho _ from X).obj
    ⟨_, S.admissible_R x, ⟨(S.augmentation_weakEq x).isoHo.symm⟩⟩

/-- The derived bicategory. -/
def derive : BicategoryData I where
  toBicategoryStruct := S.frame
  pentagon := S.coherenceLift.pentagon
  triangle := S.coherenceLift.triangle

/-- Lax localization. -/
def localize : LaxFunctor C S.derive (fun i : I => i) :=
  S.toFrame

end Resolution

abbrev Resolution.reindex {C : BicategoryData I} [∀ i j, Relative (C.hom i j)]
    (S : Resolution C) {J : Type*} (r : J → I) : Resolution (C.reindex r) where
  Admissible := S.Admissible
  admissible_unit i := S.admissible_unit (r i)
  admissible_compose := S.admissible_compose
  map_weakEq := S.map_weakEq
  R := S.R
  eps := S.eps
  admissible_R := S.admissible_R
  eps_weakEq := S.eps_weakEq

end BicategoryData

end

end OAI.CategoryTheory.DG
