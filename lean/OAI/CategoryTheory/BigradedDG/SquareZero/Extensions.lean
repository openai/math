import OAI.CategoryTheory.DG.PointedDiagrams

/-!
We specify square-zero extensions with split weights and the Segal condition on their homology.
-/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG
universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

scoped instance arrowLike (X Y : Cochain) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Hom X Y) X Y)

variable {x y z a b : J}
variable (A : SplitDiagram J DG.DGCat)

abbrev Label (x) := (A.obj x).Obj

abbrev cell (i j : Label A x) : Cochain := (A.obj x).homComplex i j

def Mapped {f : x ⟶ y} (hf : Active f)
    (i : Label A x) (j : Label A y) : Prop :=
  (A.map hf).obj i = j

def SplitLabels {p : x ⟶ a} {q : x ⟶ b} (s : Cuts p q)
    (i : Label A x) (l : Label A a) (r : Label A b) : Prop :=
  (A.split s).obj i = (l, r)

abbrev cell_pair (i j k : Label A x) : Pairing (cell A j k) (cell A i j) (cell A i k) :=
  (A.obj x).comp i j k

abbrev cell_one (i : Label A x) : cell A i i := (A.obj x).unit i

/-- Blank-leaf scalar. -/
abbrev cell_unit (e : IsEmpty (Slot x)) (i j : Label A x) :
    cell A i j ⟶ 𝟙_ Cochain :=
  (A.unit e).hom.map i j

/-- Applying a functor, with named landing objects. -/
def homAt {X Y : DG.DGCat} (f : X ⟶ Y) {i j i' j'}
    (h : f.obj i = i') (k : f.obj j = j') : (X.homComplex i j) ⟶ (Y.homComplex i' j') := by
  subst i' j'
  exact f.map i j

abbrev cell_map {f : x ⟶ y} (hf : Active f) {i j i' j'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    (cell A i j) ⟶ (cell A i' j') :=
  homAt _ I J'

abbrev cell_split {p : x ⟶ a} {q : x ⟶ b} (s : Cuts p q)
    {i j i' j' i'' j''}
    (I : SplitLabels A s i i' i'') (J' : SplitLabels A s j j' j'') :
    (cell A i j) ⟶ (cell A i' j' ⊗ cell A i'' j'') :=
  homAt _ I J'

lemma Mapped.id (i : Label A x) :
    Mapped A (Active.id x) i i := by
  rw [Mapped, A.map_id]
  rfl

variable {A} in
lemma Mapped.comp {f : x ⟶ y} {g : y ⟶ z}
    {hf : Active f} {hg : Active g} {i i' i''}
    (e : Mapped A hf i i') (e' : Mapped A hg i' i'') :
    Mapped A (hf.comp hg) i i'' := by
  rw [Mapped, A.map_comp]
  exact (congrArg (A.map hg).obj e).trans e'

variable {A} in
lemma SplitLabels.flip {p : x ⟶ a} {q : x ⟶ b} {s : Cuts p q} {i l r}
    (e : SplitLabels A s i l r) :
    SplitLabels A s.flip i r l := by
  rw [SplitLabels, A.flip]
  exact congrArg Prod.swap e

/-- A nonvanishing cut of weights. -/
def SplitsWeight (x y z : Bool) := x.toNat = y.toNat + z.toNat

lemma SplitsWeight.l (y) : SplitsWeight y y false := by simp [SplitsWeight]

lemma SplitsWeight.r (y) : SplitsWeight y false y := by simp [SplitsWeight]

lemma SplitsWeight.nil : SplitsWeight false false false := rfl

lemma SplitsWeight.flip {x y z} (d : SplitsWeight x y z) : SplitsWeight x z y :=
  Eq.trans d (add_comm _ _)

/-- Raw homogeneous coordinates. -/
structure ExtensionData where
  component (w : Bool) (x : J) (i j : Label A x) : Cochain
  left (w : Bool) (x i j k) : Pairing (cell A j k) (component w x i j) (component w x i k)
  right (w : Bool) (x i j k) : Pairing (component w x j k) (cell A i j) (component w x i k)
  map (w : Bool) {x y : J} {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    (component w x i j) ⟶ (component w y i' j')
  split {w m n} (δ : SplitsWeight w m n) {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (s : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A s i i' i'') (J' : SplitLabels A s j j' j'') :
    (component w x i j) ⟶ (component m a i' j' ⊗ component n b i'' j'')
  augmentation (x i j) : component false x i j ⟶ cell A i j

variable {A}

/-- All the homogeneous laws literally typed on label diagrams. -/
structure Laws (s : ExtensionData A) : Prop where

  left_one (w : Bool) (x i j v) : (s.left w x i j j).e (cell_one A j) v = v
  right_one (w : Bool) (x i j v) : (s.right w x i i j).e v (cell_one A i) = v
  left_left (w : Bool) (x i j k l a b c) :
    (s.left w x i k l).e a ((s.left w x i j k).e b c) =
      (s.left w x i j l).e ((cell_pair A j k l).e a b) c
  left_right (w : Bool) (x i j k l a b c) :
    (s.left w x i k l).e a ((s.right w x i j k).e b c) =
      (s.right w x i j l).e ((s.left w x j k l).e a b) c
  right_right (w : Bool) (x i j k l a b c) :
    (s.right w x i k l).e a ((cell_pair A i j k).e b c) =
      (s.right w x i j l).e ((s.right w x j k l).e a b) c

  map_left (w : Bool) {x y : J} {f : x ⟶ y} (hf : Active f) {i j k i' j' k'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') (K : Mapped A hf k k') (u v) :
    s.map w hf I K ((s.left w x i j k).e u v) =
      (s.left w y i' j' k').e (cell_map A hf J' K u) (s.map w hf I J' v)
  map_right (w : Bool) {x y : J} {f : x ⟶ y} (hf : Active f) {i j k i' j' k'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') (K : Mapped A hf k k') (u v) :
    s.map w hf I K ((s.right w x i j k).e u v) =
      (s.right w y i' j' k').e (s.map w hf J' K u) (cell_map A hf I J' v)
  map_id (w : Bool) (x : J) (i j) :
    s.map w (Active.id x) (.id A i) (.id A j) = 𝟙 (s.component w x i j)
  map_comp (w : Bool) {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
    (hf : Active f) (hg : Active g)
    {i j i' j' i'' j''} (I : Mapped A hf i i') (J' : Mapped A hf j j')
    (K : Mapped A hg i' i'') (L : Mapped A hg j' j'') :
    s.map w (hf.comp hg) (I.comp K) (J'.comp L) = s.map w hf I J' ≫ s.map w hg K L

  ideal_zero_empty {x : J} (h : IsEmpty (Slot x)) (i j) (v : s.component true x i j) : v = 0
  split_left {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j k i' j' k' i'' j'' k''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') (K : SplitLabels A d k k' k'') (u v) :
    s.split δ d I K ((s.left w x i j k).e u v) =
      (Tensor.pair (s.left wa a i' j' k') (s.left wb b i'' j'' k'')).e
        (cell_split A d J' K u) (s.split δ d I J' v)
  split_right {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j k i' j' k' i'' j'' k''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') (K : SplitLabels A d k k' k'') (u v) :
    s.split δ d I K ((s.right w x i j k).e u v) =
      (Tensor.pair (s.right wa a i' j' k') (s.right wb b i'' j'' k'')).e
        (s.split δ d J' K u) (cell_split A d I J' v)

  flip {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    s.split δ.flip d.flip I.flip J'.flip = s.split δ d I J' ≫ (β_ _ _).hom
  cons (w : Bool) {x e : J} {p : x ⟶ e} {q : x ⟶ x} (d : Cuts p q) (eq : q = 𝟙 x)
    (he : IsEmpty (Slot e)) {i j i' j'}
    (I : SplitLabels A d i i' i) (J' : SplitLabels A d j j' j) :
    s.split (.r w) d I J' ≫ (s.augmentation _ _ _ ≫ cell_unit A he i' j') ▷ s.component w x i j = (λ_ _).inv
  natural {w wa wb} (δ : SplitsWeight w wa wb)
    {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)
    {i j k l' m n i' j' k' l'' m' n'}
    (I : SplitLabels A cx i k m) (J' : SplitLabels A cx j l' n)
    (K : SplitLabels A cy i' k' m') (L : SplitLabels A cy j' l'' n')
    (P : Mapped A hf i i') (Q : Mapped A hf j j')
    (U : Mapped A hl k k') (V : Mapped A hl l' l'')
    (W : Mapped A hr m m') (Z : Mapped A hr n n') :
    s.map w hf P Q ≫ s.split δ cy K L =
      s.split δ cx I J' ≫ (s.map wa hl U V ⊗ₘ s.map wb hr W Z)

  coassoc {w wa wb wc w₁ w₂} (dd₀ : SplitsWeight w₁ wa wb) (de₀ : SplitsWeight w₂ wb wc)
    (df₀ : SplitsWeight w w₁ wc) (dg₀ : SplitsWeight w wa w₂)
    {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {t : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c}
    (d : Cuts p q) (e : Cuts r t) (f : Cuts i h) (g : Cuts l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ t = h)
    {X Y U V α β γ δ η κ S T}
    (df : SplitLabels A f X U η) (df' : SplitLabels A f Y V κ)
    (dd : SplitLabels A d U α γ) (dd' : SplitLabels A d V β δ)
    (dg : SplitLabels A g X α S) (dg' : SplitLabels A g Y β T)
    (de : SplitLabels A e S γ η) (de' : SplitLabels A e T δ κ) :
    s.split df₀ f df df' ≫ s.split dd₀ d dd dd' ▷ s.component wc c η κ ≫
      (α_ _ _ _).hom =
      s.split dg₀ g dg dg' ≫ s.component wa a α β ◁ s.split de₀ e de de'

  augmentation_left (x i j k u v) :
    s.augmentation x i k ((s.left false x i j k).e u v) =
      (cell_pair A i j k).e u (s.augmentation x i j v)
  augmentation_right (x i j k u v) :
    s.augmentation x i k ((s.right false x i j k).e u v) =
      (cell_pair A i j k).e (s.augmentation x j k u) v
  augmentation_map {x y : J} {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    s.augmentation x i j ≫ cell_map A hf I J' =
      s.map false hf I J' ≫ s.augmentation y i' j'
  augmentation_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    s.augmentation x i j ≫ cell_split A d I J' =
      s.split .nil d I J' ≫ (s.augmentation a i' j' ⊗ₘ s.augmentation b i'' j'')

variable (A) in
structure Extension extends ExtensionData A where
  laws : Laws toExtensionData

def BijectiveFace (s : ExtensionData A) : Prop :=
  ∀ x i j, Function.Bijective (s.augmentation x i j)

structure ExtensionMap (s t : ExtensionData A) where
  app (w x i j) : s.component w x i j ⟶ t.component w x i j
  left (w x i j k u v) :
    app w x i k ((s.left w x i j k).e u v) =
      (t.left w x i j k).e u (app w x i j v)
  right (w x i j k u v) :
    app w x i k ((s.right w x i j k).e u v) =
      (t.right w x i j k).e (app w x j k u) v
  map (w) {x y : J} {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    app w x i j ≫ t.map w hf I J' =
      s.map w hf I J' ≫ app w y i' j'
  split {w wa wb} (δ : SplitsWeight w wa wb)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    app w x i j ≫ t.split δ d I J' =
      s.split δ d I J' ≫ (app wa a i' j' ⊗ₘ app wb b i'' j'')
  augmentation (x i j) :
    app false x i j ≫ t.augmentation x i j = s.augmentation x i j

abbrev Extension.Hom (s t : Extension A) := ExtensionMap s.toExtensionData t.toExtensionData

variable {X Y Z : Cochain}

lemma app_comp (f : X ⟶ Y) (g : Y ⟶ Z) (v) : (f ≫ g) v = g (f v) := rfl

namespace ExtensionMap

open Category
variable {s t u v : ExtensionData A}

def id (s : ExtensionData A) : ExtensionMap s s where
  app _ _ _ _ := 𝟙 _
  left := by intros; rfl
  right := by intros; rfl
  map := by intros; simp
  split := by intros; simp
  augmentation := by intros; simp

def comp (f : ExtensionMap s t) (g : ExtensionMap t u) : ExtensionMap s u where
  app w x i j := f.app w x i j ≫ g.app w x i j
  left := by intros; rw [app_comp, f.left, g.left]; rfl
  right := by intros; rw [app_comp, f.right, g.right]; rfl
  map := by intros; rw [assoc,g.map,← assoc,f.map,assoc]
  split := by intros; rw [assoc,g.split,← assoc,f.split,assoc,tensorHom_comp_tensorHom]
  augmentation := by intros; rw [assoc,g.augmentation,f.augmentation]

end ExtensionMap

end

end OAI.CategoryTheory.BigradedDG.SquareZero

/-! ## Joint Segal and span tests -/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG
universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

variable {A : SplitDiagram J DG.DGCat}

variable {X Y Z : Cochain}

open Function

/-- Joint quasi-isomorphism to two factors. -/
def HomologyProduct (f : X ⟶ Y) (g : X ⟶ Z) : Prop :=
  Function.Bijective (fun x => (Morita.CohomologyMap.ofMap f x, Morita.CohomologyMap.ofMap g x))

/-- Segal test. -/
structure SegalCondition (s : ExtensionData A) : Prop where
  onBase {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    (s.split .nil d I J').QuasiIso
  ideal {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    HomologyProduct (s.split (.l true) d I J') (s.split (.r true) d I J')

/-- Quotient quasi-isomorphism (tested with any quotient witness). -/
def Successive (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (W : Cochain) (p : Y ⟶ W) (q : W ⟶ Z), g = p ≫ q ∧ Surjective p ∧
    (∀ y, p y = 0 ↔ ∃ x, f x = y) ∧ q.QuasiIso

/-- A filtered object. -/
structure ExtensionFiltration (A : SplitDiagram J DG.DGCat) where
  all : Extension A
  part : ℕ → Extension A
  up (n) : (part n).Hom (part (n+1))
  send (n) : (part n).Hom all
  square (n x i j) :
    (up n).app true x i j ≫ (send (n+1)).app true x i j = (send n).app true x i j
  injective (n x i j) : Injective ((send n).app true x i j)
  exhaustive (x i j y) : ∃ n z, (send n).app true x i j z = y

/-- A comparison, target to be split into a system of layers. -/
structure FilteredComparison (source : Extension A) (steps : ℕ → Extension A) where
  filtration : ExtensionFiltration A
  totalMap : filtration.all.Hom source
  stepMap (n) : (filtration.part n).Hom (steps n)
  quasiIso (x i j) : (totalMap.app true x i j).QuasiIso
  zero (x i j) : ((stepMap 0).app true x i j).QuasiIso
  succ (n x i j) : Successive ((filtration.up n).app true x i j) ((stepMap (n+1)).app true x i j)

lemma hm_comp (f : X ⟶ Y) (g : Y ⟶ Z) (v) :
    Morita.CohomologyMap.ofMap (f ≫ g) v = Morita.CohomologyMap.ofMap g
      (Morita.CohomologyMap.ofMap f v) := by
  change mapH (Algebra.BigradedComplex.CochainMap.comp g f) v = _
  rw [mapH_comp]; rfl

lemma hm_id (v) : Morita.CohomologyMap.ofMap (𝟙 X) v = v := by
  change mapH X.id v = _
  rw [mapH_id]; rfl

lemma hm_quasiIso (f : X ⟶ Y) :
    f.QuasiIso ↔ Bijective (Morita.CohomologyMap.ofMap f) :=
  quasi_iff_total f

lemma quasiIso_comp_left {f : X ⟶ Y} (p : f.QuasiIso) (g : Y ⟶ Z) :
    (f ≫ g).QuasiIso ↔ g.QuasiIso := by
  rw [hm_quasiIso, hm_quasiIso, funext (hm_comp _ _)]
  exact ((hm_quasiIso _).mp p).of_comp_iff _

lemma quasiIso_comp_right (f : X ⟶ Y) {g : Y ⟶ Z} (p : g.QuasiIso) :
    (f ≫ g).QuasiIso ↔ f.QuasiIso := by
  rw [hm_quasiIso, hm_quasiIso, funext (hm_comp _ _)]
  exact ((hm_quasiIso _).mp p).of_comp_iff' _

variable {X' Y' Z' : Cochain}

theorem HomologyProduct.pre {a : X ⟶ X'} (ha : a.QuasiIso)
    {f : X' ⟶ Y} {g : X' ⟶ Z} :
    HomologyProduct (a ≫ f) (a ≫ g) ↔ HomologyProduct f g := by
  simp only [HomologyProduct, hm_comp]
  exact ((hm_quasiIso _).mp ha).of_comp_iff (fun x => (Morita.CohomologyMap.ofMap f x,
        Morita.CohomologyMap.ofMap g x))

theorem HomologyProduct.post {f : X ⟶ Y} {g : X ⟶ Z}
    {a : Y ⟶ Y'} {b : Z ⟶ Z'} (ha : a.QuasiIso) (hb : b.QuasiIso) :
    HomologyProduct (f ≫ a) (g ≫ b) ↔ HomologyProduct f g := by
  simp only [HomologyProduct, hm_comp]
  exact (((hm_quasiIso _).mp ha).prodMap ((hm_quasiIso _).mp hb)).of_comp_iff'
    (fun x => (Morita.CohomologyMap.ofMap f x, Morita.CohomologyMap.ofMap g x))

lemma quasiIso_tensor {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f.QuasiIso) (hg : g.QuasiIso) :
    (f ⊗ₘ g).QuasiIso := Tensor.quasi _ _ hf hg

theorem ExtensionMap.segalCondition {s t : ExtensionData A} (f : ExtensionMap s t)
    (h : ∀ w x i j, (f.app w x i j).QuasiIso) :
    SegalCondition s ↔ SegalCondition t := by
  constructor
  · intro h0
    constructor
    · intros
      rw [← quasiIso_comp_left (h _ _ _ _), f.split,
        quasiIso_comp_right _ (quasiIso_tensor (h _ _ _ _) (h _ _ _ _))]
      apply h0.onBase
    · intros
      rw [← HomologyProduct.pre (h _ _ _ _), f.split, f.split, HomologyProduct.post]
      · apply h0.ideal
      all_goals apply Tensor.quasi <;> apply h
  · intro h0
    constructor
    · intros
      rw [← quasiIso_comp_right _ (quasiIso_tensor (h _ _ _ _) (h _ _ _ _)),
        ← f.split, quasiIso_comp_left (h _ _ _ _)]
      apply h0.onBase
    · intros
      rw [← HomologyProduct.post (quasiIso_tensor (h _ _ _ _) (h _ _ _ _))
          (quasiIso_tensor (h _ _ _ _) (h _ _ _ _)),
        ← f.split, ← f.split, HomologyProduct.pre (h _ _ _ _)]
      apply h0.ideal

lemma Successive.post {f : X ⟶ Y} {g : Y ⟶ Z} (h : Successive f g)
    {a : Z ⟶ X'} (ha : a.QuasiIso) :
    Successive f (g ≫ a) := by
  obtain ⟨W, p, q, rfl, p₁, p₂, hq⟩ := h
  exact ⟨W, p, q ≫ a, Category.assoc .., p₁, p₂, (quasiIso_comp_left hq _).mpr ha⟩

open DG.Chains

lemma hm_zero (v) : Morita.CohomologyMap.ofMap (0 : X ⟶ Y) v = 0 := by
  obtain ⟨x, h, rfl⟩ := X.surj v
  change mapH _ _ = _
  rw [mapH_cl]
  exact Y.cl_zero _

lemma hm_add (f g : X ⟶ Y) (v) :
    Morita.CohomologyMap.ofMap (f + g) v = Morita.CohomologyMap.ofMap f v +
      Morita.CohomologyMap.ofMap g v := by
  obtain ⟨x, h, rfl⟩ := X.surj v
  change mapH _ _ = mapH _ _ + mapH _ _
  rw [mapH_cl, mapH_cl, mapH_cl]
  exact Y.cl_add _ _

lemma HomologyProduct.ofInverse (f : X ⟶ Y) (g : X ⟶ Z)
    (a : Y ⟶ X) (b : Z ⟶ X)
    (e : (f ≫ a) + (g ≫ b) = 𝟙 X)
    (fa : a ≫ f = 𝟙 Y) (gb : b ≫ g = 𝟙 Z)
    (fb : b ≫ f = 0) (ga : a ≫ g = 0) :
    HomologyProduct f g := by
  constructor
  · intro x y h
    obtain ⟨u, v⟩ := Prod.mk.inj h
    rw [← hm_id x, ← hm_id y, ← e, hm_add, hm_add]
    simp only [hm_comp, u, v]
  · rintro ⟨y, z⟩
    refine ⟨Morita.CohomologyMap.ofMap a y + Morita.CohomologyMap.ofMap b z, ?_⟩
    simp only [map_add, ← hm_comp, fa, gb, fb, ga, hm_zero, hm_id, add_zero, zero_add]

end

end OAI.CategoryTheory.BigradedDG.SquareZero
