import OAI.CategoryTheory.BigradedDG.SquareZero.BaseDiagram

/-!
Compatible presentations of labeled cells assemble into a diagram respecting units and coproducts.
-/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG
universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

open FilteredDG
variable {c : GradingBounds}

open Category

def TransportsHom {X Y : FilteredCat c} (f : X ⟶ Y) (i j : X.Obj) (k l : Y.Obj)
    (a : totalHom X i j ⟶ totalHom Y k l) : Prop :=
  HomTransport f.underlying i j k l a

namespace TransportsHom

variable {X Y Z : FilteredCat c} {f : X ⟶ Y}
  {i j : X.Obj} {k l : Y.Obj} {m n : Z.Obj}
  {a : totalHom X i j ⟶ totalHom Y k l}

lemma one (X : FilteredCat c) (i j : X.Obj) :
    TransportsHom (𝟙 X) i j i j (𝟙 (totalHom X i j)) :=
  HomTransport.one _ _ _

lemma comp (t : TransportsHom f i j k l a) {g : Y ⟶ Z} {b} (s : TransportsHom g k l m n b) :
    TransportsHom (f ≫ g) i j m n (a ≫ b) :=
  HomTransport.comp t s

lemma found (f : X ⟶ Y) (h : f.underlying.obj i = k) (e : f.underlying.obj j = l) :
    ∃ a, TransportsHom f i j k l a :=
  ⟨_, HomTransport.hit _ h e⟩

lemma right (t : TransportsHom f i j k l a) (Z : FilteredCat c) (m n : Z.Obj) :
    ∃ b, TransportsHom (f ▷ Z) (i, m) (j, n) (k, m) (l, n) b :=
  found _ (congrArg (·, m) (HomTransport.fst t)) (congrArg (·, n) (HomTransport.snd t))

lemma left (t : TransportsHom f i j k l a) (Z : FilteredCat c) (m n : Z.Obj) :
    ∃ b, TransportsHom (Z ◁ f) (m, i) (n, j) (m, k) (n, l) b :=
  found _ (congrArg (m,·) (HomTransport.fst t)) (congrArg (n,·) (HomTransport.snd t))

lemma tensor (t : TransportsHom f i j k l a) {X' Y' : FilteredCat c} {g : X' ⟶ Y'}
    {i' j' k' l' b} (s : TransportsHom g i' j' k' l' b) :
    ∃ d, TransportsHom (f ⊗ₘ g) (i, i') (j, j') (k, k') (l, l') d :=
  found _ (congrArg₂ Prod.mk (HomTransport.fst t) (HomTransport.fst s))
          (congrArg₂ Prod.mk (HomTransport.snd t) (HomTransport.snd s))

lemma braid (X Y : FilteredCat c) (i j k l) :
    ∃ b, TransportsHom (β_ X Y).hom (i, k) (j, l) (k, i) (l, j) b := found _ rfl rfl

lemma unitor (X : FilteredCat c) (i j) :
    ∃ b, TransportsHom (λ_ X).inv i j (⟨⟩, i) (⟨⟩, j) b := found _ rfl rfl

lemma assoc (X Y Z : FilteredCat c) (i j k l m n) :
    ∃ b, TransportsHom (α_ X Y Z).hom ((i, k), m) ((j, l), n) (i, (k, m)) (j, (l, n)) b :=
  found _ rfl rfl

lemma ext {g : X ⟶ Y}
    (h : ∀ i j, ∃ k l a b, TransportsHom f i j k l a ∧ TransportsHom g i j k l b ∧ a = b) :
    f = g := by
  refine FilteredCat.hom_ext (HomTransport.ext (fun i j => ?_))
  obtain ⟨_, _, _, _, t, u, rfl⟩ := h i j
  exact ⟨_, _, _, t, u⟩

end TransportsHom

section

variable {M M' N N' P : Cochain} {X Y Z X' Y' : FilteredCat c}
  {i j : X.Obj} {k l : Y.Obj}
  {i' j' : X'.Obj} {k' l' : Y'.Obj}

def box (f : M ⟶ totalHom X i j) (g : N ⟶ totalHom Y k l) :
    M ⊗ N ⟶ totalHom (X ⊗ Y) (i, k) (j, l) :=
  (f ⊗ₘ g) ≫ pack X Y i j k l

variable (f : M ⟶ totalHom X i j) (g : N ⟶ totalHom Y k l)

lemma box_pre (a : M' ⟶ M) (b : N' ⟶ N) :
    box (a ≫ f) (b ≫ g) = (a ⊗ₘ b) ≫ box f g := by
  rw [box, box, ← tensorHom_comp_tensorHom, assoc]

lemma box_pre₁ (a : M' ⟶ M) :
    box (a ≫ f) g = (a ▷ N) ≫ box f g := by
  simpa using box_pre f g a (𝟙 _)

lemma box_pre₂ (b : N' ⟶ N) :
    box f (b ≫ g) = (M ◁ b) ≫ box f g := by
  simpa using box_pre f g (𝟙 _) b

lemma box_add₁ (f' : M ⟶ totalHom X i j) :
    box (f + f') g = box f g + box f' g := by
  rw [box, tensor_add_left, Preadditive.add_comp]; rfl

lemma box_add₂ (g' : N ⟶ totalHom Y k l) :
    box f (g + g') = box f g + box f g' := by
  rw [box, tensor_add_right, Preadditive.add_comp]; rfl

lemma box_zero₁ : box (0 : M ⟶ totalHom X i j) g = 0 := by
  rw [box, tensor_zero_left, Limits.zero_comp]

end

section

variable {M N P : Cochain} {X Y Z X' Y' : FilteredCat c}
  {i j : X.Obj} {k l : Y.Obj} {m n : Z.Obj}
  {i' j' : X'.Obj} {k' l' : Y'.Obj}
  {F : X ⟶ X'} {G : Y ⟶ Y'}

lemma box_post {a b t}
    (A : TransportsHom F i j i' j' a) (B : TransportsHom G k l k' l' b)
    (T : TransportsHom (F ⊗ₘ G) (i, k) (j, l) (i', k') (j', l') t)
    (f : M ⟶ totalHom X i j) (g : N ⟶ totalHom Y k l) :
    box f g ≫ t = box (f ≫ a) (g ≫ b) := by
  rw [box, assoc, ← pack_natural A B T, ← assoc, tensorHom_comp_tensorHom]
  rfl

lemma box_post₁ {a t}
    (A : TransportsHom F i j i' j' a)
    (T : TransportsHom (F ▷ Y) (i, k) (j, l) (i', k) (j', l) t)
    (f : M ⟶ totalHom X i j) (g : N ⟶ totalHom Y k l) :
    box f g ≫ t = box (f ≫ a) g := by
  rw [box, assoc, pack_right A T, ← assoc, ← tensorHom_id, tensorHom_comp_tensorHom, comp_id]
  rfl

lemma box_post₂ {b t}
    (B : TransportsHom G k l k' l' b)
    (T : TransportsHom (X ◁ G) (i, k) (j, l) (i, k') (j, l') t)
    (f : M ⟶ totalHom X i j) (g : N ⟶ totalHom Y k l) :
    box f g ≫ t = box f (g ≫ b) := by
  rw [box, assoc, pack_left B T, ← assoc, ← id_tensorHom, tensorHom_comp_tensorHom, comp_id]
  rfl

lemma box_braid {t}
    (T : TransportsHom (β_ X Y).hom (i, k) (j, l) (k, i) (l, j) t)
    (f : M ⟶ totalHom X i j) (g : N ⟶ totalHom Y k l) :
    box f g ≫ t = (β_ M N).hom ≫ box g f := by
  rw [box, assoc, pack_braid T, ← assoc, BraidedCategory.braiding_naturality, assoc]
  rfl

lemma box_unitor {t}
    (T : TransportsHom (λ_ X).inv i j (⟨⟩, i) (⟨⟩, j) t)
    (f : M ⟶ totalHom X i j) :
    (λ_ M).inv ≫ box (𝟙 (totalHom (𝟙_ (FilteredCat c)) ⟨⟩ ⟨⟩)) f = f ≫ t := by
  erw [box, id_tensorHom, ← pack_unitor T]
  exact (leftUnitor_inv_naturality_assoc f _).symm

lemma box_empty (p : N ⟶ 𝟙_ Cochain) (f : M ⟶ totalHom X i j) :
    box (X := 𝟙_ (FilteredCat c)) (i := ⟨⟩) (j := ⟨⟩) p f =
      (p ▷ M) ≫ box (𝟙 (totalHom (𝟙_ (FilteredCat c)) ⟨⟩ ⟨⟩)) f := by
  erw [← box_pre₁, comp_id]

lemma box_assoc {t}
    (T : TransportsHom (α_ X Y Z).hom ((i, k), m) ((j, l), n) (i, (k, m)) (j, (l, n)) t)
    (f : M ⟶ totalHom X i j) (g : N ⟶ totalHom Y k l) (h : P ⟶ totalHom Z m n) :
    box (box f g) h ≫ t = (α_ M N P).hom ≫ box f (box g h) := by
  have L :
      box (box f g) h =
        ((f ⊗ₘ g) ⊗ₘ h) ≫
          pack X Y i j k l ▷ totalHom Z m n ≫
          pack (X ⊗ Y) Z (i, k) (j, l) m n := by
    rw [box, ← assoc, ← tensorHom_id, tensorHom_comp_tensorHom, comp_id]; rfl
  have R :
      box f (box g h) =
        (f ⊗ₘ (g ⊗ₘ h)) ≫
          totalHom X i j ◁ pack Y Z k l m n ≫
          pack X (Y ⊗ Z) i j (k, m) (l, n) := by
    rw [box, ← assoc, ← id_tensorHom, tensorHom_comp_tensorHom, comp_id]; rfl
  rw [L, R, assoc, assoc, pack_assoc T, ← assoc, associator_naturality, assoc]

end

section
variable {X Y Z : FilteredCat c} {i j k l m n} {M N P MN NP S : Cochain}

private lemma paste {t}
    (T : TransportsHom (α_ X Y Z).hom ((i, k), m) ((j, l), n) (i, (k, m)) (j, (l, n)) t)
    (a : M ⟶ totalHom X i j) (b : N ⟶ totalHom Y k l) (c : P ⟶ totalHom Z m n)
    {f : S ⟶ MN ⊗ P} {g : S ⟶ M ⊗ NP}
    {d : MN ⟶ M ⊗ N} {e : NP ⟶ N ⊗ P}
    (h : f ≫ (d ▷ P) ≫ (α_ _ _ _).hom = g ≫ M ◁ e) :
    f ≫ box (d ≫ box a b) c ≫ t =
      g ≫ box a (e ≫ box b c) := by
  rw [box_pre₁, box_pre₂, assoc, box_assoc T, ← assoc (d ▷ P), ← assoc, h, assoc]

end

section

variable (A : SplitDiagram J DG.DGCat)
  {x y z a b : J}

lemma move {f : x ⟶ y} (hf : Active f) (i) : ∃ j, Mapped A hf i j := ⟨_, rfl⟩

lemma cut {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) (i) :
    ∃ j k, SplitLabels A d i j k := ⟨_, _, rfl⟩

lemma map_homTransport {f : x ⟶ y} (hf : Active f)
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    HomTransport (A.map hf) i j i' j' (cell_map A hf I J') :=
  .hit ..

lemma move_id (x i j) :
    cell_map A (Active.id x) (.id A i) (.id A j) = 𝟙 _ :=
  (map_homTransport ..).same (.one ..) (A.map_id x)

lemma map_cat {f : x ⟶ y} {g : y ⟶ z}
    (hf : Active f) (hg : Active g) {i j i' j' i'' j''}
    (I : Mapped A hf i i') (J' : Mapped A hf j j')
    (K : Mapped A hg i' i'') (L : Mapped A hg j' j'') :
    cell_map A (hf.comp hg) (I.comp K) (J'.comp L) =
      cell_map A hf I J' ≫ cell_map A hg K L :=
  (map_homTransport ..).same
    ((map_homTransport A hf I J').comp (map_homTransport A hg K L)) (A.map_comp hf hg)

lemma unit_homTransport (e : IsEmpty (Slot x)) (i j) :
    HomTransport (A.unit e).hom i j ⟨⟩ ⟨⟩ (cell_unit A e i j) :=
  .refl ..

lemma map_empty {f : x ⟶ y} (hf : Active f)
    (e : IsEmpty (Slot x)) (e' : IsEmpty (Slot y))
    {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    cell_map A hf I J' ≫ cell_unit A e' i' j' = cell_unit A e i j :=
  ((map_homTransport A hf I J').comp (unit_homTransport ..)).same (unit_homTransport ..)
    (A.unit_natural hf e e')

lemma cut_homTransport {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    HomTransport (A.split d) i j (i', i'') (j', j'') (cell_split A d I J') :=
  .hit ..

lemma cut_flip {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q)
    {i j i' j' i'' j''} (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'') :
    cell_split A d.flip I.flip J'.flip = cell_split A d I J' ≫ (β_ _ _).hom :=
  (cut_homTransport ..).same
    ((cut_homTransport A d I J').comp (.refl (β_ (A.obj a) (A.obj b)).hom _ _))
    (A.flip d)

section Cons

variable {p : x ⟶ a} {q : x ⟶ x}
    (d : Cuts p q) (eq : q = 𝟙 x) (he : IsEmpty (Slot a))

include eq he

lemma cons_label (i) : ∃ i', SplitLabels A d i i' i := by
  have h :
      Prod.snd ((A.split d ≫ (A.unit he).hom ▷ A.obj x).obj i) = i := by
    rw [A.cons d eq]; rfl
  exact ⟨_, Prod.ext rfl h⟩

lemma cut_cons {i j i' j'} (I : SplitLabels A d i i' i) (J' : SplitLabels A d j j' j) :
    cell_split A d I J' ≫ cell_unit A he i' j' ▷ cell A i j =
      (λ_ _).inv :=
  ((cut_homTransport A d I J').comp ((unit_homTransport A he i' j').right (A.obj x) i j)).same
    (.refl (λ_ (A.obj x)).inv _ _) (A.cons d eq he)

end Cons

section Natural

variable {a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)

include el er

lemma natural_label (i) :
    ∃ k m i' k' m', SplitLabels A cx i k m ∧ SplitLabels A cy i' k' m' ∧
      Mapped A hf i i' ∧ Mapped A hl k k' ∧ Mapped A hr m m' :=
  ⟨_, _, _, _, _, rfl,
    show (A.map hf ≫ A.split cy).obj i = _
    by rw [A.natural cx cy hf hl hr el er]; rfl, rfl,rfl,rfl⟩

lemma cut_natural
    {i j k l' m n i' j' k' l'' m' n'}
    (I : SplitLabels A cx i k m) (J' : SplitLabels A cx j l' n)
    (K : SplitLabels A cy i' k' m') (L : SplitLabels A cy j' l'' n')
    (P : Mapped A hf i i') (Q : Mapped A hf j j')
    (U : Mapped A hl k k') (V : Mapped A hl l' l'')
    (W : Mapped A hr m m') (Z : Mapped A hr n n') :
    cell_map A hf P Q ≫ cell_split A cy K L =
      cell_split A cx I J' ≫ (cell_map A hl U V ⊗ₘ cell_map A hr W Z) :=
  ((map_homTransport A hf P Q).comp (cut_homTransport A cy K L)).same
    ((cut_homTransport A cx I J').comp ((map_homTransport A hl U V).tensor
          (map_homTransport A hr W Z)))
    (A.natural cx cy hf hl hr el er)

end Natural

variable {ab bc c' : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {t : bc ⟶ c'}
    {l : x ⟶ a} {h : x ⟶ c'}
    (d : Cuts p q) (e : Cuts r t) (f : Cuts i h) (g : Cuts l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ t = h)
include e₁ e₂ e₃

lemma coassoc_label (X) :
    ∃ U η α γ S, SplitLabels A f X U η ∧ SplitLabels A d U α γ ∧
      SplitLabels A g X α S ∧ SplitLabels A e S γ η := by
  have hh := congrArg
    (fun k : A.obj x ⟶ A.obj a ⊗ A.obj b ⊗ A.obj c' => k.obj X)
    (A.coassoc d e f g e₁ e₂ e₃).symm
  exact ⟨_, _, _, _, _, rfl, rfl,
    Prod.ext (without_expected_type congrArg Prod.fst hh) rfl,
    without_expected_type congrArg Prod.snd hh⟩

lemma cut_coassoc
    {X Y U V α β γ δ η κ S T}
    (df : SplitLabels A f X U η) (df' : SplitLabels A f Y V κ)
    (dd : SplitLabels A d U α γ) (dd' : SplitLabels A d V β δ)
    (dg : SplitLabels A g X α S) (dg' : SplitLabels A g Y β T)
    (de : SplitLabels A e S γ η) (de' : SplitLabels A e T δ κ) :
    cell_split A f df df' ≫ (cell_split A d dd dd' ▷ cell A η κ) ≫
      (α_ _ _ _).hom =
      cell_split A g dg dg' ≫ cell A α β ◁ cell_split A e de de' :=
  ((cut_homTransport A f df df').comp
    (((cut_homTransport A d dd dd').right (A.obj c') η κ).comp
      (.refl (α_ (A.obj a) (A.obj b) (A.obj c')).hom _ _))).same
    ((cut_homTransport A g dg dg').comp ((cut_homTransport A e de de').left (A.obj a) α β))
    (A.coassoc d e f g e₁ e₂ e₃)

end

variable {A : SplitDiagram J DG.DGCat} {D : FilteredDiagram J c}
  {x y a b : J} {s : Extension A}

section
variable (t : BaseMap A D)

lemma BaseMap.steps {f : x ⟶ y} (hf : Active f) {i j i' j'}
    (I : Mapped A hf i i') (J' : Mapped A hf j j') :
    TransportsHom (D.map hf) (t.index i) (t.index j) (t.index i') (t.index j') (t.action hf I J') :=
  t.homTransport_action ..

lemma BaseMap.transports_unit (e : IsEmpty (Slot x)) (i j) :
    TransportsHom (D.unit e).hom (t.index i) (t.index j) ⟨⟩ ⟨⟩ (t.counit e i j) :=
  t.homTransport_counit ..

variable {p : x ⟶ a} {q : x ⟶ b}
    (d : Cuts p q) {i j i' j' i'' j''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'')

lemma BaseMap.transports_split :
    TransportsHom (D.split d) (t.index i) (t.index j) (t.index i', t.index i'') (t.index j',
        t.index j'')
      (t.splitMap d I J') :=
  t.homTransport_splitMap ..

lemma BaseMap.splitIdeal :
    t.homMap i j ≫ t.splitMap d I J' =
      cell_split A d I J' ≫ box (t.homMap i' j') (t.homMap i'' j'') :=
  t.homMap_splitMap ..

end

namespace Marking
variable {t : BaseMap A D} (m : Marking t s)

lemma counit_false (e : IsEmpty (Slot x)) (i j) :
    m.realizeHom false x i j ≫ t.counit e i j =
      s.augmentation x i j ≫ cell_unit A e i j := by
  rw [m.onBase, assoc, t.homMap_counit]

lemma counit_true (e : IsEmpty (Slot x)) (i j) :
    m.realizeHom true x i j ≫ t.counit e i j = 0 := by
  exact DFunLike.ext _ _ fun v => by
    rw [s.laws.ideal_zero_empty e i j v, map_zero, map_zero]

variable {p : x ⟶ a} {q : x ⟶ b}
    (d : Cuts p q) {i j i' j' i'' j''}
    (I : SplitLabels A d i i' i'') (J' : SplitLabels A d j j' j'')

lemma splitIdeal :
    m.realizeHom true x i j ≫ t.splitMap d I J' =
      (s.split (.l true) d I J' ≫ box (m.realizeHom true a i' j') (m.realizeHom false b i'' j'')) +
      (s.split (.r true) d I J' ≫ box (m.realizeHom false a i' j') (m.realizeHom true b i'' j'')) :=
  m.splitMap ..

lemma splitIdeal_nil :
    m.realizeHom false x i j ≫ t.splitMap d I J' =
      s.split .nil d I J' ≫ box (m.realizeHom false a i' j') (m.realizeHom false b i'' j'') :=
  m.splitMap_nil ..

end Marking

structure JointlySurjective {t : BaseMap A D} (m : Marking t s) : Prop where
  labels (x : J) : Function.Surjective (t.index (x := x))
  segalCondition {x : J} {Z : Cochain} {i j : Label A x} {f g : t.homComplex i j ⟶ Z}
    (base : t.homMap i j ≫ f = t.homMap i j ≫ g)
    (punt : m.realizeHom true x i j ≫ f = m.realizeHom true x i j ≫ g) : f = g

namespace JointlySurjective
variable {t : BaseMap A D} {m : Marking t s} (z : JointlySurjective m)
include z

lemma detect {Y : FilteredCat c} {f g : D.obj x ⟶ Y}
    (h : ∀ i j : Label A x, ∃ k l a b,
      TransportsHom f (t.index i) (t.index j) k l a ∧ TransportsHom g (t.index i)
        (t.index j) k l b ∧
      t.homMap i j ≫ a = t.homMap i j ≫ b ∧
      m.realizeHom true x i j ≫ a = m.realizeHom true x i j ≫ b) :
    f = g := by
  refine TransportsHom.ext (fun i j => ?_)
  obtain ⟨i, rfl⟩ := z.labels x i
  obtain ⟨j, rfl⟩ := z.labels x j
  obtain ⟨_, _, _, _, A, B, h, k⟩ := h i j
  exact ⟨_, _, _, _, A, B, z.segalCondition h k⟩

lemma map_id (x : J) : D.map (Active.id x) = 𝟙 _ := by
  refine z.detect (fun i j => ⟨_, _, _, _, t.steps _ (.id A i) (.id A j), .one .., ?_, ?_⟩)
  · rw [t.homMap_action, move_id, id_comp, comp_id]
  · rw [m.action, s.laws.map_id, id_comp, comp_id]

lemma map_comp {w : J} {f : x ⟶ y} {g : y ⟶ w} (hf : Active f) (hg : Active g) :
    D.map (hf.comp hg) = D.map hf ≫ D.map hg := by
  refine z.detect (fun i j => ?_)
  obtain ⟨i', I⟩ := move A hf i
  obtain ⟨j', J'⟩ := move A hf j
  obtain ⟨_, K⟩ := move A hg i'
  obtain ⟨_, L⟩ := move A hg j'
  refine ⟨_, _, _, _, t.steps _ (I.comp K) (J'.comp L),
    (t.steps hf I J').comp (t.steps hg K L), ?_, ?_⟩
  · rw [t.homMap_action, map_cat A hf hg I J' K L, ← assoc, t.homMap_action, assoc, assoc,
        t.homMap_action]
  · rw [m.action, s.laws.map_comp _ hf hg I J' K L, ← assoc, m.action, assoc, assoc, m.action]

lemma unit_natural {f : x ⟶ y} (hf : Active f) (e : IsEmpty (Slot x)) (e' : IsEmpty (Slot y)) :
    D.map hf ≫ (D.unit e').hom = (D.unit e).hom := by
  refine z.detect (fun i j => ?_)
  obtain ⟨_, I⟩ := move A hf i
  obtain ⟨_, J'⟩ := move A hf j
  refine ⟨_, _, _, _, (t.steps hf I J').comp (t.transports_unit e' _ _), t.transports_unit e i j,
      ?_, ?_⟩
  · rw [← assoc, t.homMap_action, assoc, t.homMap_counit, t.homMap_counit, map_empty A hf e e']
  · rw [← assoc, m.action, assoc, m.counit_true, m.counit_true, Limits.comp_zero]

lemma flip {p : x ⟶ a} {q : x ⟶ b} (d : Cuts p q) :
    D.split d.flip = D.split d ≫ (β_ _ _).hom := by
  refine z.detect (fun i j => ?_)
  obtain ⟨i', i'', I⟩ := cut A d i
  obtain ⟨j', j'', J'⟩ := cut A d j
  obtain ⟨_, T⟩ := TransportsHom.braid (D.obj a) (D.obj b)
    (t.index i') (t.index j') (t.index i'') (t.index j'')
  refine ⟨_, _, _, _, t.transports_split d.flip I.flip J'.flip, (t.transports_split d I J').comp T,
      ?_, ?_⟩
  · rw [← assoc, t.splitIdeal, t.splitIdeal, cut_flip A d I J', assoc, assoc, box_braid T]
  · rw [← assoc, m.splitIdeal, m.splitIdeal, Preadditive.add_comp, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [s.laws.flip (.l true) d I J', assoc, assoc, box_braid T]
    · rw [s.laws.flip (.r true) d I J', assoc, assoc, box_braid T]

lemma cons {p : x ⟶ a} {q : x ⟶ x} (d : Cuts p q) (eq : q = 𝟙 x) (he : IsEmpty (Slot a)) :
    D.split d ≫ (D.unit he).hom ▷ D.obj x = (λ_ _).inv := by
  refine z.detect (fun i j => ?_)
  obtain ⟨i', I⟩ := cons_label A d eq he i
  obtain ⟨j', J'⟩ := cons_label A d eq he j
  obtain ⟨_, T⟩ := TransportsHom.unitor (D.obj x) (t.index i) (t.index j)
  obtain ⟨_, R⟩ := (t.transports_unit he i' j').right (D.obj x) (t.index i) (t.index j)
  refine ⟨_, _, _, _, (t.transports_split d I J').comp R, T, ?_, ?_⟩
  · rw [← assoc, t.splitIdeal, assoc, box_post₁ (t.transports_unit he i' j') R, t.homMap_counit,
        box_empty,
      ← assoc, cut_cons A d eq he I J', box_unitor T]
  · rw [← assoc, m.splitIdeal, Preadditive.add_comp, assoc,
        box_post₁ (t.transports_unit he i' j') R,
      m.counit_true, box_zero₁, Limits.comp_zero, zero_add, assoc, box_post₁ (t.transports_unit he i' j') R,
      m.counit_false, box_empty, ← assoc, s.laws.cons _ d eq he I J', box_unitor T]

lemma natural {a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) :
    D.map hf ≫ D.split cy = D.split cx ≫ (D.map hl ⊗ₘ D.map hr) := by
  refine z.detect (fun i j => ?_)
  obtain ⟨_, _, _, _, _, I, K, P, U, W⟩ := natural_label A cx cy hf hl hr el er i
  obtain ⟨_, _, _, _, _, J', L, Q, V, Z⟩ := natural_label A cx cy hf hl hr el er j
  obtain ⟨_, T⟩ := (t.steps hl U V).tensor (t.steps hr W Z)
  refine ⟨_, _, _, _, (t.steps hf P Q).comp (t.transports_split cy K L),
      (t.transports_split cx I J').comp T, ?_, ?_⟩
  · rw [← assoc, ← assoc, t.homMap_action, t.splitIdeal, assoc, assoc, t.splitIdeal,
      box_post (t.steps hl U V) (t.steps hr W Z) T, t.homMap_action, t.homMap_action, box_pre,
      ← assoc, cut_natural A cx cy hf hl hr el er I J' K L P Q U V W Z, assoc]
  · rw [← assoc, ← assoc, m.action, m.splitIdeal, assoc, m.splitIdeal, Preadditive.add_comp,
        Preadditive.comp_add]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      rw [assoc, box_post (t.steps hl U V) (t.steps hr W Z) T, m.action, m.action, box_pre,
        ← assoc, s.laws.natural _ cx cy hf hl hr el er I J' K L P Q U V W Z, assoc]

section Coassoc

variable {c' ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s' : bc ⟶ c'}
    {l : x ⟶ a} {h : x ⟶ c'}
    (d : Cuts p q) (e : Cuts r s') (f : Cuts i h) (g : Cuts l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s' = h)

include e₁ e₂ e₃

section
variable
    {X Y U V α β γ δ η κ S T}
    (df : SplitLabels A f X U η) (df' : SplitLabels A f Y V κ)
    (dd : SplitLabels A d U α γ) (dd' : SplitLabels A d V β δ)
    (dg : SplitLabels A g X α S) (dg' : SplitLabels A g Y β T)
    (de : SplitLabels A e S γ η) (de' : SplitLabels A e T δ κ)
    {vL vR v}
    (L : TransportsHom (D.split d ▷ D.obj c')
      (t.index U, t.index η) (t.index V, t.index κ)
      ((t.index α, t.index γ), t.index η) ((t.index β, t.index δ), t.index κ) vL)
    (R : TransportsHom (D.obj a ◁ D.split e)
      (t.index α, t.index S) (t.index β, t.index T)
      (t.index α, (t.index γ, t.index η)) (t.index β, (t.index δ, t.index κ)) vR)
    (A' : TransportsHom (α_ (D.obj a) (D.obj b) (D.obj c')).hom
      ((t.index α, t.index γ), t.index η) ((t.index β, t.index δ), t.index κ)
      (t.index α, (t.index γ, t.index η)) (t.index β, (t.index δ, t.index κ)) v)

include df df' dd dd' dg dg' de de' L R A'

omit z in
private lemma co_homMap :
    t.homMap X Y ≫ t.splitMap f df df' ≫ vL ≫ v =
    t.homMap X Y ≫ t.splitMap g dg dg' ≫ vR := by
  conv_lhs => rw [← assoc, t.splitIdeal, assoc]
  conv_rhs => rw [← assoc, t.splitIdeal, assoc]
  rw [box_post₂ (t.transports_split e de de') R,
    ← assoc _ vL, box_post₁ (t.transports_split d dd dd') L, t.splitIdeal, t.splitIdeal]
  exact paste A' _ _ _ (cut_coassoc A d e f g e₁ e₂ e₃ df df' dd dd' dg dg' de de')

omit z in
private lemma co_ideal :
    m.realizeHom true x X Y ≫ t.splitMap f df df' ≫ vL ≫ v =
    m.realizeHom true x X Y ≫ t.splitMap g dg dg' ≫ vR := by
  conv_lhs =>
    rw [← assoc, m.splitIdeal, Preadditive.add_comp]
    lhs
    rw [assoc, ← assoc _ vL, box_post₁ (t.transports_split d dd dd') L, m.splitIdeal,
      box_add₁, Preadditive.add_comp, Preadditive.comp_add]
  conv_lhs =>
    rhs
    rw [assoc, ← assoc _ vL, box_post₁ (t.transports_split d dd dd') L, m.splitIdeal_nil]
  conv_rhs =>
    rw [← assoc, m.splitIdeal, Preadditive.add_comp, assoc, assoc,
      box_post₂ (t.transports_split e de de') R, box_post₂ (t.transports_split e de de') R,
      m.splitIdeal_nil, m.splitIdeal, box_add₂, Preadditive.comp_add]
  rw [add_assoc]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  all_goals
    refine paste A' _ _ _ ?_
    exact s.laws.coassoc _ _ _ _ d e f g e₁ e₂ e₃ df df' dd dd' dg dg' de de'

end

lemma coassoc :
    D.split f ≫ D.split d ▷ D.obj c' ≫ (α_ _ _ _).hom =
      D.split g ≫ D.obj a ◁ D.split e := by
  refine z.detect (fun X Y => ?_)
  obtain ⟨U, η, α, γ, S, df, dd, dg, de⟩ := coassoc_label A d e f g e₁ e₂ e₃ X
  obtain ⟨V, κ, β, δ, T, df', dd', dg', de'⟩ := coassoc_label A d e f g e₁ e₂ e₃ Y
  obtain ⟨_, L⟩ := (t.transports_split d dd dd').right (D.obj c') (t.index η) (t.index κ)
  obtain ⟨_, R⟩ := (t.transports_split e de de').left (D.obj a) (t.index α) (t.index β)
  obtain ⟨_, A'⟩ := TransportsHom.assoc (D.obj a) (D.obj b) (D.obj c')
    (t.index α) (t.index β) (t.index γ) (t.index δ) (t.index η) (t.index κ)
  exact ⟨_, _, _, _, (t.transports_split f df df').comp (L.comp A'),
      (t.transports_split g dg dg').comp R,
    co_homMap d e f g e₁ e₂ e₃ df df' dd dd' dg dg' de de' L R A',
    co_ideal d e f g e₁ e₂ e₃ df df' dd dd' dg dg' de de' L R A'⟩

end Coassoc

def toDiagram : SplitDiagram J (FilteredCat c) where
  obj := D.obj
  map := D.map
  unit := D.unit
  split := D.split
  map_id := z.map_id
  map_comp := z.map_comp
  unit_natural := z.unit_natural
  natural := z.natural
  flip := z.flip
  cons := z.cons
  coassoc := z.coassoc

end JointlySurjective

end

end OAI.CategoryTheory.BigradedDG.SquareZero
