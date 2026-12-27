module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Impl.Guard

/-!
# Restriction arrows

Guard closure and the calculus `On F X Y` of arrows on a restriction.
Each such arrow contains its own further restrictions to all stronger
covers `G`. Thus e.g. for `t : On [e] X Y`, `u : On [f] Y Z`, we
write

    t.ar G he ≫ u.ar G hf

with `he : S.Covers G [e]`, `hf : S.Covers G [f]`.
Global arrows are `On [] X Y`, with underlying `.hom : X.obj ⟶ Y.obj`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {F G R : List (Edge ι)} {e x y z : Edge ι}

namespace Bundle

lemma regular (X : Bundle S C) (h : Forest F) :
    QSlot.Regular X.obj (S.cuts F) := by
  exact Impl.regular X h

lemma guard (X : Bundle S C) (h : S.guard x y z) :
    QSlot.Killed (X.slot [x, y]) (S.cut z) := by
  exact Impl.guard X h

lemma slot_nil_π (X : Bundle S C) : X.π [] = 𝟙 X.obj := rfl

lemma quotient (X : Bundle S C) (F : List (Edge ι)) :
    QSlot.IsQuotient X.obj (S.cuts F) (X.π F) :=
  QSlot.π_isQuotient _ _

lemma slot_regular (X : Bundle S C) (h : Forest (G ++ F)) :
    QSlot.Regular (X.slot F) (S.cuts G) := by
  apply (X.regular h).qslot
  simp [Scene.cuts, List.Subperm.refl]

lemma killed (X : Bundle S C) (h : S.Entails F e) :
    QSlot.Killed (X.slot F) (S.cut e) := by
  induction h with
  | mem he => exact (X.quotient F).killed (List.mem_map_of_mem he)
  | guard g _ _ ix iy =>
    exact (X.guard g).res (fun p hp => by
      rcases List.mem_cons.mp hp with rfl|h
      · exact ix
      obtain rfl := List.mem_singleton.mp h
      exact iy)

lemma killed_cuts (X : Bundle S C) (h : S.Covers G F) :
    ∀ p ∈ S.cuts F, QSlot.Killed (X.slot G) p := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact X.killed (h _ he)

/-- Further restriction. -/
def res (X : Bundle S C) (h : S.Covers G F) : X.slot F ⟶ X.slot G :=
  QSlot.res X.obj _ _ (X.killed_cuts h)

@[reassoc (attr := simp)]
lemma π_res (X : Bundle S C) (h : S.Covers G F) :
    X.π F ≫ X.res h = X.π G :=
  QSlot.π_res _ _ _ _

instance (X : Bundle S C) (h : S.Covers G F) : Epi (X.res h) :=
  epi_of_epi_fac (X.π_res h)

@[simp]
lemma res_refl (X : Bundle S C) (F : List (Edge ι)) :
    X.res (G := F) .refl = 𝟙 (X.slot F) := by
  rw [← cancel_epi (X.π F), π_res, Category.comp_id]

@[reassoc (attr := simp)]
lemma res_trans (X : Bundle S C) (g : S.Covers G F) (h : S.Covers R G) :
    X.res g ≫ X.res h = X.res (h.trans g) := by
  rw [← cancel_epi (X.π F), π_res_assoc, π_res, π_res]

lemma res_nil (X : Bundle S C) (F : List (Edge ι)) :
    X.res (G := F) .nil = X.π F :=
  (Category.id_comp _).symm.trans (X.π_res .nil)

lemma res_tail (X : Bundle S C) (e : Edge ι) (F : List (Edge ι)) :
    X.res (G := e :: F) .tail = QSlot.singleπ (X.slot F) (S.cut e) :=
  (cancel_epi (X.π F)).mp (X.π_res .tail)

lemma res_tail' (X : Bundle S C) (e : Edge ι) (F : List (Edge ι)) :
    X.res (G := e :: F) .tail = QSlot.π (X.slot F) [S.cut e] :=
  (X.res_tail _ _).trans (Category.id_comp _).symm

lemma cq (X : Bundle S C) (e : Edge ι) (F : List (Edge ι)) :
    QSlot.IsQuotient (X.slot F) [S.cut e] (X.res (G := e :: F) .tail) := by
  rw [res_tail]
  exact QSlot.single_isQuotient (X.slot F) (S.cut e)

end Bundle

/-- Arrow on the restriction to `F`. -/
structure On (F : List (Edge ι)) (X Y : Bundle S C) where
  ar (G : List (Edge ι)) (h : S.Covers G F) : X.slot G ⟶ Y.slot G
  res {G R : List (Edge ι)} (g : S.Covers G F) (h : S.Covers R G) :
    X.res h ≫ ar R (h.trans g) = ar G g ≫ Y.res h

namespace On

attribute [reassoc] res

variable {W X Y Z : Bundle S C}

@[ext (iff := false)]
lemma ext {f g : On F X Y} (eq : f.ar F .refl = g.ar F .refl) : f = g := by
  have he : f.ar = g.ar := by
    funext G h
    rw [← cancel_epi (X.res h), f.res .refl, g.res .refl, eq]
  cases f
  cases g
  congr

/-- Underlying arrow. -/
def hom (f : On [] X Y) : X.obj ⟶ Y.obj :=
  f.ar [] .refl

lemma hom_ext {f g : On [] X Y} (eq : f.hom = g.hom) : f = g := ext eq

@[reassoc (attr := simp)]
lemma π_ar (f : On [] X Y) (F : List (Edge ι)) :
    X.π F ≫ f.ar F .nil = f.hom ≫ Y.π F := by
  have h := f.res .refl (Scene.Covers.nil (F := F))
  rw [X.res_nil, Y.res_nil] at h
  exact h

lemma ar_eq (f : On [] X Y) (F : List (Edge ι)) :
    f.ar F .nil = QSlot.map (S.cuts F) f.hom := by
  rw [← cancel_epi (X.π F), π_ar]
  exact (QSlot.π_map _ _).symm

lemma ar_cons (f : On F X Y) (e : Edge ι) (g : S.Covers G F) :
    f.ar (e :: G) (.trans .tail g) =
      QSlot.map [S.cut e] (f.ar G g) := by
  rw [← cancel_epi (X.res (G := e :: G) .tail), f.res g, Y.res_tail', X.res_tail']
  exact (QSlot.π_map [S.cut e] _).symm

/-- Weaken to a larger restriction. -/
@[simps ar]
def more (f : On F X Y) (g : S.Covers G F) : On G X Y where
  ar _ h := f.ar _ (h.trans g)
  res h _ := f.res (h.trans g) _

/-- Composition. -/
@[simps ar]
def comp (f : On F X Y) (g : On F Y Z) : On F X Z where
  ar _ h := f.ar _ h ≫ g.ar _ h
  res h _ := by rw [f.res_assoc h, g.res h, Category.assoc]

@[simp]
lemma comp_hom (f : On [] X Y) (g : On [] Y Z) :
    (f.comp g).hom = f.hom ≫ g.hom := rfl

@[simps ar]
def id : On F X X where
  ar _ _ := 𝟙 _
  res _ _ := by simp

@[simp]
lemma id_hom (X : Bundle S C) : (id (X := X)).hom = 𝟙 _ := rfl

instance : Zero (On F X Y) :=
  ⟨⟨fun _ _ => 0, by intros; simp⟩⟩

@[simp] lemma zero_ar (g : S.Covers G F) : (0 : On F X Y).ar G g = 0 := rfl
@[simp] lemma zero_hom : (0 : On [] X Y).hom = 0 := rfl

/-- Precompose by global arrow. -/
@[simps! ar]
def pre (f : On F Y Z) (g : On [] X Y) : On F X Z :=
  (g.more .nil).comp f

/-- Postcompose by global arrow. -/
@[simps! ar]
def post (f : On F X Y) (g : On [] Y Z) : On F X Z :=
  f.comp (g.more .nil)

@[simp]
lemma pre_hom (f : On [] Y Z) (g : On [] X Y) :
    (f.pre g).hom = g.hom ≫ f.hom := rfl
@[simp]
lemma post_hom (f : On [] X Y) (g : On [] Y Z) :
    (f.post g).hom = f.hom ≫ g.hom := rfl

/-- Extend from the minimal restriction. -/
def of (f : X.slot F ⟶ Y.slot F) : On F X Y where
  ar G g := QSlot.down _ (X.π F ≫ f ≫ Y.res g) (Y.killed_cuts (G := G) .refl)
  res {G R} g h := by
    rw [← cancel_epi (X.π G), Bundle.π_res_assoc]
    erw [QSlot.π_down, QSlot.π_down_assoc]
    rw [Category.assoc, Category.assoc, Bundle.res_trans]

@[simp]
lemma of_ar (f : X.slot F ⟶ Y.slot F) : (of f).ar F .refl = f := by
  rw [← cancel_epi (X.π F)]
  erw [QSlot.π_down _ _ (Y.killed_cuts (G := F) .refl)]
  rw [Bundle.res_refl, Category.comp_id]

/-- From global arrow. -/
def ofHom (f : X.obj ⟶ Y.obj) : On [] X Y := of f

@[simp] lemma ofHom_hom (f : X.obj ⟶ Y.obj) : (ofHom f).hom = f :=
  of_ar (F := []) (X := X) (Y := Y) f

end On

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
