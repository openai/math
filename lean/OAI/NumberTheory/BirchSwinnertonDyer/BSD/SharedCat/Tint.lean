module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Color

/-!
# Colors on complexes

A `Palette` on a complex records a color in each degree, e.g. an assigned
delay. A type of preservation on cochains is expressed by asking that they
be good, i.e. preserve colors. We can similarly impose this on homotopies,
in particular contractions, through a degree.

For cellular complexes there are induced palettes from colors on the diagram
(`Tint`). We ask a tint to also track compatibility with diagram arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open CochainComplex HomComplex

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
  {B : Type*} {T : B → C} {B' : Type*} {S : B' → C}
  {k m n : ℤ} {W X Y Z : CochainComplex C ℤ}

/-- Colors on the terms of a complex. -/
@[ext]
structure Palette (T : B → C) (X : CochainComplex C ℤ) where
  app : ∀ i, Color T (X.X i)

namespace Palette

/-- Good cochains preserve colors. -/
def Good (x : Palette T X) (y : Palette T Y) (f : Cochain X Y m) : Prop :=
  ∀ i j h, Color.Good (x.app i) (y.app j) (f.v i j h)

/-- Differential respects colors. -/
def Valid (x : Palette T X) : Prop :=
  ∀ i j, Color.Good (x.app i) (x.app j) (X.d i j)

variable {x : Palette T X} {y : Palette T Y} {z : Palette T Z}

namespace Good

@[simp] lemma zero : Good x y (0 : Cochain X Y m) :=
  fun _ _ _ => Color.Good.zero

variable {f g : Cochain X Y m}

lemma add (hf : Good x y f) (hg : Good x y g) : Good x y (f+g) :=
  fun _ _ _ => (hf ..).add (hg ..)

lemma neg (hf : Good x y f) : Good x y (-f) :=
  fun _ _ _ => (hf ..).neg

lemma sub (hf : Good x y f) (hg : Good x y g) : Good x y (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma zsmul (hf : Good x y f) (a : ℤ) : Good x y (a • f) :=
  fun _ _ _ => (hf ..).zsmul _

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Cochain X Y m}
    (h : ∀ i ∈ s, Good x y (f i)) : Good x y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma comp (hf : Good x y f) {g : Cochain Y Z n} (hg : Good y z g)
    {r} (h : m + n = r) : Good x z (f.comp g h) := by
  intro i j p
  rw [Cochain.comp_v _ _ _ _ (i + m) _ rfl (by omega)]
  exact (hf ..).comp (hg ..)

lemma diff (hf : Good x y f) (hx : Valid x) (hy : Valid y)
    (n) : Good x y (δ m n f) := by
  by_cases h : m + 1 = n
  · intro i j p
    rw [δ_v _ _ h f i j p _ _ rfl rfl]
    exact ((hf ..).comp (hy ..)).add (((hx ..).comp (hf ..)).zsmul n.negOnePow)
  · rw [δ_shape _ _ h]
    exact zero

end Good

/-- Combine two palettes. -/
def both (x : Palette T X) (x' : Palette S X) : Palette (Sum.elim T S) X where
  app i := Color.both (x.app i) (x'.app i)

@[simp] lemma both_app {x' : Palette S X} (i) :
    (both x x').app i = Color.both (x.app i) (x'.app i) := rfl

@[simp] lemma good_both {x' : Palette S X} {y' : Palette S Y} {f : Cochain X Y m} :
    Good (both x x') (both y y') f ↔ Good x y f ∧ Good x' y' f := by
  simp only [Good, both_app, Color.good_both, forall_and]

@[simp] lemma valid_both {x' : Palette S X} :
    Valid (both x x') ↔ Valid x ∧ Valid x' := by
  simp only [Valid, both_app, Color.good_both, forall_and]

end Palette

namespace PMor

/-- Good PMor: underlying cochain is good. -/
def Good (x : Palette T X) (y : Palette T Y) (f : PMor k X Y) : Prop :=
  ∀ i, Color.Good (x.app i) (y.app i) (f.f i)

/-- There is a good homotopy between PMors. -/
def Same (x : Palette T X) (y : Palette T Y) (f g : PMor k X Y) : Prop :=
  ∃ H : f.Homotopy g, x.Good y H.h

variable {w : Palette T W} {x : Palette T X} {y : Palette T Y} {z : Palette T Z}
  {f g i : PMor k X Y}

namespace Good

lemma coe (h : Good x y f) : Palette.Good x y f.coe := by
  intro i j p
  obtain rfl : i = j := by omega
  exact h i

@[simp] lemma coe_iff : Palette.Good x y f.coe ↔ Good x y f :=
  ⟨fun h i => h i i _,coe⟩

@[simp] lemma zero : Good x y (0 : PMor k X Y) := by rw [← coe_iff]; simp

@[simp] lemma id : Good x x (ofHom k (𝟙 _)) := by simp [Good]

lemma ofHom {f : X ⟶ Y} (h : ∀ i, Color.Good (x.app i) (y.app i) (f.f i)) :
    Good x y (ofHom k f) := by
  simpa [Good]

lemma add (hf : Good x y f) (hg : Good x y g) : Good x y (f + g) :=
  fun _ => (hf _).add (hg _)

lemma neg (hf : Good x y f) : Good x y (-f) :=
  fun _ => (hf _).neg

lemma sub (hf : Good x y f) (hg : Good x y g) : Good x y (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma comp (hf : Good x y f) {g : PMor k Y Z} (hg : Good y z g) :
    Good x z (f.comp g) := by
  intro i
  rw [comp_f]
  exact (hf i).comp (hg i)

end Good

@[simp] lemma good_both {x' : Palette S X} {y' : Palette S Y} :
    Good (x.both x') (y.both y') f ↔ Good x y f ∧ Good x' y' f := by
  simp [Good, forall_and]

namespace Same

lemma mk {H : Cochain X Y (-1)} (h : EqLE k (δ (-1) 0 H) (f.coe - g.coe))
    (good : x.Good y H) : Same x y f g :=
  ⟨⟨_,h⟩,good⟩

lemma ofEqLE (h : EqLE k f.coe g.coe) : Same x y f g :=
  ⟨HomotopyLE.ofEqLE h, Palette.Good.zero⟩

@[refl, simp] lemma refl (f : PMor k X Y) : Same x y f f :=
  ofEqLE (EqLE.refl _)

lemma of_eq (h : f = g) : Same x y f g := h ▸ refl _

@[symm] lemma symm : Same x y f g → Same x y g f
  | ⟨H,h⟩ => ⟨H.symm, h.neg⟩

lemma trans : Same x y f g → Same x y g i → Same x y f i
  | ⟨H,h⟩, ⟨K,j⟩ => ⟨H.trans K, h.add j⟩

instance : Trans (Same (k := k) x y) (Same x y) (Same x y) := ⟨trans⟩

lemma add {f' g' : PMor k X Y} : Same x y f g → Same x y f' g' → Same x y (f + f') (g + g')
  | ⟨H,h⟩, ⟨K,j⟩ => ⟨H.add K, h.add j⟩

lemma class_eq (h : Same x y f g) : f.classOf = g.classOf :=
  PMor.class_eq h.choose

lemma post {i : PMor k Y Z} : Same x y f g → Good y z i → Same x z (f.comp i) (g.comp i)
  | ⟨H,h⟩, hg => ⟨H.post i, h.comp hg.coe rfl⟩

lemma pre {i : PMor k W X} : Same x y f g → Good w x i → Same w y (i.comp f) (i.comp g)
  | ⟨H,h⟩, hg => ⟨H.pre i, hg.coe.comp h rfl⟩

lemma weaken (h : Same x y f g) {l} (le : l ≤ k) :
    Same x y (f.weaken le) (g.weaken le) := by
  obtain ⟨H,h⟩ := h
  exact ⟨H.weaken le,h⟩

end Same

end PMor

/-- There is a good contraction (nullhomotopy) through degree `k`. -/
def Contracts (k : ℤ) (x : Palette T X) (y : Palette T Y) (f : X ⟶ Y) : Prop :=
  PMor.Same x y (PMor.ofHom k f) 0

namespace Contracts

variable {x : Palette T X} {y : Palette T Y} {f : X ⟶ Y}

lemma iff : Contracts k x y f ↔
    ∃ H : Cochain X Y (-1), EqLE k (δ (-1) 0 H) (Cochain.ofHom f) ∧ x.Good y H := by
  constructor
  · rintro ⟨⟨H,h⟩,g⟩; exact ⟨H, by simpa using h, g⟩
  · rintro ⟨H,h,g⟩; exact PMor.Same.mk (by simpa using h) g

lemma mono (h : Contracts k x y f) {l} (le : l ≤ k) : Contracts l x y f :=
  PMor.Same.weaken h le

end Contracts

/-- Coloring of a diagram, respected by its arrows. -/
@[ext]
structure Tint (T : B → C) {ι : Type*} [Category* ι] (X : ι ⥤ C) where
  app : ∀ i, Color T (X.obj i)
  map {i j} (f : i ⟶ j) : Color.Good (app i) (app j) (X.map f)

namespace Tint

variable {ι κ : Type*} [Category* ι] [Category* κ] {X Y Z : ι ⥤ C}

def Good (x : Tint T X) (y : Tint T Y) (f : X ⟶ Y) : Prop :=
  ∀ i, Color.Good (x.app i) (y.app i) (f.app i)

def Strict (x : Tint T X) (y : Tint T Y) (f : X ⟶ Y) : Prop :=
  ∀ i, Color.Strict (x.app i) (y.app i) (f.app i)

variable {x : Tint T X} {y : Tint T Y} {z : Tint T Z} {f : X ⟶ Y}

lemma Strict.good (h : Strict x y f) : Good x y f := fun _ => (h _).good

@[simp] lemma Good.id : Good x x (𝟙 _) := fun _ => Color.Good.id

lemma Good.comp (hf : Good x y f) {g : Y ⟶ Z} (hg : Good y z g) :
    Good x z (f ≫ g) := fun i => (hf i).comp (hg i)

def pull (x : Tint T X) (F : κ ⥤ ι) : Tint T (F ⋙ X) where
  app i := x.app (F.obj i)
  map f := x.map (F.map f)

lemma Good.pull (hf : Good x y f) (F : κ ⥤ ι) :
    Good (x.pull F) (y.pull F) (Functor.whiskerLeft F f) := fun _ => hf _

def both (x : Tint T X) (x' : Tint S X) : Tint (Sum.elim T S) X where
  app i := Color.both (x.app i) (x'.app i)
  map f := Color.good_both.mpr ⟨x.map f, x'.map f⟩

variable {x' : Tint S X} {y' : Tint S Y}

@[simp] lemma both_app (i) : (both x x').app i = Color.both (x.app i) (x'.app i) := rfl

@[simp] lemma good_both :
    Good (both x x') (both y y') f ↔ Good x y f ∧ Good x' y' f := by simp [Good, forall_and]

@[simp] lemma strict_both :
    Strict (both x x') (both y y') f ↔ Strict x y f ∧ Strict x' y' f := by
  simp [Strict, forall_and]

def top (T : B → C) (X : ι ⥤ C) : Tint T X where
  app _ _ := ⊤
  map _ := fun _ _ _ => trivial

@[simp] lemma good_top : Good x (top T Y) f := fun _ _ _ _ => trivial

def delay [FDel C] (X : ι ⥤ C) (p : ι → ℝ)
    (h : ∀ ⦃i j⦄ (f : i ⟶ j), Del (p j - p i) (X.map f)) :
    Tint (Prod.fst : C × ℝ → C) X where
  app i := Color.delay _ (p i)
  map f := Color.good_delay.mpr (h f)

variable {J : Type*} {F : J → ι ⥤ C} (π : ∀ j, X ⟶ F j) (c : ∀ j, Tint T (F j))

/-- Coloring induced from a family of maps. -/
def induced : Tint T X where
  app i := Color.induced (fun j => (π j).app i) (fun j => (c j).app i)
  map f := by
    rw [Color.good_induced_iff]
    intro j
    rw [(π j).naturality]
    exact (Color.good_induced _ _ j).comp ((c j).map f)

lemma good_induced (j) : Good (induced π c) (c j) (π j) := fun _ => Color.good_induced _ _ j

lemma good_induced_iff {f : Y ⟶ X} :
    Good y (induced π c) f ↔ ∀ j, Good y (c j) (f ≫ π j) :=
  ⟨fun h j => h.comp (good_induced _ _ j),
    fun h i => (Color.good_induced_iff _ _).mpr fun j => h j i⟩

end Tint

namespace Cell

variable {ι : Type*} [Preorder ι] {X Y : ι ⥤ C}
  (c : Cell ι) [c.HasCochain C] (x : Tint T X)

/-- Induced palette from colors on cells. -/
def palette : Palette T (c.cochain X) where
  app n := Color.induced (c.π X n) x.app

lemma good_π (n i) : Color.Good ((c.palette x).app n) (x.app i) (c.π X n i) :=
  Color.good_induced _ _ i

lemma good_iff_π {A : C} {a : Color T A} {f : A ⟶ (c.cochain X).X n} :
    Color.Good a ((c.palette x).app n) f ↔ ∀ i, Color.Good a (x.app i) (f ≫ c.π X n i) :=
  Color.good_induced_iff ..

omit [c.HasCochain C] in
lemma good_edge (i j) : Color.Good (x.app i) (x.app j) (c.edge X i j) := by
  rw [edge]
  split
  · exact (x.map _).zsmul _
  · exact Color.Good.zero

@[simp] lemma valid_palette : (c.palette x).Valid := by
  intro n m
  by_cases h : n + 1 = m
  · subst m
    rw [good_iff_π]
    intro j
    rw [d_π, Cell.δ]
    exact Color.Good.sum fun i _ => (c.good_π x n i).comp (c.good_edge x i j)
  · rw [HomologicalComplex.shape _ _ _ h]
    exact Color.Good.zero

lemma palette_both (x' : Tint S X) :
    c.palette (x.both x') = (c.palette x).both (c.palette x') := by
  apply Palette.ext
  funext n b
  cases b <;> rfl

variable {x} {y : Tint T Y} {f : X ⟶ Y}

lemma good_cochainMap (hf : x.Good y f) (n) :
    Color.Good ((c.palette x).app n) ((c.palette y).app n) ((c.cochainMap f).f n) := by
  rw [good_iff_π]
  intro i
  rw [cochainMap_π]
  exact (c.good_π x n i).comp (hf i)

lemma strict_cochainMap (hf : x.Strict y f) (n) :
    Color.Strict ((c.palette x).app n) ((c.palette y).app n) ((c.cochainMap f).f n) := by
  intro b g
  refine ⟨fun h i => ?_, fun h => c.good_cochainMap hf.good n h⟩
  rw [← hf i _, Category.assoc, ← cochainMap_π, ← Category.assoc]
  exact h i

/-- A contraction of the cellular cochain map through degree k that respects colors. -/
abbrev Null (k : ℤ) (x : Tint T X) (y : Tint T Y) (f : X ⟶ Y) : Prop :=
  Contracts k (c.palette x) (c.palette y) (c.cochainMap f)

/-- Through degree k the cellular complex is contractible respecting colors. -/
abbrev Contractible (k : ℤ) (x : Tint T X) : Prop :=
  Contracts k (c.palette x) (c.palette x) (𝟙 _)

@[simp] lemma null_id_iff :
    c.Null k x x (𝟙 X) ↔ c.Contractible k x := by
  have e : c.cochainMap (𝟙 X) = 𝟙 _ := c.cochainFunctor.map_id X
  rw [Null, e]

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
