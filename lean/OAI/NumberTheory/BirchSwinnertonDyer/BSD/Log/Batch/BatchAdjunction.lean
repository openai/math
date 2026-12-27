module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Batch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BatchAdj

/-! Both adjunctions for a batch sum. We define their operations
directly by slicing and joining representatives, for definitional
properties (not via `Adjunction.homEquiv`). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log.Batch
open Proj
variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]
  {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
variable {C : Control R} {D : Control (spread β R)} (B : Batch β C D)
  {X X' : Proj D} {Y Y' : Proj C}

def colsRep (a : Rep (B.total.obj X) Y) : Rep X (B.pull.obj Y) where
  mat := a.mat.cols
  good := B.good_cols X.size a.good
  right := by
    rw [← MF.cols_mul_diag]
    exact B.rel_cols X.size a.right
  left := B.rel_cols X.size a.left

def descRep (b : Rep X (B.pull.obj Y)) : Rep (B.total.obj X) Y where
  mat := b.mat.joinCols R Y.n
  good := B.good_joinCols Y.size b.good
  right := B.rel_of_cols Y.size (by
    change D.Rel (b.mat.joinCols R Y.n * X.e.diag R).cols _
    rw [MF.cols_mul_diag]
    exact b.right)
  left := B.rel_of_cols Y.size b.left

def rowsRep (a : Rep Y (B.total.obj X)) : Rep (B.pull.obj Y) X where
  mat := a.mat.rows
  good := B.good_rows X.size a.good
  right := B.rel_rows X.size a.right
  left := by
    rw [← MF.rows_diag_mul]
    exact B.rel_rows X.size a.left

def liftRep (b : Rep (B.pull.obj Y) X) : Rep Y (B.total.obj X) where
  mat := b.mat.joinRows R Y.n
  good := B.good_joinRows Y.size b.good
  right := B.rel_of_rows Y.size b.right
  left := B.rel_of_rows Y.size (by
    change D.Rel (X.e.diag R * b.mat.joinRows R Y.n).rows _
    rw [MF.rows_diag_mul]
    exact b.left)

def cols : (B.total.obj X ⟶ Y) → (X ⟶ B.pull.obj Y) :=
  Hom.lift (fun a => (B.colsRep a).arrow)
    (fun _ _ h => (Rep.arrow_eq_iff ..).mpr (B.rel_cols X.size h))

@[simp] theorem cols_arrow (a : Rep (B.total.obj X) Y) :
    B.cols a.arrow = (B.colsRep a).arrow :=
  Hom.lift_arrow ..

theorem rel_mat_cols (f : B.total.obj X ⟶ Y) :
    D.Rel (B.cols f).mat (f.mat.cols) := by
  have h := (B.colsRep f.rep).rel_mat_arrow
  rw [← cols_arrow, Hom.arrow_rep] at h
  exact h

@[simp] theorem mat_cols [D.Exact] (f : B.total.obj X ⟶ Y) :
    (B.cols f).mat = f.mat.cols := (B.rel_mat_cols f).eq

def desc : (X ⟶ B.pull.obj Y) → (B.total.obj X ⟶ Y) :=
  Hom.lift (fun a => (B.descRep a).arrow)
    (fun _ _ h => (Rep.arrow_eq_iff ..).mpr (B.rel_joinCols Y.size h))

@[simp] theorem desc_arrow (a : Rep X (B.pull.obj Y)) :
    B.desc a.arrow = (B.descRep a).arrow :=
  Hom.lift_arrow ..

theorem rel_mat_desc (f : X ⟶ B.pull.obj Y) :
    C.Rel (B.desc f).mat (f.mat.joinCols R Y.n) := by
  have h := (B.descRep f.rep).rel_mat_arrow
  rw [← desc_arrow, Hom.arrow_rep] at h
  exact h

@[simp] theorem mat_desc [C.Exact] (f : X ⟶ B.pull.obj Y) :
    (B.desc f).mat = f.mat.joinCols R Y.n := (B.rel_mat_desc f).eq

def rows : (Y ⟶ B.total.obj X) → (B.pull.obj Y ⟶ X) :=
  Hom.lift (fun a => (B.rowsRep a).arrow)
    (fun _ _ h => (Rep.arrow_eq_iff ..).mpr (B.rel_rows X.size h))

@[simp] theorem rows_arrow (a : Rep Y (B.total.obj X)) :
    B.rows a.arrow = (B.rowsRep a).arrow :=
  Hom.lift_arrow ..

theorem rel_mat_rows (f : Y ⟶ B.total.obj X) :
    D.Rel (B.rows f).mat (f.mat.rows) := by
  have h := (B.rowsRep f.rep).rel_mat_arrow
  rw [← rows_arrow, Hom.arrow_rep] at h
  exact h

@[simp] theorem mat_rows [D.Exact] (f : Y ⟶ B.total.obj X) :
    (B.rows f).mat = f.mat.rows := (B.rel_mat_rows f).eq

def lift : (B.pull.obj Y ⟶ X) → (Y ⟶ B.total.obj X) :=
  Hom.lift (fun a => (B.liftRep a).arrow)
    (fun _ _ h => (Rep.arrow_eq_iff ..).mpr (B.rel_joinRows Y.size h))

@[simp] theorem lift_arrow (a : Rep (B.pull.obj Y) X) :
    B.lift a.arrow = (B.liftRep a).arrow :=
  Hom.lift_arrow ..

theorem rel_mat_lift (f : B.pull.obj Y ⟶ X) :
    C.Rel (B.lift f).mat (f.mat.joinRows R Y.n) := by
  have h := (B.liftRep f.rep).rel_mat_arrow
  rw [← lift_arrow, Hom.arrow_rep] at h
  exact h

@[simp] theorem mat_lift [C.Exact] (f : B.pull.obj Y ⟶ X) :
    (B.lift f).mat = f.mat.joinRows R Y.n := (B.rel_mat_lift f).eq

@[simp] theorem desc_cols (f : B.total.obj X ⟶ Y) : B.desc (B.cols f) = f := by
  induction f using Hom.induction
  rw [cols_arrow, desc_arrow]
  rfl

@[simp] theorem cols_desc (f : X ⟶ B.pull.obj Y) : B.cols (B.desc f) = f := by
  induction f using Hom.induction
  rw [desc_arrow, cols_arrow]
  rfl

@[simp] theorem lift_rows (f : Y ⟶ B.total.obj X) : B.lift (B.rows f) = f := by
  induction f using Hom.induction
  rw [rows_arrow, lift_arrow]
  rfl

@[simp] theorem rows_lift (f : B.pull.obj Y ⟶ X) : B.rows (B.lift f) = f := by
  induction f using Hom.induction
  rw [lift_arrow, rows_arrow]
  rfl

theorem cols_ext {f g : B.total.obj X ⟶ Y} (h : B.cols f = B.cols g) : f = g := by
  rw [← B.desc_cols f, h, desc_cols]
theorem rows_ext {f g : Y ⟶ B.total.obj X} (h : B.rows f = B.rows g) : f = g := by
  rw [← B.lift_rows f, h, lift_rows]

theorem cols_comp (f : B.total.obj X ⟶ Y) (g : Y ⟶ Y') :
    B.cols (f ≫ g) = B.cols f ≫ B.pull.map g := by
  induction f using Hom.induction
  induction g using Hom.induction
  rw [Rep.arrow_comp_arrow, cols_arrow, cols_arrow, Reindex.map_arrow, Rep.arrow_comp_arrow]
  rfl

theorem cols_total_comp (f : X ⟶ X') (g : B.total.obj X' ⟶ Y) :
    B.cols (B.total.map f ≫ g) = f ≫ B.cols g := by
  induction f using Hom.induction
  induction g using Hom.induction
  rename_i a b
  rw [total_arrow, Rep.arrow_comp_arrow, cols_arrow, cols_arrow, Rep.arrow_comp_arrow]
  exact congrArg Rep.arrow (Rep.ext (MF.cols_mul_diag b.mat a.mat))

theorem rows_comp (f : Y ⟶ Y') (g : Y' ⟶ B.total.obj X) :
    B.rows (f ≫ g) = B.pull.map f ≫ B.rows g := by
  induction f using Hom.induction
  induction g using Hom.induction
  rw [Rep.arrow_comp_arrow, rows_arrow, rows_arrow, Reindex.map_arrow, Rep.arrow_comp_arrow]
  rfl

theorem rows_comp_total (f : Y ⟶ B.total.obj X) (g : X ⟶ X') :
    B.rows (f ≫ B.total.map g) = B.rows f ≫ g := by
  induction f using Hom.induction
  induction g using Hom.induction
  rename_i a b
  rw [total_arrow, Rep.arrow_comp_arrow, rows_arrow, rows_arrow, Rep.arrow_comp_arrow]
  exact congrArg Rep.arrow (Rep.ext (MF.rows_diag_mul b.mat a.mat))

theorem desc_comp (f : X ⟶ X') (g : X' ⟶ B.pull.obj Y) :
    B.desc (f ≫ g) = B.total.map f ≫ B.desc g :=
  B.cols_ext (by rw [cols_desc, cols_total_comp, cols_desc])

theorem lift_comp (f : B.pull.obj Y ⟶ X) (g : X ⟶ X') :
    B.lift (f ≫ g) = B.lift f ≫ B.total.map g :=
  B.rows_ext (by rw [rows_lift, rows_comp_total, rows_lift])

def leftCore : Adjunction.CoreHomEquiv B.total B.pull where
  homEquiv _ _ := ⟨B.cols, B.desc, B.desc_cols, B.cols_desc⟩
  homEquiv_naturality_left_symm := B.desc_comp
  homEquiv_naturality_right := B.cols_comp

def rightCore : Adjunction.CoreHomEquiv B.pull B.total where
  homEquiv _ _ := ⟨B.lift, B.rows, B.rows_lift, B.lift_rows⟩
  homEquiv_naturality_left_symm := B.rows_comp
  homEquiv_naturality_right := B.lift_comp

/-- Batch total as left adjoint. -/
def left : B.total ⊣ B.pull := .mkOfHomEquiv B.leftCore
/-- Batch total as right adjoint. -/
def right : B.pull ⊣ B.total := .mkOfHomEquiv B.rightCore

theorem left_homEquiv : B.left.homEquiv = B.leftCore.homEquiv :=
  Adjunction.mkOfHomEquiv_homEquiv ..
theorem right_homEquiv : B.right.homEquiv = B.rightCore.homEquiv :=
  Adjunction.mkOfHomEquiv_homEquiv ..

def incl (X : Proj D) : X ⟶ B.pull.obj (B.total.obj X) := B.cols (𝟙 _)
def proj (X : Proj D) : B.pull.obj (B.total.obj X) ⟶ X := B.rows (𝟙 _)

theorem incl_unit : B.left.unit.app X = B.incl X := rfl
theorem proj_counit : B.right.counit.app X = B.proj X := rfl

@[reassoc] theorem incl_naturality (f : X ⟶ X') :
    f ≫ B.incl X' = B.incl X ≫ B.pull.map (B.total.map f) :=
  B.left.unit.naturality _

@[reassoc] theorem proj_naturality (f : X ⟶ X') :
    B.pull.map (B.total.map f) ≫ B.proj X' = B.proj X ≫ f :=
  B.right.counit.naturality _

@[reassoc] theorem incl_pull (f : B.total.obj X ⟶ Y) :
    B.incl X ≫ B.pull.map f = B.cols f := by
  rw [incl, ← cols_comp, Category.id_comp]

@[reassoc] theorem pull_proj (f : Y ⟶ B.total.obj X) :
    B.pull.map f ≫ B.proj X = B.rows f := by
  rw [proj, ← rows_comp, Category.comp_id]

@[reassoc (attr := simp)] theorem incl_desc (f : X ⟶ B.pull.obj Y) :
    B.incl X ≫ B.pull.map (B.desc f) = f := by rw [incl_pull, cols_desc]

@[reassoc (attr := simp)] theorem lift_proj (f : B.pull.obj Y ⟶ X) :
    B.pull.map (B.lift f) ≫ B.proj X = f := by rw [pull_proj, rows_lift]

theorem incl_ext {f g : B.total.obj X ⟶ Y}
    (h : B.incl X ≫ B.pull.map f = B.incl X ≫ B.pull.map g) : f = g :=
  B.cols_ext (by simpa only [incl_pull] using h)

theorem proj_ext {f g : Y ⟶ B.total.obj X}
    (h : B.pull.map f ≫ B.proj X = B.pull.map g ≫ B.proj X) : f = g :=
  B.rows_ext (by simpa only [pull_proj] using h)

@[reassoc (attr := simp)] theorem incl_proj : B.incl X ≫ B.proj X = 𝟙 X := by
  let T := B.total.obj X
  rw [incl, proj, Proj.id_eq T, cols_arrow, rows_arrow, Rep.arrow_comp_arrow,
    Proj.id_eq X, Rep.arrow_eq_iff]
  change D.Rel (T.e.rows * T.e.cols) X.e
  have h : T.e.blocks = X.e := MF.blocks_diag _
  rw [MF.rows_mul_cols, ← h]
  exact B.rel_blocks X.size X.size T.idem'

def adj : BatchAdj B.pull B.total where
  left := B.left
  right := B.right
  split _ := B.incl_proj

@[simp] theorem adj_incl : B.adj.incl X = B.incl X := rfl
@[simp] theorem adj_proj : B.adj.proj X = B.proj X := rfl

@[simp] theorem adj_desc (f : X ⟶ B.pull.obj Y) :
    B.adj.desc f = B.desc f := by
  change (B.left.homEquiv _ _).symm f = _
  rw [left_homEquiv]
  rfl

@[simp] theorem adj_lift (f : B.pull.obj Y ⟶ X) :
    B.adj.lift f = B.lift f := by
  change B.right.homEquiv _ _ f = _
  rw [right_homEquiv]
  rfl

instance : B.total.Faithful := B.adj.faithful
instance : B.total.ReflectsIsomorphisms := B.adj.reflectsIsomorphisms

end BSD.Log.Batch

end OAI.NumberTheory.BirchSwinnertonDyer
