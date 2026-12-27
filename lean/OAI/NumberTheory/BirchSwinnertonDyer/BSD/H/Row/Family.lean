module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Matrices
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Families of free symmetric registers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

variable {I : Type}

structure Menu (I : Type) where
  Tok : Type
  shape : Tok → Shape I
  pos (a : Tok) (i : I) : 0 < (shape a).card i

inductive Word (m : Menu I)
| atom : m.Tok → Word m
| nil
| mul : Word m → Word m → Word m
| add : Word m → Word m → Word m

variable {m : Menu I} {R : Type}

namespace Word

@[instance_reducible]
def shape : Word m → Shape I :=
  Word.rec m.shape 1 (fun _ _ => (· * ·)) (fun _ _ => (· + ·))

@[simp] theorem shape_atom (a : m.Tok) : (atom a).shape = m.shape a := rfl
@[simp] theorem shape_nil : (nil : Word m).shape = 1 := rfl
@[simp] theorem shape_mul (g h : Word m) : (g.mul h).shape = g.shape * h.shape := rfl
@[simp] theorem shape_add (g h : Word m) : (g.add h).shape = g.shape + h.shape := rfl

@[instance_reducible]
def cnt : Word m → ℕ :=
  Word.rec (fun _ => 1) 1 (fun _ _ => (· * ·)) (fun _ _ => (· + ·))

@[simp] theorem cnt_atom (a : m.Tok) : (atom a).cnt = 1 := rfl
@[simp] theorem cnt_nil : (nil : Word m).cnt = 1 := rfl
@[simp] theorem cnt_mul (g h : Word m) : (g.mul h).cnt = g.cnt * h.cnt := rfl
@[simp] theorem cnt_add (g h : Word m) : (g.add h).cnt = g.cnt + h.cnt := rfl

theorem cnt_pos (g : Word m) : 0 < g.cnt := by
  induction g with
  | atom | nil => exact Nat.succ_pos _
  | mul _ _ ih jh => exact Nat.mul_pos ih jh
  | add _ _ ih => exact Nat.add_pos_left ih _


@[instance_reducible]
def grade : Word m → (I → ℕ) :=
  Word.rec (fun a => (m.shape a).card) 1 (fun _ _ => (· * ·)) (fun _ _ x _ => x)

@[simp] theorem grade_atom (a : m.Tok) : (atom a).grade = (m.shape a).card := rfl
@[simp] theorem grade_nil : (nil : Word m).grade = 1 := rfl
@[simp] theorem grade_mul (g h : Word m) : (g.mul h).grade = g.grade * h.grade := rfl
@[simp] theorem grade_add (g h : Word m) : (g.add h).grade = g.grade := rfl

theorem grade_pos (g : Word m) (i : I) : 0 < g.grade i := by
  induction g with
  | atom => exact m.pos ..
  | nil => exact Nat.succ_pos _
  | mul _ _ ih jh => exact Nat.mul_pos ih jh
  | add _ _ ih => exact ih

def Good : Word m → Prop
| atom _ | nil => True
| mul g h => g.Good ∧ h.Good
| add g h => g.Good ∧ h.Good ∧ g.grade = h.grade

theorem card {g : Word m} (hg : g.Good) (i) :
    g.shape.card i = g.grade i * g.cnt := by
  induction g with
  | atom => rw [cnt_atom, mul_one]; rfl
  | nil => exact Fintype.card_unit
  | mul _ _ ih jh =>
    rw [shape_mul, Shape.card_mul, ih hg.1, jh hg.2]
    exact mul_mul_mul_comm ..
  | add _ _ ih jh =>
    rw [shape_add, Shape.card_add, ih hg.1, jh hg.2.1, ← hg.2.2, ← mul_add]; rfl

theorem exists_bare (g : Word m) :
    ∃ h : Word m, h.Good ∧ h.cnt = 1 ∧ h.grade = g.grade := by
  induction g with
  | atom a => exact ⟨.atom a, trivial, rfl, rfl⟩
  | nil => exact ⟨.nil, trivial, rfl, rfl⟩
  | add _ _ ih => exact ih
  | mul _ _ ih jh =>
    obtain ⟨x,hx,cx,gx⟩ := ih
    obtain ⟨y,hy,cy,gy⟩ := jh
    exact ⟨x.mul y, ⟨hx, hy⟩, by rw [cnt_mul,cx,cy, mul_one], by rw [grade_mul, gx, gy]; rfl⟩

end Word

/-- The registers. -/
structure Reg (m : Menu I) (_R : Type) where
  word : Word m
  good : word.Good

namespace Reg

def shape (g : Reg m R) : Shape I := g.1.shape
def grade (g : Reg m R) : I → ℕ := g.1.grade
def cnt (g : Reg m R) : ℕ := g.1.cnt

def atom (a : m.Tok) : Reg m R := ⟨.atom a, trivial⟩
def nil : Reg m R := ⟨.nil, trivial⟩

def mul (g h : Reg m R) : Reg m R := ⟨g.1.mul h.1, g.2, h.2⟩
def add (g h : Reg m R) (e : g.grade = h.grade) : Reg m R :=
  ⟨g.1.add h.1, g.2, h.2, e⟩
attribute [instance_reducible] shape grade cnt atom nil mul add
theorem cnt_pos (g : Reg m R) : 0 < g.cnt := g.1.cnt_pos

theorem grade_pos (g : Reg m R) (i) : 0 < g.grade i := g.1.grade_pos i

theorem card (g : Reg m R) (i) : g.shape.card i = g.grade i * g.cnt := Word.card g.2 i

theorem pos (g : Reg m R) (i) : 0 < g.shape.card i :=
  g.card i ▸ Nat.mul_pos (g.grade_pos i) g.cnt_pos

instance (g : Reg m R) (i : I) : Nonempty (g.shape i) :=
  Fintype.card_pos_iff.mp (g.pos i)

theorem exists_bare (g : Reg m R) :
    ∃ h : Reg m R, h.cnt = 1 ∧ h.grade = g.grade := by
  obtain ⟨h,e,z⟩ := g.1.exists_bare
  exact ⟨⟨h,e⟩,z⟩

@[simp] theorem shape_atom (a : m.Tok) : (atom a : Reg m R).shape = m.shape a := rfl
@[simp] theorem grade_atom (a : m.Tok) : (atom a : Reg m R).grade = (m.shape a).card := rfl
@[simp] theorem cnt_atom (a : m.Tok) : (atom a : Reg m R).cnt = 1 := rfl

@[simp] theorem shape_add (g h : Reg m R) e : (g.add h e).shape = g.shape + h.shape := rfl

@[simp] theorem grade_add (g h : Reg m R) e : (g.add h e).grade = g.grade := rfl
@[simp] theorem cnt_add (g h : Reg m R) e : (g.add h e).cnt = g.cnt + h.cnt := rfl

variable {X Y Z : Reg m R}

/-- Same-grade re-indexing. -/
structure Renum (X Y : Reg m R) where
  grade : X.grade = Y.grade
  reix : Reindex X.shape Y.shape

namespace Renum

def refl (X : Reg m R) : Renum X X := ⟨rfl, .refl _⟩
def trans (e : Renum X Y) (f : Renum Y Z) : Renum X Z :=
  ⟨e.grade.trans f.grade, e.reix.trans f.reix⟩
def symm (e : Renum X Y) : Renum Y X := ⟨e.grade.symm, e.reix.symm⟩

variable (X Y Z) in
def assoc : Renum ((X.mul Y).mul Z) (X.mul (Y.mul Z)) :=
  ⟨mul_assoc X.grade Y.grade Z.grade, .assoc _ _ _⟩
variable (X Y) in
def swap : Renum (X.mul Y) (Y.mul X) := ⟨mul_comm X.grade Y.grade, .swap _ _⟩
variable (X) in
def unitL : Renum (nil.mul X) X := ⟨one_mul X.grade, .unitL _⟩
variable (X) in
def unitR : Renum (X.mul nil) X := ⟨mul_one X.grade, .unitR _⟩
def mul {W} (e : Renum X Y) (f : Renum Z W) : Renum (X.mul Z) (Y.mul W) :=
  ⟨congrArg₂ (·*·) e.grade f.grade, e.reix.mul f.reix⟩

end Renum
end Reg

variable {A B C D : Shape I} [CommRing R]

open scoped Classical

namespace Mat

/-- Matrix of a partial function. -/
def Single (x : Mat A B R) : Prop :=
  ∀ i b, (∀ a, x i a b = 0) ∨ ∃ t, ∀ a, x i a b = if t = a then 1 else 0

namespace Single

theorem graph (f : ∀ i, B i → A i) : (Mat.graph R f).Single :=
  fun i b => .inr ⟨f i b, fun _ => rfl⟩

theorem tr_graph (f : ∀ i, B i → A i) (hf : ∀ i, Function.Injective (f i)) :
    (Mat.graph R f).tr.Single := by
  intro i a
  by_cases ha : ∃ b, f i b = a
  · obtain ⟨b,rfl⟩ := ha
    exact .inr ⟨b, by simp [Mat.graph, (hf i).eq_iff, eq_comm]⟩
  · exact .inl (fun b => by simp [Mat.graph, not_exists.mp ha b])

theorem mm {x : Mat A B R} {y : Mat B C R} (hx : x.Single) (hy : y.Single) :
    (x ◆ y).Single := by
  intro i c
  rcases hy i c with hc|⟨t,hc⟩
  · exact .inl (by simp [Matrix.mul_apply,hc])
  · simpa [Matrix.mul_apply,hc] using hx i t

theorem kron {x : Mat A B R} {y : Mat C D R} (hx : x.Single) (hy : y.Single) :
    (x ⍟ y).Single := by
  intro i bd
  rcases hx i bd.1 with h|⟨t,h⟩
  · exact .inl (by simp [h])
  rcases hy i bd.2 with g|⟨u,g⟩
  · exact .inl (by simp [g])
  right
  refine ⟨(t,u), fun a => ?_⟩
  rcases a with ⟨a,c⟩
  simp only [kron_apply,h,g]
  simp [← ite_and]
  congr 1
  change _ = ((t,u) = (a,c))
  simp [and_comm]

end Single

/-- In the additive span of matrices of partial functions. -/
inductive Little : Mat A B R → Prop
| single {x} : x.Single → Little x
| zero : Little 0
| add {x y} : Little x → Little y → Little (x+y)
| neg {x} : Little x → Little (-x)

namespace Little

theorem mm {x : Mat A B R} {y : Mat B C R} (hx : x.Little) (hy : y.Little) :
    (x ◆ y).Little := by
  induction hx with
  | single e =>
    induction hy with
    | single f => exact single (e.mm f)
    | zero => rw [Mat.mm_zero]; exact zero
    | add _ _ ih jh => rw [Mat.mm_add]; exact add ih jh
    | neg _ ih => rw [Mat.mm_neg]; exact neg ih
  | zero => rw [Mat.zero_mm]; exact zero
  | add _ _ ih jh => rw [Mat.add_mm]; exact add ih jh
  | neg _ ih => rw [Mat.neg_mm]; exact neg ih

theorem kron {x : Mat A B R} {y : Mat C D R} (hx : x.Little) (hy : y.Little) :
    (x ⍟ y).Little := by
  induction hx with
  | single e =>
    induction hy with
    | single f => exact single (e.kron f)
    | zero => rw [Mat.kron_zero]; exact zero
    | add _ _ ih jh => rw [Mat.kron_add]; exact add ih jh
    | neg _ ih => rw [Mat.kron_neg]; exact neg ih
  | zero => rw [Mat.zero_kron]; exact zero
  | add _ _ ih jh => rw [Mat.add_kron]; exact add ih jh
  | neg _ ih => rw [Mat.neg_kron]; exact neg ih

end Little
end Mat

namespace Reg

variable {X Y Z W : Reg m R}

structure Allowed {X Y : Reg m R} (f : Mat Y.shape X.shape R) : Prop where
  cross : X.grade ≠ Y.grade → f = 0
  little : f.Little
  little_tr : f.tr.Little

namespace Allowed

theorem tr {f : Mat Y.shape X.shape R} (hf : Allowed f) : Allowed f.tr :=
  ⟨fun h => by rw [hf.cross (mt Eq.symm h)]; rfl, hf.little_tr, hf.little⟩

theorem graph (e : X.grade = Y.grade) {f} (hf : ∀ i, Function.Injective (f i)) :
    Allowed (X := X) (Y := Y) (Mat.graph R f) :=
  ⟨fun h => (h e).elim, .single (.graph _), .single (.tr_graph _ hf)⟩

theorem perm (e : Renum X Y) : Allowed (e.reix.mat R) :=
  graph e.grade fun i => (e.reix i).injective

theorem one : Allowed (1 : Mat X.shape X.shape R) := by
  rw [← Reindex.mat_refl]
  exact perm (Renum.refl _)

theorem mm {f : Mat Y.shape X.shape R} {g : Mat X.shape Z.shape R} (hf : Allowed f)
    (hg : Allowed g) : Allowed (f ◆ g) := by
  refine ⟨fun h => ?_, hf.little.mm hg.little, by rw [Mat.tr_mm]; exact hg.little_tr.mm hf.little_tr⟩
  by_cases e : Z.grade = X.grade
  · rw [hf.cross (fun e' => h (e.trans e')), Mat.zero_mm]
  · rw [hg.cross e, Mat.mm_zero]

theorem kron {f : Mat Y.shape X.shape R} {g : Mat Z.shape W.shape R} (hf : Allowed f)
    (hg : Allowed g) : Allowed (X := X.mul W) (Y := Y.mul Z) (f ⍟ g) := by
  refine ⟨fun h => ?_, hf.little.kron hg.little, hf.little_tr.kron hg.little_tr⟩
  by_cases e : X.grade = Y.grade
  · rw [hg.cross (fun e' => h (congrArg₂ (·*·) e e'))]; exact Mat.kron_zero _
  · rw [hf.cross e]; exact Mat.zero_kron _

def group (X Y : Reg m R) : AddSubgroup (Mat Y.shape X.shape R) where
  carrier := Allowed
  zero_mem' := ⟨fun _ => rfl, .zero, .zero⟩
  add_mem' {f g} hf hg := by
    change Allowed f at hf; change Allowed g at hg
    exact ⟨fun h => by rw [hf.cross h, hg.cross h, add_zero], .add hf.little hg.little,
      .add hf.little_tr hg.little_tr⟩
  neg_mem' {f} hf := by
    change Allowed f at hf
    exact ⟨fun h => by rw [hf.cross h, neg_zero], .neg hf.little, .neg hf.little_tr⟩

end Allowed

open CategoryTheory
abbrev Hom (X Y : Reg m R) := ↥(Allowed.group X Y)

instance : SmallCategory (Reg m R) where
  Hom := Hom
  id _ := ⟨1, Allowed.one⟩
  comp f g := ⟨g.1 ◆ f.1, Allowed.mm g.2 f.2⟩
  id_comp _ := Subtype.ext (Mat.mm_one ..)
  comp_id _ := Subtype.ext (Mat.one_mm ..)
  assoc _ _ _ := Subtype.ext (Mat.mm_assoc ..).symm

def mat (f : X ⟶ Y) : Mat Y.shape X.shape R := f.1

@[ext] theorem ext {f g : X ⟶ Y} (e : mat f = mat g) : f = g := Subtype.ext e

theorem allowed (f : X ⟶ Y) : Allowed (mat f) := f.2

instance : Preadditive (Reg m R) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Mat.mm_add ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Mat.add_mm ..)

@[simp] theorem mat_id : mat (𝟙 X) = 1 := rfl
@[simp] theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) : mat (f ≫ g) = mat g ◆ mat f := rfl
@[simp] theorem mat_zero : mat (0 : X ⟶ Y) = 0 := rfl
@[simp] theorem mat_add (f g : X ⟶ Y) : mat (f + g) = mat f + mat g := rfl
@[simp] theorem mat_sub (f g : X ⟶ Y) : mat (f - g) = mat f - mat g := rfl
@[simp] theorem mat_neg (f : X ⟶ Y) : mat (-f) = -(mat f) := rfl

def matAdd : (X ⟶ Y) →+ Mat Y.shape X.shape R where
  toFun := mat
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem mat_sum {ι : Type*} (t : Finset ι) (f : ι → (X ⟶ Y)) :
    mat (∑ i ∈ t, f i) = ∑ i ∈ t, mat (f i) := map_sum matAdd f t

/-- Reindexing as a register symmetry. -/
def perm (e : Renum X Y) : X ≅ Y where
  hom := ⟨_, Allowed.perm e⟩
  inv := ⟨_, Allowed.perm e.symm⟩
  hom_inv_id := ext e.reix.sx
  inv_hom_id := ext e.reix.xs

@[simp] theorem mat_perm_hom (e : Renum X Y) :
    mat (perm e).hom = e.reix.mat R := rfl

@[simp] theorem mat_perm_inv (e : Renum X Y) :
    mat (perm e).inv = e.symm.reix.mat R := rfl

theorem perm_refl : perm (Renum.refl X) = Iso.refl X := Iso.ext (ext Reindex.mat_refl)

theorem perm_trans (e : Renum X Y) (f : Renum Y Z) :
    perm (e.trans f) = perm e ≪≫ perm f := Iso.ext (ext (Reindex.mat_trans ..))

theorem perm_symm (e : Renum X Y) : perm e.symm = (perm e).symm := rfl

open MonoidalCategory

def tensor (f : X ⟶ Y) (g : Z ⟶ W) : X.mul Z ⟶ Y.mul W :=
  ⟨_, (allowed f).kron (allowed g)⟩

instance : MonoidalCategoryStruct (Reg m R) where
  tensorObj := mul
  tensorUnit := nil
  tensorHom := tensor
  whiskerLeft X _ _ g := tensor (𝟙 X) g
  whiskerRight f Z := tensor f (𝟙 Z)
  associator _ _ _ := perm (.assoc _ _ _)
  leftUnitor _ := perm (.unitL _)
  rightUnitor _ := perm (.unitR _)

theorem mat_tensor (f : X ⟶ Y) (g : Z ⟶ W) :
    mat (f ⊗ₘ g) = mat f ⍟ mat g := rfl

theorem mat_whiskerLeft (f : X ⟶ Y) : mat (Z ◁ f) = (1 : Mat Z.shape Z.shape R) ⍟ mat f := rfl

theorem mat_whiskerRight (f : X ⟶ Y) : mat (f ▷ Z) = mat f ⍟ (1 : Mat Z.shape Z.shape R) := rfl

theorem perm_mul (e : Renum X Y) (f : Renum Z W) :
    (perm (X := X ⊗ Z) (Y := Y ⊗ W) (e.mul f)).hom = (perm e).hom ⊗ₘ (perm f).hom :=
  ext (Reindex.mat_mul ..)

theorem perm_refl_hom : (perm (Renum.refl X)).hom = 𝟙 X := by rw [perm_refl]; rfl

theorem perm_trans_hom (e : Renum X Y) (f : Renum Y Z) :
    (perm (e.trans f)).hom = (perm e).hom ≫ (perm f).hom :=
  ext (Reindex.mat_trans ..)

theorem perm_symm_hom (e : Renum X Y) : (perm e.symm).hom = (perm e).inv := rfl

theorem associator_eq : α_ X Y Z = perm (.assoc _ _ _) := rfl
theorem leftUnitor_eq : λ_ X = perm (.unitL _) := rfl
theorem rightUnitor_eq : ρ_ X = perm (.unitR _) := rfl

instance : MonoidalCategory (Reg m R) := by
  refine MonoidalCategory.ofTensorHom
    (fun _ _ => ext Mat.kron_one)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => ext (Mat.kron_mm ..))
    (fun _ _ _ => ext (Reindex.assoc_nat ..))
    (fun _ => ext (Reindex.unitL_nat ..))
    (fun _ => ext (Reindex.unitR_nat ..)) ?_ ?_
  · intros
    simp only [associator_eq, ← perm_refl_hom, ← perm_mul, ← perm_trans_hom]
    rfl
  · intros
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, ← perm_refl_hom, ← perm_mul, ← perm_trans_hom]
    rfl

instance : SymmetricCategory (Reg m R) where
  braiding _ _ := perm (.swap _ _)
  braiding_naturality_right _ _ _ _ := ext (Reindex.swap_nat ..)
  braiding_naturality_left _ _ := ext (Reindex.swap_nat ..)
  hexagon_forward _ _ _ := by
    simp only [associator_eq, ← id_tensorHom, ← tensorHom_id, ← perm_refl_hom, ← perm_mul,
      ← perm_trans_hom]; rfl
  hexagon_reverse _ _ _ := by
    simp only [associator_eq, ← perm_symm_hom, ← id_tensorHom, ← tensorHom_id,
      ← perm_refl_hom, ← perm_mul, ← perm_trans_hom]; rfl
  symmetry _ _ := Iso.hom_inv_id _

instance : MonoidalPreadditive (Reg m R) where
  whiskerLeft_zero := ext (Mat.kron_zero ..)
  zero_whiskerRight := ext (Mat.zero_kron ..)
  whiskerLeft_add _ _ := ext (Mat.kron_add ..)
  add_whiskerRight _ _ := ext (Mat.add_kron ..)

theorem braiding_eq : β_ X Y = perm (.swap _ _) := rfl

@[simp] theorem shape_tensor : (X ⊗ Y).shape = X.shape * Y.shape := rfl
@[simp] theorem grade_tensor : (X ⊗ Y).grade = X.grade * Y.grade := rfl
@[simp] theorem cnt_tensor : (X ⊗ Y).cnt = X.cnt * Y.cnt := rfl
@[simp] theorem shape_unit : (𝟙_ (Reg m R)).shape = 1 := rfl
@[simp] theorem grade_unit : (𝟙_ (Reg m R)).grade = 1 := rfl
@[simp] theorem cnt_unit : (𝟙_ (Reg m R)).cnt = 1 := rfl

theorem cross (h : X.grade ≠ Y.grade) (f : X ⟶ Y) : f = 0 :=
  ext ((allowed f).cross h)

def tr (f : X ⟶ Y) : Y ⟶ X := ⟨_, (allowed f).tr⟩

@[simp] theorem mat_tr (f : X ⟶ Y) : mat (tr f) = (mat f).tr := rfl
@[simp] theorem tr_tr (f : X ⟶ Y) : tr (tr f) = f := rfl
@[simp] theorem tr_id : tr (𝟙 X) = 𝟙 X := ext Mat.tr_one
@[simp] theorem tr_comp (f : X ⟶ Y) (g : Y ⟶ Z) : tr (f ≫ g) = tr g ≫ tr f :=
  ext (Mat.tr_mm ..)
@[simp] theorem tr_add (f g : X ⟶ Y) : tr (f+g) = tr f + tr g := rfl
@[simp] theorem tr_neg (f : X ⟶ Y) : tr (-f) = -(tr f) := rfl
@[simp] theorem tr_tensor (f : X ⟶ Y) (g : Z ⟶ W) : tr (f ⊗ₘ g) = tr f ⊗ₘ tr g := rfl

def dual (e : X ≅ Y) : X ≅ Y where
  hom := tr e.inv
  inv := tr e.hom
  hom_inv_id := by rw [← tr_comp]; simp
  inv_hom_id := by rw [← tr_comp]; simp

@[simp] theorem dual_hom (e : X ≅ Y) : (dual e).hom = tr e.inv := rfl
@[simp] theorem dual_inv (e : X ≅ Y) : (dual e).inv = tr e.hom := rfl

end Reg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
