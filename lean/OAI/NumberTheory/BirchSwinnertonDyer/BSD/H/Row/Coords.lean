module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Reg.RegFrames
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Coordinates for bases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open CategoryTheory
open scoped Classical

variable {I J : Type} {A B C D : Shape I} {R : Type} [CommRing R]

/-- A basis with columns labeled by B and rows labeled by A. -/
structure Coords (A B : Shape I) (R : Type) [CommRing R] where
  mat : Mat A B R
  inv : Mat B A R
  mat_inv : mat ◆ inv = 1
  inv_mat : inv ◆ mat = 1

attribute [simp] Coords.mat_inv Coords.inv_mat

namespace Coords

@[simp] theorem mat_inv_assoc (e : Coords A B R) (x : Mat A C R) :
    e.mat ◆ e.inv ◆ x = x := by rw [← Mat.mm_assoc]; simp

@[simp] theorem inv_mat_assoc (e : Coords A B R) (x : Mat B C R) :
    e.inv ◆ e.mat ◆ x = x := by rw [← Mat.mm_assoc]; simp

@[ext] theorem ext {e f : Coords A B R} (h : e.mat = f.mat) : e = f := by
  have k : e.inv = f.inv := by rw [← e.inv_mat_assoc f.inv, h]; simp
  cases e; cases f; congr

theorem card [CharZero R] (e : Coords A B R) (i) : A.card i = B.card i := by
  have h := Matrix.trace_mul_comm (e.mat i) (e.inv i)
  simp only [← Mat.mm_apply,mat_inv,inv_mat,Mat.one_apply, Matrix.trace_one] at h
  exact Nat.cast_injective h


def refl (A : Shape I) (R) [CommRing R] : Coords A A R :=
  ⟨1, 1, by simp, by simp⟩

@[simp] theorem mat_refl (A : Shape I) (R) [CommRing R] :
    (refl A R).mat = 1 := rfl

@[simp] theorem inv_refl (A : Shape I) (R) [CommRing R] :
    (refl A R).inv = 1 := rfl
variable (e : Coords A B R)

def symm  : Coords B A R :=
  ⟨e.inv, e.mat, by simp, by simp⟩

@[simp] theorem mat_symm  :
    (symm e).mat = e.inv := rfl

@[simp] theorem inv_symm  :
    (symm e).inv = e.mat := rfl

def mul (f : Coords B C R) : Coords A C R :=
  ⟨e.mat ◆ f.mat, f.inv ◆ e.inv, by simp, by simp⟩

@[simp] theorem mat_mul (f : Coords B C R) :
    (mul e f).mat = e.mat ◆ f.mat := rfl

@[simp] theorem inv_mul (f : Coords B C R) :
    (mul e f).inv = f.inv ◆ e.inv := rfl

def dual  : Coords A B R :=
  ⟨e.inv.tr, e.mat.tr, by rw [← Mat.tr_mm]; simp, by rw [← Mat.tr_mm]; simp⟩

@[simp] theorem mat_dual  :
    (dual e).mat = e.inv.tr := rfl

@[simp] theorem inv_dual  :
    (dual e).inv = e.mat.tr := rfl

def kron (f : Coords C D R) : Coords (A*C) (B*D) R :=
  ⟨e.mat ⍟ f.mat, e.inv ⍟ f.inv, by simp [Mat.kron_mm], by simp [Mat.kron_mm]⟩

@[simp] theorem mat_kron (f : Coords C D R) :
    (kron e f).mat = e.mat ⍟ f.mat := rfl

@[simp] theorem inv_kron (f : Coords C D R) :
    (kron e f).inv = e.inv ⍟ f.inv := rfl

def bidi (f : Coords C D R) : Coords (A+C) (B+D) R :=
  ⟨e.mat.bidi f.mat, e.inv.bidi f.inv, by simp [Mat.bidi_mm], by simp [Mat.bidi_mm]⟩

@[simp] theorem mat_bidi (f : Coords C D R) :
    (bidi e f).mat = e.mat.bidi f.mat := rfl

@[simp] theorem inv_bidi (f : Coords C D R) :
    (bidi e f).inv = e.inv.bidi f.inv := rfl


def pull (σ : J → I) : Coords (A.pull σ) (B.pull σ) R :=
  ⟨e.mat.pull σ, e.inv.pull σ, by rw [← Mat.pull_mm]; simp, by rw [← Mat.pull_mm]; simp⟩

@[simp] theorem mat_pull (σ : J → I) :
    (pull e σ).mat = e.mat.pull σ := rfl

@[simp] theorem inv_pull (σ : J → I) :
    (pull e σ).inv = e.inv.pull σ := rfl
variable {K : Type} [CommRing K]

def map (ϕ : R →+* K) : Coords A B K :=
  ⟨Mat.map ϕ e.mat, Mat.map ϕ e.inv, by rw [← Mat.map_mm]; simp, by rw [← Mat.map_mm]; simp⟩

@[simp] theorem mat_map (ϕ : R →+* K) :
    (map e ϕ).mat = Mat.map ϕ e.mat := rfl

@[simp] theorem inv_map (ϕ : R →+* K) :
    (map e ϕ).inv = Mat.map ϕ e.inv := rfl

def perm (e : Reindex B A) (R) [CommRing R] : Coords A B R :=
  ⟨e.mat R, e.symm.mat R, by simp, by simp⟩

@[simp] theorem mat_perm (e : Reindex B A) (R) [CommRing R] :
    (perm e R).mat = e.mat R := rfl

@[simp] theorem inv_perm (e : Reindex B A) (R) [CommRing R] :
    (perm e R).inv = e.symm.mat R := rfl
variable {m : Menu I} {X Y Z : Reg m R}

def iso (f : X ≅ Y) : Coords Y.shape X.shape R :=
  ⟨Reg.mat f.hom, Reg.mat f.inv, by simp [← Reg.mat_comp], by simp [← Reg.mat_comp]⟩

@[simp] theorem mat_iso (f : X ≅ Y) :
    (iso f).mat = Reg.mat f.hom := rfl

@[simp] theorem inv_iso (f : X ≅ Y) :
    (iso f).inv = Reg.mat f.inv := rfl

def frame (s : SumFrame X Y Z) : Coords Z.shape (X.shape+Y.shape) R :=
  ⟨Reg.joinMat s, Reg.splitMat s, by simp, by simp⟩

@[simp] theorem mat_frame (s : SumFrame X Y Z) :
    (frame s).mat = Reg.joinMat s := rfl

@[simp] theorem inv_frame (s : SumFrame X Y Z) :
    (frame s).inv = Reg.splitMat s := rfl


@[simp] theorem symm_symm : e.symm.symm = e := rfl
@[simp] theorem dual_dual : e.dual.dual = e := rfl

@[simp] theorem dual_mul (f : Coords B C R) : (e.mul f).dual = e.dual.mul f.dual :=
  ext (Mat.tr_mm ..)

@[simp] theorem dual_kron (f : Coords C D R) : (e.kron f).dual = e.dual.kron f.dual := rfl

@[simp] theorem dual_refl : (refl A R).dual = refl A R := ext Mat.tr_one

@[simp] theorem refl_mul : (refl A R).mul e = e := ext (Mat.one_mm _)

@[simp] theorem mul_refl : e.mul (refl B R) = e := ext (Mat.mm_one _)

theorem frame_frame (h : X.grade = Y.grade) :
    frame (Reg.frame h) = refl _ R := ext (Reg.join_frame h)

end Coords

def scoreSpace (A : Shape I) : Submodule ℝ (∀ i, A i → ℝ) where
  carrier := {f | ∃ c, ∀ i a, |f i a| ≤ c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,h⟩ ⟨b,g⟩
    exact ⟨a+b,fun _ _ => le_trans (abs_add_le ..) (add_le_add (h ..) (g ..))⟩
  smul_mem' := by
    rintro r f ⟨a,h⟩
    exact ⟨|r| * a,fun i b => by
      change |r * f i b| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i b) (abs_nonneg _)⟩

/-- Bounded column scores. -/
def Score (A : Shape I) := ↥(scoreSpace A)
  deriving AddCommGroup, Module ℝ, PartialOrder

namespace Score

instance : CoeFun (Score A) (fun _ => ∀ i, A i → ℝ) := ⟨fun f => f.1⟩

theorem bound (f : Score A) : ∃ c, ∀ i a, |f i a| ≤ c := f.2

@[ext] theorem ext {f g : Score A} (h : ∀ i a, f i a = g i a) : f = g :=
  Subtype.ext (funext fun i => funext (h i))

theorem le_def {f g : Score A} : f ≤ g ↔ ∀ i a, f i a ≤ g i a := Iff.rfl

def of (f : ∀ i, A i → ℝ) (h : ∃ c, ∀ i a, |f i a| ≤ c) : Score A := ⟨f,h⟩
@[simp] theorem of_apply (f : ∀ i, A i → ℝ) (h i a) : of f h i a = f i a := rfl

@[simp] theorem zero_apply (i a) : (0 : Score A) i a = 0 := rfl

variable (f g : Score A)

@[simp] theorem add_apply (i a) : (f+g) i a = f i a + g i a := rfl
@[simp] theorem neg_apply (i a) : (-f) i a = -f i a := rfl
@[simp] theorem sub_apply (i a) : (f-g) i a = f i a - g i a := rfl
@[simp] theorem smul_apply (r : ℝ) (i a) : (r • f) i a = r * f i a := rfl

def const (A : Shape I) (c : ℝ) : Score A := of (fun _ _ => c) ⟨|c|,fun _ _ => le_rfl⟩

@[simp] theorem const_apply (c) (i a) : const A c i a = c := rfl


def comp (p : ∀ i, B i → A i) : Score B :=
  of (fun i b => f i (p i b)) (by obtain ⟨c,h⟩ := f.bound; exact ⟨c,fun _ _ => h ..⟩)

@[simp] theorem comp_apply (p : ∀ i, B i → A i) (i b) :
    f.comp p i b = f i (p i b) := rfl

def kron (g : Score B) : Score (A*B) :=
  f.comp (fun _ => Prod.fst) + g.comp (fun _ => Prod.snd)

@[simp] theorem kron_apply (g : Score B) (i x) : f.kron g i x = f i x.1 + g i x.2 := rfl

def concat (g : Score B) : Score (A+B) :=
  of (fun i => Sum.elim (f i) (g i)) (by
    obtain ⟨a,h⟩ := f.bound
    obtain ⟨b,g⟩ := g.bound
    refine ⟨max a b, ?_⟩
    rintro i (x|y)
    · exact le_max_of_le_left (h ..)
    · exact le_max_of_le_right (g ..))

@[simp] theorem concat_inl (g : Score B) (i a) : f.concat g i (.inl a) = f i a := rfl
@[simp] theorem concat_inr (g : Score B) (i a) : f.concat g i (.inr a) = g i a := rfl

@[simp] theorem concat_smul (g : Score B) (r : ℝ) :
    (r • f).concat (r • g) = r • (f.concat g) := by ext _ a; cases a <;> rfl

@[simp] theorem kron_smul (g : Score B) (r : ℝ) :
    (r • f).kron (r • g) = r • (f.kron g) := by ext _ a; simp [mul_add]

end Score

/-- Read a register (indexed upstream by I) at a site with its own
sample indices J and coefficient field K. -/
structure SiteMap (I R J K : Type) [CommRing R] [NormedField K] extends Setup J K where
  σ : J → I
  ϕ : R →+* K
  integral (r : R) : ‖ϕ r‖ ≤ 1

namespace SiteMap

variable {K : Type} [NormedField K] (s : SiteMap I R J K)

def map : Mat A B R →+ Mat (A.pull s.σ) (B.pull s.σ) K where
  toFun x := (Mat.map s.ϕ x).pull s.σ
  map_zero' := by simp
  map_add' _ _ := by rw [map_add]; rfl

@[simp] theorem map_apply (x : Mat A B R) (j a b) :
    s.map x j a b = s.ϕ (x (s.σ j) a b) := rfl

@[simp] theorem map_one : s.map (1 : Mat A A R) = 1 := by simp [map]

@[simp] theorem map_mm (x : Mat A B R) (y : Mat B C R) :
    s.map (x ◆ y) = s.map x ◆ s.map y := by simp [map]

@[simp] theorem map_tr (x : Mat A B R) : s.map x.tr = (s.map x).tr := rfl

theorem map_kron (x : Mat A B R) (y : Mat C D R) :
    s.map (x ⍟ y) = s.map x ⍟ s.map y := by
  change (Mat.map s.ϕ (x ⍟ y)).pull _ = _
  rw [Mat.map_kron]
  rfl

theorem map_perm (e : Reindex A B) : s.map (e.mat R) = (e.pull s.σ).mat K := by
  change (Mat.map s.ϕ (e.mat R)).pull _ = _
  rw [Mat.map_mat]
  rfl

def table (e : Coords A B R) (f : Score B) : Scroll (A.pull s.σ) K := fun j =>
  Factor.of (.leg 0 (fun b => s.L j * f (s.σ j) b)) (s.map e.mat j)

theorem table_apply (e : Coords A B R) (f : Score B) (j) :
    s.table e f j = Factor.of (.leg 0 (fun b => s.L j * f (s.σ j) b)) (s.map e.mat j) := rfl

theorem table_mul (d : Coords A B R) (e : Coords B C R) (f : Score C) :
    s.table (d.mul e) f = (s.table e f).act (s.map d.mat) := by
  funext j
  rw [Scroll.act_apply, table_apply, table_apply, Coords.mat_mul, map_mm]
  rfl

theorem table_refl_zero :
    s.table (.refl A R) 0 = .origin _ := by
  funext j
  rw [table_apply, Coords.mat_refl, map_one, Mat.one_apply,
    Scroll.origin_apply, Factor.record_def]
  refine Factor.of_congr (congrArg (Layout.leg _) ?_) (fun _ _ => Matrix.one_apply)
  funext
  simp

theorem table_add_const (e : Coords A B R) (f : Score B) (c : ℝ) :
    s.table e (f + .const _ c) = (s.table e f).shift (fun j => s.L j * c) := by
  funext j
  rw [Scroll.shift_apply, table_apply, table_apply, Factor.of_mul_cash]
  refine Factor.of_congr (Layout.ext rfl ?_) (fun _ _ => rfl)
  ext
  simp [mul_add]


theorem table_kron (d : Coords A B R) (e : Coords C D R) (f : Score B) (g : Score D) :
    s.table (d.kron e) (f.kron g) = (s.table d f).tensor (s.table e g) := by
  funext j
  rw [table_apply, Scroll.tensor_apply, table_apply, table_apply,
    Factor.pull_of, Factor.pull_of, Factor.of_mul, Coords.mat_kron, map_kron]
  refine Factor.of_congr (Layout.ext ?_ ?_) (fun _ _ => rfl)
  · ext p x y
    change (0 = p → x = y) ↔ (0 = p → x.1 = y.1) ∧ (0 = p → x.2 = y.2)
    rw [← imp_and]
    exact imp_congr_right (fun _ => Prod.ext_iff)
  · funext
    simp [mul_add]

theorem table_column (d : Coords A B R) (f : Score B) (p : Reindex C B) :
    s.table (d.mul (Coords.perm p R)) (f.comp (fun i => p i)) = s.table d f := by
  funext j
  rw [table_apply, table_apply, Coords.mat_mul, Coords.mat_perm, map_mm, map_perm]
  apply Factor.of_equiv (p (s.σ j))
  · intros; exact imp_congr_right fun _ => (Equiv.apply_eq_iff_eq _).symm
  · intros; rfl
  · intros; exact Reindex.mm_mat_apply ..

theorem near_table (d : Coords A B R) (f : Score B) :
    s.Near (s.table d f) := by
  intro ε h
  refine Filter.Eventually.of_forall fun j => .of (Format.leg_on ?_ _) _
  exact ⟨⟨0,rfl⟩, by simpa using mul_nonneg h.le (s.L_pos j).le⟩

end SiteMap

namespace Mat

/-- Simultaneous column/row little property. -/
structure Tiny (x : Mat A B R) : Prop where
  little : x.Little
  tr : x.tr.Little

theorem Tiny.mm {x : Mat A B R} {y : Mat B C R} (h : x.Tiny) (g : y.Tiny) :
    (x ◆ y).Tiny := ⟨h.little.mm g.little, by rw [tr_mm]; exact g.tr.mm h.tr⟩

theorem Tiny.kron {x : Mat A B R} {y : Mat C D R} (h : x.Tiny) (g : y.Tiny) :
    (x ⍟ y).Tiny := ⟨h.little.kron g.little, h.tr.kron g.tr⟩

theorem Tiny.add {x y : Mat A B R} (h : x.Tiny) (g : y.Tiny) :
    (x+y).Tiny := ⟨h.little.add g.little, h.tr.add g.tr⟩

theorem Tiny.graph {f : ∀ i, B i → A i} (h : ∀ i, Function.Injective (f i)) :
    (Mat.graph R f).Tiny := ⟨.single (.graph _), .single (.tr_graph _ h)⟩

theorem Tiny.tran {x : Mat A B R} (h : x.Tiny) : x.tr.Tiny := ⟨h.tr,h.little⟩

theorem tiny_inl : (inl A B R).Tiny := Tiny.graph fun _ => Sum.inl_injective
theorem tiny_inr : (inr A B R).Tiny := Tiny.graph fun _ => Sum.inr_injective

theorem Tiny.rows {x : Mat A C R} {y : Mat B C R} (h : x.Tiny) (g : y.Tiny) :
    (x.rows y).Tiny := by
  rw [rows_eq]
  exact (tiny_inl.mm h).add (tiny_inr.mm g)

theorem Tiny.cols {x : Mat C A R} {y : Mat C B R} (h : x.Tiny) (g : y.Tiny) :
    (x.cols y).Tiny := (h.tran.rows g.tran).tran

theorem Tiny.zero : (0 : Mat A B R).Tiny := ⟨.zero,.zero⟩

theorem Tiny.one : (1 : Mat A A R).Tiny := by
  rw [← graph_id]
  exact .graph fun _ => Function.injective_id

theorem Tiny.bidi {x : Mat A B R} {y : Mat C D R} (h : x.Tiny) (g : y.Tiny) :
    (x.bidi y).Tiny := (h.cols .zero).rows (.cols .zero g)

end Mat

variable {m : Menu I} {X Y Z : Reg m R}

theorem Reg.tiny (f : X ⟶ Y) : (mat f).Tiny := ⟨(allowed f).little,(allowed f).little_tr⟩

namespace Coords

/-- A basis and its inverse tiny. -/
structure Small (e : Coords A B R) : Prop where
  mat : e.mat.Tiny
  inv : e.inv.Tiny

variable {e : Coords A B R}

theorem Small.mul {f : Coords B C R} (h : e.Small) (g : f.Small) :
    (e.mul f).Small := ⟨h.mat.mm g.mat,g.inv.mm h.inv⟩

theorem Small.kron {f : Coords C D R} (h : e.Small) (g : f.Small) :
    (e.kron f).Small := ⟨h.mat.kron g.mat,h.inv.kron g.inv⟩

theorem Small.bidi {f : Coords C D R} (h : e.Small) (g : f.Small) :
    (e.bidi f).Small := ⟨h.mat.bidi g.mat,h.inv.bidi g.inv⟩

theorem Small.refl : (Coords.refl A R).Small := ⟨.one,.one⟩

theorem Small.dual (h : e.Small) : e.dual.Small := ⟨h.inv.tran,h.mat.tran⟩

theorem Small.symm (h : e.Small) : e.symm.Small := ⟨h.inv,h.mat⟩

theorem Small.iso (f : X ≅ Y) : (Coords.iso f).Small := ⟨Reg.tiny _,Reg.tiny _⟩

theorem Small.frame (s : SumFrame X Y Z) : (Coords.frame s).Small :=
  ⟨(Reg.tiny _).cols (Reg.tiny _), (Reg.tiny _).rows (Reg.tiny _)⟩

theorem Small.perm (e : Reindex B A) : (Coords.perm e R).Small :=
  ⟨.graph (fun i => (e i).injective), .graph (fun i => (e.symm i).injective)⟩

end Coords
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
