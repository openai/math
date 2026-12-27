module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthBasic

/-!
# Interpolation from sections through arbitrary finite depth

We have spaces of sections mapping to columns (`Book`); their images
should generate any prescribed column of finite support through
arbitrary finite depth. Everything is quantitative and uniform in
families: the cost of the lift is measured in terms of the depth.
See `Rich`.

If a family of arrows **from** these spaces is given, such that the
value on a section is determined by its finite-depth image up to a
decaying error (`Coherent`), we can extend to a row on all coordinates
with correspondingly decaying weight.

The row is uniquely determined in a wide class; for uniqueness alone
one only needs a pointwise-in-the-base density condition `Detects`.

This file contains the definitions; see `Rich.interpolate`,
`Detects.ext`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound CategoryTheory

namespace BSD.Depth.Read

universe w v u₀

variable {C : Type u₀} [Category.{v} C]

abbrev Col (Y : C) (X : DSeq C) := ∀ i, Y ⟶ X.obj i

abbrev Row (X : DSeq C) (Y : C) := ∀ i, X.obj i ⟶ Y

section
variable {X : DSeq C} {Y Z : C}

abbrev pre (g : Z ⟶ Y) (x : Col Y X) : Col Z X := fun i => g ≫ x i

/-- Same image through depth `n`, i.e., coordinates of depth
**strictly** less than `n` agree. -/
def Through (n : ℤ) (x y : Col Y X) : Prop := ∀ i, X.d i < n → x i = y i

variable [Preadditive C]

open Classical

/-- Standard basis column. -/
def basis (X : DSeq C) (i : X.ι) : Col (X.obj i) X :=
  Pi.single i (𝟙 (X.obj i))

@[simp] theorem basis_self (i : X.ι) : basis X i i = 𝟙 (X.obj i) :=
  Pi.single_eq_same ..

@[simp] theorem basis_ne {i j : X.ι} (h : j ≠ i) : basis X i j = 0 :=
  Pi.single_eq_of_ne h _

variable [∀ U V : C, TopologicalSpace (U ⟶ V)]

abbrev Pairing (x : Col Y X) (f : Row X Z) (a : Y ⟶ Z) :=
  HasSum (fun i => x i ≫ f i) a

end

/-- System of sections (or more precisely, *spaces* of sections).
`ht` measures complexity (e.g., log of maximal pole order). -/
structure Book (X : DSeq C) where
  Sec : Type*
  dom : Sec → C
  col : ∀ s, Col (dom s) X
  ht : Sec → ℝ

/-- Reading specified on the sections. -/
abbrev Reading {X : DSeq C} (B : Book X) (Y : C) :=
  ∀ s : B.Sec, B.dom s ⟶ Y

/-- The row realizes the specified reading. -/
def Reads [Preadditive C] [∀ U V : C, TopologicalSpace (U ⟶ V)]
    {X : DSeq C} {Y : C} (B : Book X) (f : Row X Y) (F : Reading B Y) : Prop :=
  ∀ s, Pairing (B.col s) f (F s)

variable (S : WSys.{w} C Unit)
variable {A : Type w}

section Family
variable {X : A → DSeq C} {Y : A → C}

/-- Weight zero, depth costs logarithmically in the parameter. -/
def ColWt (u : A → ℝ) (x : ∀ a, Col (Y a) (X a)) : Prop :=
  S.Good (fun p : Σ a, (X a).ι => |u p.1| + ell ((X p.1).d p.2))
    (fun _ => ()) (fun _ => 0) (fun p => x p.1 p.2)

/-- Decaying weight, depth costs logarithmically in the parameter. -/
def RowWt (u r K : A → ℝ) (f : ∀ a, Row (X a) (Y a)) : Prop :=
  S.Good (fun p : Σ a, (X a).ι => |u p.1| + ell ((X p.1).d p.2))
    (fun _ => ()) (fun p => decay (r p.1) (K p.1) ((X p.1).d p.2))
    (fun p => f p.1 p.2)

end Family

variable [Preadditive C]

section Single
variable {X : DSeq C} {Y : C}

def positive (f : Row X Y) : Row X Y :=
  fun i => if 0 ≤ X.d i then f i else 0

/-- Row decay on nonnegative depths only; enough for uniqueness. -/
def Decays (f : Row X Y) : Prop :=
  ∃ r K : ℝ, 0 < K ∧ RowWt S (fun _ : PUnit => 0)
    (fun _ => r) (fun _ => K) (fun _ => positive f)

/-- Each coordinate has lifts through depth `n`; on coordinates of
greater depth they may have any weight-zero error. -/
def Detects (B : Book X) : Prop :=
  ∀ i : X.ι, ∃ (s : ℕ → B.Sec) (g : ∀ n, X.obj i ⟶ B.dom (s n)),
    (∀ n : ℕ, Through n (pre (g n) (B.col (s n))) (basis X i)) ∧
    ColWt S (fun p : PUnit × ℕ => ell p.2)
      (fun p => pre (g p.2) (B.col (s p.2)))

end Single

variable {X : A → DSeq C} {Y : A → C}

/-- System of sections with controlled lifts. The tests allow reindexing
by `I` (of the same universe) and a new parameter `v`. -/
structure Rich (u : A → ℝ) (B : ∀ a, Book (X a)) : Prop where
  /-- Controlled format of depth sequences. -/
  format : Format u (fun a => (X a).toShape)
  /-- Each column has a lower bound on depth. -/
  lower : ∀ a s, ∃ m : ℤ, Through m ((B a).col s) 0
  /-- Sections with polynomial height give weight-zero columns. -/
  col {I : Type w} {v : I → ℝ} (e : I → A) (hu : Poly v (fun i => u (e i)))
    (s : ∀ i, (B (e i)).Sec) (hs : Poly v (fun i => (B (e i)).ht (s i))) :
    ColWt S v (fun i => (B (e i)).col (s i))
  /-- Jointly lift all coordinates of absolute depth ≤ `n`,
  realizing their basis columns through depth `n+1`. -/
  lift {I : Type w} {v : I → ℝ} (e : I → A) (hu : Poly v (fun i => u (e i)))
    (n : I → ℕ) (hn : Moderate v (fun i => n i)) :
    ∃ (s : ∀ i, (B (e i)).Sec)
      (g : ∀ i (j : (X (e i)).Ball (n i)), (X (e i)).obj j ⟶ (B (e i)).dom (s i)),
      Poly v (fun i => (B (e i)).ht (s i)) ∧
      S.Good (fun p : Σ i, (X (e i)).Ball (n i) => v p.1)
        (fun _ => ()) (fun _ => 0) (fun p => g p.1 p.2) ∧
      ∀ i j, Through ((n i : ℤ) + 1)
        (pre (g i j) ((B (e i)).col (s i))) (basis (X (e i)) j)

/-- Readings respect the through-depth data: if two columns of
sections agree through depth `n` after precomposition, then the
corresponding readings agree (after precomposition) up to an error
of decay at `n`. This estimate holds for all families of sections
of polynomial height and precompositions of weight zero; the
through-depth `n` may be moderate. -/
def Coherent (u r K : A → ℝ) (B : ∀ a, Book (X a))
    (F : ∀ a, Reading (B a) (Y a)) : Prop :=
  ∀ {I : Type w} {v : I → ℝ} (e : I → A), Poly v (fun i => u (e i)) →
    ∀ (n : I → ℤ), Moderate v (fun i => n i) →
    ∀ (s t : ∀ i, (B (e i)).Sec),
      Poly v (fun i => (B (e i)).ht (s i)) →
      Poly v (fun i => (B (e i)).ht (t i)) →
    ∀ {Z : I → C}
      (g : ∀ i, Z i ⟶ (B (e i)).dom (s i))
      (g' : ∀ i, Z i ⟶ (B (e i)).dom (t i)),
      S.Good v (fun _ => ()) (fun _ => 0) g →
      S.Good v (fun _ => ()) (fun _ => 0) g' →
      (∀ i, Through (n i) (pre (g i) ((B (e i)).col (s i)))
        (pre (g' i) ((B (e i)).col (t i)))) →
      S.Good v (fun _ => ()) (fun i => decay (r (e i)) (K (e i)) (n i))
        (fun i => (g i ≫ F (e i) (s i)) - (g' i ≫ F (e i) (t i)))

end BSD.Depth.Read

end OAI.NumberTheory.BirchSwinnertonDyer
