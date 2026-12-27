module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MatSystem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Label


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.Depth

universe w w' v u₀

section

variable {I : Type*}

/-- Entry index for a family of matrices: index, input, output.
(Note `F i y x` itself puts the output first.) -/
@[ext] structure Entry (S T : I → Shape) where
  i : I
  x : (S i).ι
  y : (T i).ι

/-- Entry index (with sequences). -/
abbrev MEntry {C : Type*} (X Y : I → DSeq C) :=
  Entry (fun i => (X i).toShape) (fun i => (Y i).toShape)

namespace Entry

variable {S T : I → Shape}

abbrev dx (e : Entry S T) : ℤ := (S e.i).d e.x
abbrev dy (e : Entry S T) : ℤ := (T e.i).d e.y

abbrev param (u : I → ℝ) (e : Entry S T) : ℝ :=
  |u e.i| + ell e.dx + ell e.dy

lemma param_nonneg (u : I → ℝ) (e : Entry S T) : 0 ≤ param u e := by
  unfold param; positivity

lemma poly (u : I → ℝ) :
    Poly (param u) (fun e : Entry S T => u e.i) :=
  (Poly.refl _).of_le' fun _ =>
    (le_add_of_nonneg_right (ell_nonneg _)).trans (le_add_of_nonneg_right (ell_nonneg _))

lemma moderate_x (u : I → ℝ) :
    Moderate (param u) (fun e : Entry S T => e.dx) :=
  (Poly.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (ell_nonneg _))

lemma moderate_y (u : I → ℝ) :
    Moderate (param u) (fun e : Entry S T => e.dy) :=
  (Poly.refl _).of_le' fun _ => by
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (by positivity)

lemma poly_param {u v : I → ℝ} (h : Poly v u) :
    Poly (param v : Entry S T → ℝ) (param u) :=
  (((h.comp i).mono (poly v)).abs.add (moderate_x v).ell).add (moderate_y v).ell

abbrev map {J : Type*} (f : J → I)
    (e : Entry (fun j => S (f j)) (fun j => T (f j))) : Entry S T :=
  ⟨f e.i, e.x, e.y⟩

end Entry
end

section

variable {C : Type u₀} [Category.{v} C] {R : Type}

/-- The family propagation estimate. Besides format and regularity of
labels, requires uniform entry bounds at parameter `|u|+ell(input)+ell(output)`,
with auxiliary coefficient label `r`, weight `w + phi(input,output)`. -/
structure DWt (S : WSys.{w} C R) {I : Type w} {X Y : I → DSeq C}
    (u : I → ℝ) (l : I → Label) (r : I → R) (w : I → ℝ) (F : ∀ i, Mat (X i) (Y i)) :
    Prop where
  source : Format u (fun i => (X i).toShape)
  target : Format u (fun i => (Y i).toShape)
  regular : Regular u l
  entries : S.Good (Entry.param u) (fun e : MEntry X Y => r e.i)
    (fun e => w e.i + (l e.i).phi e.dx e.dy) (fun e => F e.i e.y e.x)

/-- Shorthand for `DWt` on a singleton. -/
abbrev DBound (S : WSys.{w} C R) {X Y : DSeq C}
    (l : Label) (r : R) (F : Mat X Y) : Prop :=
  DWt S (fun _ : PUnit => 0) (fun _ => l) (fun _ => r) (fun _ => 0) (fun _ => F)

/-- Predicate defining propagator arrows. -/
def IsPropagator (S : WSys.{w} C R) {X Y : DSeq C} (F : Mat X Y) : Prop :=
  ∃ l r, DBound S l r F

variable [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- Propagator system. -/
abbrev WSys.dmat (S : WSys.{w} C R) : MatSystem C (DSeq C) where
  seq X := X
  good := IsPropagator S

/-- Category of depth sequences and propagators. -/
abbrev DCat (S : WSys.{w} C R) := S.dmat.Cat

abbrev DSeq.dcat (X : DSeq C) (S : WSys.{w} C R) : DCat S := ⟨X⟩

variable {S : WSys.{w} C R} {X Y : DCat S}

/-- Delay at least `a` (typically used for nonnegative depths). -/
def Delayed (a : ℝ) (f : X ⟶ Y) : Prop :=
  ∃ l r, a ≤ l.a ∧ DBound S l r f.mat

lemma MatSystem.Hom.bound (f : X ⟶ Y) :
    ∃ l r, DBound S l r f.mat :=
  f.good

lemma MatSystem.Hom.exists_delay (f : X ⟶ Y) : ∃ a, Delayed a f := by
  obtain ⟨l,r,h⟩ := f.bound
  exact ⟨_, l, r, le_rfl, h⟩

end

section

variable {C : Type u₀} [Category.{v} C] {R : Type}

/-- Compatibility for weight systems across universes. -/
class WSys.Reindexes (S : WSys.{w} C R) (T : WSys.{w'} C R) : Prop where
  reindex {I : Type w} {J : Type w'} {X Y : I → C} {u r w} {F : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) (e : J → I) :
    T.Good (fun j => u (e j)) (fun j => r (e j)) (fun j => w (e j)) (fun j => F (e j))

lemma WSys.Good.rebase {S : WSys.{w} C R}
    {I : Type w} {J : Type w'} {X Y : I → C} {u r w} {F : ∀ i, X i ⟶ Y i}
    (h : S.Good u r w F) (T : WSys.{w'} C R) [S.Reindexes T] (e : J → I) :
    T.Good (fun j => u (e j)) (fun j => r (e j)) (fun j => w (e j)) (fun j => F (e j)) :=
  Reindexes.reindex h e

lemma WSys.Reindexes.refl [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    (S : WSys.{w} C R) [S.Law] : S.Reindexes S :=
  ⟨fun h e => h.reindex e⟩

end

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
