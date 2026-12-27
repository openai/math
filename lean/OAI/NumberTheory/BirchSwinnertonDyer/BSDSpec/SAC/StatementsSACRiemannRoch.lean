module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACSections
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

/-- Axis pairs, the smaller index first. -/
abbrev Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

abbrev Divisor (n : ℕ) := (Fin n → Pole) × (Edge n → Seam)

def rect {n : ℕ} (B : Fin n → Pole) : Divisor n := (B, 0)

def pair (A B : Pole) (s : Seam) : Divisor 2 :=
  (fun i => if i = 0 then A else B, fun _ => s)

variable {n : ℕ} (w : Weights) (D : Divisor n)

/-- Adjusted widths. -/
def width (i : Fin n) : ℝ :=
  w.width (D.1 i) + ∑ e : Edge n,
    if i = e.val.1 then w.μ (D.2 e)
    else if i = e.val.2 then w.ν (D.2 e)
    else 0

def upperEnergy (i j : Fin n) : ℝ :=
  if h : i < j then w.energy (D.2 ⟨(i,j),h⟩) else 0

def rrMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then width w D i
    else Real.sqrt (upperEnergy w D i j + upperEnergy w D j i)

def graph : SimpleGraph (Fin n) where
  Adj i j := upperEnergy w D i j ≠ 0 ∨ upperEnergy w D j i ≠ 0
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by constructor; intro i; simp [upperEnergy]

open CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]


variable [(Ind.yoneda (C := C)).PreservesZeroMorphisms]

variable (C) in
/-- Arithmetic divisor complexes and their cohomology. -/
structure Cohomology where
  R (n : ℕ) : Divisor n ⥤ CochainComplex (Ind C) ℤ
  models {n : ℕ} {I : Type} [SmallCategory I] [Finite I] (F : I ⥤ Divisor n) :
    ∃ M : I ⥤ CochainComplex C ℤ,
      (∀ i, {k | ¬IsZero ((M.obj i).X k)}.Finite) ∧
      Relation.EqvGen (fun A B : I ⥤ CochainComplex (Ind C) ℤ =>
        ∃ f : A ⟶ B, ∀ i, QuasiIso (f.app i))
        (F ⋙ R n) (M ⋙ Ind.yoneda.mapHomologicalComplex _)
  H {n : ℕ} : Divisor n → ℤ → C
  iso {n : ℕ} (D : Divisor n) (k : ℤ) :
    Nonempty (Ind.yoneda.obj (H D k) ≅ ((R n).obj D).homology k)
  vanishing {n : ℕ} (D : Divisor n) (k : ℤ) :
    k ∉ Set.Icc 0 (n : ℤ) → IsZero (H D k)

variable [MonoidalCategory C] [Length C]
variable (W : Pole ⥤ C) (R : Cohomology C)

def chi (R : Cohomology C) (D : Divisor n) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (-1 : ℝ) ^ k * len (R.H D k)

/-- Concentrated in degree k with length x. -/
def Concentrated (R : Cohomology C) (D : Divisor n) (k : ℤ) (x : ℝ) : Prop :=
  len (R.H D k) = x ∧ ∀ j, j ≠ k → IsZero (R.H D j)

def sections (R : Cohomology C) (D : Divisor n) :=
  ((R.R n).obj D).homology 0

def sectionsMap {D E : Divisor n} (h : D ≤ E) : sections R D ⟶ sections R E :=
  HomologicalComplex.homologyMap ((R.R n).map (homOfLE h)) 0

/-- Imposing p on a rectangle. -/
lemma impose (A B : Pole) {p : Seam} (hp : 0 ≤ p) : pair A B (-p) ≤ pair A B 0 :=
  ⟨le_refl _, fun _ => neg_nonpos.mpr hp⟩


lemma pair_mono {A A' B B' : Pole} (a : A ≤ A') (b : B ≤ B') :
    pair A B 0 ≤ pair A' B' 0 :=
  ⟨fun _ => by simp only [pair]; split <;> assumption, le_refl _⟩

structure RiemannRoch : Prop where
  rectangles (n : ℕ) :
    ∃ e : ∀ B : Fin n → Pole,
        sections R (rect B) ≅ Ind.yoneda.obj (rectangle W B),
      ∀ {A B} (h : A ≤ B),
        sectionsMap R (show rect A ≤ rect B from ⟨h, le_refl _⟩) ≫ (e B).hom =
          (e A).hom ≫ Ind.yoneda.map (transition W h)

  /-- In arity two take the rectangle identification in this form. -/
  joint_kernel :
    ∃ e : ∀ A B, sections R (pair A B 0) ≅ Ind.yoneda.obj (W.obj A ⊗ W.obj B),
      (∀ {A B A' B'} (a : A ≤ A') (b : B ≤ B'),
        sectionsMap R (pair_mono a b) ≫ (e A' B').hom =
          (e A B).hom ≫ Ind.yoneda.map (inc W a ⊗ₘ inc W b)) ∧
      ∀ A B (p : Seam) (hp : 0 ≤ p), p.Compact →
        let f := sectionsMap R (impose A B hp) ≫ (e A B).hom
        Mono f ∧ imageSubobject f =
          imageSubobject (Ind.yoneda.map (jointKernel W p A B).arrow)

  forest {n : ℕ} (D : Divisor n) (h : (graph w D).IsAcyclic) :
    chi R D = (rrMatrix w D).det

  star {n : ℕ} (D : Divisor n) (i : Fin n)
      (h : ∀ a b, (graph w D).Adj a b → i = a ∨ i = b) :
    chi R D = (∏ j, width w D j)
      - ∑ e : Edge n, w.energy (D.2 e) *
          ∏ j ∈ (Finset.univ.erase e.val.1).erase e.val.2, width w D j

  two_axes (s : Seam) : ∃ T : ℝ, (w.energy s = 0 → T = 0) ∧
    ∀ A B, let a := w.width A + w.μ s; let b := w.width B + w.ν s
    (T ≤ a → T ≤ b → Concentrated R (pair A B s) 0 (a*b - w.energy s)) ∧
    (a*b ≤ 0 → Concentrated R (pair A B s) 1 (w.energy s - a*b)) ∧
    (a ≤ -T → b ≤ -T → Concentrated R (pair A B s) 2 (a*b - w.energy s))

open CochainComplex
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Double slot: iterated cone for the square with final corner D.
First take cones along Q, then along P. -/
def doubleSlot (D : Divisor n) {P Q : Divisor n} (hp : 0 ≤ P) (hq : 0 ≤ Q) :=
  mappingCone (mappingCone.map
    ((R.R n).map (homOfLE (sub_le_self (D-P) hq)))
    ((R.R n).map (homOfLE (sub_le_self D hq)))
    ((R.R n).map (homOfLE (sub_le_sub (sub_le_self D hp) le_rfl)))
    ((R.R n).map (homOfLE (sub_le_self D hp)))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
