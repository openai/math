module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.Expansion

/-!
# Cohomology-theory interface

Shared by two applications of diagonal duality: rational étale cohomology
and algebraic de Rham cohomology.

This file: `HTheory`, some `Basic` properties, and a version with `Filtration`.
Further properties are specific to the two applications, in
`Excision`, `EtaleLaws`, `Comparison`.

Theories are defined on all spaces over a field, with some laws on
smooth proper schemes (`SP`).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open CategoryTheory NumberTheory.Langlands.AG Space

/-- A contravariant functor and a first Chern class. -/
structure HTheory (K R : Type) [Field K] [Field R] where
  H (X : Over (spec K)) : GAlg R
  pull {X Y : Over (spec K)} (f : X ⟶ Y) : (H Y).Hom (H X)
  pull_id (X) : pull (𝟙 X) = (H X).id
  pull_comp {X Y Z : Over (spec K)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull (f ≫ g) = (pull f).comp (pull g)
  c (X) : Pic X.left →+ H X 2

namespace HTheory

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R) {X Y Z : Over (spec K)} {n : ℕ}

/-- Smooth proper. -/
structure SP (X : Over (spec K)) : Prop where
  smooth : Smooth X.hom
  proper : Proper X.hom

abbrev basePt (K : Type) [Field K] : Over (spec K) := Over.mk (𝟙 _)
abbrev toBase (X : Over (spec K)) : X ⟶ basePt K := Over.homMk X.hom

@[simp] lemma pull_id_apply (x : T.H X n) : T.pull (𝟙 X) n x = x := by
  rw [T.pull_id]; rfl

lemma pull_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : T.H Z n) :
    T.pull (f ≫ g) n z = T.pull f n (T.pull g n z) := by
  rw [T.pull_comp]; rfl

/-- Finite disjoint union, for the `disjoint` law. -/
structure Pieces {ι : Type} {X : Over (spec K)} {Y : ι → Over (spec K)}
    (f : ∀ i, Y i ⟶ X) : Prop where
  openImm (i) : OpenImm (f i).left
  disjoint {i j} : i ≠ j →
    Disjoint (Set.range (ptMap (f i).left)) (Set.range (ptMap (f j).left))
  cover (x : X.left.Pt) : ∃ i, x ∈ Set.range (ptMap (f i).left)

def piecesMap {ι : Type} {Y : ι → Over (spec K)} (f : ∀ i, Y i ⟶ X) (n : ℕ) :
    T.H X n →ₗ[R] ∀ i, T.H (Y i) n :=
  LinearMap.pi (fun i => T.pull (f i) n)

@[simp] lemma piecesMap_apply {ι : Type} {Y : ι → Over (spec K)}
    (f : ∀ i, Y i ⟶ X) (x : T.H X n) (i : ι) :
    T.piecesMap f n x i = T.pull (f i) n x := rfl

abbrev cross (f : Z ⟶ X) (g : Z ⟶ Y) := GAlg.cross (T.pull f) (T.pull g)

/-- Basic laws on smooth proper schemes. -/
structure Basic : Prop where
  point : (T.H (basePt K)).Point
  connected {X : Over (spec K)} : SP X → ConnectedSpace X.left.Pt → (T.H X).Connected
  disjoint {ι : Type} [Finite ι] {X : Over (spec K)} {Y : ι → Over (spec K)} {f : ∀ i, Y i ⟶ X}
    (hX : SP X) (hY : ∀ i, SP (Y i)) (hf : Pieces f) (n : ℕ) :
    Function.Bijective (T.piecesMap f n)
  kunneth {X Y Z : Over (spec K)} {f : Z ⟶ X} {g : Z ⟶ Y}
    (hX : SP X) (hY : SP Y) (hZ : SP Z)
    (sq : IsPullback f.left g.left X.hom Y.hom) :
    GMod.Kunneth (T.cross f g)
  pull_c {X Y : Over (spec K)} (hX : SP X) (hY : SP Y) (f : X ⟶ Y) (l : Pic Y.left) :
    T.pull f 2 (T.c Y l) = T.c X (Pic.pull f.left l)

/-- Filtration: `F X n a` (degree n, weight a). -/
abbrev Filtration := ∀ X n, ℕ → Submodule R (T.H X n)

/-- Pullback reflects filtration. -/
def Reflects (F : T.Filtration) (f : X ⟶ Y) : Prop :=
  ∀ n a y, T.pull f n y ∈ F X n a → y ∈ F Y n a

structure Filtered (F : T.Filtration) : Prop where
  zero {X : Over (spec K)} (hX : SP X) (n : ℕ) : F X n 0 = ⊤
  anti {X : Over (spec K)} (hX : SP X) (n : ℕ) : Antitone (F X n)
  pull {X Y : Over (spec K)} (hX : SP X) (hY : SP Y) (f : X ⟶ Y) {n a : ℕ} {y} :
    y ∈ F Y n a → T.pull f n y ∈ F X n a
  cup {X : Over (spec K)} (hX : SP X) {i j n a b : ℕ} (e : i + j = n) {x y} :
    x ∈ F X i a → y ∈ F X j b → (T.H X).cup e x y ∈ F X n (a+b)
  c {X : Over (spec K)} (hX : SP X) (l : Pic X.left) : T.c X l ∈ F X 2 1
  disjoint {ι : Type} [Finite ι] {X : Over (spec K)} {Y : ι → Over (spec K)} {f : ∀ i, Y i ⟶ X}
    (hX : SP X) (hY : ∀ i, SP (Y i)) (hf : Pieces f) {n a : ℕ} {x} :
    (∀ i, T.pull (f i) n x ∈ F (Y i) n a) → x ∈ F X n a
  kunneth {X Y Z : Over (spec K)} {f : Z ⟶ X} {g : Z ⟶ Y}
    (hX : SP X) (hY : SP Y) (hZ : SP Z)
    (sq : IsPullback f.left g.left X.hom Y.hom)
    {n d : ℕ} {z} (hz : z ∈ F Z n d)
    (M : AddSubgroup (T.H Z n))
    (pure : ∀ {i j a b : ℕ} (e : i + j = n), a + b = d → ∀ {x y},
      x ∈ F X i a → y ∈ F Y j b → T.cross f g e x y ∈ M) :
    z ∈ M

lemma sp_var (X : Var K) : SP X.obj := ⟨X.smooth, X.proper⟩
abbrev SP.var (h : SP X) : Var K := ⟨X, h.smooth, h.proper⟩

@[simp] lemma comp_toBase (f : X ⟶ Y) : f ≫ toBase Y = toBase X := by
  exact Over.OverMorphism.ext (Over.w f)

end HTheory
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
