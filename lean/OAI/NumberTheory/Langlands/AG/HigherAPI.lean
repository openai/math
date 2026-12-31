module

public import OAI.NumberTheory.Langlands.AG.QC.CohomologyDefs
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Scale
public import OAI.NumberTheory.Langlands.AG.QC.TensorFunctor
public import OAI.NumberTheory.Langlands.AG.FlatDefs

/-!
# Basic theorems of higher direct image

Interface for a proof block. Applies throughout to quasi-compact separated schemes.
In particular these hypotheses are implicit on *all* spaces in the comparison
theorems; supply instances on e.g. pullbacks before applying.

Most comparisons are stated existentially (`Nonempty`); we don't specify the
comparison isomorphism or require compatibility with connecting maps. Composition
is stated just for affine factors and, on objects, acyclic input; no Leray
spectral sequence needed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC

/-- Basic higher direct image theorems. -/
class HigherAPI : Prop where
  /-- Existence including long exact sequences and vanishing on affines. -/
  hasHigher {k : Type} [CommRing k] {X Y : Space k} [QcSepScheme X] [QcSepScheme Y]
    (f : X ⟶ Y) : HasHigher f
  les_coh {k : Type} [CommRing k] (X : Space k) [QcSepScheme X] : LES (coh X)
  acyclic_iff {k : Type} [CommRing k] {X : Space k} [QcSepScheme X] (M : QC X) :
    M.Acyclic ↔ M.AcyclicOver (toPt X)
  acyclicOver_affine {k : Type} [CommRing k] {X Y : Space k}
    [QcSepScheme X] [QcSepScheme Y] {f : X ⟶ Y} (hf : Affine f) (M : QC X) :
    M.AcyclicOver f

  rpush_scale {k : Type} [CommRing k] {X Y : Space k}
    [QcSepScheme X] [QcSepScheme Y]
    (f : X ⟶ Y) (i : ℕ) (M : QC X) (s : (unit Y).Sec) :
    (rpush f i).map ((s.pullUnit f).scaleEnd M) = s.scaleEnd ((rpush f i).obj M)
  /-- Composition when first map is affine. -/
  affine_comp {k : Type} [CommRing k] {X Y Z : Space k}
    [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z]
    {f : X ⟶ Y} (hf : Affine f) (g : Y ⟶ Z) (i : ℕ) :
    Nonempty (rpush (f ≫ g) i ≅ push f ⋙ rpush g i)
  /-- Composition when second map is affine. -/
  comp_affine {k : Type} [CommRing k] {X Y Z : Space k}
    [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z]
    (f : X ⟶ Y) {g : Y ⟶ Z} (hg : Affine g) (i : ℕ) :
    Nonempty (rpush (f ≫ g) i ≅ rpush f i ⋙ push g)
  /-- Composition on an object acyclic for the first map. -/
  leray {k : Type} [CommRing k] {X Y Z : Space k}
    [QcSepScheme X] [QcSepScheme Y] [QcSepScheme Z]
    {f : X ⟶ Y} {M : QC X} (h : M.AcyclicOver f) (g : Y ⟶ Z) (i : ℕ) :
    Nonempty ((rpush (f ≫ g) i).obj M ≅ (rpush g i).obj ((push f).obj M))
  /-- Flat base change. -/
  flat {k : Type} [CommRing k] {P X T Y : Space k}
    [QcSepScheme P] [QcSepScheme X] [QcSepScheme T] [QcSepScheme Y]
    {a : P ⟶ X} {b : P ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
    (sq : IsPullback a b f g) (hg : Flat g) (i : ℕ) :
    Nonempty (rpush f i ⋙ pull g ≅ pull a ⋙ rpush b i)
  /-- Projection formula for flat target tensor factor. -/
  projection {k : Type} [CommRing k] {X Y : Space k}
    [QcSepScheme X] [QcSepScheme Y]
    (f : X ⟶ Y) (N : QC Y) (h : ∀ {A} (y : Y A), Module.Flat A (N.obj y)) (i : ℕ) :
    Nonempty (rpush f i ⋙ tensorRight N ≅ tensorRight ((pull f).obj N) ⋙ rpush f i)
  /-- Explicit cohomological dimension bound from any affine open cover. -/
  cd_cover {k : Type} [CommRing k] {X Y : Space k}
    [QcSepScheme X] [QcSepScheme Y]
    (f : X ⟶ Y) {ι : Type} [Finite ι] {U : ι → Space k}
    (j : ∀ i, U i ⟶ X) (ha : ∀ i, IsAffine (U i)) (ho : ∀ i, OpenImm (j i))
    (hc : ∀ p : X.Pt, ∃ i, p ∈ Set.range (ptMap (j i)))
    {n : ℕ} (hn : Nat.card ι ≤ n) (M : QC X) : IsZero ((rpush f n).obj M)
  /-- Finite cohomological dimension. -/
  cd {k : Type} [CommRing k] {X Y : Space k}
    [QcSepScheme X] [QcSepScheme Y]
    (f : X ⟶ Y) :
    ∃ d : ℕ, ∀ i ≥ d, ∀ M : QC X, IsZero ((rpush f i).obj M)

namespace HigherAPI

lemma les [HigherAPI] {k : Type} [CommRing k] {X Y : Space k}
    [QcSepScheme X] [QcSepScheme Y] (f : X ⟶ Y) : LES (rpush f) :=
  (hasHigher f).isHigher.les

end HigherAPI

end OAI.NumberTheory.Langlands.AG
