import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations
import OAI.Geometry.Skein.Lee.ColoringFiltration

/-!
Signed boundary rows index planar matchings. Formal and reduced sectors have bases indexed by dotted
circles.
-/

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open Lee
open scoped Classical

attribute [-simp] sign_of_ne

variable {A B : Type} [Fintype A] [Fintype B] (f : B → A)

def colorDegree (B : Type) [Fintype B] (d : Colors A) : ℤ :=
  Fintype.card B + degree d

def colorVector (d : Colors A) : Amplitude (Colors A) :=
  fun p => (∏ b : B, leeRoot (p (f b))) * monomial d p

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

/-! Web presentations at two bases, at 0 and before reduction. We can and do use finite matrices
of webs as object sets. -/

open Lee (Colors Color Amplitude)
open scoped Classical

inductive SignedPoint
| single (sign : Bool)
| double (sign : Bool)
deriving DecidableEq

def SignedPoint.isSingle : SignedPoint → Bool
| .single _ => true
| _ => false

def SignedPoint.charge : SignedPoint → ℤ
| .single b => if b then 1 else -1
| .double b => if b then 2 else -2

abbrev BoundaryList := List SignedPoint

def size (r : BoundaryList) := (r.filter SignedPoint.isSingle).length

def charge (r : BoundaryList) := (r.map SignedPoint.charge).sum

abbrev Endpoint (r s : BoundaryList) := Fin (size r + size s)

abbrev Sites (r s : BoundaryList) := {i : Endpoint r s // i.val % 2 = 0}

structure PlanarMatching (r s : BoundaryList) where
  ok : charge r = charge s
  mate : Endpoint r s → Endpoint r s
  symm : Function.Involutive mate
  free : ∀ i, mate i ≠ i
  planar : ∀ i j, ¬(i < j ∧ j < mate i ∧ mate i < mate j)

variable {r s : BoundaryList}

def compatible (x : PlanarMatching r s) (p : Colors (Endpoint r s)) : Prop :=
  ∀ i, p (x.mate i) = p i

abbrev Circles (x y : PlanarMatching r s) :=
  Quot (fun i j => x.mate i = j ∨ y.mate i = j)

instance (x y : PlanarMatching r s) : Fintype (Circles x y) := Fintype.ofFinite _

abbrev Dots (x y : PlanarMatching r s) := Colors (Circles x y)

abbrev prCircle (x y : PlanarMatching r s) : Endpoint r s → Circles x y := Quot.mk _

abbrev dotDeg (x y : PlanarMatching r s) (d : Dots x y) (n : ℕ) : Degree :=
  ⟨0, colorDegree (Sites r s) d + 4*n⟩

structure Sector where
  cell : BoundaryList → BoundaryList → Morita.BundledCategory
  shift : ∀ r s, (cell r s).Shift
  matching : ∀ {r s}, PlanarMatching r s → cell r s
  gen : ∀ r s, (cell r s).Generates matching
  through : ∀ r, cell r r
  stack : ∀ r s u, (cell r s).tensorProduct (cell s u) ⥤₀ cell r u
  beside : ∀ r s u v, (cell r s).tensorProduct (cell u v) ⥤₀ cell (r++u) (s++v)

structure FormalSector extends Sector where
  dottedBasis : ∀ {r s} (x y : PlanarMatching r s),
    Module.Basis (Dots x y × ℕ) ℂ ((cell r s).cohomology (matching x) (matching y))
  graded : ∀ {r s} (x y : PlanarMatching r s) d n, Morita.Homogeneous (dotDeg x y d n) (dottedBasis x y (d, n))

  colorEval : ∀ {r s} (x y : PlanarMatching r s),
    (cell r s).cohomology (matching x) (matching y) →ₗ[ℂ] Amplitude (Colors (Endpoint r s))
  colorEval_dottedBasis : ∀ {r s} (x y : PlanarMatching r s) d n p,
    colorEval x y (dottedBasis x y (d, n)) (p ∘ prCircle x y) =
      colorVector (prCircle x y ∘ (Subtype.val : Sites r s → _)) d p
  colorEval_supp : ∀ {r s} (x y : PlanarMatching r s) f p,
    colorEval x y f p ≠ 0 → compatible x p ∧ compatible y p

  colorEval_mul : ∀ {r s} (x y z : PlanarMatching r s) f g p,
    colorEval x z (g ⋄ f) p = colorEval y z g p * colorEval x y f p
  colorEval_id : ∀ {r s} (x : PlanarMatching r s) p, compatible x p →
    colorEval x x ((cell r s).one _) p = 1

structure ReducedSector extends Sector where
  dottedBasis : ∀ {r s} (x y : PlanarMatching r s),
    Module.Basis (Dots x y) ℂ ((cell r s).cohomology (matching x) (matching y))
  graded : ∀ {r s} (x y : PlanarMatching r s) d, Morita.Homogeneous (dotDeg x y d 0) (dottedBasis x y d)

structure Sectors where
  formal : FormalSector
  zero : ReducedSector
  reduce : ∀ r s, formal.cell r s ⥤₀ zero.cell r s
  matchingIso : ∀ {r s} (x : PlanarMatching r s),
    (zero.cell r s).Iso ((reduce r s).obj (formal.matching x)) (zero.matching x)
  truncate : ∀ {r s} (x y : PlanarMatching r s) d n,
    (matchingIso y).val ⋄ (Morita.BundledCategory.StrictFunctor.mapCohomology (reduce r s) (formal.dottedBasis x y (d, n))) ⋄ (matchingIso x).inv =
      if n = 0 then zero.dottedBasis x y d else 0

end

end OAI.Geometry.Skein.SignedDisk
