import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.Geometry.ExoticSphere.JetBounds.Corner

/-!
Bounds on the first two diagonals and a triple Massey product witness give a criterion for
recognizing the jet model.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords

def dualPair : Word .lifted := ⟨⟨2, fun i => decide (i.val = 0)⟩, by decide⟩

def alternates : ℕ → Word .lifted
  | 0 => Word.nil
  | n+1 => (alternates n).append dualPair

variable {R : PhasedCategories} {b : CylinderOps}

abbrev DiskWords (D : AnnularModel R b) :=
  ((SurfaceCategory R .lifted D.models.annulus).underlying.restrict (D.model .lifted).words.obj)

abbrev TestChain (D : AnnularModel R b) (n : ℕ) :=
  (DiskWords D).homComplex Word.nil (alternates n)

structure LowDiagonals (D : AnnularModel R b) where
  diagonalSupport (x y) : DiagonalSupport ((DiskWords D).homComplex x y)
  one (x y d) (u : (DiskWords D).cohomHom x y) :
    Morita.Homogeneous d u → totalDegree d = 1 → u ≠ 0 → d.2 = 2
  unit (d) (u : (DiskWords D).cohomHom Word.nil Word.nil) : Morita.Homogeneous d u → u ≠ 0 → d = 0
  generator : (DiskWords D).cohomHom Word.nil dualPair
  generator_degree : Morita.Homogeneous (-1, 2) generator
  generator_ne_zero : generator ≠ 0
  factors (x) (u : (DiskWords D).cohomHom Word.nil x) : Morita.Homogeneous (-1, 2) u →
    ∃ v, Morita.Homogeneous 0 v ∧ v ⋄ generator = u
  two (d) (u : (DiskWords D).cohomHom Word.nil dualPair) :
    Morita.Homogeneous d u → totalDegree d = 2 → 4 ≤ d.2 → u = 0

def DiskBound (D : AnnularModel R b) :=
  (∀ n, FirstDiagonalBound (TestChain D n) n) → LowDiagonals D

def lowDiagonals_of_cornerBound {S : Skein.SignedDisk.Sectors} {D : AnnularModel R b}
    (h : CornerBound) {c : ∀ n, CornerEmbedding (arc S n)} (l : SpinOneBound c)
    (r : ∀ n, HochschildComparison S n (TestChain D n)) (f : DiskBound D) : LowDiagonals D :=
  f (fun n => (r n).firstDiagonalBound h l)

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords

abbrev Label := Word .lifted

abbrev Traceless := {a : Mat2 // a 0 0 + a 1 1 = 0}

abbrev RelationFamily := (n : ℕ) → Set ((Fin (n+2) → Traceless) →₀ ℂ)

def bracket : ∀ n : ℕ, (Fin (n+1) → Traceless) → Mat2
  | 0, gens => (gens 0).val
  | n+1, gens =>
    let b := bracket n (Fin.tail gens)
    (gens 0).val * b - b * (gens 0).val

def currentRelations : RelationFamily :=
  fun n => {p | p.sum (fun gens z => z • bracket (n+1) gens) = 0}

structure TensorModel where
  dg : Morita.IndexedCategory Label
  product : Morita.QuasiFunctor (dg ⊠ dg) dg (fun p => p.1.append p.2)
  forgetCoefficients {x y} : dg.cohomHom x y →ₗ[ℂ] RepHom x y
  faithfully {x y} (u : dg.cohomHom x y) : Morita.Homogeneous 0 u → forgetCoefficients u = 0 → u = 0
  range (x y) (f : RepHom x y) :
    Intertwines x y f ↔ ∃ u, Morita.Homogeneous 0 u ∧ forgetCoefficients u = f
  gr {x y} (u : dg.cohomHom x y) {d} : d ≠ 0 → Morita.Homogeneous d u → forgetCoefficients u = 0

def SecondDiagonalVanishes (C : Morita.IndexedCategory Label) : Prop :=
  ∀ d, totalDegree d = 2 → 4 ≤ d.2 → ∀ u : C.cohomHom Word.nil dualPair, Morita.Homogeneous d u →
    u = 0

def HasMasseyDegree (C : Morita.IndexedCategory Label) : Prop :=
  ∃ u : C.cohomHom dualPair dualPair, Morita.Homogeneous (-4, 6) u ∧ u ≠ 0

structure CurrentCharacterization where
  Admissible : RelationFamily → Prop
  admissible_current : Admissible currentRelations
  model (r : RelationFamily) : TensorModel
  recognize {r} : Admissible r → SecondDiagonalVanishes (model r).dg → HasMasseyDegree (model r).dg → r = currentRelations
  third_diagonal_vanishes (d) : totalDegree d = 3 →
    ∀ u : (model currentRelations).dg.cohomHom Word.nil Word.nil, Morita.Homogeneous d u → u = 0

abbrev CurrentCharacterization.jet (L : CurrentCharacterization) : TensorModel :=
  L.model currentRelations

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open AnnularWords Skein.EnhancedSewing

structure MasseyWitness (C : Cochain) (p : Pairing C C C) where
  x : C
  y : C
  x_degree : x ∈ C.G (-1, 2)
  y_degree : y ∈ C.G (-1, 2)
  dx : C.d x = 0
  dy : C.d y = 0
  s : C
  t : C
  s_degree : s ∈ C.G (-3, 4)
  t_degree : t ∈ C.G (-3, 4)
  ds : C.d s = p.e x x
  dt : C.d t = p.e x y
  not_exact : ∀ m, C.d m ≠ p.e x t + p.e s y

def HasMasseyWitness {R : PhasedCategories} {b : CylinderOps} (D : AnnularModel R b) : Prop :=
  Nonempty (MasseyWitness _ ((DiskWords D).op.compPair dualPair dualPair dualPair))

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords
variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.QuasiFunctor.tensor

abbrev intoDisk {C : Morita.IndexedCategory Label} (F : Morita.QuasiFunctor C (DiskWords D) id) :=
  F.compose ((SurfaceCategory R .lifted D.models.annulus).underlying.inclusion
      (D.model .lifted).words.obj)

set_option genInjectivity false

structure DiskComparison (P : TensorModel) (D : AnnularModel R b) where
  map : Morita.QuasiFunctor P.dg (DiskWords D) id
  respects_forgetting {x y} (u : P.dg.cohomHom x y) :
    (D.model .lifted).matrices.map (map.mapCohomology u) = P.forgetCoefficients u
  tensor : Nonempty (Morita.QuasiFunctor.Comparison
    (((intoDisk map).tensor (intoDisk map)).compose
      (R.binaryOp (stackingOperation b D.models.annulus .lifted)))
    (P.product.compose (intoDisk map))
    (fun p => ((D.model .lifted).tensorIso.app p.1 p.2).val))
  compare : ∀ x y, Morita.ConeBound 2 (map.mapCohomology (i := x) (i' := y))

structure RealizedRelations (L : CurrentCharacterization) (D : AnnularModel R b) where
  relations : RelationFamily
  full : L.Admissible relations
  diskComparison : DiskComparison (L.model relations) D

def MasseyPullback : Prop :=
  ∀ {A B : Morita.DGAlgebra} (F : Morita.AlgebraMorphism A B), Morita.ConeBound 2
    (F.mapCohomology (i := ()) (i' := ())) →
    MasseyWitness _ (B.op.compPair () () ()) →
    ∃ u : A.cohomHom () (), Morita.Homogeneous (-4, 6) u ∧ u ≠ 0

lemma RealizedRelations.current {L : CurrentCharacterization}
    (flash : MasseyPullback) (dawn : LowDiagonals D) (lit : HasMasseyWitness D)
    (s : RealizedRelations L D) : s.relations = currentRelations := by
  apply L.recognize s.full
  · intro d i j u hu
    apply (s.diskComparison.compare _ _).inj i.le hu
    exact dawn.two _ _ (s.diskComparison.map.mapCohomology.map_degree hu) i j
  · obtain ⟨spark⟩ := lit
    have hh := flash (s.diskComparison.map.endAt dualPair)
      (s.diskComparison.compare dualPair dualPair)
      spark
    exact hh

structure JetRealization (L : CurrentCharacterization)
    (D : AnnularModel R b) extends DiskComparison L.jet D where
  high : Morita.ConeBound 3 (map.mapCohomology (i := Word.nil) (i' := Word.nil))

lemma DiskComparison.high {L : CurrentCharacterization} (dawn : LowDiagonals D)
    (a : DiskComparison L.jet D) : Morita.ConeBound 3 (a.map.mapCohomology (i := Word.nil)
        (i' := Word.nil)) where
  inj d h u hu z := by
    rcases lt_or_eq_of_le h with l|e
    · exact (a.compare _ _).inj (show totalDegree d ≤ 2 by omega) hu z
    · exact L.third_diagonal_vanishes _ e u hu
  surj d h u hu := by
    by_cases z : u = 0
    · exact ⟨0, Morita.Homogeneous.zero, (map_zero _).trans z.symm⟩
    have l : totalDegree d < 2 := by rw [dawn.unit d u hu z]; decide
    exact (a.compare _ _).surj l hu

def jetRealizationOfWitness {L : CurrentCharacterization}
    (dawn : LowDiagonals D) (lit : HasMasseyWitness D)
    (s : RealizedRelations L D) (flash : MasseyPullback) : JetRealization L D :=
  let a : DiskComparison L.jet D :=
    show DiskComparison (L.model currentRelations) D from s.current flash dawn lit ▸
      s.diskComparison
  ⟨a, a.high dawn⟩

end JetBounds

end

end OAI.Geometry.ExoticSphere
