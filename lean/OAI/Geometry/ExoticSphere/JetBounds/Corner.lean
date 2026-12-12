import OAI.CategoryTheory.BigradedDG.Morita.Representability
import OAI.Geometry.Skein.SignedDisk.Sectors

/-!
A corner inclusion compares the Koszul and Hochschild descriptions and bounds the first diagonal.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

def diagonal (X : Cochain) (a : ℤ) : Submodule ℂ (Morita.Cohomology X) :=
  ⨆ d, ⨆ (_ : totalDegree d = a), X.coh.G d

def DiagonalSupport (X : Cochain) : Prop :=
  ∀ d (x : Morita.Cohomology X), Morita.Homogeneous d x → x ≠ 0 →
    Even d.2 ∧ 0 ≤ totalDegree d ∧ (totalDegree d = 0 → d = 0)

variable {I : Type}

structure HochschildModel (A : Morita.IndexedCategory I) where
  right : Morita.RightModule (A ⊠ A.op)
  left : Morita.LeftModule (A ⊠ A.op)
  rightMap : ∀ i j, Morita.CohomologyMap (A.homComplex i j) (right.c () (i, j))
  leftMap : ∀ i j, Morita.CohomologyMap (A.homComplex i j) (left.c (j, i) ())
  right_bijective : ∀ i j, Function.Bijective (rightMap i j)
  left_bijective : ∀ i j, Function.Bijective (leftMap i j)
  right_action : ∀ i j k l (x : A.cohomHom j k) (y : A.cohomHom i j) (z : A.cohomHom k l),
    right.rightAction (j := (j, k)) (j' := (i, l)) (rightMap j k x) (Morita.crossProduct y z) =
      rightMap i l (z ⋄ x ⋄ y)
  left_action : ∀ i j k l (x : A.cohomHom j k) (y : A.cohomHom i j) (z : A.cohomHom k l),
    left.leftAction (i := (k, j)) (i' := (l, i)) (Morita.crossProduct z y) (leftMap j k x) =
      leftMap i l (z ⋄ x ⋄ y)

def HochschildModel.hochschild {A : Morita.IndexedCategory I} (b : HochschildModel A) :=
  (b.right ⊚ b.left).c () ()

/-- Ordinary traces modulo vertex contributions, dualized. -/
def traces (A : Morita.IndexedCategory I) : Submodule ℂ (∀ i, A.cohomHom i i →ₗ[ℂ] ℂ) where
  carrier := {t |
    (∀ i, t i (A.one i) = 0) ∧
    (∀ i j (x : A.cohomHom i j) (y : A.cohomHom j i), t i (y ⋄ x) = t j (x ⋄ y))}
  zero_mem' := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨F, F'⟩ ⟨G, G'⟩
    exact ⟨fun i => add_eq_zero_iff_eq_neg.mpr (by simp [F, G]),
      fun i j x y => congrArg₂ (·+·) (F' i j x y) (G' i j x y)⟩
  smul_mem' := by
    rintro z f ⟨F, F'⟩
    exact ⟨fun i => show z * _ = 0 from mul_eq_zero_of_right z (F i),
      fun i j x y => congrArg (z * ·) (F' i j x y)⟩

def SimplePairing (i j : I) (X : Cochain) : Prop :=
  (i ≠ j → Subsingleton (Morita.Cohomology X)) ∧
  (i = j → ∃ x : Morita.Cohomology X, Morita.Homogeneous 0 x ∧ x ≠ 0 ∧ ∀ y, ∃ c : ℂ, y = c • x)

structure KoszulAmbient (A : Morita.IndexedCategory I) where
  finite_objects : Finite I
  finite_homs : ∀ i j, ∃ n, ∃ f : A.cohomHom i j →ₗ[ℂ] (Fin n → ℂ), Function.Injective f
  sign : I → ℤ
  parity : ∀ i j d (x : A.cohomHom i j), Morita.Homogeneous d x → x ≠ 0 →
    d.1 = 0 ∧ 0 ≤ d.2 ∧ Even (d.2 - sign i - sign j)
  identity_ne_zero : ∀ i, A.one i ≠ 0
  span : ∀ i (x : A.cohomHom i i), Morita.Homogeneous 0 x → ∃ c : ℂ, x = c • A.one i
  degree_zero_diagonal : ∀ i j (x : A.cohomHom i j), Morita.Homogeneous 0 x → x ≠ 0 → i = j
  hochschild_concentrated : ∀ b : HochschildModel A, ∀ d (x : Morita.Cohomology b.hochschild), Morita.Homogeneous d x → x ≠ 0 → d = 0
  hull : Morita.PerfectHull A
  simple : I → hull.category
  simple_pairing : ∀ i j, SimplePairing i j (hull.category.homComplex (hull.includeObj i) (simple j))
  koszul : ∀ i j d (x : hull.category.cohomology (simple i) (simple j)), Morita.Homogeneous d x → x ≠ 0 → totalDegree d = 0

def KoszulAmbient.complementaryExt {A : Morita.IndexedCategory I} (a : KoszulAmbient A) {J : Type}
    (f : J → I) :=
  a.hull.category.underlying.restrict (fun i : {i // i ∉ Set.range f} => a.simple i.1)

structure CornerEmbedding (A : Morita.IndexedCategory I) where
  ambient : Morita.BundledCategory
  koszul : KoszulAmbient ambient.underlying
  vertex : I → ambient
  embed : Morita.QuasiFunctor A ambient.underlying vertex
  inj : Function.Injective vertex
  fullyFaithful : embed.FullyFaithful

abbrev CornerEmbedding.traceSpace {A : Morita.IndexedCategory I} (c : CornerEmbedding A) :=
  traces (c.koszul.complementaryExt c.vertex)

def Injects (V W : Type) [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W] :=
  ∃ f : V →ₗ[ℂ] W, Function.Injective f

def CornerBound : Prop :=
  ∀ {J : Type} {A : Morita.IndexedCategory J} (c : CornerEmbedding A) (b : HochschildModel A),
    DiagonalSupport b.hochschild ∧ Injects (diagonal b.hochschild 1) c.traceSpace

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.SignedDisk

def pair : BoundaryList := [.single true, .single false]

def strip : ℕ → BoundaryList
  | 0 => []
  | n+1 => strip n ++ pair

abbrev arc (D : Sectors) (n : ℕ) : Morita.IndexedCategory (PlanarMatching [] (strip n)) :=
  (D.zero.cell [] (strip n)).underlying.restrict D.zero.matching

def spinOne (n : ℕ) :=
  Nat.choose (2*n) (n+1) - Nat.choose (2*n) (n+2)

def SpinOneBound {D : Sectors} (c : ∀ n : ℕ, CornerEmbedding (arc D n)) : Prop :=
  ∀ n, Injects (c n).traceSpace (Fin (spinOne n) → ℂ)

def diagMap {X Y : Cochain} (f : Morita.CohomologyMap X Y) (a : ℤ) :
    diagonal X a →ₗ[ℂ] diagonal Y a :=
  (f.toLinearMap.comp (diagonal X a).subtype).codRestrict (diagonal Y a) (by
    intro x
    suffices diagonal X a ≤ (diagonal Y a).comap f.toLinearMap from this x.property
    exact iSup_le fun d => iSup_le fun h _ hx =>
      (le_iSup₂ (f := fun d (_ : totalDegree d = a) => Y.coh.G d) d h) (f.map_degree hx))

def FirstDiagonalBound (X : Cochain) (n : ℕ) : Prop :=
  DiagonalSupport X ∧ Injects (diagonal X 1) (Fin (spinOne n) → ℂ)

set_option genInjectivity false
attribute [local irreducible] HochschildModel.hochschild
structure HochschildComparison (D : Sectors) (n : ℕ) (X : Cochain) where
  model : HochschildModel (arc D n)
  cohomologyMap : Morita.CohomologyMap X model.hochschild
  bij : Function.Bijective cohomologyMap

theorem HochschildComparison.firstDiagonalBound (h : CornerBound)
    {D : Sectors} {c : ∀ n, CornerEmbedding (arc D n)} (l : SpinOneBound c)
    {n : ℕ} {X : Cochain} (r : HochschildComparison D n X) : FirstDiagonalBound X n := by
  rcases h (c n) r.model with ⟨safe, f, inj⟩
  constructor
  · intro d x hx nz
    exact safe d _ (r.cohomologyMap.map_degree hx)
      (fun e => nz (r.bij.injective (e.trans (map_zero _).symm)))
  · rcases l n with ⟨g, hg⟩
    refine ⟨g.comp (f.comp (diagMap r.cohomologyMap 1)), ?_⟩
    intro x y e
    change g (f (diagMap r.cohomologyMap 1 x)) = g (f (diagMap r.cohomologyMap 1 y)) at e
    exact Subtype.ext (r.bij.injective (congrArg Subtype.val (inj (hg e))))

end JetBounds

end

end OAI.Geometry.ExoticSphere
