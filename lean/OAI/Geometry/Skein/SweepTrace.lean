import OAI.Algebra.LaurentSeriesAtInfinity.Basic
import OAI.Geometry.ExoticSphere.SweepOperators

/-!
Loop traces on embedded circle families satisfy a polarized trace identity. Balanced products of
their coefficients admit a phase-lifting condition.
-/

namespace OAI.Geometry.Skein.SweepTrace

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open EnhancedSewing TangleCategory Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
  Manifold.Surface

abbrev PathClass {X : Type} [TopologicalSpace X] (x y : X) :=
  Path.Homotopic.Quotient x y

/-- Circular strip, x coordinate of sweep first. Orientation unrestricted. -/
structure CircleFamily (s : Site) (U : OpenManifold 2) where
  f : Circle × U.X → s.m.inside.X
  localDiffeo : (smoothCircle.prod U).atlas.LocalDiffeo s.m.inside.atlas f
  inj : Function.Injective f

set_option genInjectivity false

structure Sweep (P : TangleCategories) where

  trace {s U} (c : CircleFamily s U) (a : s.obj) {x : U.X} (g : PathClass x x) :
    Algebra.LaurentSeriesAtInfinity (Morita.CohomologyEnd (P.C s) a)
  homogeneous {s U} (c : CircleFamily s U) (a) {x : U.X} (g : PathClass x x) (i) :
    Morita.Homogeneous (Morita.denominatorDegree i) (trace c a g i).val
  comm {s U} (c : CircleFamily s U) (a) {x y : U.X} (g : PathClass x x) (h : PathClass y y) (i j) :
    Commute (trace c a g i) (trace c a h j)
  commute_of_disjoint {s U V} (c : CircleFamily s U) (d : CircleFamily s V)
      (dis : Disjoint (Set.range c.f) (Set.range d.f))
      (a) {x : U.X} {y : V.X} (g : PathClass x x) (h : PathClass y y) (i j) :
    Commute (trace c a g i) (trace d a h j)
  cyclic {s U} (c : CircleFamily s U) (a) {x y : U.X} (u : PathClass x y) (v : PathClass y x) :
    trace c a (u.trans v) = trace c a (v.trans u)
  refl_eq_two {s U} (c : CircleFamily s U) (a) (x : U.X) : trace c a (.refl x) = 2
  polarized_identity {s U} (c : CircleFamily s U) (a) {x : U.X} (g h j : PathClass x x) :
    trace c a g * trace c a h * trace c a j -
    trace c a g * trace c a (h.trans j) -
    trace c a h * trace c a (j.trans g) -
    trace c a j * trace c a (g.trans h) +
    trace c a ((g.trans h).trans j) + trace c a ((g.trans j).trans h) = 0
  restrict {s U V} (c : CircleFamily s U) (d : CircleFamily s V)
      (r : C(U.X, V.X)) (eq : ∀ z u, c.f (z, u) = d.f (z, r u))
      (a) {x : U.X} (g : PathClass x x) : trace c a g = trace d a (g.map r)
  place {s t U} (p : UnaryPlacement s t) (c : CircleFamily s U) (d : CircleFamily t U)
      (eq : p.s.f ∘ c.f = d.f)
      (a) {x : U.X} (g : PathClass x x) :
    Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one p).onEnd a) (trace c a g) = trace d (p.obj a) g
  integral {s U} (c : CircleFamily s U) (a : s.obj)
      (empty : ∀ z, a.w (c.f z) = 0)
      {x : U.X} (g : PathClass x x) :
    (trace c a g).Bound 0

variable {P : TangleCategories}

/-- `true` positive. -/
abbrev SignedWord (I : Type) := List (I × Bool)

def exponent {I : Type} [DecidableEq I] (w : SignedWord I) (i : I) : ℤ :=
  (w.map fun l => if l.1 = i then (if l.2 then 1 else -1) else 0).sum

def evaluate {I X : Type} [TopologicalSpace X] {x : X} (g : I → PathClass x x) :
    SignedWord I → PathClass x x
  | [] => .refl x
  | (i,t) :: l => (if t then g i else (g i).symm).trans (evaluate g l)

def LiftsBalancedProducts (L : PhaseLift P) (F : Sweep P) : Prop :=
  ∀ {s : PhasedSite .lifted} {U} (c : CircleFamily s.site U) (a : PhasedTangle s)
    {x : U.X} {I : Type} [DecidableEq I] (g : I → PathClass x x)
    (l : List (SignedWord I × ℤ)), (∀ i, (l.map fun r => exponent r.1 i).sum = 0) →
      (l.map fun r => F.trace c a.tangle (evaluate g r.1) r.2).prod ∈
        ((L.drop s).onEnd a).range

open scoped _root_.Manifold ContDiff

private def torusEmbeddingD :=
  (smoothCircle.atlas.prodAssoc smoothCircle.atlas openBand.atlas).symm.trans
    ((Diffeomorph.prodComm smoothCircle.atlas.I smoothCircle.atlas.I smoothCircle.X
          smoothCircle.X ∞).prodCongr
      (Diffeomorph.refl openBand.atlas.I openBand.X ∞))

variable {M : ExoticSphere.AnnularWords.Models}

def torusEmbedding (M : ExoticSphere.AnnularWords.Models) (p : BoundaryPoints M.torus.cylinder) :
    CircleFamily ⟨M.torus.cylinder, p⟩ ExoticSphere.AnnularWords.annulusModel where
  f := fun (x, y, r) => ((y, x), r)
  localDiffeo := torusEmbeddingD.isLocalDiffeomorph
  inj := torusEmbeddingD.injective

def roundPath : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

def generator : PathClass ((1, 0) : ExoticSphere.AnnularWords.annulusModel.X) (1, 0) :=
  .mk (roundPath.map (continuous_id.prodMk continuous_const))

def Sweep.torusTrace (F : Sweep P) (M : ExoticSphere.AnnularWords.Models)
    (p : BoundaryPoints M.torus.cylinder)
    (a : (Site.mk M.torus.cylinder p).obj) :=
  F.trace (torusEmbedding M p) a generator * F.trace (torusEmbedding M p) a generator.symm

def LiftsTorusTrace (L : PhaseLift P) (F : Sweep P) {b : CylinderOps}
    (T : ExoticSphere.Sweep.SweepSystem L.phased b M) :
    Prop :=
  ∀ p i, (L.drop (b.atQ p p)).mapCohomology (T.mode p i) =
    (F.torusTrace M _ (b.unit p).tangle i).val

def NearbyCoefficients (F : Sweep P) : Prop :=
  ∀ {s} (c : CircleFamily s ExoticSphere.AnnularWords.annulusModel)
    {x : ExoticSphere.AnnularWords.annulusModel.X} (g : PathClass x x) (a b i),
    (P.C s).LocallyNilpotentCommutator (F.trace c a g i).val (F.trace c b g i).val

variable {s t : Site} {U V : OpenManifold 2}

def CircleFamily.push (c : CircleFamily s U) (p : UnaryPlacement s t) : CircleFamily t U where
  f := p.s.f ∘ c.f
  localDiffeo := SmoothStructure.LocalDiffeo.comp c.localDiffeo p.s.preservesOrientation.regular
  inj := p.s.inj.comp c.inj

lemma Sweep.push (F : Sweep P) (p : UnaryPlacement s t) (c : CircleFamily s U)
    (d : CircleFamily t V)
    (r : C(U.X, V.X)) (eq : ∀ z u, p.s.f (c.f (z, u)) = d.f (z, r u))
    (a) {x : U.X} (g : PathClass x x) :
    Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one p).onEnd a) (F.trace c a g) =
      F.trace d (p.obj a) (g.map r) :=
  (F.place p c (c.push p) rfl a g).trans (F.restrict _ d r eq _ g)

def CircleFamily.pull (d : CircleFamily s V) {r : U.X → V.X}
    (reg : U.atlas.LocalDiffeo V.atlas r) (inj : Function.Injective r) :
    CircleFamily s U where
  f := d.f ∘ Prod.map id r
  localDiffeo := SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod smoothCircle.atlas.id_local reg) d.localDiffeo
  inj := d.inj.comp (Function.injective_id.prodMap inj)

open Path.Homotopic.Quotient in
lemma Sweep.based (F : Sweep P) (c : CircleFamily s U) (a) {x y : U.X} (g : PathClass x x)
    (u : PathClass y x) :
    F.trace c a ((u.trans g).trans u.symm) = F.trace c a g := by
  rw [F.cyclic, ← trans_assoc, symm_trans, refl_trans]

end

end OAI.Geometry.Skein.SweepTrace
