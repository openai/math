import OAI.Geometry.ExoticSphere.AnnularWords.TensorWords
import OAI.Geometry.ExoticSphere.Detection.TraceMovies
import OAI.Geometry.Manifold.TorusGluing

/-!
The annular model identifies charge sectors with graded tensor representations.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace AnnularWords

open Skein Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface

abbrev annulusModel := smoothCircle.prod openBand

def toBand (t : ℝ) : Band := if h : t ∈ Band then ⟨t, h⟩ else 0

open TopologicalSpace
local instance : T2Space smoothTorus.X := inferInstanceAs (T2Space (Circle × Circle))
local instance : SecondCountableTopology smoothTorus.X := inferInstanceAs (SecondCountableTopology (Circle × Circle))
local instance : T2Space annulusModel.X := inferInstanceAs (T2Space (Circle × Band))
local instance : SecondCountableTopology annulusModel.X := inferInstanceAs (SecondCountableTopology (Circle × Band))

abbrev coord (p : (Manifold.Collars.openDisk 2).X) : Skein.Euclidean 2 := p.val

structure Models where
  annulusOrientation : Orientation.Field annulusModel
  torusOrientation : Orientation.Field smoothTorus
  torusChart : ∃ e : Manifold.Collars.OrientedEmbedding (Manifold.Collars.openDisk 2)
    (Manifold.Collars.OrientedManifold.mk smoothTorus torusOrientation),
    ∀ p, e.f p = (Circle.exp (coord p 1), Circle.exp (coord p 0))
  annulusChart : ∃ e : Manifold.Collars.OrientedEmbedding (Manifold.Collars.openDisk 2)
    (Manifold.Collars.OrientedManifold.mk annulusModel annulusOrientation),
    ∀ p, e.f p = (Circle.exp (coord p 1), toBand (coord p 0))

abbrev Models.annulus (m : Models) : Manifold.Collars.OrientedManifold 2 :=
  ⟨annulusModel, m.annulusOrientation⟩

abbrev Models.torus (m : Models) : Manifold.Collars.OrientedManifold 2 :=
  ⟨smoothTorus, m.torusOrientation⟩

end AnnularWords

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing Skein.TangleCategory Skein Manifold.Gluing

variable {h : PhaseMode}

def HasStraightRows (m : Models) (c : WordRealization h m.annulus) : Prop :=
  ∀ (x : Word h), ∃ w : Fin x.n → Band, StrictMono w ∧
    (support (c.obj x).tangle.w = {p | ∃ i z, p = ((z,0),w i)}) ∧
    ∀ i z v,
      ((c.obj x).tangle.w ((z, 0), w i) v) 0 = v.2 ∧
      ((c.obj x).tangle.w ((z, 0), w i) v) 1 =
        if x.sign i then v.1.2 else -v.1.2

structure AnnularModelAt (R : PhasedCategories) (b : CylinderOps) (m : Models) (h : PhaseMode) where
  words : WordRealization h m.annulus
  straight : HasStraightRows m words
  tensorIso : TensorIso R b words
  matrices : MatrixModel tensorIso
  degrees : WordDegreeBound R words
  faithful {x y} (u : words.hom R x y) : Morita.Homogeneous 0 u → matrices.map u = 0 → u = 0
  range (x y) (f : RepHom x y) :
    Intertwines x y f ↔ ∃ u : words.hom R x y, Morita.Homogeneous 0 u ∧ matrices.map u = f
  generates : (SurfaceCategory R h m.annulus).Generates words.obj

structure AnnularModel (R : PhasedCategories) (b : CylinderOps) where
  models : Models
  model : ∀ h, AnnularModelAt R b models h

end AnnularWords

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing Skein.TangleCategory Skein Manifold.Gluing

set_option genInjectivity false

variable {b : CylinderOps} {R : PhasedCategories} {K : BallOperations}
variable {h : PhaseMode}

def Regular : Subalgebra ℂ (GL₂ → ℂ) := Algebra.adjoin ℂ
  ((Set.range fun ij : BasisIndex × BasisIndex => fun g : GL₂ => g.val ij.1 ij.2) ∪
    (Set.range fun ij : BasisIndex × BasisIndex => fun g : GL₂ => g.inv ij.1 ij.2))

structure MatrixCoefficient (x y : Word h) (f : GL₂ → RepHom x y) : Prop where
  regular : ∀ i j, (fun g => f g i j) ∈ Regular
  conjugation_equivariant : ∀ g k, f (g * k * g⁻¹) * act x g = act y g * f k
  scale_invariant : h = .lifted → ∀ g k (z : ℂ), g.val = z • k.val → f g = f k

variable (M : Models)

structure AnnulusInTorus where
  strip : Manifold.Collars.OrientedEmbedding M.annulus.cylinder.inside M.torus.cylinder.inside
  fixed : ∀ x y w, strip.f ((x, y), w) = ((x, Circle.exp y.val), w)

variable {M}

def onTorus (Z : AnnulusInTorus M) (R : PhasedCategories) (D : WordRealization h M.annulus) :
    WordRealization h M.torus :=
  ⟨fun x => (R.emptyBoundaryOps.one h _ _ Z.strip).obj (D.obj x)⟩

abbrev WordAppend {Y : Manifold.Collars.OrientedManifold 2} (R : PhasedCategories)
    (c : WordRealization h Y) :=
  (SurfaceCategory R h Y).underlying.restrict c.obj

def AnnulusInTorus.enter (Z : AnnulusInTorus M) (R : PhasedCategories)
    (D : WordRealization h M.annulus) :
    Morita.QuasiFunctor (WordAppend R D) (WordAppend R (onTorus Z R D)) id :=
  (R.unaryPlacementAction h _ _ Z.strip).sub _ _ id (by
    intro x
    by_cases e : x.n = 0
    · simp only [id_eq, WordRealization.obj, e, ite_true]
      exact R.emptyBoundaryOps.unary_empty ..
    · simp only [id_eq, WordRealization.obj, onTorus, ite_eq_right e])

structure TorusModelAt (D : AnnularModelAt R b M h) (Z : AnnulusInTorus M) where
  tensorIso : TensorIso R b (onTorus Z R D.words)
  read : GL₂ → MatrixModel tensorIso
  degrees : WordDegreeBound R (onTorus Z R D.words)
  faithful {x y} (u : (onTorus Z R D.words).hom R x y) :
    Morita.Homogeneous 0 u → (∀ g, (read g).map u = 0) → u = 0
  range (x y) (f : GL₂ → RepHom x y) :
    MatrixCoefficient x y f ↔ ∃ u, Morita.Homogeneous 0 u ∧ ∀ g, (read g).map u = f g
  constants (g x y) (u : D.words.hom R x y) :
    (read g).map (x := x) (y := y) ((Z.enter R D.words).mapCohomology (i := x) (i' := y) u)
      = D.matrices.map u

variable (M)

abbrev Models.emptyBoundary := nil h M.torus.cylinder

abbrev Models.empty (M : Models) (h : PhaseMode) : PhasedTangle (M.emptyBoundary (h := h)) :=
  EnhancedSewing.emptyTangle

def OppositeSheets {M : Models} (p : PhasedFilm K (M.empty .lifted) (M.empty .lifted)) : Prop :=
  p.diagram.list = [] ∧ ∃ a b : Band, a < b ∧ ∃ t : OpenUnit,
    support p.diagram.w = {x | x.2 = t ∧ (x.1.2 = a ∨ x.1.2 = b)} ∧
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      (∀ z v, p.diagram.w ((z, a), t) v 0 = c * (id (α := ℝ) v.2) ∧ p.diagram.w ((z, a), t) v 1 =
          d * (id (α := ℝ) v.1.2)) ∧
      (∀ z v, p.diagram.w ((z, b), t) v 0 = c * (id (α := ℝ) v.2) ∧ p.diagram.w ((z, b), t) v 1 =
          -d * (id (α := ℝ) v.1.2))

variable {M}

abbrev torusCategory (M : Models) (R : PhasedCategories) := SurfaceCategory R .lifted M.torus

abbrev vacuumEnd (M : Models) (R : PhasedCategories) : Morita.DGAlgebra :=
  (torusCategory M R).underlying.endAlgebra (M.empty .lifted)

def traceProduct (g : GL₂) : ℂ := g.val.trace * g.inv.trace

structure TorusModel (Q : FilmEvaluation K R) (D : AnnularModel R b) where
  inclusion : AnnulusInTorus D.models
  model (h : PhaseMode) : TorusModelAt (D.model h) inclusion
  mark : Detection.TraceMovie K (D.models.empty .lifted)
  oppositeSheets : OppositeSheets mark.movie
  paired_value (p) : OppositeSheets (K := K) p → Q.eval p = (mark.evaluate Q).val
  paired_trace (g) : ((model .lifted).read g).map (x := Word.nil) (y := Word.nil)
    (mark.evaluate Q).val = traceProduct g • 1

def TorusModel.pin {Q : FilmEvaluation K R} {D : AnnularModel R b}
    (H : TorusModel Q D) : Morita.DegreeZeroClass (vacuumEnd D.models R) () :=
  ⟨(H.mark.evaluate Q).val, (H.mark.evaluate Q).degree⟩

end AnnularWords

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

/-! ## Charges and annular GL-readings -/

namespace AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing
open scoped Morita

variable {h : PhaseMode} {ι : Type*} {S : Morita.BundledCategory}

/-- Degree support. -/
def DegreeBound (cl : ι → S) : Prop :=
  ∀ i j d (u : S.cohomology (cl i) (cl j)), Morita.Homogeneous d u → u ≠ 0 →
    d.1 ≤ 0 ∧ 0 ≤ d.2 ∧ (d.2 = 0 → d.1 = 0)

structure Representation (w : ι → Word h) (cl : ι → S) where
  degreeBound : DegreeBound cl
  map {i j} : S.cohomology (cl i) (cl j) →ₗ[ℂ] RepHom (w i) (w j)
  mul {i j k} (v : S.cohomology (cl j) (cl k)) (u : S.cohomology (cl i) (cl j)) :
    map (v ⋄ u) = map v * map u
  one (i) : map (S.one (cl i)) = 1
  map_eq_zero_of_degree_ne {i j} (u : S.cohomology (cl i) (cl j)) {d} : d ≠ 0 → Morita.Homogeneous d u → map u = 0
  faithful {i j} (u : S.cohomology (cl i) (cl j)) : Morita.Homogeneous 0 u → map u = 0 → u = 0
  range (i j) (f : RepHom (w i) (w j)) :
    Intertwines (w i) (w j) f ↔ ∃ u : S.cohomology (cl i) (cl j), Morita.Homogeneous 0 u ∧ map u = f

namespace Representation
variable {w : ι → Word h} {cl : ι → S} (r : Representation w cl)
variable {T : Morita.BundledCategory}

lemma ext_elem {i j} {u v : S.cohomology (cl i) (cl j)} (hu : Morita.Homogeneous 0 u)
    (hv : Morita.Homogeneous 0 v)
    (e : r.map u = r.map v) : u = v :=
  sub_eq_zero.mp (r.faithful _ (hu.sub hv) (by rw [map_sub, e, sub_self]))

lemma intertwines {i j} (u : S.cohomology (cl i) (cl j)) :
    Intertwines (w i) (w j) (r.map u) := by
  apply (r.range i j _).mpr
  induction u using (S.homComplex ..).coh.cx.toGrading.induction with
  | H d x hx =>
    by_cases hd : d = 0
    · cases hd; exact ⟨x, hx, rfl⟩
    exact ⟨0, .zero, by rw [map_zero, r.map_eq_zero_of_degree_ne _ hd hx]⟩
  | A x y ih jh =>
    obtain ⟨a, ha, ae⟩ := ih
    obtain ⟨b, hb, be⟩ := jh
    exact ⟨a+b, ha.add hb, by rw [map_add, ae, be, map_add]⟩

def reindex (r : Representation w cl) {κ : Type*} (f : κ → ι) :
    Representation (w ∘ f) (cl ∘ f) where
  degreeBound i j := r.degreeBound (f i) (f j)
  map {i j} := r.map (i := f i) (j := f j)
  mul {i j k} := r.mul (i := f i) (j := f j) (k := f k)
  one i := r.one (f i)
  map_eq_zero_of_degree_ne {i j} := r.map_eq_zero_of_degree_ne (i := f i) (j := f j)
  faithful {i j} := r.faithful (i := f i) (j := f j)
  range i j := r.range (f i) (f j)

def pull (r : Representation w cl) (obj : ι → T)
    (F : ∀ i j, Morita.CohomologyMap (T.homComplex (obj i) (obj j)) (S.homComplex (cl i) (cl j)))
    (bij : ∀ i j, Function.Bijective (F i j))
    (mul : ∀ i j k v u, F i k (v ⋄ u) = F j k v ⋄ F i j u)
    (one : ∀ i, F i i (T.one (obj i)) = S.one (cl i)) :
    Representation w obj where
  degreeBound i j d u hu neu := r.degreeBound i j d _ ((F i j).map_degree hu) (fun e =>
    neu ((bij i j).1 (e.trans (map_zero _).symm)))
  map {i j} := r.map.comp (F i j).toLinearMap
  mul {i j k} v u := by
    change r.map (F i k (v ⋄ u)) = _
    rw [mul i j k, r.mul]
    rfl
  one i := by
    change r.map (F i i (T.one (obj i))) = _
    rw [one, r.one]
  map_eq_zero_of_degree_ne {i j} u {d} nd hu := r.map_eq_zero_of_degree_ne (F i j u) nd ((F i j).map_degree hu)
  faithful {i j} u hu e :=
    (bij i j).1 ((r.faithful _ ((F i j).map_degree hu) e).trans (map_zero _).symm)

  range i j f := by
    rw [r.range]
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨v, rfl⟩ := (bij i j).2 u
      exact ⟨v, (F _ _).reflects_degree (bij _ _).1 hu, e⟩
    · rintro ⟨u, hu, e⟩
      exact ⟨_, (F i j).map_degree hu, e⟩

def ofOp (obj : ι → T) (F : T ⥤ₕ S)
    (bij : ∀ i j, Function.Bijective (F.mapCohomology (x := obj i) (y := obj j)))
    (r : Representation w (F.obj ∘ obj)) : Representation w obj :=
  r.pull obj (fun _ _ => F.mapCohomology) bij
    (fun _ _ _ => F.underlying.mapCohomology_mul) (fun _ => F.underlying.mapCohomology_one _)

def ofIso (r : Representation w cl) (obj : ι → S) (g : ∀ i, S.Iso (obj i) (cl i)) :
    Representation w obj := by
  let F (i j) :=
    (Morita.CohomologyMap.atLeft (S.underlying.compPair (cl i) _ _) (g j).degree).comp
      (Morita.CohomologyMap.atRight (S.underlying.compPair _ _ _) (g i).inv_degree)
  refine r.pull obj F ?_ ?_ ?_
  · intro i j
    let G (v : S.cohomology (cl i) (cl j)) := (g j).inv ⋄ v ⋄ (g i).val

    have L : Function.LeftInverse G (F i j) := by
      intro u
      change (g j).inv ⋄ ((g j).val ⋄ u ⋄ (g i).inv) ⋄ (g i).val = _
      rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc (g j).inv, (g j).inverse_laws.2,
          Morita.id_cohomComp, Morita.cohomComp_assoc,
        (g i).inverse_laws.2, Morita.cohomComp_id]
    refine ⟨L.injective, fun v => ⟨G v, ?_⟩⟩
    change (g j).val ⋄ ((g j).inv ⋄ v ⋄ (g i).val) ⋄ (g i).inv = v
    rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc (g j).val, (g j).inverse_laws.1,
        Morita.id_cohomComp, Morita.cohomComp_assoc,
      (g i).inverse_laws.1, Morita.cohomComp_id]
  · intro i j k v u
    change (g k).val ⋄ (v ⋄ u) ⋄ (g i).inv =
      ((g k).val ⋄ v ⋄ (g j).inv) ⋄ (g j).val ⋄ u ⋄ (g i).inv
    rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, Morita.cohomComp_assoc,
        ← Morita.cohomComp_assoc (g j).inv, (g j).inverse_laws.2, Morita.id_cohomComp]
  · intro i
    change (g i).val ⋄ S.underlying.one _ ⋄ (g i).inv = _
    rw [Morita.id_cohomComp]
    exact (g i).inverse_laws.1

def color (r : Representation (Word.erase ∘ w) cl) : Representation w cl where
  degreeBound := r.degreeBound
  map := r.map
  mul := r.mul
  one := r.one
  map_eq_zero_of_degree_ne := r.map_eq_zero_of_degree_ne
  faithful := r.faithful
  range := r.range

def rename (r : Representation w cl) (w' : ι → Word h) (e : ∀ i, w i = w' i) :
    Representation w' cl :=
  Eq.mp (congrArg (fun u => Representation u cl) (funext e)) r

theorem rename_map (w' : ι → Word h) (e : ∀ i, w i = w' i)
    {i j} (u : S.cohomology (cl i) (cl j)) (a : (w j).cols) (b : (w i).cols) :
    (r.rename w' e).map u (Word.castCol (e j) a) (Word.castCol (e i) b) =
    r.map u a b := by
  cases funext e
  rfl

variable {R : PhasedCategories} {b : CylinderOps} {Y : Manifold.Collars.OrientedManifold 2}
  {c : WordRealization h Y}

def TensorCompatible (f : TensorIso R b c) (r : Representation id (S := SurfaceCategory R h Y)
      c.obj) :
    Prop :=
  ∀ {x x' y y'} (u : c.hom R x x') (v : c.hom R y y') i j k l,
    r.map (f.tensorHom u v) (Fin.append i k) (Fin.append j l) =
      r.map u i j * r.map v k l

def matrixModel (f : TensorIso R b c) (r : Representation id (S := SurfaceCategory R h Y) c.obj)
    (e : r.TensorCompatible f) : MatrixModel f where
  map := r.map
  mul := r.mul
  one := r.one
  map_eq_zero_of_degree_ne := r.map_eq_zero_of_degree_ne
  map_tensor := e

variable {m : Models}

def annularModel {c : WordRealization h m.annulus} (f : TensorIso R b c)
    (r : Representation id (S := SurfaceCategory R h m.annulus) c.obj)
    (s : HasStraightRows m c) (e : r.TensorCompatible f)
    (g : (SurfaceCategory R h m.annulus).Generates c.obj) :
    AnnularModelAt R b m h where
  words := c
  straight := s
  tensorIso := f
  matrices := r.matrixModel f e
  degrees := r.degreeBound
  faithful := r.faithful
  range := r.range
  generates := g

end Representation

def AnnularModelAt.representation {R : PhasedCategories} {b : CylinderOps} {m : Models}
    (k : AnnularModelAt R b m h) :
    Representation id (S := SurfaceCategory R h m.annulus) k.words.obj where
  degreeBound := k.degrees
  map := k.matrices.map
  mul := k.matrices.mul
  one := k.matrices.one
  map_eq_zero_of_degree_ne := k.matrices.map_eq_zero_of_degree_ne
  faithful := k.faithful
  range := k.range

end AnnularWords

end

end OAI.Geometry.ExoticSphere
