import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.Geometry.Skein.PlanarQuotient
import OAI.Geometry.Skein.SignedDisk.Closure

/-!
Simultaneous changes of source and target identify families of arrows in the two tangle categories.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk Skein
open OAI.Geometry.Skein.TangleCategory
open scoped OAI.CategoryTheory.BigradedDG.Morita

structure PairedCategories where
  coefficients : BallOperations
  sector : Sector
  cylinders : FilmComposition coefficients
  placements : Placements coefficients
  cubes : TangleAction coefficients placements.toTangleOperations sector

namespace PairedCategories

variable (D : PairedCategories) {p q r s i j : OrderedConfig}
  {a b c d : DiskTangle p q} {u v w : DiskTangle r s}

abbrev HomPair (a b : DiskTangle p q) := TangleCategory.Hom D.coefficients a b × D.cubes.h a b

def one (a : DiskTangle p q) : D.HomPair a a := (D.cylinders.id a, D.cubes.one a)

def comp (g : D.HomPair b c) (f : D.HomPair a b) : D.HomPair a c :=
  (D.cylinders.comp g.1 f.1, g.2 ⋄ f.2)

def act (m : Composition D.cubes.juxtaposition p q r s i j) (f : D.HomPair a b)
    (g : D.HomPair u v) :
    D.HomPair (m.act a u) (m.act b v) :=
  (D.placements.two m.actual f.1 g.1, D.cubes.act m f.2 g.2)

def ofClearMovie (w : UnlabelledFilm D.coefficients a b) : D.HomPair a b :=
  (mkClass w.val, D.cubes.eval w)

def HasDegree (k : Degree) (f : D.HomPair a b) : Prop :=
  Homogeneous k f.1 ∧ Morita.Homogeneous k f.2

def HomogeneousAtZero (f : D.HomPair a b) : Prop := ∃ t : ℤ, D.HasDegree (0, t) f

def RepresentedByMovie (f : D.HomPair a b) : Prop :=
  ∃ w : UnlabelledFilm D.coefficients a b, D.ofClearMovie w = f

lemma HasDegree.homogeneousAtZero {D : PairedCategories} {f : D.HomPair a b} (h : D.HasDegree 0 f) :
    D.HomogeneousAtZero f := ⟨0, h⟩

lemma hasDegree_ofClearMovie (w : UnlabelledFilm D.coefficients a b) :
    D.HasDegree (degree w.val) (D.ofClearMovie w) :=
  ⟨homogeneous_mkClass w.val, D.cubes.loc w⟩

lemma representedByMovie_ofClearMovie (w : UnlabelledFilm D.coefficients a b) :
    D.RepresentedByMovie (D.ofClearMovie w) := ⟨w, rfl⟩

lemma one_comp (f : D.HomPair a b) : D.comp (D.one b) f = f :=
  Prod.ext (D.cylinders.left _) (Morita.id_cohomComp _)

lemma comp_one (f : D.HomPair a b) : D.comp f (D.one a) = f :=
  Prod.ext (D.cylinders.right _) (Morita.cohomComp_id _)

lemma comp_assoc (h : D.HomPair c d) (g : D.HomPair b c) (f : D.HomPair a b) :
    D.comp (D.comp h g) f = D.comp h (D.comp g f) :=
  Prod.ext (D.cylinders.assoc ..) (Morita.cohomComp_assoc ..)

def compLinear : D.HomPair b c →ₗ[ℂ] D.HomPair a b →ₗ[ℂ] D.HomPair a c := by
  refine LinearMap.mk₂ ℂ D.comp ?_ ?_ ?_ ?_
  all_goals intros; apply Prod.ext <;> simp [comp]

def actLinear (m : Composition D.cubes.juxtaposition p q r s i j) :
    D.HomPair a b →ₗ[ℂ] D.HomPair u v →ₗ[ℂ] D.HomPair (m.act a u) (m.act b v) := by
  refine LinearMap.mk₂ ℂ (D.act m) ?_ ?_ ?_ ?_
  all_goals intros; apply Prod.ext <;> simp [act, TangleAction.act, Morita.BundledCategory.StrictFunctor.mapCohomology₂]

lemma compLinear_apply (f : D.HomPair b c) (g : D.HomPair a b) :
    D.compLinear f g = D.comp f g := rfl

lemma actLinear_apply (m : Composition D.cubes.juxtaposition p q r s i j) (f : D.HomPair a b)
    (g : D.HomPair u v) :
    D.actLinear m f g = D.act m f g := rfl

class Laws (D : PairedCategories) : Prop where
  one_representedByMovie {p q : OrderedConfig} (a : DiskTangle p q) : D.RepresentedByMovie (D.one a)
  comp_representedByMovie {p q : OrderedConfig} {a b c : DiskTangle p q} {g : D.HomPair b c} {f : D.HomPair a b} :
    D.RepresentedByMovie g → D.RepresentedByMovie f → D.RepresentedByMovie (D.comp g f)
  act_representedByMovie {p q r s i j : OrderedConfig} (m : Composition D.cubes.juxtaposition p q r s i j)
      {a b : DiskTangle p q} {u v : DiskTangle r s} {f : D.HomPair a b} {g : D.HomPair u v} :
    D.RepresentedByMovie f → D.RepresentedByMovie g → D.RepresentedByMovie (D.act m f g)
  act_one {p q r s i j : OrderedConfig} (m : Composition D.cubes.juxtaposition p q r s i j) (a : DiskTangle p q) (u : DiskTangle r s) :
    D.act m (D.one a) (D.one u) = D.one _
  act_comp {p q r s i j : OrderedConfig} (m : Composition D.cubes.juxtaposition p q r s i j)
      {a b c : DiskTangle p q} {u v w : DiskTangle r s} (g : D.HomPair b c) (k : D.HomPair v w)
      (f : D.HomPair a b) (h : D.HomPair u v) (beam : D.HomogeneousAtZero k ∨ D.HomogeneousAtZero f) :
    D.act m (D.comp g f) (D.comp k h) = D.comp (D.act m g k) (D.act m f h)
  one_hasDegree {p q : OrderedConfig} (a : DiskTangle p q) : D.HasDegree 0 (D.one a)
  comp_hasDegree {p q : OrderedConfig} {a b c : DiskTangle p q} {k l} {g : D.HomPair b c} {f : D.HomPair a b} :
    D.HasDegree k g → D.HasDegree l f → D.HasDegree (k+l) (D.comp g f)
  act_hasDegree {p q r s i j : OrderedConfig} (m : Composition D.cubes.juxtaposition p q r s i j)
      {a b : DiskTangle p q} {u v : DiskTangle r s} {k l} {f : D.HomPair a b} {g : D.HomPair u v} :
    D.HasDegree k f → D.HasDegree l g → D.HasDegree (k+l) (D.act m f g)

section laws
variable [D.Laws]

lemma hasDegree_one (a : DiskTangle p q) : D.HasDegree 0 (D.one a) := Laws.one_hasDegree _

lemma homogeneousAtZero_one (a : DiskTangle p q) : D.HomogeneousAtZero (D.one a) :=
  (D.hasDegree_one a).homogeneousAtZero

lemma representedByMovie_one (a : DiskTangle p q) : D.RepresentedByMovie (D.one a) :=
  Laws.one_representedByMovie _

lemma act_one (m : Composition D.cubes.juxtaposition p q r s i j) (a u) :
    D.act m (D.one a) (D.one u) = D.one _ := Laws.act_one ..

lemma act_comp (m : Composition D.cubes.juxtaposition p q r s i j)
    (g : D.HomPair b c) (k : D.HomPair v w) (f : D.HomPair a b) (h : D.HomPair u v)
    (beam : D.HomogeneousAtZero k ∨ D.HomogeneousAtZero f) :
    D.act m (D.comp g f) (D.comp k h) = D.comp (D.act m g k) (D.act m f h) :=
  Laws.act_comp _ _ _ _ _ beam

lemma act_split (m : Composition D.cubes.juxtaposition p q r s i j) (f : D.HomPair a b)
    (g : D.HomPair u v) :
    D.act m f g = D.comp (D.act m f (D.one v)) (D.act m (D.one a) g) := by
  rw [← D.act_comp _ _ _ _ _ (.inl (D.homogeneousAtZero_one _)), comp_one, one_comp]

variable {D}

lemma RepresentedByMovie.comp {g : D.HomPair b c} {f : D.HomPair a b} (hg : D.RepresentedByMovie g)
    (hf : D.RepresentedByMovie f) :
    D.RepresentedByMovie (D.comp g f) := Laws.comp_representedByMovie hg hf

lemma RepresentedByMovie.act {f : D.HomPair a b} {g : D.HomPair u v} (hf : D.RepresentedByMovie f)
    (hg : D.RepresentedByMovie g)
    (m : Composition D.cubes.juxtaposition p q r s i j) :
    D.RepresentedByMovie (D.act m f g) := Laws.act_representedByMovie m hf hg

lemma HasDegree.comp {k l} {g : D.HomPair b c} {f : D.HomPair a b} (hg : D.HasDegree k g)
    (hf : D.HasDegree l f) :
    D.HasDegree (k+l) (D.comp g f) := Laws.comp_hasDegree hg hf

lemma HasDegree.act {k l} {f : D.HomPair a b} {g : D.HomPair u v} (hf : D.HasDegree k f)
    (hg : D.HasDegree l g)
    (m : Composition D.cubes.juxtaposition p q r s i j) :
    D.HasDegree (k+l) (D.act m f g) := Laws.act_hasDegree m hf hg

lemma HomogeneousAtZero.act {f : D.HomPair a b} {g : D.HomPair u v} (hf : D.HomogeneousAtZero f)
    (hg : D.HomogeneousAtZero g)
    (m : Composition D.cubes.juxtaposition p q r s i j) : D.HomogeneousAtZero (D.act m f g) := by
  obtain ⟨k, hf⟩ := hf
  obtain ⟨l, hg⟩ := hg
  exact ⟨k+l, hf.act hg m⟩

end laws

structure GeometricIso (a b : DiskTangle p q) where
  val : D.HomPair a b
  inv : D.HomPair b a
  val_inv : D.comp val inv = D.one b
  inv_val : D.comp inv val = D.one a
  hasDegree : D.HasDegree 0 val
  hasDegreeInv : D.HasDegree 0 inv
  representedByMovie : D.RepresentedByMovie val
  representedByMovieInv : D.RepresentedByMovie inv

namespace GeometricIso
variable {D}

def symm (x : D.GeometricIso a b) : D.GeometricIso b a :=
  ⟨x.inv, x.val, x.inv_val, x.val_inv, x.hasDegreeInv, x.hasDegree, x.representedByMovieInv,
      x.representedByMovie⟩

lemma val_inv_comp (x : D.GeometricIso a b) (f : D.HomPair c b) :
    D.comp x.val (D.comp x.inv f) = f := by rw [← comp_assoc, val_inv, one_comp]

lemma inv_val_comp (x : D.GeometricIso a b) (f : D.HomPair c a) :
    D.comp x.inv (D.comp x.val f) = f := x.symm.val_inv_comp f

lemma cancel_left (x : D.GeometricIso a b) (f g : D.HomPair c a) :
    D.comp x.val f = D.comp x.val g ↔ f = g :=
  ⟨fun h => by rw [← x.inv_val_comp f, h, inv_val_comp], congrArg _⟩

lemma cancel_right (x : D.GeometricIso a b) (f g : D.HomPair b c) :
    D.comp f x.val = D.comp g x.val ↔ f = g :=
  ⟨fun h => by rw [← D.comp_one f, ← x.val_inv, ← comp_assoc,h, comp_assoc, val_inv, comp_one],
   fun h => by rw [h]⟩

variable [D.Laws]

def refl (D : PairedCategories) [D.Laws] (a : DiskTangle p q) : D.GeometricIso a a :=
  ⟨D.one a, D.one a, D.one_comp _, D.one_comp _, D.hasDegree_one _, D.hasDegree_one _,
    D.representedByMovie_one _, D.representedByMovie_one _⟩

def trans (x : D.GeometricIso a b) (y : D.GeometricIso b c) : D.GeometricIso a c :=
  ⟨D.comp y.val x.val, D.comp x.inv y.inv,
    by rw [comp_assoc, val_inv_comp,y.val_inv],
    by rw [comp_assoc, inv_val_comp,x.inv_val],
    by simpa only [add_zero] using y.hasDegree.comp x.hasDegree,
    by simpa only [add_zero] using x.hasDegreeInv.comp y.hasDegreeInv,
    y.representedByMovie.comp x.representedByMovie, x.representedByMovieInv.comp y.representedByMovieInv⟩

def act (x : D.GeometricIso a b) (y : D.GeometricIso u v)
    (m : Composition D.cubes.juxtaposition p q r s i j) :
    D.GeometricIso (m.act a u) (m.act b v) :=
  ⟨D.act m x.val y.val, D.act m x.inv y.inv,
    by rw [← D.act_comp _ _ _ _ _ (.inl y.hasDegree.homogeneousAtZero),val_inv,val_inv,act_one],
    by rw [← D.act_comp _ _ _ _ _ (.inl y.hasDegreeInv.homogeneousAtZero),inv_val,inv_val,act_one],
    by simpa only [add_zero] using x.hasDegree.act y.hasDegree m,
    by simpa only [add_zero] using x.hasDegreeInv.act y.hasDegreeInv m,
    x.representedByMovie.act y.representedByMovie m, x.representedByMovieInv.act y.representedByMovieInv m⟩

end GeometricIso

/-- A square commuting with comparison isomorphisms. -/
def Square {D : PairedCategories} (x : D.GeometricIso a c) (y : D.GeometricIso b d)
    (f : D.HomPair a b) (g : D.HomPair c d) : Prop :=
  D.comp y.val f = D.comp g x.val

namespace Square
variable {D} {x : D.GeometricIso a c} {y : D.GeometricIso b d} {f : D.HomPair a b}
  {g : D.HomPair c d}

lemma eqn (h : Square x y f g) : D.comp y.val f = D.comp g x.val := h

lemma one (x : D.GeometricIso a c) : Square x x (D.one a) (D.one c) := by
  rw [Square, comp_one, one_comp]

lemma symm (h : Square x y f g) : Square x.symm y.symm g f := by
  show D.comp y.inv g = D.comp f x.inv
  rw [← y.cancel_left, y.val_inv_comp, ← comp_assoc, h.eqn,
    comp_assoc, x.val_inv, comp_one]

variable [D.Laws]

lemma refl (f : D.HomPair a b) : Square (.refl D a) (.refl D b) f f :=
  (D.one_comp _).trans (D.comp_one _).symm

lemma trans {e l : DiskTangle p q}
    {x' : D.GeometricIso c e} {y' : D.GeometricIso d l} {k : D.HomPair e l}
    (h : Square x y f g) (h' : Square x' y' g k) :
    Square (x.trans x') (y.trans y') f k := by
  show D.comp (D.comp y'.val y.val) f = D.comp k (D.comp x'.val x.val)
  rw [comp_assoc, h.eqn, ← comp_assoc, h'.eqn, comp_assoc]

lemma act {z : DiskTangle r s} {x' : D.GeometricIso u w} {y' : D.GeometricIso v z}
    {f' : D.HomPair u v} {g' : D.HomPair w z}
    (h : Square x y f g) (h' : Square x' y' f' g')
    (m : Composition D.cubes.juxtaposition p q r s i j) :
    Square (x.act x' m) (y.act y' m) (D.act m f f') (D.act m g g') := by
  show D.comp (D.act m y.val y'.val) _ = D.comp _ (D.act m x.val x'.val)
  rw [← D.act_comp _ _ _ _ _ (.inl y'.hasDegree.homogeneousAtZero),
    ← D.act_comp _ _ _ _ _ (.inr x.hasDegree.homogeneousAtZero), h.eqn, h'.eqn]

end Square

/-! ## The spacing isomorphisms for x composition -/

abbrev stack (a : DiskTangle p q) (b : DiskTangle q r) : DiskTangle p r :=
  (Composition.stack (J := D.cubes.juxtaposition) p q r).act a b

abbrev stackMaps (f : D.HomPair a b) {a' b' : DiskTangle q r} (g : D.HomPair a' b') :
    D.HomPair (D.stack a a') (D.stack b b') :=
  D.act (.stack ..) f g

/-- Whiskers and spacing isomorphisms for x operations. -/
structure StackCoherence where
  unit (p : OrderedConfig) : DiskTangle p p
  assoc {p q r s : OrderedConfig} (a : DiskTangle p q) (b : DiskTangle q r) (c : DiskTangle r s) :
    D.GeometricIso (D.stack (D.stack a b) c) (D.stack a (D.stack b c))
  left {p q : OrderedConfig} (a : DiskTangle p q) : D.GeometricIso (D.stack (unit p) a) a
  right {p q : OrderedConfig} (a : DiskTangle p q) : D.GeometricIso (D.stack a (unit q)) a
  assoc_nat {p q r s : OrderedConfig}
      {a a' : DiskTangle p q} {b b' : DiskTangle q r} {c c' : DiskTangle r s}
      (f : D.HomPair a a') (g : D.HomPair b b') (h : D.HomPair c c') :
    Square (assoc a b c) (assoc a' b' c') (D.stackMaps (D.stackMaps f g) h) (D.stackMaps f (D.stackMaps g h))
  left_nat {p q : OrderedConfig} {a b : DiskTangle p q} (f : D.HomPair a b) :
    Square (left a) (left b) (D.stackMaps (D.one _) f) f
  right_nat {p q : OrderedConfig} {a b : DiskTangle p q} (f : D.HomPair a b) :
    Square (right a) (right b) (D.stackMaps f (D.one _)) f
  pentagon {p q r s t : OrderedConfig} (a : DiskTangle p q) (b : DiskTangle q r) (c : DiskTangle r s) (d : DiskTangle s t) :
    D.comp (assoc a b (D.stack c d)).val (assoc (D.stack a b) c d).val =
      D.comp (D.stackMaps (D.one a) (assoc b c d).val)
        (D.comp (assoc a (D.stack b c) d).val (D.stackMaps (assoc a b c).val (D.one d)))
  trimL {p q r : OrderedConfig} (a : DiskTangle p q) (b : DiskTangle q r) :
    D.comp (left (D.stack a b)).val (assoc (unit p) a b).val = D.stackMaps (left a).val (D.one b)
  trimM {p q r : OrderedConfig} (a : DiskTangle p q) (b : DiskTangle q r) :
    D.comp (D.stackMaps (D.one a) (left b).val) (assoc a (unit q) b).val =
      D.stackMaps (right a).val (D.one b)
  trimR {p q r : OrderedConfig} (a : DiskTangle p q) (b : DiskTangle q r) :
    D.comp (D.stackMaps (D.one a) (right b).val) (assoc a b (unit r)).val = (right (D.stack a b)).val
  trim_id (p : OrderedConfig) : (left (unit p)).val = (right (unit p)).val
  empty : unit .nil = SignedDisk.emptyTangle
  empty_mapFamily (w : UnlabelledFilm D.coefficients (unit .nil) (D.stack (unit .nil) (unit .nil))) :
    w.val.val.w = 0 → D.ofClearMovie w = (left (unit .nil)).inv

structure Duality (T : D.StackCoherence) where
  rev {p q : OrderedConfig} (a : DiskTangle p q) : DiskTangle q p
  turn {p q : OrderedConfig} (a : DiskTangle p q) : ℤ
  cup {p q : OrderedConfig} (a : DiskTangle p q) : D.HomPair (T.unit p) (D.stack a (rev a))
  cap {p q : OrderedConfig} (a : DiskTangle p q) : D.HomPair (D.stack (rev a) a) (T.unit q)
  cup_hasDegree {p q : OrderedConfig} (a : DiskTangle p q) : D.HasDegree (0, turn a) (cup a)
  cap_hasDegree {p q : OrderedConfig} (a : DiskTangle p q) : D.HasDegree (0, -turn a) (cap a)
  cup_representedByMovie {p q : OrderedConfig} (a : DiskTangle p q) : D.RepresentedByMovie (cup a)
  cap_representedByMovie {p q : OrderedConfig} (a : DiskTangle p q) : D.RepresentedByMovie (cap a)
  triangle {p q : OrderedConfig} (a : DiskTangle p q) :
    D.comp (D.stackMaps (D.one a) (cap a)) (D.comp (T.assoc a (rev a) a).val
      (D.stackMaps (cup a) (D.one a))) =
        D.comp (T.right a).inv (T.left a).val
  triangle_rev {p q : OrderedConfig} (a : DiskTangle p q) :
    D.comp (D.stackMaps (cap a) (D.one (rev a))) (D.comp (T.assoc (rev a) a (rev a)).inv
      (D.stackMaps (D.one (rev a)) (cup a))) =
        D.comp (T.left (rev a)).inv (T.right (rev a)).val

end PairedCategories

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! `Diagram` algebra on the two readings. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.PairedCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk Skein
open OAI.Geometry.Skein.TangleCategory
open scoped OAI.CategoryTheory.BigradedDG.Morita

variable (D : PairedCategories) (I : Type) {p q r s i j : OrderedConfig}

abbrev row (p : OrderedConfig) : List Bool := List.ofFn p.sign

abbrev cat (e : OrderedPair) : OrderedConfig → OrderedConfig → OrderedConfig :=
  D.cubes.juxtaposition.cat e

structure MorphismFamily (p q : OrderedConfig) where
  src : DiskTangle p q
  dst : DiskTangle p q
  arrows : I → D.HomPair src dst

def passive (a : DiskTangle p q) : D.MorphismFamily I p q := ⟨a, a, fun _ => D.one a⟩

variable {I}

def EquivalentFamilies (a b : D.MorphismFamily I p q) : Prop :=
  ∃ (x : D.GeometricIso a.src b.src) (y : D.GeometricIso a.dst b.dst),
    ∀ i, Square x y (a.arrows i) (b.arrows i)

def DegreeZeroFamily (a : D.MorphismFamily I p q) : Prop := ∀ i, D.HomogeneousAtZero (a.arrows i)

def mapFamily (m : Composition D.cubes.juxtaposition p q r s i j) (a : D.MorphismFamily I p q)
    (b : D.MorphismFamily I r s) :
    D.MorphismFamily I i j :=
  ⟨m.act a.src b.src, m.act a.dst b.dst,
   fun i => D.act m (a.arrows i) (b.arrows i)⟩

abbrev stackFamily (a : D.MorphismFamily I p q) (b : D.MorphismFamily I q r) :
    D.MorphismFamily I p r :=
  D.mapFamily (.stack ..) a b

abbrev sideFamily (e : OrderedPair) (a : D.MorphismFamily I p q) (b : D.MorphismFamily I r s) :
    D.MorphismFamily I (D.cat e p r) (D.cat e q s) :=
  D.mapFamily (.beside ..) a b

lemma row_nil : row .nil = [] := rfl

lemma row_cat (e : OrderedPair) (p q : OrderedConfig) :
    row (D.cat e p q) = row p ++ row q := by
  let f : SignedPoint → Bool := fun | .single b => b | .double b => b
  have h (p : OrderedConfig) : row p = p.boundaryList.map f := by simp [row, OrderedConfig.boundaryList, f, Function.comp_def]
  rw [h, h p, h q, ← List.map_append, ← D.cubes.juxtaposition.merge e p q]
  rfl

variable {D}

lemma EquivalentFamilies.symm {a b : D.MorphismFamily I p q} (h : D.EquivalentFamilies a b) :
    D.EquivalentFamilies b a := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨x.symm, y.symm, fun i => (h i).symm⟩

section laws
variable [D.Laws]

lemma EquivalentFamilies.refl (a : D.MorphismFamily I p q) : D.EquivalentFamilies a a :=
  ⟨_, _, fun _ => Square.refl _⟩

lemma EquivalentFamilies.trans {a b c : D.MorphismFamily I p q} (h : D.EquivalentFamilies a b)
    (k : D.EquivalentFamilies b c) :
    D.EquivalentFamilies a c := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  exact ⟨_, _, fun i => (h i).trans (k i)⟩

lemma EquivalentFamilies.mapFamily {a a' : D.MorphismFamily I p q} {b b' : D.MorphismFamily I r s}
    (h : D.EquivalentFamilies a a') (k : D.EquivalentFamilies b b')
      (m : Composition D.cubes.juxtaposition p q r s i j) :
    D.EquivalentFamilies (D.mapFamily m a b) (D.mapFamily m a' b') := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, k⟩ := k
  exact ⟨_, _, fun i => (h i).act (k i) m⟩

lemma DegreeZeroFamily.mapFamily {a : D.MorphismFamily I p q} {b : D.MorphismFamily I r s}
    (h : D.DegreeZeroFamily a) (k : D.DegreeZeroFamily b)
      (m : Composition D.cubes.juxtaposition p q r s i j) :
    D.DegreeZeroFamily (D.mapFamily m a b) :=
  fun i => (h i).act (k i) m

variable (D I)

lemma mapFamily_passive (m : Composition D.cubes.juxtaposition p q r s i j) (a : DiskTangle p q)
    (b : DiskTangle r s) :
    D.mapFamily m (D.passive I a) (D.passive I b) = D.passive I (m.act a b) := by
  change MorphismFamily.mk _ _ (fun _ => D.act m (D.one a) (D.one b)) = _
  rw [D.act_one]; rfl

lemma degreeZeroFamily_passive (a : DiskTangle p q) : D.DegreeZeroFamily (D.passive I a) :=
  fun _ => D.homogeneousAtZero_one _

end laws

lemma GeometricIso.equivalentFamilies_passive (I : Type) {a b : DiskTangle p q}
    (e : D.GeometricIso a b) :
    D.EquivalentFamilies (D.passive I a) (D.passive I b) :=
  ⟨e, e, fun _ => Square.one _⟩

variable (D)

structure Connectors (D : PairedCategories) where
  onto : Function.Surjective row
  any : OrderedPair
  connector {p q : OrderedConfig} : row p = row q → DiskTangle p q

namespace Connectors
variable {D} (A : D.Connectors) (I)

def raw : PlanarQuotient.DiagramOperations where
  Boundary := OrderedConfig
  Juxtaposition := OrderedPair
  signs := row
  cat := D.cat
  rows := D.row_cat
  onto := A.onto
  any := A.any
  Diagram := D.MorphismFamily I
  Rel := D.EquivalentFamilies
  Elementary := D.DegreeZeroFamily
  identityOfEq h := D.passive I (A.connector h)
  stack := D.stackFamily
  beside e := D.sideFamily e

abbrev Compare {I : Type} (a : D.MorphismFamily I p q) (b : D.MorphismFamily I r s) : Prop :=
  (A.raw I).Compares a b

end Connectors

/-- The layout comparison laws, stated using tagged pairs. -/
structure LayoutModel (T : D.StackCoherence) where
  connectors : D.Connectors
  ad_unit (p : OrderedConfig) : Nonempty (D.GeometricIso (connectors.connector (p := p) (q := p) rfl) (T.unit p))
  ad_x {p q r : OrderedConfig} (f : row p = row q) (g : row q = row r) :
    Nonempty (D.GeometricIso (D.stack (connectors.connector f) (connectors.connector g)) (connectors.connector (f.trans g)))
  ad_y (e : OrderedPair) {p q r s : OrderedConfig} (f : row p = row q) (g : row r = row s) :
    Nonempty (D.GeometricIso
      ((Composition.beside (J := D.cubes.juxtaposition) e p q r s).act (connectors.connector f) (connectors.connector g))
      (connectors.connector (p := D.cat e p r) (q := D.cat e q s)
        (by rw [row_cat,row_cat,f,g])))
  grid {I : Type} (e : OrderedPair) {p q r i j k : OrderedConfig} (a : D.MorphismFamily I p q) (b : D.MorphismFamily I i j)
      (c : D.MorphismFamily I q r) (d : D.MorphismFamily I j k) (easy : D.DegreeZeroFamily b ∨ D.DegreeZeroFamily c) :
    D.EquivalentFamilies
      (D.stackFamily (D.sideFamily e a b) (D.sideFamily e c d))
      (D.sideFamily e (D.stackFamily a c) (D.stackFamily b d))
  y_movieEquiv {I : Type} (e e' : OrderedPair) {p q r s : OrderedConfig} (a : D.MorphismFamily I p q) (b : D.MorphismFamily I r s) :
    connectors.Compare (D.sideFamily e a b) (D.sideFamily e' a b)

  y_left {I : Type} {p q : OrderedConfig} (a : D.MorphismFamily I p q) :
    ∃ e, connectors.Compare (D.sideFamily e (D.passive I (connectors.connector (p := .nil) (q := .nil) rfl)) a) a
  y_right {I : Type} {p q : OrderedConfig} (a : D.MorphismFamily I p q) :
    ∃ e, connectors.Compare (D.sideFamily e a (D.passive I (connectors.connector (p := .nil) (q := .nil) rfl))) a
  y_assoc {I : Type} {p q r s i j : OrderedConfig} (a : D.MorphismFamily I p q)
      (b : D.MorphismFamily I r s) (c : D.MorphismFamily I i j) :
    ∃ e f g h, connectors.Compare
      (D.sideFamily e (D.sideFamily f a b) c) (D.sideFamily g a (D.sideFamily h b c))
  slide {I : Type} {p q : OrderedConfig} (z : D.MorphismFamily I .nil .nil) (a : D.MorphismFamily I p q)
      (easy : D.DegreeZeroFamily z ∨ D.DegreeZeroFamily a) :
    ∃ e e', connectors.Compare (D.sideFamily e z a) (D.sideFamily e' a z)

namespace LayoutModel
variable {D} [D.Laws] {T : D.StackCoherence} (S : D.LayoutModel T)

def operations (I : Type) : PlanarQuotient.DiagramSystem where
  toDiagramOperations := S.connectors.raw I
  equiv _ _ := ⟨EquivalentFamilies.refl, EquivalentFamilies.symm, EquivalentFamilies.trans⟩
  elementary_identityOfEq _ := D.degreeZeroFamily_passive I _
  elementary_stack h k := DegreeZeroFamily.mapFamily h k (.stack ..)
  elementary_beside _ _ _ _ _ _ _ h k := DegreeZeroFamily.mapFamily h k (.beside ..)
  rel_stack h k := EquivalentFamilies.mapFamily h k (.stack ..)
  rel_beside _ _ _ _ _ _ _ _ _ h k := EquivalentFamilies.mapFamily h k (.beside ..)
  stack_identityOfEq f g := by
    change D.EquivalentFamilies (D.mapFamily (.stack ..) (D.passive I (S.connectors.connector f))
        (D.passive I (S.connectors.connector g))) _
    rw [D.mapFamily_passive]
    exact (S.ad_x f g).some.equivalentFamilies_passive I
  identityOfEq_stack a := by
    exact ((S.ad_unit _).some.equivalentFamilies_passive I |>.mapFamily (.refl a) (.stack ..)).trans
      ⟨_, _, fun i => T.left_nat (a.arrows i)⟩
  stack_identityOfEq_end a := by
    exact ((EquivalentFamilies.refl a).mapFamily ((S.ad_unit _).some.equivalentFamilies_passive I)
        (.stack ..)).trans
      ⟨_, _, fun i => T.right_nat (a.arrows i)⟩
  stack_assoc a b c := ⟨_, _, fun i => T.assoc_nat (a.arrows i) (b.arrows i) (c.arrows i)⟩
  beside_identityOfEq e _ _ _ _ f g := by
    change D.EquivalentFamilies (D.mapFamily (.beside e ..) (D.passive I (S.connectors.connector f))
        (D.passive I (S.connectors.connector g))) _
    rw [D.mapFamily_passive]
    exact (S.ad_y e f g).some.equivalentFamilies_passive I
  interchange := S.grid
  beside_juxtaposition := S.y_movieEquiv
  beside_left a := by obtain ⟨e,h⟩ := S.y_left a; exact ⟨OrderedConfig.nil,e,row_nil,h⟩
  beside_right a := by obtain ⟨e,h⟩ := S.y_right a; exact ⟨OrderedConfig.nil,e,row_nil,h⟩
  beside_assoc := S.y_assoc

def classOf (a : D.MorphismFamily I p q) : (S.operations I).Class := (S.operations I).mkClass a

lemma west_classOf (a : D.MorphismFamily I p q) : (S.classOf a).source = row p := rfl

lemma east_classOf (a : D.MorphismFamily I p q) : (S.classOf a).target = row q := rfl

lemma classOf_eq {a b : D.MorphismFamily I p q} :
    S.classOf a = S.classOf b ↔ D.EquivalentFamilies a b := (S.operations I).mkClass_eq

lemma classOf_x (a : D.MorphismFamily I p q) (b : D.MorphismFamily I q r) :
    S.classOf (D.stackFamily a b) = (S.classOf a).comp (S.classOf b) :=
      (S.operations I).mkClass_stack a b

lemma classOf_y (e : OrderedPair) (a : D.MorphismFamily I p q) (b : D.MorphismFamily I r s) :
    S.classOf (D.sideFamily e a b) = (S.classOf a).tensor (S.classOf b) :=
      (S.operations I).mkClass_beside e a b

lemma classOf_pass {a : D.MorphismFamily I p q} (h : D.DegreeZeroFamily a) :
    (S.classOf a).HasElementaryRep :=
  (S.operations I).hasElementaryRep h

lemma classOf_slide (z : D.MorphismFamily I .nil .nil) (a : D.MorphismFamily I p q)
    (easy : D.DegreeZeroFamily z ∨ D.DegreeZeroFamily a) :
    (S.classOf z).tensor (S.classOf a) = (S.classOf a).tensor (S.classOf z) := by
  obtain ⟨e, f, h⟩ := S.slide z a easy
  rw [← S.classOf_y e z, ← S.classOf_y f a]
  exact (S.operations I).sound h

variable (I)

lemma classOf_ad (h : row p = row q) :
    S.classOf (D.passive I (S.connectors.connector h)) = (S.operations I).id (row p) :=
  (S.operations I).mkClass_identityOfEq h

lemma classOf_unit (p : OrderedConfig) :
    S.classOf (D.passive I (T.unit p)) = (S.operations I).id (row p) := by
  rw [← S.classOf_ad I (p := p) (q := p) rfl]
  exact S.classOf_eq.mpr <| ((S.ad_unit p).some.equivalentFamilies_passive I).symm

lemma classOf_object_x (a : DiskTangle p q) (b : DiskTangle q r) :
    S.classOf (D.passive I (D.stack a b)) =
      (S.classOf (D.passive I a)).comp (S.classOf (D.passive I b)) := by
  rw [stack, ← D.mapFamily_passive]
  exact S.classOf_x _ _

lemma classOf_object_y (e : OrderedPair) (a : DiskTangle p q) (b : DiskTangle r s) :
    S.classOf (D.passive I ((Composition.beside (J := D.cubes.juxtaposition) e p q r s).act a b)) =
      (S.classOf (D.passive I a)).tensor (S.classOf (D.passive I b)) := by
  rw [← D.mapFamily_passive]
  exact S.classOf_y _ _ _

def changeEnds (a : DiskTangle p q) (f : row p = row r) (g : row q = row s) : DiskTangle r s :=
  D.stack (S.connectors.connector f.symm) (D.stack a (S.connectors.connector g))

lemma classOf_changeEnds (a : DiskTangle p q) (f : row p = row r) (g : row q = row s) :
    S.classOf (D.passive I (S.changeEnds a f g)) = S.classOf (D.passive I a) := by
  rw [changeEnds, classOf_object_x, classOf_object_x, classOf_ad, classOf_ad,
    PlanarQuotient.DiagramSystem.comp_id, PlanarQuotient.DiagramSystem.id_comp _ _ _ f.symm]

end LayoutModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.PairedCategories
