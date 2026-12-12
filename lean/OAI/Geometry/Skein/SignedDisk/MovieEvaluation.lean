import OAI.Geometry.Skein.SignedDisk.Subdivision
import OAI.Geometry.Skein.SignedDisk.WebSector.Boundary

/-!
Evaluation of elementary movies on the resolution cubes gives the local signed map and its
normalization.
-/

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Lee.Diagram (OrientedBoundary Word)
open TangleMovie
open scoped Classical

open Projection
open OAI.Topology.AlexanderSpanier (χ b0)

variable {F : Sectors} {A B : OrientedBoundary} {val : Word A B → F.formal.port A B}
variable (R : MatrixModel F val)

variable {x y : Word A B}

local notation "C" => Morita.BundledCategory.homComplex (F.formal.port A B) (val x) (val y)

lemma MatrixModel.cycle {h q z} (loc : z ∈ (C).G ⟨h, q⟩) (d : (C).d z = 0) :
    Equivariant.Cycle h q (R.matrix x y z) :=
  ⟨(R.chart x y h q).mapsTo loc, by rw [← R.diff x y h q z loc, d, map_zero]⟩

lemma MatrixModel.homotopic {h q z w} {pz : (C).d z = 0} {pw : (C).d w = 0}
    (lz : z ∈ (C).G ⟨h, q⟩) (lw : w ∈ (C).G ⟨h, q⟩)
    (e : Equivariant.Homotopic h q (R.matrix x y z) (R.matrix x y w)) :
    (C).cl z pz = (C).cl w pw := by
  obtain ⟨m, fit, e⟩ := e
  obtain ⟨t, lt, rfl⟩ := (R.chart x y (h-1) q).surjOn fit
  refine ((C).cl_eq ..).mpr ⟨t, ?_⟩
  have ld : (C).d t ∈ (C).G ((⟨h-1, q⟩ : Degree) + step) := (C).cx.d_mem lt
  have r : (⟨h-1, q⟩ : Degree) + step = ⟨h, q⟩ := by
    change (h-1+1, q+(0 : ℤ)) = (h, q)
    simp
  rw [r] at ld
  apply (R.chart x y h q).injOn ld (Submodule.sub_mem _ lz lw)
  rw [map_sub, e, R.diff x y (h-1) q _ lt]

theorem positiveEntry_injOn {a b l r : ℝ} {W : FramedSurface}
    (e : BoundaryReadings W a b l r x y)
    (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))
    (thin : AdmitsProjection W a b l r)
    (d : b0 (W.rectangle a b l r) = b0 (W.border a b l r)) :
    Set.InjOn (R.positiveEntry x y)
      {z | Morita.Homogeneous ⟨0, boundaryCard A B - χ (W.rectangle a b l r)⟩ z} := by
  rintro z lz w lw eq
  obtain ⟨f, lf, pf, rfl⟩ := (C).surj_G lz
  obtain ⟨g, lg, pg, rfl⟩ := (C).surj_G lw
  have cf := R.cycle lf pf
  have cg := R.cycle lg pg
  apply R.homotopic lf lg
  rw [Equivariant.homotopic_iff_ordinary cf.degree cg.degree]
  refine (e.exists_chainMap thin).unique (e.colorRelation_degree m) cf.toOrdinary_mem
    cg.toOrdinary_mem ?_
    (fun i _ => e.colorRelation_full m d i)
  change Equivariant.toOrdinary (R.matrix _ _ f) (Equivariant.positiveState y)
    (Equivariant.positiveState x) =
    Equivariant.toOrdinary (R.matrix _ _ g) (Equivariant.positiveState y) (Equivariant.positiveState x)
  rw [R.positiveEntry_cl, R.positiveEntry_cl] at eq
  rw [Equivariant.toOrdinary_apply, Equivariant.toOrdinary_apply, eq]

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Lee.Diagram (OrientedBoundary Word)
open TangleMovie
open scoped Classical

open Projection
open OAI.Topology.AlexanderSpanier (χ)
open TangleMovie.RegularEnds

structure Box where
  a : ℝ
  b : ℝ
  l : ℝ
  r : ℝ

variable {A B C : OrientedBoundary}

structure Film (s : Box) (x y : Word A B) where
  w : FramedSurface
  picture : RegularBox w s.a s.b s.l s.r
  shape : Projection.BoundaryReadings w s.a s.b s.l s.r x y

variable {s : Box} {x y : Word A B}

abbrev Film.support (f : Film s x y) :=
  f.w.rectangle s.a s.b s.l s.r

abbrev Film.leaf (f : Film s x y) (t : ℝ) : Set Space :=
  {p | (t,p) ∈ f.support}

abbrev Film.q (f : Film s x y) := boundaryCard A B - χ f.support

def Film.lit (f : Film s x y) : Prop :=
  ∀ p ∈ f.support,
    ((connectedComponentIn f.support p) ∩
       f.w.border s.a s.b s.l s.r).Nonempty

/-- Same orientation on support. -/
def Film.like {A' B' : OrientedBoundary} {x' y' : Word A' B'}
    (f : Film s x y) (g : Film s x' y') : Prop :=
  ∀ p ∈ f.support, ∃ L : TransversePlane →ₗ[ℝ] TransversePlane, 0 < L.det ∧ ∀ v, g.w.conormal p v =
    L (f.w.conormal p v)

variable {F : Sectors}

structure FilmEvaluation (D : WordModel F) where
  exists_film : ∀ (s : Box) w, RegularBox w s.a s.b s.l s.r →
    ∃ A B, ∃ x y : Word A B, ∃ f : Film s x y, f.w = w

  eval : ∀ {s A B} {x y : Word A B}, Film s x y →
    (F.formal.port A B).cohomology (D.cube x) (D.cube y)
  graded : ∀ {s A B} {x y : Word A B} (f : Film s x y),
    Morita.Homogeneous ⟨0, f.q⟩ (eval f)

  represents : ∀ {s A B} {x y : Word A B} (f : Film s x y)
    (z : Morita.Homogeneous.Representative ⟨0, f.q⟩ (eval f)),
    RepresentsOnBox f.w s.a s.b s.l s.r
      (Equivariant.MovieMap.mk x y f.q (D.read.matrix x y z.val) (D.read.cycle z.degree z.closed))
  normalized : ∀ {s A B} {x y : Word A B} (f : Film s x y), f.lit →
    D.read.positiveEntry x y (eval f) = 1

  unframed : ∀ {s A B} {x y : Word A B} (f g : Film s x y),
    f.support = g.support → f.like g → eval f = eval g

variable {A' B' L R : OrientedBoundary}

structure Merge (A B A' B' L R : OrientedBoundary) : Prop where
  left : boundaryList A ++ boundaryList A' = boundaryList L
  right : boundaryList B ++ boundaryList B' = boundaryList R

def Merge.side (m : Merge A B A' B' L R) (F : Sector) :
    (F.port A B).tensorProduct (F.port A' B') ⥤₀ F.port L R := by
  unfold Sector.port
  rw [←m.left, ←m.right]
  exact F.beside ..

structure MovieEvaluation (D : WordModel F) extends FilmEvaluation D where
  /-- End comparison uses the two leaf supports, not the full pictures. -/
  juxtapose : ∀ {A B A' B' L R} (m : Merge A B A' B' L R)
    (x : Word A B) (x' : Word A' B') (z : Word L R),
    Set Space → Set Space →
    (F.formal.port L R).cohomology
      ((m.side F.formal.toSector).obj (D.cube x, D.cube x')) (D.cube z)

  beside : ∀ {s A B A' B' L R} (m : Merge A B A' B' L R)
    {x y : Word A B} {x' y' : Word A' B'} {u v : Word L R}
    (f : Film s x y) (g : Film s x' y') (h : Film s u v),
    (∀ p ∈ f.support, ∀ q ∈ g.support, p.2.2.1 < q.2.2.1) →
    h.support = f.support ∪ g.support →
    f.like h → g.like h →
    let bot := juxtapose m x x' u (f.leaf s.a) (g.leaf s.a)
    let top := juxtapose m y y' v (f.leaf s.b) (g.leaf s.b)
    (Morita.Homogeneous 0 bot ∧ Morita.IsInvertible bot) ∧ (Morita.Homogeneous 0 top ∧ Morita.IsInvertible top) ∧
      eval h ⋄ bot = top ⋄ Morita.BundledCategory.StrictFunctor.mapCohomology₂ (m.side F.formal.toSector)
        (eval f) (eval g)

end

end OAI.Geometry.Skein.SignedDisk

/-! `Shuffle x y z l` states that the word z is the y-juxtaposition reading, with x in the
lower-y band and y above. -/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Diagram
open scoped Classical

variable {A B C A' B' C' L M R : OrientedBoundary}

def kind : Step A B → Bool ⊕ Bool
  | .cup .. => .inl true
  | .cap .. => .inl false
  | .cross _ e .. => .inr e

def offset : Step A B → ℕ
  | .cup i .. => i.top.val
  | .cap i .. => i.top.val
  | .cross i .. => i.top.val

inductive Shuffle : ∀ {A B A' B' L R}, Word A B → Word A' B' → Word L R → List Bool → Prop
| nil {A A' L : OrientedBoundary} (m : boundaryList A ++ boundaryList A' = boundaryList L) : Shuffle (.nil A) (.nil A') (.nil L) []
| consLowerEmbedding {A B C A' B' L M R : OrientedBoundary} {s : Step A B} {t : Step L M} {x : Word B C} {y : Word A' B'}
    {z : Word M R} {l : List Bool}
    (m : boundaryList A ++ boundaryList A' = boundaryList L)
    (k : kind t = kind s)
    (o : offset t = offset s)
    (tail : Shuffle x y z l) :
    Shuffle (.cons s x) y (.cons t z) (true::l)
| consUpperEmbedding {A B A' B' C' L M R : OrientedBoundary} {s : Step A' B'} {t : Step L M} {x : Word A B} {y : Word B' C'}
    {z : Word M R} {l : List Bool}
    (m : boundaryList A ++ boundaryList A' = boundaryList L)
    (k : kind t = kind s)
    (o : offset t = A.n + offset s)
    (tail : Shuffle x y z l) :
    Shuffle x (.cons s y) (.cons t z) (false::l)

theorem Shuffle.merge {x : Word A B} {y : Word A' B'} {z : Word L R} {l}
    (s : Shuffle x y z l) : Merge A B A' B' L R := by
  induction s with
  | nil m => exact ⟨m,m⟩
  | consLowerEmbedding m _ _ _ ih => exact ⟨m,ih.right⟩
  | consUpperEmbedding m _ _ _ ih => exact ⟨m,ih.right⟩

theorem Shuffle.cat {x : Word A B} {y : Word A' B'} {z : Word L M} {l}
    {u : Word B C} {v : Word B' C'} {w : Word M R} {n}
    (s : Shuffle x y z l) (s' : Shuffle u v w n) :
    Shuffle (x.cat u) (y.cat v) (z.cat w) (l++n) := by
  induction s with
  | nil => simpa [Word.cat] using s'
  | consLowerEmbedding m k o tail ih => rw [Word.cat, Word.cat]; exact .consLowerEmbedding m k o (ih s')
  | consUpperEmbedding m k o tail ih => rw [Word.cat, Word.cat]; exact .consUpperEmbedding m k o (ih s')

/-- Extract the isomorphism in cohomology. -/
def classOf {S : Morita.BundledCategory} {x y} (l : ChainIso S x y) : S.Iso x y where
  val := (S.homComplex x y).cl _ l.closed
  inv := (S.homComplex y x).cl _ l.closedInv
  degree := (S.homComplex x y).cl_G _ l.gr
  inv_degree := (S.homComplex y x).cl_G _ l.grInv
  inverse_laws := by
    constructor
    · rw [Morita.IndexedCategory.mul, Pairing.H_cl]
      exact Cochain.cl_congr _ l.cancel
    · rw [Morita.IndexedCategory.mul, Pairing.H_cl]
      exact Cochain.cl_congr _ l.cancelInv

variable {F : Sectors} (D : WordModel F)

abbrev CubeHom (x x' : Word A B) :=
  (F.formal.port A B).cohomology (D.cube x) (D.cube x')

def stackLayoutIso {x x' : Word A B} {y y' : Word B C}
    (f : CubeHom D x x') (g : CubeHom D y y') : CubeHom D (x.cat y) (x'.cat y') :=
  (classOf (D.cat x' y')).val ⋄
    Morita.BundledCategory.StrictFunctor.mapCohomology₂ (F.formal.stack ..) f g ⋄
    (classOf (D.cat x y)).inv

structure ShuffleIso where
  iso : ∀ {A B A' B' L R} {x : Word A B} {y : Word A' B'} {z : Word L R} {l}
    (s : Shuffle x y z l),
    (F.formal.port L R).Iso
      ((s.merge.side F.formal.toSector).obj (D.cube x, D.cube y)) (D.cube z)

def ShuffleIso.sideLayoutIso {D : WordModel F} (Y : ShuffleIso D)
    {x x' : Word A B} {y y' : Word A' B'} {z z' : Word L R} {l l'}
    (s : Shuffle x y z l) (s' : Shuffle x' y' z' l')
    (f : CubeHom D x x') (g : CubeHom D y y') : CubeHom D z z' :=
  (Y.iso s').val ⋄
    Morita.BundledCategory.StrictFunctor.mapCohomology₂ (s.merge.side F.formal.toSector) f g ⋄
    (Y.iso s).inv

structure Coherence extends ShuffleIso D where
  pivot_id : ∀ {A B} (x : Word A B),
    D.read.positiveEntry x x ((F.formal.port A B).one _) = 1
  pivot_stack : ∀ {A B C} {x x' : Word A B} {y y' : Word B C}
      (f : CubeHom D x x') (g : CubeHom D y y'),
    D.read.positiveEntry _ _ (stackLayoutIso D f g) =
      D.read.positiveEntry x x' f * D.read.positiveEntry y y' g
  pivot_side : ∀ {A B A' B' L R}
      {x x' : Word A B} {y y' : Word A' B'} {z z' : Word L R} {l l'}
      (s : Shuffle x y z l) (s' : Shuffle x' y' z' l')
      (f : CubeHom D x x') (g : CubeHom D y y'),
    D.read.positiveEntry z z' (toShuffleIso.sideLayoutIso s s' f g) =
      D.read.positiveEntry x x' f * D.read.positiveEntry y y' g
  interchange : ∀ {A B C A' B' C' L M R}
      {x x' : Word A B} {y y' : Word A' B'} {z z' : Word L M} {l l'}
      {u u' : Word B C} {v v' : Word B' C'} {w w' : Word M R} {n n'}
      (s : Shuffle x y z l) (s' : Shuffle x' y' z' l')
      (t : Shuffle u v w n) (t' : Shuffle u' v' w' n')
      (f : CubeHom D x x') (g : CubeHom D y y')
      (h : CubeHom D u u') (k : CubeHom D v v')
      {q}, Morita.Homogeneous ⟨0, q⟩ g →
    toShuffleIso.sideLayoutIso (s.cat t) (s'.cat t') (stackLayoutIso D f h) (stackLayoutIso D g k) =
      stackLayoutIso D (toShuffleIso.sideLayoutIso s s' f g) (toShuffleIso.sideLayoutIso t t' h k)

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

/-! Interleaving labels in a word. -/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Diagram
open scoped Classical

variable {A B C D L R : OrientedBoundary}

@[simp] def width : {A B : OrientedBoundary} → Word A B → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ x => width x + 1

@[simp] lemma width_cat (x : Word A B) (y : Word B C) :
    width (x.cat y) = width x + width y := by
  induction x with
  | nil => simp [Word.cat]
  | cons s x ih => simp [Word.cat,ih]; omega

inductive Select {α : Type*} : List Bool → List α → List α → List α → Prop
  | nil : Select [] [] [] []
  | lowerEmbedding {b x y z} (a : α) (tail : Select b x y z) :
      Select (true::b) (a::x) y (a::z)
  | upperEmbedding {b x y z} (a : α) (tail : Select b x y z) :
      Select (false::b) x (a::y) (a::z)

variable {α : Type*} {p q r : List α} {b : List Bool}

lemma Select.append {p' q' r' : List α} {b'} (s : Select b p q r)
    (t : Select b' p' q' r') : Select (b++b') (p++p') (q++q') (r++r') := by
  induction s with
  | nil => exact t
  | lowerEmbedding _ _ ih => exact .lowerEmbedding _ ih
  | upperEmbedding _ _ ih => exact .upperEmbedding _ ih

variable {x : Word A B} {y : Word C D} {z : Word L R}

/-- Selecting along a word shuffle implies all widths automatically. -/
lemma Select.widths (a : Select b p q r) (s : Shuffle x y z b) :
    p.length = width x ∧ q.length = width y ∧ r.length = width z := by
  induction s generalizing p q r with
  | nil => cases a; exact ⟨rfl,rfl,rfl⟩
  | consLowerEmbedding _ _ _ _ ih =>
      cases a with
      | lowerEmbedding _ t => simp [(ih t).1,(ih t).2.1,(ih t).2.2]
  | consUpperEmbedding _ _ _ _ ih =>
      cases a with
      | upperEmbedding _ t => simp [(ih t).1,(ih t).2.1,(ih t).2.2]

lemma Shuffle.select (s : Shuffle x y z b) (hp : p.length = width x)
    (hq : q.length = width y) : ∃ r, Select b p q r := by
  induction s generalizing p q with
  | nil =>
    simp at hp hq
    subst p; subst q
    exact ⟨_, .nil⟩
  | consLowerEmbedding _ _ _ _ ih =>
    cases p with
    | nil => simp at hp
    | cons a p =>
      simp at hp
      obtain ⟨r, t⟩ := ih hp hq
      exact ⟨_, .lowerEmbedding a t⟩
  | consUpperEmbedding _ _ _ _ ih =>
    cases q with
    | nil => simp at hq
    | cons a q =>
      simp at hq
      obtain ⟨r, t⟩ := ih hp hq
      exact ⟨_, .upperEmbedding a t⟩

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

/-- The signed ribbon obtained from a class representative in degree (0,q). -/
def toRibbon {j : CubeHom D x y} {q} (g : Morita.Homogeneous.Representative ⟨0, q⟩ j) :
    Equivariant.MovieMap A B :=
  ⟨x, y, q, D.read.matrix x y g.val, D.read.cycle g.degree g.closed⟩

lemma toRibbon_equivalent_iff {j j' : CubeHom D x y} {q} (g : Morita.Homogeneous.Representative
      ⟨0, q⟩ j)
    (h : Morita.Homogeneous.Representative ⟨0, q⟩ j') : (toRibbon D g).Equivalent (toRibbon D h) ↔
      j = j' := by
  constructor
  · intro e
    unfold toRibbon at e
    cases e with
    | mk e =>
      rw [← g.class_eq, ← h.class_eq]
      exact D.read.homotopic g.degree h.degree e
  · rintro rfl
    let p := Morita.primitiveOfEq g.degree h.degree (g.class_eq.trans h.class_eq.symm)
    have pn : p.val ∈ ((F.formal.port A B).homComplex ..).G ⟨0-1, q⟩ := by
      have m := p.degree
      rwa [show (⟨0, q⟩ : Degree)-step = ⟨0-1, q⟩ from
        Prod.ext rfl (sub_zero q)] at m
    refine .mk ⟨_, (D.read.chart ..).mapsTo pn, ?_⟩
    rw [← D.read.diff _ _ _ _ _ pn, p.boundary, map_sub]

def RepresentsLocalMap (W : FramedSurface) (s : Box) (j : CubeHom D x y) : Prop :=
  ∃ q, ∃ g : Morita.Homogeneous.Representative ⟨0, q⟩ j, RepresentsOnBox W s.a s.b s.l s.r
    (toRibbon D g)

abbrev area (W : FramedSurface) (s : Box) := W.rectangle s.a s.b s.l s.r

abbrev degree (W : FramedSurface) (s : Box) (A B : OrientedBoundary) :=
  boundaryCard A B - χ (area W s)

abbrev ValidDiagram (W : FramedSurface) (s : Box) := RegularBox W s.a s.b s.l s.r

abbrev HasBoundaryWords (W : FramedSurface) (s : Box) (x y : Word A B) :=
  Projection.BoundaryReadings W s.a s.b s.l s.r x y

variable {D} {j : CubeHom D x y}
namespace RepresentsLocalMap

lemma picture (p : RepresentsLocalMap D W s j) : ValidDiagram W s :=
  let ⟨_, _, h⟩ := p; h.1

lemma shape (p : RepresentsLocalMap D W s j) : HasBoundaryWords W s x y :=
  let ⟨_, _, h⟩ := p; h.boundary

lemma degree_eq (p : RepresentsLocalMap D W s j) :
    ∃ g : Morita.Homogeneous.Representative ⟨0, MovieMap.degree W s A B⟩ j,
      RepresentsOnBox W s.a s.b s.l s.r (toRibbon D g) := by
  obtain ⟨q, g, h⟩ := p
  cases show q = MovieMap.degree W s A B from h.quantumDegree_eq
  exact ⟨g, h⟩

lemma homogeneous (p : RepresentsLocalMap D W s j) :
    Morita.Homogeneous ⟨0, MovieMap.degree W s A B⟩ j :=
  let ⟨g, _⟩ := p.degree_eq
  g.class_eq ▸ Cochain.cl_G _ _ g.degree

lemma unique (p : RepresentsLocalMap D W s j) {j' : CubeHom D x y}
    (p' : RepresentsLocalMap D W s j') :
    j = j' :=
  let ⟨_, h⟩ := p.degree_eq
  let ⟨_, h'⟩ := p'.degree_eq
  (toRibbon_equivalent_iff ..).mp (h.unique h')

lemma realizes (p : RepresentsLocalMap D W s j) (g : Morita.Homogeneous.Representative
      ⟨0, MovieMap.degree W s A B⟩ j) :
    RepresentsOnBox W s.a s.b s.l s.r (toRibbon D g) :=
  let ⟨_, h'⟩ := p.degree_eq
  representsOnBox_iff_ordinary.mpr (h'.ordinary.of_equivalent
      (Equivariant.MovieMap.equivalent_iff_ordinary.mp ((toRibbon_equivalent_iff ..).mpr rfl)))

lemma moves (p : RepresentsLocalMap D W s j) (m : BoxDeformation W Z s.a s.b s.l s.r) :
    RepresentsLocalMap D Z s j :=
  let ⟨_, _, h⟩ := p; ⟨_, _, h.of_deforms m.symm⟩

variable (D)

lemma some (p : ValidDiagram W s) :
    ∃ A B, ∃ x y : Word A B, ∃ j : CubeHom D x y, RepresentsLocalMap D W s j := by
  obtain ⟨A, B, ⟨x, y, q, f, h⟩, e⟩ := RepresentsOnBox.exists_representation p
  obtain ⟨v, hv, rfl⟩ := (D.read.chart ..).surjOn h.degree
  let N := (F.formal.port A B).homComplex (D.cube x) (D.cube y)
  have w : N.d v = 0 := by
    have l : N.d v ∈ N.G ⟨0+1, q+0⟩ := N.cx.d_mem hv
    apply (D.read.chart ..).injOn l (Submodule.zero_mem _)
    rw [map_zero, D.read.diff _ _ _ _ _ hv]
    exact h.2
  exact ⟨A, B, x, y, N.cl v w, q, ⟨v, hv, w, rfl⟩, e⟩

end RepresentsLocalMap

lemma boundaries_eq {S : OrientedCurve} {A' B'} {x' : Word A' B'}
    (p : ReadsMovie S l r x) (q : ReadsMovie S l r x') : A = A' ∧ B = B' :=
  ⟨p.ends.2.1.choose_spec.boundary_eq q.ends.2.1.choose_spec,
   p.ends.2.2.choose_spec.boundary_eq q.ends.2.2.choose_spec⟩

lemma RepresentsLocalMap.between (D : WordModel F) (p : ValidDiagram W s)
    (h : HorizontalReading W s.a s.l s.r x) (k : HorizontalReading W s.b s.l s.r y) :
    ∃ j : CubeHom D x y, RepresentsLocalMap D W s j := by
  obtain ⟨_, _, _, _, _, z⟩ := RepresentsLocalMap.some D p
  obtain ⟨rfl, rfl⟩ := boundaries_eq h z.shape.south
  cases h.word_eq z.shape.south
  cases k.word_eq z.shape.north
  exact ⟨_, z⟩

private def via {X : Cochain} {r s : Degree} (e : r = s)
    {x} (p : Morita.Homogeneous.Representative (X := X) r x) :
      Morita.Homogeneous.Representative s x :=
  ⟨p.val, e ▸ p.degree, p.closed, p.class_eq⟩

private def repPair {X Y Z : Cochain} (k : Pairing X Y Z)
    {r s x y} (p : Morita.Homogeneous.Representative r x)
      (q : Morita.Homogeneous.Representative s y) :
    Morita.Homogeneous.Representative (r+s) (k.H.e x y) where
  val := k.e p.val q.val
  degree := k.deg p.degree q.degree
  closed := k.deriv_closed p.closed q.closed
  class_eq := (k.H_cl p.closed q.closed).symm.trans
    (congrArg₂ (fun x y => k.H.e x y) p.class_eq q.class_eq)

private def repMap {X Y : Cochain} (f : Hom X Y)
    {r x} (p : Morita.Homogeneous.Representative r x) : Morita.Homogeneous.Representative r
      (mapH f x) where
  val := f p.val
  degree := f.preservesDegree p.degree
  closed := map_closed f p.closed
  class_eq := (mapH_cl f p.closed).symm.trans (congrArg _ p.class_eq)

private def repChange {S : Morita.BundledCategory} {x y x' y'} (u : ChainIso S x x')
    (v : ChainIso S y y')
    {r z} (p : Morita.Homogeneous.Representative r z) :
    Morita.Homogeneous.Representative r ((classOf v).val ⋄ z ⋄ (classOf u).inv) :=
  via (show 0+(r+0) = r by simp) (repPair (S.underlying.compPair ..)
    ⟨_, v.gr, v.closed, rfl⟩ (repPair (S.underlying.compPair ..) p ⟨_, u.grInv, u.closedInv, rfl⟩))

private lemma ribbon_ext {q} {m n : Equivariant.WordMaps x y} {p h}
    (e : m = n) : Equivariant.MovieMap.mk x y q m p = ⟨x,y,q,n,h⟩ := by cases e; rfl

lemma RepresentsLocalMap.vert {k : CubeHom D y z}
    (p : RepresentsLocalMap D W ⟨a, t, l, r⟩ j) (h : RepresentsLocalMap D W ⟨t, b, l, r⟩ k) :
    RepresentsLocalMap D W ⟨a, b, l, r⟩ (k ⋄ j) := by
  obtain ⟨q, g, u⟩ := p; obtain ⟨q', g', v⟩ := h
  refine ⟨q+q', via (r := ⟨0, q'+q⟩) (s := ⟨0, q+q'⟩) (Prod.ext rfl (add_comm q' q))
    (repPair ((F.formal.port A B).underlying.compPair ..) g' g), ?_⟩
  obtain ⟨_, w⟩ := u.vertical v
  refine Eq.mp (congrArg (RepresentsOnBox W a b l r) ?_) w
  symm; exact ribbon_ext (D.read.mul x y z g.val g'.val)

lemma RepresentsLocalMap.row {x' y' : Word B C} {k : CubeHom D x' y'}
    (p : RepresentsLocalMap D W ⟨a, b, l, u⟩ j) (h : RepresentsLocalMap D W ⟨a, b, u, r⟩ k) :
    RepresentsLocalMap D W ⟨a, b, l, r⟩ (stackLayoutIso D j k) := by
  obtain ⟨q, g, v⟩ := p; obtain ⟨q', g', w⟩ := h
  refine ⟨q+q', repChange (D.cat x x') (D.cat y y')
    (repMap ((F.formal.stack ..).map ..) (repPair (product ..) g g')), ?_⟩
  refine Eq.mp (congrArg (RepresentsOnBox W a b l r) ?_) (v.horizontal w)
  symm; exact ribbon_ext (D.paste _ _ _ _ _ _ _ _ g'.degree)

lemma RepresentsLocalMap.identity (h : RepresentsOnBox W s.a s.b s.l s.r
      (Equivariant.MovieMap.id x)) :
    RepresentsLocalMap D W s ((F.formal.port A B).one (D.cube x)) := by
  let S := F.formal.port A B
  refine ⟨0, ⟨_, S.underlying.id_degree _, S.underlying.id_closed _, rfl⟩, ?_⟩
  refine Eq.mp (congrArg (RepresentsOnBox W s.a s.b s.l s.r) ?_) h
  symm; exact ribbon_ext (D.read.one x)

lemma RepresentsLocalMap.slices (p : RepresentsLocalMap D W ⟨a, b, l, r⟩ j)
    (h : ValidDiagram W ⟨a, t, l, r⟩) (k : ValidDiagram W ⟨t, b, l, r⟩) :
    ∃ z : Word A B, ∃ j₁ : CubeHom D x z, ∃ j₂ : CubeHom D z y,
      RepresentsLocalMap D W ⟨a, t, l, r⟩ j₁ ∧ RepresentsLocalMap D W ⟨t, b, l, r⟩ j₂ ∧ j =
        j₂ ⋄ j₁ := by
  obtain ⟨_, _, _, _, _, f⟩ := RepresentsLocalMap.some D h
  obtain ⟨rfl, rfl⟩ := boundaries_eq p.shape.south f.shape.south
  cases p.shape.south.word_eq f.shape.south
  obtain ⟨_, g⟩ := RepresentsLocalMap.between D k f.shape.north p.shape.north
  exact ⟨_, _, _, f, g, p.unique (f.vert g)⟩

inductive Sections (D : WordModel F) (W : FramedSurface) (a b l u r : ℝ) (A C : OrientedBoundary) :
    {x y : Word A C} → CubeHom D x y → Prop
| mk {B : OrientedBoundary} {x y : Word A B} {x' y' : Word B C} {j : CubeHom D x y} {k : CubeHom D x' y'}
    (p : RepresentsLocalMap D W ⟨a, b, l, u⟩ j) (h : RepresentsLocalMap D W ⟨a, b, u, r⟩ k) :
    Sections D W a b l u r A C (stackLayoutIso D j k)

lemma RepresentsLocalMap.sections (p : RepresentsLocalMap D W ⟨a, b, l, r⟩ j)
    (h : ValidDiagram W ⟨a, b, l, u⟩) (k : ValidDiagram W ⟨a, b, u, r⟩) :
    Sections D W a b l u r A B j := by
  obtain ⟨_, _, _, _, _, f⟩ := RepresentsLocalMap.some D h

  obtain ⟨_, _, _, _, _, g⟩ := RepresentsLocalMap.some D k
  cases f.shape.east.boundary_eq g.shape.west h.regularFamily.time_lt.le
  have v := f.row g
  obtain ⟨rfl, rfl⟩ := boundaries_eq p.shape.south v.shape.south
  cases p.shape.south.word_eq v.shape.south
  cases p.shape.north.word_eq v.shape.north
  rw [p.unique v]
  exact .mk f g

variable (D)

def movieClass (f : Film s x y) : CubeHom D x y :=
  (RepresentsLocalMap.between D (s := s) f.picture f.shape.south f.shape.north).choose

lemma movieClass_ok (f : Film s x y) : RepresentsLocalMap D f.w s (movieClass D f) :=
  (RepresentsLocalMap.between D (s := s) f.picture f.shape.south f.shape.north).choose_spec

theorem exists_moviePresentation (s : Box) (W) (p : ValidDiagram W s) :
    ∃ A B, ∃ x y : Word A B, ∃ f : Film s x y, f.w = W :=
  let ⟨_, _, _, k⟩ := RepresentsOnBox.exists_representation p
  ⟨_, _, _, _, ⟨W, p, k.boundary⟩, rfl⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Lee.Diagram (OrientedBoundary Word)
open TangleMovie
open scoped Classical

variable {F : Sectors} {D : WordModel F}

abbrev WordModel.reduced (D : WordModel F)
    {a b : OrientedBoundary} (x : Word a b) : F.zero.port a b :=
  (F.reduce ..).obj (D.cube x)

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Lee.Diagram (OrientedBoundary Word)
open TangleMovie
open scoped Classical

open Projection

variable {A B : OrientedBoundary} {F : Sectors} {D : WordModel F}

abbrev emptyBoundary : OrientedBoundary := ⟨0, Fin.elim0⟩

end

end OAI.Geometry.Skein.SignedDisk
