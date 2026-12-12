import OAI.Geometry.Skein.SignedDisk.ResolutionCube.ThroughStrands

/-!
For a word of elementary diagrams, evaluation on colored vertices identifies chain maps and their
differentials with matrices.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

structure TermLabels {a b : BoundaryDegree} {J : Type}
    (x : J → Web a b) (p : J → Degree) where
  names : List ℕ
  stepLabel : J → List StepLabel
  code : ∀ i, (x i).BinaryColoring → List (ℕ × ℕ)
  order : ∀ i, (stepLabel i).map StepLabel.name = names
  trace : ∀ i s, (code i s).map Prod.fst = names
  degree_eq : ∀ i, StepLabel.weight (stepLabel i) = p i
  unique : Function.Injective stepLabel
  colors_injective : ∀ i {s s'}, leftBoundary s = leftBoundary s' → code i s = code i s' → s = s'

section
variable {a b : BoundaryDegree} {t : Base} {u : WebComplexes t a b}

abbrev termLabels (m : LabeledFrame u) : TermLabels m.base m.shift :=
  ⟨m.names, m.stepLabel, m.code, m.order, m.trace, m.weight_eq_shift, m.unique, m.colors_injective⟩

abbrev TermLabels.labeledFrame {J : Type} [Fintype J] {x : J → Web a b} {p : J → Degree}
    (s : TermLabels x p) (P : TermFrame u x p) : LabeledFrame u :=
  { Index := J
    base := x
    shift := p
    decomposition := P
    names := s.names
    stepLabel := s.stepLabel
    code := s.code
    order := s.order
    trace := s.trace
    weight_eq_shift := s.degree_eq
    unique := s.unique
    colors_injective := s.colors_injective }

end

abbrev vertexDegree (x : Word A B) (i : Equivariant.Vertex x) : Degree :=
  (Equivariant.height x i, Equivariant.shift x i)

structure CubePresentation (x : Word A B) where
  complex : orientedModel.complexes A B
  web : Equivariant.Vertex x → Web (degreeOfBoundary A) (degreeOfBoundary B)
  shape_eq : ∀ i, Equivariant.shape x i = (web i).diagram
  frame : TermFrame complex web (vertexDegree x)
  labels : List ℕ → TermLabels web (vertexDegree x)

abbrev CubePresentation.labeledFrame {x : Word A B} (b : ResolutionCube.CubePresentation x)
    (p : List ℕ) :
    LabeledFrame b.complex :=
  (b.labels p).labeledFrame b.frame

abbrev CubePresentation.nil (A) : ResolutionCube.CubePresentation (.nil A) where
  complex := unitComplex _ _
  web _ := through _
  shape_eq _ := rfl
  frame := unitFrame ..
  labels _ := termLabels (LabeledFrame.through .formal _)

open Lee Lee.Complexes Lee.Tangle Lee.Tangle.Boundary in
abbrev CubePresentation.cons (s : Step A B) {x : Word B C} (b : ResolutionCube.CubePresentation x) :
    ResolutionCube.CubePresentation (.cons s x) where
  complex := ResolutionCube.stack (stepComplex s) b.complex
  web i := (face s i.1).stack (b.web i.2)
  shape_eq i := congrArg₂ Boundary.compose (face_shape s i.1) (b.shape_eq i.2)
  frame := stackFrame (stepFrame s) b.frame
  labels p := termLabels ((labeledFrameStep s (p.headD 0)).stack (b.labeledFrame p.tail))

def cubePresentation (x : Word A B) : ResolutionCube.CubePresentation x :=
  Word.rec (motive := fun _ _ p => ResolutionCube.CubePresentation p) CubePresentation.nil
    (fun s _ b => CubePresentation.cons s b) x

abbrev cube (x : Word A B) : orientedModel.complexes A B := (cubePresentation x).complex

abbrev resolutionWeb (x : Word A B) :
    Equivariant.Vertex x → Web (degreeOfBoundary A) (degreeOfBoundary B) :=
  (cubePresentation x).web

lemma resolutionWeb_shape (x : Word A B) (i) :
    Equivariant.shape x i = (resolutionWeb x i).diagram := (cubePresentation x).shape_eq i

abbrev cubeFrame (x : Word A B) : TermFrame (cube x) (resolutionWeb x) (vertexDegree x) :=
  (cubePresentation x).frame

abbrev labeling (x : Word A B) (p : List ℕ) : LabeledFrame (cube x) :=
  (cubePresentation x).labeledFrame p

lemma index_names (x : Word A B) (p : List ℕ) (h : p.length = width x) :
    (labeling x p).names = p := by
  induction x generalizing p with
  | nil =>
    simp at h; subst p; rfl
  | cons s x ih =>
    cases p with
    | nil => simp at h
    | cons a p =>
      simp at h
      exact congrArg (a :: ·) (ih p h)

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

open Lee Lee.Complexes
open TangleMovie TangleMovie.Equivariant

def vertexColor (x : Word A B) (p : x.State) : (resolutionWeb x p.1).BinaryColoring :=
  reindexColors (resolutionWeb_shape x p.1) p.2

abbrev cubeMaps (x y : Word A B) := (orientedModel.complexes A B).homComplex (cube x) (cube y)

def evalMatrix (x y : Word A B) : cubeMaps x y →ₗ[ℂ] WordMaps x y where
  toFun f := Matrix.of fun q p =>
    blockMatrix (cubeFrame x) (cubeFrame y) q.1 p.1 f (vertexColor y q) (vertexColor x p)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma evalMatrix_entry (x y : Word A B) (f : cubeMaps x y) (q p) :
    ResolutionCube.evalMatrix x y f q p = blockMatrix (cubeFrame x) (cubeFrame y) q.1 p.1 f
      (vertexColor y q) (vertexColor x p) := rfl

lemma evalMatrix_row (x y : Word A B) (f : cubeMaps x y) (j i) :
    GradedSum.row (ResolutionCube.evalMatrix x y f) j i =
      reindexMatrix (resolutionWeb_shape x i) (resolutionWeb_shape y j)
        (blockMatrix (cubeFrame x) (cubeFrame y) j i f) := rfl

variable {x y z : Word A B}

lemma row_ext {M N : WordMaps x y} (h : ∀ j i, GradedSum.row M j i = GradedSum.row N j i) :
    M = N := by
  ext p q
  exact congrArg (fun M => M p.2 q.2) (h p.1 q.1)

lemma evalMatrix_mul (g : cubeMaps y z) (f : cubeMaps x y) :
    ResolutionCube.evalMatrix x z (g ⊚₀ f) = ResolutionCube.evalMatrix y z g *
      ResolutionCube.evalMatrix x y f := by
  apply row_ext
  intro j i
  rw [evalMatrix_row, blockMatrix_mul _ (cubeFrame y), GradedSum.row_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [evalMatrix_row, evalMatrix_row, reindexMatrix_mul _ (resolutionWeb_shape y k)]

lemma evalMatrix_e (x : Word A B) : ResolutionCube.evalMatrix x x (unit _ _) = 1 := by
  apply row_ext
  intro j i
  rw [evalMatrix_row]
  by_cases h : j = i
  · subst j; rw [blockMatrix_e, reindexMatrix_one, GradedSum.row_one]
  · rw [blockMatrix_e_ne _ h, map_zero]
    ext t p
    exact (Matrix.one_apply_ne (fun g => h (congrArg Sigma.fst g))).symm

lemma degree_rows (M : WordMaps x y) (d : Degree) :
    Equivariant.HasDegree d.1 d.2 M ↔
      ∀ j i, DegreeCompatible (d + vertexDegree x i - vertexDegree y j) (GradedSum.row M j i) := by
  simp only [Equivariant.HasDegree, GradedSum.HasHomologicalDegree, Foam.mem_foamSpan_iff,
      DegreeCompatible,
    Prod.fst_sub, Prod.fst_add, ne_eq, sub_eq_zero, forall_and]
  exact and_congr (forall_congr' (fun _ =>
    forall_congr' fun _ => imp_congr (not_congr eq_comm) Iff.rfl)) Iff.rfl

lemma degree_evalMatrix (f : cubeMaps x y) (d : Degree) :
    Equivariant.HasDegree d.1 d.2 (ResolutionCube.evalMatrix x y f) ↔ ∀ j i,
      ResolutionCube.Admissible (d + vertexDegree x i - vertexDegree y j)
        (blockMatrix (cubeFrame x) (cubeFrame y) j i f) := by
  rw [degree_rows]
  refine forall_congr' fun j => forall_congr' fun i => ?_
  rw [evalMatrix_row, reindexMatrix_admissible]; rfl

lemma evalMatrix_loc {d : Degree} {f : cubeMaps x y} (h : Homogeneous d f) :
    Equivariant.HasDegree d.1 d.2 (ResolutionCube.evalMatrix x y f) :=
  (degree_evalMatrix _ d).mpr (fun j i => blockMatrix_loc _ _ j i h)

lemma reduction_evalMatrix {d : Degree} {f : cubeMaps x y} (h : Homogeneous d f) :
    map reductionFunctor f = 0 ↔ Equivariant.HasDegree d.1 (d.2 - 4)
      (ResolutionCube.evalMatrix x y f) := by
  convert (reduction_blockMatrix (cubeFrame x) (cubeFrame y) h).trans (degree_evalMatrix f (d - qDegree 4)).symm using 1
  simp [qDegree]

lemma evalMatrix_inj {d : Degree} {f g : cubeMaps x y} (h : Homogeneous d f) (k : Homogeneous d g)
    (e : ResolutionCube.evalMatrix x y f = ResolutionCube.evalMatrix x y g) : f = g := by
  apply blockMatrix_ext (cubeFrame x) (cubeFrame y) h k
  intro j i
  apply (reindexMatrix_bij (resolutionWeb_shape x i) (resolutionWeb_shape y j)).1
  rw [← evalMatrix_row, ← evalMatrix_row, e]

lemma evalMatrix_surj {M : WordMaps x y} (d : Degree) (h : Equivariant.HasDegree d.1 d.2 M) :
    ∃ f, Homogeneous d f ∧ ResolutionCube.evalMatrix x y f = M := by
  choose N e using fun j i =>
    (reindexMatrix_bij (resolutionWeb_shape x i) (resolutionWeb_shape y j)).2 (GradedSum.row M j i)
  have g := (degree_rows _ d).mp h
  obtain ⟨f, hf, z⟩ := blockMatrix_surj (cubeFrame x) (cubeFrame y) N (g := d) (by
    intro j i
    have := g j i
    rw [← e, reindexMatrix_admissible] at this
    exact this)
  exact ⟨f, hf, row_ext fun j i => by rw [evalMatrix_row, z, e]⟩

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

open Lee Lee.Complexes
open TangleMovie TangleMovie.Equivariant

open Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle Lee.Diagram

variable (s : Step A B) (x : Word B C)

def headVertex (p : (Word.cons s x).State) : State s.complex := firstState p

def tailVertex (p : (Word.cons s x).State) : x.State := secondState p

def stepComplexVertexColor (p : State s.complex) : (face s p.1).BinaryColoring :=
  reindexColors (face_shape s p.1) p.2

def splitVertexColor (p : (Word.cons s x).State) :
    ((face s (headVertex s x p).1).stack (resolutionWeb x (tailVertex s x p).1)).BinaryColoring :=
  vertexColor (.cons s x) p

lemma splitVertexColor_parts (p) :
    WebSector.leftColors (splitVertexColor s x p) = stepComplexVertexColor s (headVertex s x p) ∧
    WebSector.rightColors (splitVertexColor s x p) = vertexColor x (tailVertex s x p) :=
  let t :=
    reindexColors_Out (face_shape s (headVertex s x p).1) (resolutionWeb_shape x
        (tailVertex s x p).1) p.2
  ⟨congrArg Prod.fst t, congrArg Prod.snd t⟩

lemma stepComplex_differentialBlock (q p : State s.complex) :
    differentialBlock (stepFrame s) q.1 p.1 (stepComplexVertexColor s q)
      (stepComplexVertexColor s p) = s.complex.d q p :=
  congrArg (fun M => M q.2 p.2) (differentialBlock_stepComplex s q.1 p.1)

lemma stepComplex_one (q p : State s.complex) :
    blockMatrix (stepFrame s) (stepFrame s) q.1 p.1 (CategoryTheory.TwistedComplex.unit _ _)
      (stepComplexVertexColor s q) (stepComplexVertexColor s p) =
      (1 : s.complex.Matrices s.complex) q p := by
  rcases q with ⟨j, t⟩; rcases p with ⟨i, u⟩
  by_cases h : j = i
  · subst j
    simp [blockMatrix_e, Matrix.one_apply, stepComplexVertexColor]
  · simp [blockMatrix_e_ne _ h, h]

lemma vertexColor_one (q p : x.State) :
    blockMatrix (cubeFrame x) (cubeFrame x) q.1 p.1 (CategoryTheory.TwistedComplex.unit _ _)
      (vertexColor x q) (vertexColor x p) =
      (1 : WordMaps x x) q p := by rw [← evalMatrix_entry,evalMatrix_e]

lemma d_stepComplex (q p : (Word.cons s x).State) :
    let Q := headVertex s x q
    let P := headVertex s x p
    let Q' := tailVertex s x q
    let P' := tailVertex s x p
    (Word.cons s x).basedComplex.complex.d q p =
      s.complex.d Q P * (1 : WordMaps x x) Q' P' +
      Algebra.BigradedComplex.sign ℂ (ResolutionCube.shift s P.1) *
        ((1 : s.complex.Matrices s.complex) Q P * x.basedComplex.complex.d Q' P') := by
  intro Q P Q' P'
  change χ (0 * (ResolutionCube.shift s P.1).1) * _ + χ (1 * (ResolutionCube.shift s P.1).1) * _ = _
  rw [Int.zero_mul, χ_zero, one_mul, one_mul]; rfl

lemma differentialBlock_evalMatrix (x : Word A B) (q p : x.State) :
    differentialBlock (cubeFrame x) q.1 p.1 (vertexColor x q) (vertexColor x p) =
      x.basedComplex.complex.d q p := by
  induction x with
  | nil A =>
    exact congrArg (fun M => M (vertexColor (.nil A) q) (vertexColor (.nil A) p))
      (differentialBlock_through (degreeOfBoundary A) _ _)
  | cons s x ih =>
    rw [d_stepComplex]
    change differentialBlock (stackFrame (stepFrame s) (cubeFrame x))
      ((headVertex s x q).1, (tailVertex s x q).1) ((headVertex s x p).1, (tailVertex s x p).1)
      (splitVertexColor s x q) (splitVertexColor s x p) = _
    rw [differentialBlock_X, Matrix.add_apply, Matrix.smul_apply, stackMatrix_entry,
        stackMatrix_entry,
      (splitVertexColor_parts s x q).1, (splitVertexColor_parts s x q).2,
      (splitVertexColor_parts s x p).1, (splitVertexColor_parts s x p).2,
      stepComplex_differentialBlock, vertexColor_one, stepComplex_one, ih, smul_eq_mul]

lemma differentialBlock_row (x : Word A B) (j i) :
    GradedSum.row x.basedComplex.complex.d j i =
      reindexMatrix (resolutionWeb_shape x i) (resolutionWeb_shape x j)
        (differentialBlock (cubeFrame x) j i) :=
  Matrix.ext fun t p => (differentialBlock_evalMatrix x ⟨j, t⟩ ⟨i, p⟩).symm

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

open Lee Lee.Complexes
open TangleMovie TangleMovie.Equivariant

lemma evalMatrix_d {x y : Word A B} {f : cubeMaps x y} {g} (h : Homogeneous g f) :
    ResolutionCube.evalMatrix x y (∂₀ f) = y.basedComplex.complex.d *
      ResolutionCube.evalMatrix x y f -
      Algebra.BigradedComplex.sign ℂ g • (ResolutionCube.evalMatrix x y f *
          x.basedComplex.complex.d) := by
  apply row_ext
  intro j i
  have row_sub (a b : WordMaps x y) :
      GradedSum.row (a-b) j i = GradedSum.row a j i - GradedSum.row b j i := rfl
  rw [row_sub, GradedSum.row_smul, GradedSum.row_mul, GradedSum.row_mul, evalMatrix_row,
    blockMatrix_d _ _ _ _ h, map_sub, map_smul, map_sum, map_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl (fun k _ => ?_))
    (congrArg _ (Finset.sum_congr rfl (fun k _ => ?_)))
  · rw [differentialBlock_row, evalMatrix_row, ← reindexMatrix_mul]
  · rw [evalMatrix_row, differentialBlock_row, ← reindexMatrix_mul]

def normalizedMatrix (x y : Word A B) : cubeMaps x y →ₗ[ℂ] WordMaps x y :=
  (Equivariant.basisChange x y).symm.toLinearMap.comp (ResolutionCube.evalMatrix x y)

lemma evalMatrix_normalizedMatrix (x y : Word A B) (f : cubeMaps x y) :
    Equivariant.toOrdinary (normalizedMatrix x y f) = ResolutionCube.evalMatrix x y f :=
      toOrdinary_fromOrdinary _

lemma normalizedMatrix_plus (x y : Word A B) (f : cubeMaps x y) :
    normalizedMatrix x y f (positiveState y) (positiveState x) = ResolutionCube.evalMatrix x y f
      (positiveState y) (positiveState x) := by
  rw [← evalMatrix_normalizedMatrix, toOrdinary_apply, stateScale_positive, stateScale_positive,
      div_one, one_mul]

lemma normalizedMatrix_d {x y : Word A B} {f : cubeMaps x y} {g} (h : Homogeneous g f) :
    normalizedMatrix x y (∂₀ f) = Equivariant.diff g.1 (normalizedMatrix x y f) := by
  apply toOrdinary_injective
  rw [evalMatrix_normalizedMatrix, Equivariant.diff, toOrdinary_sub, toOrdinary_mul,
      toOrdinary_smul, toOrdinary_mul, evalMatrix_normalizedMatrix,
    toOrdinary_d, toOrdinary_d, evalMatrix_d h]
  rfl

def pivotEntry (x y : Word A B) : cubeMaps x y →ₗ[ℂ] ℂ where
  toFun f := normalizedMatrix x y f (positiveState y) (positiveState x)
  map_add' := by simp
  map_smul' := by simp

lemma pivotEntry_d {x y : Word A B} (f : cubeMaps x y) : pivotEntry x y (∂₀ f) = 0 := by
  induction f using (cubeMaps x y).cx.toGrading.induction with
  | A => simp only [map_add, *,add_zero]
  | H g f hf =>
    change normalizedMatrix _ _ _ _ _ = _
    rw [normalizedMatrix_d hf]
    simp [Equivariant.diff, Matrix.mul_apply, (isolated_allPlus x).1, (isolated_allPlus y).2]

def evaluation (A B) : ResolutionCube.MatrixModel orientedModel (fun x : Word A B => cube x) where
  toMatrix := normalizedMatrix
  bijOn_degree x y h q := by
    constructor
    · intro f hf; apply hasDegree_toOrdinary.mp
      rw [evalMatrix_normalizedMatrix]; exact evalMatrix_loc hf
    constructor
    · intro f hf g hg e
      apply ResolutionCube.evalMatrix_inj hf hg
      rw [← evalMatrix_normalizedMatrix, ← evalMatrix_normalizedMatrix, e]
    · intro M hM
      obtain ⟨f, hf, e⟩ := ResolutionCube.evalMatrix_surj (h, q) (hasDegree_toOrdinary.mpr hM)
      exact ⟨f, hf, toOrdinary_injective (by rw [evalMatrix_normalizedMatrix, e])⟩
  map_d _ _ _ _ _ hf := normalizedMatrix_d hf
  map_mul x y z f g := toOrdinary_injective (by
    rw [evalMatrix_normalizedMatrix, toOrdinary_mul, evalMatrix_normalizedMatrix,
        evalMatrix_normalizedMatrix]
    exact evalMatrix_mul g f)
  map_one x := toOrdinary_injective (by rw [evalMatrix_normalizedMatrix, toOrdinary_one]; exact evalMatrix_e x)
  specialize x y h q f hf := by
    rw [← hasDegree_toOrdinary, evalMatrix_normalizedMatrix]
    exact reduction_evalMatrix hf
  reduction_surjective x y := full_R (cubeFrame x) (cubeFrame y)
  pivot x y :=
    (cubeMaps x y).boundaries.liftQ ((pivotEntry x y).comp (cubeMaps x y).cycles.subtype) (by
      rintro ⟨a, ha⟩ ⟨b, rfl⟩
      exact pivotEntry_d b)
  pivot_cl _ _ _ _ := rfl

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b : BoundaryDegree} {u v u' v' : WebComplexes .formal a b}
  {A : LabeledFrame u} {A' : LabeledFrame u'} {F : ChainIso (WebComplexes .formal a b) u u'}
  {B : LabeledFrame v} {B' : LabeledFrame v'} {G : ChainIso (WebComplexes .formal a b) v v'}

structure LabelsAgree (A : LabeledFrame u) (A' : LabeledFrame u') (i : A.Index) (j : A'.Index)
    (s : (A.base i).BinaryColoring) (t : (A'.base j).BinaryColoring) : Prop where
  stepLabel : (A.stepLabel i).Perm (A'.stepLabel j)
  sign : StepLabel.sign (A.stepLabel i) (A'.stepLabel j) = 1
  leftColors : leftBoundary s = leftBoundary t
  code : (A.code i s).Perm (A'.code j t)

lemma RespectsFrame.both (h : RespectsFrame A A' F) (dn : A.names.Nodup)
    {i j s t} (p : LabelsAgree A A' i j s t) :
    ∃ e : WebIso (A.base i) (A'.base j), e.colorEquiv s = t ∧
      F.val ⊚₀ A.decomposition.incl i = A'.decomposition.incl j ⊚₀ (label _ e).val ∧
      A'.decomposition.proj j ⊚₀ F.val = (label _ e).val ⊚₀ A.decomposition.proj i := by
  obtain ⟨e, tv, leg⟩ := h.mapsTerm dn p.stepLabel
  rw [p.sign, one_smul] at leg
  refine ⟨e, A'.colors_injective_perm _ ((e.leftBoundary s).trans p.leftColors)
      ((tv.match_code s).symm.trans p.code)
    (h.names.nodup_iff.mp dn), leg, ?_⟩
  apply A.decomposition.incl_ext
  intro k
  rw [assoc, assoc]
  by_cases g : i = k
  · subst k; rw [leg, ← assoc, A'.decomposition.proj_incl_self, left, A.decomposition.proj_incl_self, right]
  · obtain ⟨f, _, go⟩ := h.transport dn
    have t : j ≠ f k := fun e =>
      g (A.eq_of_perm (p.stepLabel.trans (e.symm ▸ (go k).stepLabel.symm)) dn)
    obtain ⟨_, _, l⟩ := go k
    rw [l, map_smul, ← assoc, A'.decomposition.proj_incl_ne t, zero_mul, smul_zero,
        A.decomposition.proj_incl_ne g, map_zero]

lemma RespectsFrame.eval_blockMatrix (h : RespectsFrame A A' F) (k : RespectsFrame B B' G)
    (dn : A.names.Nodup) (dn' : B.names.Nodup)
    {i i' s s' j j' t t'} (p : LabelsAgree A A' i i' s s') (q : LabelsAgree B B' j j' t t')
    (f : (WebComplexes .formal a b).homComplex u v) :
    blockMatrix A'.decomposition B'.decomposition j' i' (change F G f) t' s' =
      blockMatrix A.decomposition B.decomposition j i f t s := by
  obtain ⟨e, rfl, leg, _⟩ := h.both dn p
  obtain ⟨d, rfl, _, back⟩ := k.both dn' q
  symm
  refine blockMatrix_square _ _ _ _ _ _ _ _ _ _ leg back ?_ _ _
  change _ = (_ ⊚₀ _ ⊚₀ F.inv) ⊚₀ _
  rw [assoc, assoc, ChainIso.inv_val, right]

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
