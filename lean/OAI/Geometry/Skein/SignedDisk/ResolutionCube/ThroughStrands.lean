import OAI.Geometry.Skein.SignedDisk.ResolutionCube.Coherence
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.SingleCrossing

/-!
Adding through strands extends the oriented coloring and the differential of an elementary crossing.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Word)
open TangleMovie

structure BoundaryModel where
  degree : OrientedBoundary → BoundaryDegree
  fit : ∀ {A C L : OrientedBoundary}, SignedDisk.boundaryList A ++ SignedDisk.boundaryList C = SignedDisk.boundaryList L → degree L = degree A + degree C

abbrev rowModel : BoundaryModel where
  degree A := boundaryDegree (SignedDisk.boundaryList A)
  fit h := by rw [← h, boundaryDegree_add]

abbrev orientedModel : BoundaryModel where
  degree := degreeOfBoundary
  fit h := by rw [← boundaryDegree_row,← h,boundaryDegree_add,boundaryDegree_row,boundaryDegree_row]

lemma rowModel_orientedModel : ResolutionCube.rowModel = orientedModel := by
  suffices (fun A => boundaryDegree (SignedDisk.boundaryList A)) = degreeOfBoundary by
    unfold ResolutionCube.rowModel orientedModel
    congr
  exact funext boundaryDegree_row

abbrev BoundaryModel.complexes (P : BoundaryModel) (A B : OrientedBoundary) :=
  WebComplexes .formal (P.degree A) (P.degree B)

-- Recognition with sites replacing row gauges.
structure MatrixModel (P : BoundaryModel) {a b : OrientedBoundary}
    (val : Word a b → P.complexes a b) where
  toMatrix : ∀ x y, (P.complexes a b).homComplex (val x) (val y) →ₗ[ℂ] Equivariant.WordMaps x y
  bijOn_degree : ∀ x y h q, Set.BijOn (toMatrix x y)
    (((P.complexes a b).homComplex (val x) (val y)).G ⟨h,q⟩) {f | Equivariant.HasDegree h q f}
  map_d : ∀ x y h q, let C := (P.complexes a b).homComplex (val x) (val y)
    ∀ f ∈ C.G ⟨h, q⟩, toMatrix x y (C.d f) = Equivariant.diff h (toMatrix x y f)
  map_mul : ∀ x y z f g, toMatrix x z (((P.complexes a b).underlying.compPair _ (val y) _).e g f)
    = toMatrix y z g * toMatrix x y f
  map_one : ∀ x, toMatrix x x ((P.complexes a b).underlying.id _) = 1

  /-- Specialize by quotient *before* taking cohomology. -/
  specialize : ∀ x y h q f, f ∈ ((P.complexes a b).homComplex (val x) (val y)).G ⟨h, q⟩ →
    (reductionFunctor.map (val x) (val y) f = 0 ↔ Equivariant.HasDegree h (q-4) (toMatrix x y f))
  reduction_surjective : ∀ x y, Function.Surjective (reductionFunctor.map (val x) (val y))

  pivot : ∀ x y, (P.complexes a b).cohomology (val x) (val y) →ₗ[ℂ] ℂ
  pivot_cl : ∀ x y f hf, pivot x y (((P.complexes a b).homComplex _ _).cl f hf)
    = toMatrix x y f (Equivariant.positiveState y) (Equivariant.positiveState x)

structure CubeStructure (P : BoundaryModel) where
  cube : ∀ {A B}, Word A B → P.complexes A B
  read : ∀ {A B}, ResolutionCube.MatrixModel P (@cube A B)

  unitIso : ∀ A, ChainIso (P.complexes A A) (unitComplex .formal (P.degree A)) (cube (.nil A))
  stackIso : ∀ {A B C} (x : Word A B) (y : Word B C),
    ChainIso (P.complexes A C) (ResolutionCube.stack (cube x) (cube y)) (cube (x.cat y))
  shuffleIso : ∀ {A B C D L R} {x : Word A B} {y : Word C D} {z : Word L R} {b}
    (s : Shuffle x y z b),
    ChainIso (P.complexes L R) (juxtapose (P.fit s.merge.left) (P.fit s.merge.right)
      (cube x) (cube y)) (cube z)

  labeling : ∀ {A B} (x : Word A B), List ℕ → LabeledFrame (cube x)
  names : ∀ {A B} (x : Word A B) (p : List ℕ),
    p.length = width x → (labeling x p).names = p
  respectsFrame_nil : ∀ A, RespectsFrame (LabeledFrame.through .formal (P.degree A)) (labeling (.nil A) []) (unitIso A)
  respectsFrame_cat : ∀ {A B C} (x : Word A B) (y : Word B C) {p q : List ℕ},
    p.length = width x → q.length = width y →
    RespectsFrame ((labeling x p).stack (labeling y q)) (labeling (x.cat y) (p ++ q)) (stackIso x y)

  respectsFrame_shuffleLayout : ∀ {A B C D L R} {x : Word A B} {y : Word C D} {z : Word L R} {b}
    (s : Shuffle x y z b) {p q r}, Select b p q r →
    RespectsFrame ((labeling x p).side (labeling y q) (P.fit s.merge.left) (P.fit s.merge.right))
      (labeling z r) (shuffleIso s)

  paste : ∀ {A B C} (x u : Word A B) (y v : Word B C) h q f g,
    Homogeneous (h, q) g →
    read.toMatrix _ _ (change (stackIso x y) (stackIso u v) (map (stackFunctor _) (f ⊗₀ g))) =
      Equivariant.gradedTensor h (read.toMatrix x u f) (read.toMatrix y v g)

  plus_cat : ∀ {A B C} (x u : Word A B) (y v : Word B C) f g,
    read.toMatrix _ _ (change (stackIso x y) (stackIso u v) (map (stackFunctor _) (f ⊗₀ g)))
      (Equivariant.positiveState _) (Equivariant.positiveState _) =
    read.toMatrix x u f (Equivariant.positiveState _) (Equivariant.positiveState _) *
      read.toMatrix y v g (Equivariant.positiveState _) (Equivariant.positiveState _)

  plus_shuffleLayout : ∀ {A B C D L R} {x u : Word A B} {y v : Word C D} {z w : Word L R} {b b'}
    (s : Shuffle x y z b) (s' : Shuffle u v w b') f g,
    read.toMatrix z w (change (shuffleIso s) (shuffleIso s')
      (map (sideFunctor (P.fit s.merge.left) (P.fit s.merge.right) _) (f ⊗₀ g)))
      (Equivariant.positiveState _) (Equivariant.positiveState _) =
    read.toMatrix x u f (Equivariant.positiveState _) (Equivariant.positiveState _) *
      read.toMatrix y v g (Equivariant.positiveState _) (Equivariant.positiveState _)

variable {A B : OrientedBoundary}

def CubeStructure.dictionary (D : CubeStructure ResolutionCube.rowModel) :
    WordModel webSectors where
  cube := D.cube
  read := {
    matrix := D.read.toMatrix
    chart := D.read.bijOn_degree
    diff := D.read.map_d
    mul := D.read.map_mul
    one := D.read.map_one
    ker_reduce := D.read.specialize
    surj := D.read.reduction_surjective
    positiveEntry := D.read.pivot
    positiveEntry_cl := D.read.pivot_cl
  }
  nil := D.unitIso
  cat := D.stackIso
  paste := D.paste

variable {C D L R : OrientedBoundary}

private def sideRow {a b c d l r : BoundaryList} (hl : a ++ c = l) (hr : b ++ d = r)
    (F : Sector) :
    (F.cell a b).tensorProduct (F.cell c d) ⥤₀ F.cell l r := by
  rw [← hl, ← hr]; exact F.beside ..

private lemma sideRow_eq {a b c d l r : BoundaryList} (hl : a ++ c = l) (hr : b ++ d = r) :
    sideRow hl hr webSectors.formal.toSector =
      sideFunctor (show boundaryDegree l = boundaryDegree a +
          boundaryDegree c from hl ▸ boundaryDegree_add a c)
        (show boundaryDegree r = boundaryDegree b + boundaryDegree d from hr ▸ boundaryDegree_add b
            d) .formal := by
  subst hl hr; rfl

/-- The merge-side functor is precisely the hall operation. -/
lemma side_eq (m : Merge A B C D L R) :
    m.side webSectors.formal.toSector =
      sideFunctor (ResolutionCube.rowModel.fit m.left)
        (ResolutionCube.rowModel.fit m.right) .formal :=
  sideRow_eq m.left m.right

/-- Pull an isomorphism back along equality of source functors. -/
def reSource {S T : Morita.BundledCategory} {F G : S ⥤₀ T} (e : F = G) {x : S} {y : T}
    (p : T.Iso (G.obj x) y) : T.Iso (F.obj x) y := e.symm ▸ p

def CubeStructure.shuffleCoherence (D : CubeStructure ResolutionCube.rowModel) :
    ShuffleIso D.dictionary where
  iso s := reSource (side_eq s.merge) (D.shuffleIso s).iso

variable {P : BoundaryModel}

abbrev CubeStructure.cubeHom (H : CubeStructure P) (x y : Word A B) :=
  (P.complexes A B).cohomology (H.cube x) (H.cube y)

def CubeStructure.byX (H : CubeStructure P)
    {x u : Word A B} {y v : Word B C} (f : H.cubeHom x u) (g : H.cubeHom y v) :
    H.cubeHom (x.cat y) (u.cat v) :=
  (H.stackIso u v).iso.val ⋄ Morita.BundledCategory.StrictFunctor.mapCohomology₂
    (stackFunctor _) f g ⋄ (H.stackIso x y).iso.inv

def CubeStructure.byY (H : CubeStructure P)
    {x u : Word A B} {y v : Word C D} {z w : Word L R} {b b'}
    (s : Shuffle x y z b) (s' : Shuffle u v w b')
    (f : H.cubeHom x u) (g : H.cubeHom y v) : H.cubeHom z w :=
  (H.shuffleIso s').iso.val ⋄
    Morita.BundledCategory.StrictFunctor.mapCohomology₂ (sideFunctor (P.fit s.merge.left)
        (P.fit s.merge.right) _) f g ⋄
    (H.shuffleIso s).iso.inv

lemma reSource_change {S T U : Morita.BundledCategory} {F G : S.tensorProduct T ⥤₀ U} (e : F = G)
    {x x' : S} {y y' : T} {z z' : U}
    (p : U.Iso (G.obj (x, y)) z) (q : U.Iso (G.obj (x', y')) z')
    (f : S.cohomology x x') (g : T.cohomology y y') :

    (reSource e q).val ⋄ Morita.BundledCategory.StrictFunctor.mapCohomology₂ F f g ⋄ (reSource e p).inv =
      q.val ⋄ Morita.BundledCategory.StrictFunctor.mapCohomology₂ G f g ⋄ p.inv := by
  subst e; rfl

lemma CubeStructure.sideLayoutIso_eq (H : CubeStructure ResolutionCube.rowModel)
    {x u : Word A B} {y v : Word C D} {z w : Word L R} {b b'}
    (s : Shuffle x y z b) (s' : Shuffle u v w b')
    (f : H.cubeHom x u) (g : H.cubeHom y v) :
    H.shuffleCoherence.sideLayoutIso s s' f g = H.byY s s' f g :=
  reSource_change (side_eq s.merge) (H.shuffleIso s).iso (H.shuffleIso s').iso f g

lemma CubeStructure.stackLayoutIso_eq (H : CubeStructure ResolutionCube.rowModel)
    {x u : Word A B} {y v : Word B C} (f : H.cubeHom x u) (g : H.cubeHom y v) :
    stackLayoutIso H.dictionary f g = H.byX f g := rfl

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

structure OrientedColoring (x : Web (degreeOfBoundary A) (degreeOfBoundary B)) where
  webColoring : x.BinaryColoring
  leftColors : leftBoundary webColoring = orientedBoundaryColors A
  rightColors : rightBoundary webColoring = orientedBoundaryColors B
  oriented : Oriented webColoring

abbrev OrientedColoring.step (s : Step A B) : OrientedColoring (face s (orientedVertex s)) :=
  ⟨orientedStepColor s, leftColors_orientedStepColor s, rightColors_orientedStepColor s,
      oriented_orientedStepColor s⟩

lemma OrientedColoring.phaseProfile {x y : Web (degreeOfBoundary A) (degreeOfBoundary B)}
    (b : OrientedColoring x) (c : OrientedColoring y)
    (e : WebIso x y) (h : CircleFree y) : x.phaseProfile = y.phaseProfile := by
  have : e.colorEquiv b.webColoring = c.webColoring := by
    apply h
    rw [WebSector.aligned_iff, e.leftBoundary, e.rightBoundary, b.leftColors, c.leftColors,
        b.rightColors, c.rightColors]
    exact ⟨rfl, rfl⟩
  exact e.phaseProfile_eq b.oriented (by rw [this]; exact c.oriented)

def OrientedColoring.through (A : OrientedBoundary) :
    OrientedColoring (through (degreeOfBoundary A)) where
  webColoring := throughColors (degreeOfBoundary A) _ (orientedColoring_length A)
  leftColors := leftBoundary_throughColors ..
  rightColors := (through_RightBoundary _).trans (leftBoundary_throughColors ..)
  oriented := oriented_through (consistent_degreeOfBoundary A (leftBoundary_throughColors ..))

abbrev fit {L : OrientedBoundary} (l : SignedDisk.boundaryList A ++ SignedDisk.boundaryList C =
      SignedDisk.boundaryList L) :
    degreeOfBoundary L = degreeOfBoundary A + degreeOfBoundary C :=
  orientedModel.fit l

abbrev OrientedColoring.side {x : Web (degreeOfBoundary A) (degreeOfBoundary B)}
    {y : Web (degreeOfBoundary C) (degreeOfBoundary D)}
    (b : OrientedColoring x) (c : OrientedColoring y) (l : SignedDisk.boundaryList A ++
        SignedDisk.boundaryList C = SignedDisk.boundaryList L)
      (r : SignedDisk.boundaryList B ++ SignedDisk.boundaryList D = SignedDisk.boundaryList M) :
    OrientedColoring (x.side y (fit l) (fit r)) where
  webColoring := pairColors (fit l) (fit r) b.webColoring (toggle (degreeOfBoundary A).charge c.webColoring)
  leftColors := by rw [leftBoundary_side,lo_pairColors,hi_pairColors,toggle,leftBoundary_colorMap,b.leftColors,c.leftColors,orientedColoring_append l]
  rightColors := by rw [rightBoundary_side,lo_pairColors,hi_pairColors,toggle,rightBoundary_colorMap,b.rightColors,c.rightColors,orientedColoring_append r,x.balanced]
  oriented := oriented_side (by rw [lo_pairColors]; exact b.oriented)
    (by rw [hi_pairColors, toggle_invol]; exact c.oriented)

variable {s : Step A B} {t : Step L M}

structure LowerEmbedding (s : Step A B) (C : OrientedBoundary) (t : Step L M) : Prop where
  left_eq : SignedDisk.boundaryList A ++ SignedDisk.boundaryList C = SignedDisk.boundaryList L
  right_eq : SignedDisk.boundaryList B ++ SignedDisk.boundaryList C = SignedDisk.boundaryList M
  kind_eq : kind t = kind s
  offset_eq : offset t = offset s

structure UpperEmbedding (C : OrientedBoundary) (s : Step A B) (t : Step L M) : Prop where
  left_eq : SignedDisk.boundaryList C ++ SignedDisk.boundaryList A = SignedDisk.boundaryList L
  right_eq : SignedDisk.boundaryList C ++ SignedDisk.boundaryList B = SignedDisk.boundaryList M
  kind_eq : kind t = kind s
  offset_eq : offset t = C.n + offset s

lemma LowerEmbedding.m (h : LowerEmbedding s C t) : matchBit t = matchBit s :=
  match_lo h.kind_eq h.offset_eq h.left_eq

lemma UpperEmbedding.m (h : UpperEmbedding C s t) : matchBit t = matchBit s :=
  match_hi h.kind_eq h.offset_eq h.left_eq

/-- Step markings. -/
abbrev labeledFrameStep (s : Step A B) (k : ℕ) : LabeledFrame (stepComplex s) where
  Index := ResolutionCube.Resolution s
  base := face s
  shift := ResolutionCube.shift s
  decomposition := stepFrame s
  names := [k]
  stepLabel i := [⟨k, ResolutionCube.shift s i, (LabeledFrame.number (bit s i))⟩]
  code i p := [(k, LabeledFrame.number (localBit (offset s) (smoothingType s i) (rightBoundary p)))]
  order _ := rfl
  trace _ _ := rfl
  weight_eq_shift _ := by simp [StepLabel.weight]
  unique := by intro i j e; simp at e; exact bit_unique s e.2
  colors_injective i _ _ w e := (hasSmoothingType_face s i).colors_injective w (by simpa using e)

lemma stepLabel_bit (k : kind t = kind s) (m : matchBit t = matchBit s) (n i) :
    (labeledFrameStep s n).stepLabel i = (labeledFrameStep t n).stepLabel (bitEq k i) := by
  simp only [shift_bit k m, bit_eq]

lemma stepLabel_orientedVertex (k : kind t = kind s) (m : matchBit t = matchBit s) (n) :
    (labeledFrameStep s n).stepLabel (orientedVertex s) = (labeledFrameStep t n).stepLabel
      (orientedVertex t) := by
  rw [stepLabel_bit k m, bit_orientedVertex k m]

lemma smoothingType_orientedVertex (k : kind t = kind s) (m : matchBit t = matchBit s) :
    smoothingType t (orientedVertex t) = smoothingType s (orientedVertex s) := by rw [← bit_orientedVertex k m,smoothingType_bit]

lemma code_step (s : Step A B) (n i p) :
    (labeledFrameStep s n).code i p =
      [(n, LabeledFrame.number (localBit (offset s) (smoothingType s i) (rightBoundary p)))] := rfl

lemma LowerEmbedding.orientedVertex_code (h : LowerEmbedding s C t) (n) :
    (labeledFrameStep s n).code (orientedVertex s) (orientedStepColor s) =
      (labeledFrameStep t n).code (orientedVertex t) (orientedStepColor t) := by
  rw [code_step, code_step, h.offset_eq, smoothingType_orientedVertex h.kind_eq h.m,
      rightColors_orientedStepColor t, orientedColoring_append h.right_eq,
    ← rightColors_orientedStepColor s, ((hasSmoothingType_face ..).fits (orientedStepColor s)).resolution_lo]

lemma UpperEmbedding.orientedVertex_code (h : UpperEmbedding C s t) (n) :
    (labeledFrameStep s n).code (orientedVertex s) (toggle (degreeOfBoundary C).charge
        (orientedStepColor s)) =
      (labeledFrameStep t n).code (orientedVertex t) (orientedStepColor t) := by
  rw [code_step, code_step, h.offset_eq, smoothingType_orientedVertex h.kind_eq h.m, toggle,
      rightBoundary_colorMap, rightColors_orientedStepColor, rightColors_orientedStepColor,
    orientedColoring_append h.right_eq, ← orientedColoring_length C, resolution_hi]

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

/-! Extend an elementary step to larger boundary by adding through strands. -/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee.Diagram (OrientedBoundary Step Word)
open TangleMovie

attribute [local implicit_reducible] degreeOfBoundary

variable {A B C D L M N : OrientedBoundary}

variable {s : Step A B} {t : Step L M}

lemma differentialBlock_through (a : BoundaryDegree) (j i) :
    differentialBlock (unitFrame .formal a) j i = 0 := differentialBlock_singletonFrame (through a) j i

lemma saddleEntry_left (s : Step A B) (j i : ResolutionCube.Resolution s)
    (p : (face s i).BinaryColoring) (q : (face s j).BinaryColoring)
    {c : BoundaryDegree} (p' q' : (through c).BinaryColoring) :
    differentialBlock (stepFrame s) j i q p * (1 : (through c).Matrix (through c)) q' p' =
      saddleEntry (offset s) (bit s i) (bit s j)
        (leftBoundary p ++ leftBoundary p') (rightBoundary p ++ rightBoundary p')
          (leftBoundary q ++ leftBoundary q') (rightBoundary q ++ rightBoundary q') := by
  rw [differentialBlock_saddleEntry, Matrix.one_apply]
  split
  · next h =>
      subst h
      rw [mul_one, saddleEntry, saddleEntry]
      simp only [List.append_cancel_right_eq]
      split
      · next h =>
          rw [List.getElem?_append_left (by rw [leftBoundary_length]; exact bit_bound j h.2.1)]
      · rfl
  · next h =>
      rw [mul_zero, saddleEntry, ite_eq_right]
      intro e
      apply h
      exact through_ext (List.append_inj e.2.2.1
          (by rw [leftBoundary_length, leftBoundary_length])).2.symm

lemma saddleEntry_right (s : Step A B) (j i : ResolutionCube.Resolution s)
    (p : (face s i).BinaryColoring) (q : (face s j).BinaryColoring)
    {c : BoundaryDegree} (p' q' : (through c).BinaryColoring) :
    (1 : (through c).Matrix (through c)) q' p' * differentialBlock (stepFrame s) j i q p =
      saddleEntry (c.size + offset s) (bit s i) (bit s j)
        (leftBoundary p' ++ leftBoundary p) (rightBoundary p' ++ rightBoundary p)
          (leftBoundary q' ++ leftBoundary q) (rightBoundary q' ++ rightBoundary q) := by
  rw [differentialBlock_saddleEntry, Matrix.one_apply]
  split
  · next h =>
      subst q'
      simp [saddleEntry, ← leftBoundary_length p', getElem?_append]
  · next h =>
      rw [mul_comm (0 : ℂ), mul_zero, saddleEntry, ite_eq_right]
      intro e
      exact h (through_ext (List.append_inj e.2.2.1
            (by rw [leftBoundary_length, leftBoundary_length])).1.symm)

namespace LowerEmbedding
variable (h : LowerEmbedding s C t)

abbrev base (i) := (face s i).side (through (degreeOfBoundary C)) (fit h.left_eq) (fit h.right_eq)

def move (i) : WebIso (h.base i) (face t (bitEq h.kind_eq i)) :=
  circleFreeWebIso ((thin_face s i).side (through_circleFree _) _ _) (thin_face ..)
    ((hasSmoothingType_face _ _).runs (by
      intro p
      rw [leftBoundary_side, rightBoundary_side, through_RightBoundary, h.offset_eq,
          smoothingType_bit]
      exact ((hasSmoothingType_face ..).fits _).lo _))

def route : FrameIso
    (sideFrame (fit h.left_eq) (fit h.right_eq) (stepFrame s) (unitFrame .formal
          (degreeOfBoundary C)))
    (stepFrame t) where
  reindex := (Equiv.prodPUnit _).trans (bitEq h.kind_eq)
  degree_eq j := (add_zero _).trans (shift_bit h.kind_eq h.m j.1).symm
  webIso j := h.move j.1
  differential_eq := by
    rintro ⟨j, ⟨⟩⟩ ⟨i, ⟨⟩⟩ q p
    change _ = differentialBlock _ (bitEq h.kind_eq j) (bitEq h.kind_eq i) ((h.move j).colorEquiv q)
      ((h.move i).colorEquiv p)
    rw [differentialBlock_Y, differentialBlock_through, map_zero, smul_zero, add_zero,
        blockMatrix_e, sideMatrix_entry, phaseFactor_one,
      Units.val_one, one_mul, saddleEntry_left,
      differentialBlock_saddleEntry, bit_eq, bit_eq, h.offset_eq,
      WebIso.leftBoundary, WebIso.rightBoundary, WebIso.leftBoundary, WebIso.rightBoundary, leftBoundary_side, rightBoundary_side, leftBoundary_side, rightBoundary_side]

lemma phaseProfile (i) : (h.base i).phaseProfile = (face t (bitEq h.kind_eq i)).phaseProfile := by
  obtain ⟨e⟩ : Nonempty (WebIso (h.base (orientedVertex s)) (face t (orientedVertex t))) := by
    rw [← bit_orientedVertex h.kind_eq h.m]
    exact ⟨h.move _⟩
  have tic :=
    ((OrientedColoring.step s).side (OrientedColoring.through C) h.left_eq h.right_eq).phaseProfile
    (OrientedColoring.step t) e (thin_face ..)
  rw [phaseProfile_side, phaseProfile_through, PhaseProfile.one_lift, mul_one] at tic ⊢
  rw [face_phaseProfile s i, face_phaseProfile t (bitEq h.kind_eq i), tic, shift_bit h.kind_eq h.m,
    ← shift_bit h.kind_eq h.m (orientedVertex s), bit_orientedVertex h.kind_eq h.m]

abbrev lay := h.route.layout

lemma sealed (n) :
    RespectsFrame ((labeledFrameStep s n).side (LabeledFrame.through .formal (degreeOfBoundary C))
        (fit h.left_eq) (fit h.right_eq))
      (labeledFrameStep t n) h.lay := by
  refine ⟨List.Perm.refl _, fun _ => ⟨h.route.reindex, h.route.reindex.surjective, ?_⟩⟩
  rintro ⟨i, ⟨⟩⟩
  refine ⟨h.move i, ⟨List.Perm.of_eq (stepLabel_bit h.kind_eq h.m n i), h.phaseProfile i, ?_⟩, ?_⟩
  · intro p
    change ((labeledFrameStep s n).code i (lo p)).Perm
      ((labeledFrameStep t n).code (bitEq h.kind_eq i) ((h.move i).colorEquiv p))
    rw [code_step, code_step, h.offset_eq, smoothingType_bit, WebIso.rightBoundary,
        rightBoundary_side,
      ((hasSmoothingType_face ..).fits (lo p)).resolution_lo]
  · change _ = StepLabel.sign ((labeledFrameStep s n).stepLabel i) ((labeledFrameStep t n).stepLabel
        (bitEq h.kind_eq i)) • _
    rw [stepLabel_bit h.kind_eq h.m, StepLabel.sign_self, one_smul]
    exact h.route.leg _

end LowerEmbedding

namespace UpperEmbedding
variable (h : UpperEmbedding C s t)

abbrev base (i) := (through (degreeOfBoundary C)).side (face s i) (fit h.left_eq) (fit h.right_eq)

def move (i) : WebIso (h.base i) (face t (bitEq h.kind_eq i)) :=
  circleFreeWebIso ((through_circleFree _).side (thin_face s i) _ _) (thin_face ..)
    ((hasSmoothingType_face _ _).runs (by
      intro p
      rw [leftBoundary_side, rightBoundary_side, through_RightBoundary, h.offset_eq,
          smoothingType_bit,
        show C.n = (leftBoundary (lo p)).length from (leftBoundary_length (lo p)).symm]
      exact ((hasSmoothingType_face ..).fits _).hi _))

def route : FrameIso
    (sideFrame (fit h.left_eq) (fit h.right_eq) (unitFrame .formal (degreeOfBoundary C))
        (stepFrame s))
    (stepFrame t) where
  reindex := (Equiv.punitProd _).trans (bitEq h.kind_eq)
  degree_eq j := (zero_add _).trans (shift_bit h.kind_eq h.m j.2).symm
  webIso j := h.move j.2
  differential_eq := by
    rintro ⟨⟨⟩, j⟩ ⟨⟨⟩, i⟩ q p
    change _ = differentialBlock _ (bitEq h.kind_eq j) (bitEq h.kind_eq i) ((h.move j).colorEquiv q)
      ((h.move i).colorEquiv p)
    rw [differentialBlock_Y, differentialBlock_through, map_zero, LinearMap.zero_apply, zero_add,
        Algebra.BigradedComplex.sign_zero, one_smul,
      blockMatrix_e, sideMatrix_entry, phaseFactor_face,
      Units.val_one, one_mul, saddleEntry_right,
      differentialBlock_saddleEntry, bit_eq, bit_eq, h.offset_eq,
      WebIso.leftBoundary, WebIso.rightBoundary, WebIso.leftBoundary, WebIso.rightBoundary, leftBoundary_side, rightBoundary_side, leftBoundary_side, rightBoundary_side]
    rfl

lemma phaseProfile (i) : (h.base i).phaseProfile = (face t (bitEq h.kind_eq i)).phaseProfile := by
  obtain ⟨e⟩ : Nonempty (WebIso (h.base (orientedVertex s)) (face t (orientedVertex t))) := by
    rw [← bit_orientedVertex h.kind_eq h.m]
    exact ⟨h.move _⟩
  have tic :=
    ((OrientedColoring.through C).side (OrientedColoring.step s) h.left_eq h.right_eq).phaseProfile
    (OrientedColoring.step t) e (thin_face ..)
  rw [phaseProfile_side, phaseProfile_through, one_mul] at tic ⊢
  rw [face_phaseProfile s i, face_phaseProfile t (bitEq h.kind_eq i), PhaseProfile.mul_lift,
      shiftProfile_lift, tic, shift_bit h.kind_eq h.m,
    ← shift_bit h.kind_eq h.m (orientedVertex s), bit_orientedVertex h.kind_eq h.m]

abbrev lay := h.route.layout

lemma sealed (n) :
    RespectsFrame ((LabeledFrame.through .formal (degreeOfBoundary C)).side (labeledFrameStep s n)
        (fit h.left_eq) (fit h.right_eq))
      (labeledFrameStep t n) h.lay := by
  refine ⟨List.Perm.refl _, fun _ => ⟨h.route.reindex, h.route.reindex.surjective, ?_⟩⟩
  rintro ⟨⟨⟩, i⟩
  refine ⟨h.move i, ⟨List.Perm.of_eq (stepLabel_bit h.kind_eq h.m n i), h.phaseProfile i, ?_⟩, ?_⟩
  · intro p
    change ((labeledFrameStep s n).code i (hi p)).Perm
      ((labeledFrameStep t n).code (bitEq h.kind_eq i) ((h.move i).colorEquiv p))
    rw [code_step, code_step, h.offset_eq, smoothingType_bit, WebIso.rightBoundary,
        rightBoundary_side,
      show C.n = (rightBoundary (lo p)).length from (rightBoundary_length (lo p)).symm, resolution_hi]
  · change _ = StepLabel.sign ((labeledFrameStep s n).stepLabel i) ((labeledFrameStep t n).stepLabel
        (bitEq h.kind_eq i)) • _
    rw [stepLabel_bit h.kind_eq h.m, StepLabel.sign_self, one_smul]
    exact h.route.leg _

end UpperEmbedding

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
