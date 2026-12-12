import OAI.Geometry.Skein.SignedDisk.ResolutionCube.BlockMatrices
import OAI.Geometry.Skein.SignedDisk.WebSector.Orientation

/-!
A crossing gives a two-term complex whose differential is the saddle map between its smoothings.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee Lee.Complexes OAI.CategoryTheory.BigradedDG.BarData Lee.Tangle Lee.Tangle.Boundary
  Lee.BasedTangle Lee.Diagram
open TangleMovie

variable {A B C D L M R : OrientedBoundary}

def orientedBoundaryColors (A : OrientedBoundary) := List.ofFn (orient A.n A.directions)

def direction (A : OrientedBoundary) := List.ofFn A.directions

lemma direction_length (A : OrientedBoundary) : (ResolutionCube.direction A).length = A.n :=
  List.length_ofFn

lemma row_direction (A : OrientedBoundary) :
    SignedDisk.boundaryList A = (ResolutionCube.direction A).map SignedPoint.single := by
  rw [ResolutionCube.direction, List.map_ofFn]; rfl

lemma direction_append (e : SignedDisk.boundaryList A ++ SignedDisk.boundaryList B =
      SignedDisk.boundaryList C) :
    ResolutionCube.direction C = ResolutionCube.direction A ++ ResolutionCube.direction B := by
  rw [row_direction, row_direction, row_direction, ← List.map_append] at e
  exact List.map_injective_iff.mpr (fun _ _ => SignedPoint.single.inj) e.symm

lemma orientedColoring_length (A : OrientedBoundary) : (orientedBoundaryColors A).length = A.n :=
  List.length_ofFn

lemma orientedColoring_getElem? (A : OrientedBoundary) (k : ℕ) :
    (orientedBoundaryColors A)[k]? = (ResolutionCube.direction A)[k]?.map (changeShade k) := by
  by_cases h : k < A.n
  · simp only [orientedBoundaryColors, ResolutionCube.direction, List.getElem?_ofFn, dite_eq_left h,
        Option.map_some]
    have : isEven k = checkerboard (⟨k, h⟩ : Fin A.n) := by
      rw [Bool.eq_iff_iff]; simp [isEven, checkerboard]; omega
    rw [changeShade, this]; rfl
  · simp only [orientedBoundaryColors, ResolutionCube.direction, List.getElem?_ofFn, dite_eq_right h,
        Option.map_none]

lemma orientedColoring_append (e : SignedDisk.boundaryList A ++ SignedDisk.boundaryList B =
      SignedDisk.boundaryList C) :
    orientedBoundaryColors C = orientedBoundaryColors A ++ (orientedBoundaryColors B).map
      (changeShade (degreeOfBoundary A).charge) := by
  apply List.ext_getElem?; intro k
  rw [orientedColoring_getElem?, direction_append e]
  by_cases h : k < A.n
  · rw [List.getElem?_append_left (by rwa [direction_length]),
      List.getElem?_append_left (by rwa [orientedColoring_length]),orientedColoring_getElem?]
  · rw [List.getElem?_append_right (by rw [direction_length]; omega),
      List.getElem?_append_right (by rw [orientedColoring_length]; omega),
      direction_length, orientedColoring_length, List.getElem?_map, orientedColoring_getElem?, Option.map_map,
      ← changeShade_add]
    unfold changeShade
    rw [show isEven k = isEven ((degreeOfBoundary A).charge + (↑(k-A.n) : ℤ)) by
      rw [Bool.eq_iff_iff]
      simp only [isEven, decide_eq_true_eq]
      have : (A.n : ℤ)%2 = (degreeOfBoundary A).charge%2 := (degreeOfBoundary A).parity
      omega]

lemma orientedVertex_LeftColors (s : Step A B) :
    leftBoundary (Equivariant.positiveStep s).2 = orientedBoundaryColors A := by
  exact congrArg List.ofFn
    ((Diagram.colorVector A.n).eq_symm_apply.mp s.basedComplex.left)

lemma orientedVertex_RightColors (s : Step A B) :
    rightBoundary (Equivariant.positiveStep s).2 = orientedBoundaryColors B :=
  congrArg List.ofFn ((Diagram.colorVector B.n).eq_symm_apply.mp s.basedComplex.right)

lemma step_height (s : Step A B) : (degreeOfBoundary A).charge = (degreeOfBoundary B).charge := by
  rw [← totalDirection_degreeOfBoundary A, ← totalDirection_degreeOfBoundary B, ← orientedBoundaryColors,
      ← orientedBoundaryColors, ← orientedVertex_LeftColors s, ← orientedVertex_RightColors s,
      totalDirection_leftBoundary]

abbrev Resolution (s : Step A B) := s.complex.gradedSum.Vertex

abbrev orientedVertex (s : Step A B) : ResolutionCube.Resolution s := (Equivariant.positiveStep s).1

abbrev shift (s : Step A B) (i : ResolutionCube.Resolution s) : Degree :=
  (s.complex.gradedSum.h i, s.complex.gradedSum.q i)

def bit : (s : Step A B) → ResolutionCube.Resolution s → Bool
  | .cup .. => fun _ => false
  | .cap .. => fun _ => false
  | .cross .. => id

abbrev matchBit (s : Step A B) := bit s (orientedVertex s)

lemma bit_unique (s : Step A B) : Function.Injective (bit s) := by
  cases s
  · intro i j; cases i; cases j; intro; rfl
  · intro i j; cases i; cases j; intro; rfl
  · exact fun _ _ h => h

lemma bit_exists (s : Step A B) (b) : (∃ i, bit s i = b) ↔
    b = false ∨ (kind s).isRight := by
  cases s
  · change (∃ _ : Unit, false = b) ↔ b = false ∨ false = true
    simp [eq_comm]
  · change (∃ _ : Unit, false = b) ↔ b = false ∨ false = true
    simp [eq_comm]
  · exact ⟨fun _ => .inr rfl, fun _ => ⟨b, rfl⟩⟩

variable {s : Step A B} {t : Step C D}

def bitEq (k : kind t = kind s) : ResolutionCube.Resolution s ≃ ResolutionCube.Resolution t :=
  (Equiv.ofInjective _ (bit_unique s)).trans
    ((Set.equivOfEq (by ext b; rw [Set.mem_range, Set.mem_range, bit_exists, bit_exists, k])).trans
      (Equiv.ofInjective _ (bit_unique t)).symm)

lemma bit_eq (k : kind t = kind s) (i) : bit t (bitEq k i) = bit s i :=
  congrArg Subtype.val ((Equiv.ofInjective _ (bit_unique t)).apply_symm_apply _)

def profile : Bool ⊕ Bool → Bool → Bool → Degree
  | .inl _, _, _ => 0
  | .inr _, b, i => (homologicalShift (if b then 1 else 0) i, quantumShift (if b then 1 else 0) i)

lemma shift_eq (s : Step A B) (i) :
    ResolutionCube.shift s i = profile (kind s) (matchBit s) (bit s i) := by
  cases s
  · rfl
  · rfl
  · rw [matchBit, orientedVertex, Equivariant.positiveStep, Equivariant.orientedVertex_cross]; rfl

lemma bit_bound (i : ResolutionCube.Resolution s) (h : bit s i = true) : offset s < A.n := by
  cases s with
  | cup => contradiction
  | cap => contradiction
  | cross g => exact g.top.isLt

private def orientedBit (l : List Bool) (k : ℕ) : Bool ⊕ Bool → Bool
  | .inl _ => false
  | .inr e => if l[k]? = l[k+1]? then e else !e

private lemma matchBit_eq_orientedBit (s : Step A B) :
    matchBit s = orientedBit (ResolutionCube.direction A) (offset s) (kind s) := by
  cases s with
  | cup | cap => rfl
  | cross i e a =>
    rw [matchBit, orientedVertex, Equivariant.positiveStep, Equivariant.orientedVertex_cross]
    change (if CrossingStates.Parallel i a then e else !e) =
      if (List.ofFn a)[i.top.val]? = (List.ofFn a)[i.bot.val]? then e else !e
    refine if_congr ?_ rfl rfl
    simp only [CrossingStates.Parallel, getElem?_ofFn, Option.some.injEq]

lemma match_lo (k : kind t = kind s) (o : offset t = offset s)
    (m : SignedDisk.boundaryList A ++ SignedDisk.boundaryList L = SignedDisk.boundaryList C) :
      matchBit t = matchBit s := by
  rw [matchBit_eq_orientedBit, matchBit_eq_orientedBit, k, o, direction_append m]
  cases s with
  | cup | cap => rfl
  | cross i =>
    rw [offset, kind, orientedBit, orientedBit]
    rw [List.getElem?_append_left (by rw [direction_length]; exact i.top.isLt),
      List.getElem?_append_left (by rw [direction_length]; exact i.bot.isLt)]

lemma match_hi (k : kind t = kind s) (o : offset t = L.n + offset s)
    (m : SignedDisk.boundaryList L ++ SignedDisk.boundaryList A = SignedDisk.boundaryList C) :
      matchBit t = matchBit s := by
  rw [matchBit_eq_orientedBit, matchBit_eq_orientedBit, k, o, direction_append m,
      ← direction_length]
  cases kind s
  · rfl
  · rw [orientedBit, orientedBit, add_assoc, getElem?_append, getElem?_append]

lemma bit_orientedVertex (k : kind t = kind s) (m : matchBit t = matchBit s) :
    bitEq k (orientedVertex s) = orientedVertex t :=
  bit_unique _ ((bit_eq ..).trans m.symm)

lemma shift_bit (k : kind t = kind s) (m : matchBit t = matchBit s) (i) :
    ResolutionCube.shift t (bitEq k i) = ResolutionCube.shift s i := by rw [shift_eq,shift_eq,m,bit_eq,k]

def pattern : Bool ⊕ Bool → Bool → SmoothingType
  | .inl true, _ => .cup
  | .inl false, _ => .cap
  | .inr e, i => if e = i then .straight else .bent

abbrev smoothingType (s : Step A B) (i : ResolutionCube.Resolution s) := pattern (kind s) (bit s i)

lemma hasSmoothingType_step (s : Step A B) (i) :
    HasSmoothingType (offset s) (smoothingType s i) (s.complex.gradedSum.resolution i) := by
  cases s with
  | cup => exact hasSmoothingType_arc _
  | cap => exact hasSmoothingType_cap _
  | cross g e =>
    cases e <;> cases i <;> first | exact straight_id .. | exact hasSmoothingType_bend g

lemma smoothingType_bit (k : kind t = kind s) (i) :
    smoothingType t (bitEq k i) = smoothingType s i := by rw [smoothingType,smoothingType,bit_eq,k]

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee Lee.Complexes OAI.CategoryTheory.BigradedDG.BarData Lee.Tangle Lee.Tangle.Boundary
  Lee.BasedTangle Lee.Diagram
open TangleMovie

variable {A B C D L M R : OrientedBoundary}

variable {m n r : ℕ} {X Y X' Y' : Diagram.Resolution m n}

def reindexColors (e : X = X') : X.State ≃ X'.State :=
  e ▸ Equiv.refl _

lemma reindexColors_LeftColors (e : X = X') (s) :
    leftBoundary (reindexColors e s) = leftBoundary s := by
  cases e; rfl

lemma reindexColors_RightColors (e : X = X') (s) :
    rightBoundary (reindexColors e s) = rightBoundary s := by
  cases e; rfl

lemma reindexColors_Out {Z Z' : Diagram.Resolution n r} (e : X = X') (d : Z = Z')
    (s : (X ◆ Z).State) :
    Boundary.components (reindexColors (congrArg₂ _ e d : X ◆ Z = X' ◆ Z') s) =
      (reindexColors e (Boundary.components s).1, reindexColors d (Boundary.components s).2) := by cases e; cases d; rfl

def reindexMatrix (e : X = X') (d : Y = Y') : X'.StateMatrix Y' →ₗ[ℂ] X.StateMatrix Y :=
  { toFun := fun M => Matrix.of fun t s => M (reindexColors d t) (reindexColors e s)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable (e : X = X') (d : Y = Y')

lemma reindexMatrix_entry (M : X'.StateMatrix Y') (t s) :
    reindexMatrix e d M t s = M (reindexColors d t) (reindexColors e s) := rfl

lemma reindexMatrix_one : reindexMatrix e e 1 = 1 := by cases e; rfl

lemma reindexMatrix_mul {Z Z' : Diagram.Resolution m n} (c : Z = Z')
    (N : Y'.StateMatrix Z') (M : X'.StateMatrix Y') :
    reindexMatrix e c (N * M) = reindexMatrix d c N * reindexMatrix e d M := by
  cases c; cases d; cases e; rfl

lemma reindexMatrix_bij : Function.Bijective (reindexMatrix e d) := by
  cases e; cases d; exact Function.bijective_id

def DegreeCompatible (g : Degree) (M : X.StateMatrix Y) :=
  (g.1 ≠ 0 → M = 0) ∧ Foam.IsPolynomialAt g.2 M

lemma reindexMatrix_admissible (g : Degree) (M : X'.StateMatrix Y') :
    DegreeCompatible g (reindexMatrix e d M) ↔ DegreeCompatible g M := by cases e; cases d; rfl

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee Lee.Complexes OAI.CategoryTheory.BigradedDG.BarData Lee.Tangle Lee.Tangle.Boundary
  Lee.BasedTangle Lee.Diagram
open TangleMovie

variable {A B C D L M R : OrientedBoundary}

def shiftProfile (q : ℤ) : PhaseProfile where
  atHeight h := imagUnit ^ (q*h)
  zero := by simp

lemma shiftProfile_zero : shiftProfile 0 = 1 :=
  PhaseProfile.ext (by funext h; simp [shiftProfile, PhaseProfile.one_at])

lemma shiftProfile_lift (q h) : (shiftProfile q).shiftBy h = shiftProfile q := by
  apply PhaseProfile.ext; funext k
  simp [PhaseProfile.lift_at, shiftProfile, mul_add, zpow_add]

lemma shiftProfile_phaseFactor (g : PhaseProfile) (b i j h : ℤ) :
    phaseFactor (g * shiftProfile (b-i)) (g * shiftProfile (b-j)) (i-j) h = 1 := by
  rw [phaseFactor, PhaseProfile.mul_at, PhaseProfile.mul_at, mul_div_mul_left_eq_div]
  change imagUnit ^ _ * (imagUnit ^ ((b-j)*h) / imagUnit ^ ((b-i)*h)) = 1
  rw [div_eq_mul_inv, ← zpow_sub, ← zpow_add, show -(i-j)*h + ((b-j)*h-(b-i)*h) =
      0 by ring, zpow_zero]

open Skein BoundaryWord

private lemma shape_bare (s : Step A B) (i : ResolutionCube.Resolution s) :
    ∃ u : BareWeb (degreeOfBoundary A) (degreeOfBoundary B), s.complex.gradedSum.resolution i =
      u.diagram := by
  cases s with
  | cup g => exact ⟨⟨.empty,(cupResolution g).strands⟩,rfl⟩
  | cap g => exact ⟨⟨.empty,(capResolution g).strands⟩,rfl⟩
  | @cross n g e =>
    change ∃ _, crossingResolution g e i = _
    unfold crossingResolution
    by_cases h : e = i
    · exact ⟨⟨.empty, (Diagram.identityResolution (n+2)).strands⟩, ite_eq_left h⟩
    · exact ⟨⟨.sum (.boundary n) (.sum .empty .empty), (turnback g).strands⟩, ite_eq_right h⟩

variable (s : Step A B)

private def base (i : ResolutionCube.Resolution s) :
    Web (degreeOfBoundary A) (degreeOfBoundary B) where
  toBareWeb := (shape_bare s i).choose
  balanced := step_height s
  planar := (shape_bare s i).choose_spec ▸ preservesProduct_step s i

private def initialColor : (base s (orientedVertex s)).BinaryColoring :=
  reindexColors (shape_bare s (orientedVertex s)).choose_spec (Equivariant.positiveStep s).2

def face (i : ResolutionCube.Resolution s) : Web (degreeOfBoundary A) (degreeOfBoundary B) :=
  (base s i).changePhase
    (orientationProfile (initialColor s) * shiftProfile
        ((ResolutionCube.shift s (orientedVertex s)).2 - (ResolutionCube.shift s i).2))

lemma face_shape (i) : s.complex.gradedSum.resolution i = (face s i).diagram :=
  (shape_bare s i).choose_spec

lemma hasSmoothingType_face (i) :
    HasSmoothingType (offset s) (smoothingType s i) (face s i).diagram := by
  rw [← face_shape]
  exact hasSmoothingType_step s i

lemma thin_face (i) : CircleFree (face s i) := (hasSmoothingType_face ..).thin

def orientedStepColor : (face s (orientedVertex s)).BinaryColoring :=
  reindexColors (face_shape s (orientedVertex s)) (Equivariant.positiveStep s).2

lemma leftColors_orientedStepColor : leftBoundary (orientedStepColor s) = orientedBoundaryColors A :=
  (reindexColors_LeftColors ..).trans (orientedVertex_LeftColors s)

lemma rightColors_orientedStepColor : rightBoundary (orientedStepColor s) = orientedBoundaryColors B :=
  (reindexColors_RightColors ..).trans (orientedVertex_RightColors s)

private lemma phaseProfile_orientedVertex :
    (face s (orientedVertex s)).phaseProfile = orientationProfile (initialColor s) := by
  change _ * shiftProfile ((ResolutionCube.shift s (orientedVertex s)).2 - _) = _
  rw [sub_self, shiftProfile_zero, mul_one]

lemma face_phaseProfile (i) :
    (face s i).phaseProfile = (face s (orientedVertex s)).phaseProfile *
      shiftProfile ((ResolutionCube.shift s (orientedVertex s)).2 -
        (ResolutionCube.shift s i).2) := by
  rw [phaseProfile_orientedVertex]; rfl

lemma oriented_orientedStepColor : Oriented (orientedStepColor s) :=
  ⟨consistent_degreeOfBoundary A (leftColors_orientedStepColor s),
    (phaseProfile_orientedVertex s).trans ((changePhaseIso _ _).orientationProfile_eq (initialColor s)).symm⟩

lemma phaseFactor_face (j i h) :
    phaseFactor (face s i).phaseProfile (face s j).phaseProfile (step + ResolutionCube.shift s i -
        ResolutionCube.shift s j).2 h = 1 := by
  rw [Prod.snd_sub, Prod.snd_add, show step.2 = 0 from rfl, zero_add,
    face_phaseProfile s i, face_phaseProfile s j, shiftProfile_phaseFactor]

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open Lee Lee.Complexes OAI.CategoryTheory.BigradedDG.BarData Lee.Tangle Lee.Tangle.Boundary
  Lee.BasedTangle Lee.Diagram
open TangleMovie

variable {A B C D L M R : OrientedBoundary}

attribute [local implicit_reducible] degreeOfBoundary
open TangleMovie.Equivariant.Saddle TangleMovie.Foam

private lemma saddle_degree_one {n : ℕ} (i : Position n) (e : Bool) :
    IsPolynomialAt 1 (saddleMatrix i (crossingResolution i e false)
        (crossingResolution i e true)) := by
  let x : Orientations (n+2) := fun _ => false
  let c := Matching.orbitCoordinates (crossingResolution i e false) (crossingResolution i e true)
  have h := OpenFoam.isPolynomialAt_matrix (weightedDisk i e x c) (hasGenus_dottedDisks _ _ _)
  rw [Equivariant.Saddle.degree, Equivariant.Saddle.render] at h
  have k := h.smul (scalar i e x)⁻¹
  rwa [inv_smul_smul₀ (Equivariant.Saddle.scalar_ne_zero _ _ _)] at k

def saddleEntry (k : ℕ) (i j : Bool) (w e w' e' : List Bool) : ℂ :=
  if i = false ∧ j = true ∧ w = w' ∧ e = e' then
    leeRoot (w[k]?.getD false) else 0

def stepDifferential (s : Step A B) (j i : ResolutionCube.Resolution s) :
    (face s i).Matrix (face s j) :=
  Matrix.of fun t p =>
    saddleEntry (offset s) (bit s i) (bit s j) (leftBoundary p) (rightBoundary p) (leftBoundary t)
      (rightBoundary t)

set_option backward.isDefEq.respectTransparency false in
lemma saddleEntry_d (s : Step A B) (j i : ResolutionCube.Resolution s)
    (t : (s.complex.gradedSum.resolution j).State) (p : (s.complex.gradedSum.resolution i).State) :
    saddleEntry (offset s) (bit s i) (bit s j) (leftBoundary p) (rightBoundary p) (leftBoundary t)
      (rightBoundary t)
      = s.complex.d ⟨j, t⟩ ⟨i, p⟩ := by
  cases s with
  | cup | cap =>
    rw [bit, saddleEntry, ite_eq_right (by simp)]
    rfl
  | cross g e =>
    change saddleEntry g.top.val i j _ _ _ _ =
      (if i = false ∧ j = true then saddleMatrix g _ _ t p else 0)
    by_cases h : i = false ∧ j = true
    · rw [ite_eq_left h, saddleMatrix_apply]
      unfold saddleEntry
      refine if_congr (by rw [WebSector.aligned_iff]; exact (and_iff_right h.1).trans (and_iff_right h.2)) ?_ rfl
      rw [show (leftBoundary p)[g.top.val]? = some (Diagram.sourceColors p g.top)
        from getElem?_ofFn (Diagram.sourceColors p) g.top]
      rfl
    · rw [saddleEntry, ite_eq_right h, ite_eq_right]
      exact fun a => h ⟨a.1, a.2.1⟩

lemma stepDifferential_d (s : Step A B) (j i : ResolutionCube.Resolution s) :
    reindexMatrix (face_shape s i) (face_shape s j) (stepDifferential s j i)
      = GradedSum.row s.complex.d j i := by
  ext t p
  rw [reindexMatrix_entry, stepDifferential, Matrix.of_apply, reindexColors_LeftColors,
      reindexColors_RightColors,
    reindexColors_LeftColors, reindexColors_RightColors, saddleEntry_d]
  rfl

private lemma inactive {s : Step A B} {j i} (h : ¬(bit s i = false ∧ bit s j = true)) :
    stepDifferential s j i = 0 := by
  ext
  rw [stepDifferential, Matrix.of_apply, saddleEntry, ite_eq_right (fun a => h ⟨a.1, a.2.1⟩)]
  rfl

private lemma active {n : ℕ} (g : Position n) (e : Bool) (a b h) :
    let s := Step.cross g e a b h
    ResolutionCube.Admissible (step + ResolutionCube.shift s false - ResolutionCube.shift s true)
      (stepDifferential s true false) := by
  intro s
  rw [show step + ResolutionCube.shift s false - ResolutionCube.shift s true = (0, 1) by
    let k := CrossingStates.crossingShift g e a
    change (1, 0) + (homologicalShift k false, quantumShift k false) - (homologicalShift k true,
        quantumShift k true) = (0, 1)
    ext <;> simp [quantumShift]]
  apply (reindexMatrix_admissible (face_shape s false) (face_shape s true) _ _).mp
  erw [stepDifferential_d]
  refine ⟨fun h => (h rfl).elim, ?_⟩
  have :
      GradedSum.row s.complex.d true false = saddleMatrix g (crossingResolution g e false)
        (crossingResolution g e true) := by
    ext t p; exact ite_eq_left (show false = false ∧ true = true from ⟨rfl, rfl⟩)
  rw [this]
  exact saddle_degree_one g e

variable {m n : BoundaryDegree}

abbrev singletonFrame (w : Web m n) :
    TermFrame (webObject .formal w) (fun _ : Unit => w) (fun _ => 0) := .single _ _

lemma differentialBlock_singletonFrame (w : Web m n) (j i) :
    differentialBlock (singletonFrame w) j i = 0 := by
  unfold differentialBlock twist Decomposition.twist
  change evalWebMap (inverseMap (_ ⊚₀ ∂₀ (CategoryTheory.TwistedComplex.unit _ _))) = _
  rw [d_unit, map_zero, map_zero, map_zero]

structure StepCube (s : Step A B) where
  obj : WebComplexes .formal (degreeOfBoundary A) (degreeOfBoundary B)
  frame : TermFrame obj (face s) (ResolutionCube.shift s)
  differential_eq : ∀ j i, differentialBlock frame j i = stepDifferential s j i

private lemma cross_stepCube {r : ℕ} (g : Position r) (e a b h) :
    Nonempty (StepCube (Step.cross g e a b h)) := by
  let s := Step.cross g e a b h
  obtain ⟨f, hf, ef⟩ := evalWebMap_surj (active g e a b h)
  obtain ⟨z, c, p, d⟩ :=
    pair_envelopeFrame (S := WebCategory .formal _ _) (face s) (ResolutionCube.shift s) f hf
      (d_webCategory _)
  refine ⟨⟨z, c, ?_⟩⟩
  change ∀ j i : Bool, differentialBlock (x := face s) c j i = stepDifferential s j i
  intro j i
  by_cases h : i = false ∧ j = true
  · obtain ⟨rfl, rfl⟩ := h
    erw [differentialBlock, p]
    exact ef
  · erw [differentialBlock, d j i (by revert h; cases i <;> cases j <;> simp), map_zero]
    exact (inactive (s := s) (i := i) (j := j) h).symm

def stepCube : (s : Step A B) → StepCube s
  | .cup g a b h =>
    let s := Step.cup g a b h
    ⟨_, singletonFrame (face s (orientedVertex s)), fun j i =>
      (differentialBlock_singletonFrame (face s (orientedVertex s)) j i).trans
        (inactive (s := s) (j := j) (i := i) (fun h => Bool.false_ne_true h.2)).symm⟩
  | .cap g a b h =>
    let s := Step.cap g a b h
    ⟨_, singletonFrame (face s (orientedVertex s)), fun j i =>
      (differentialBlock_singletonFrame (face s (orientedVertex s)) j i).trans
        (inactive (s := s) (j := j) (i := i) (fun h => Bool.false_ne_true h.2)).symm⟩
  | .cross g e a b h => (cross_stepCube g e a b h).some

abbrev stepComplex (s : Step A B) := (stepCube s).obj

abbrev stepFrame (s : Step A B) : TermFrame (stepComplex s) (face s) (ResolutionCube.shift s) :=
  (stepCube s).frame

lemma differentialBlock_stepComplex (s : Step A B) (j i) :
    reindexMatrix (face_shape s i) (face_shape s j) (differentialBlock (stepFrame s) j i) =
      GradedSum.row s.complex.d j i := by rw [(stepCube s).differential_eq,stepDifferential_d]

lemma differentialBlock_saddleEntry (s : Step A B) (j i t p) :
    differentialBlock (stepFrame s) j i t p =
      saddleEntry (offset s) (bit s i) (bit s j) (leftBoundary p) (rightBoundary p) (leftBoundary t)
        (rightBoundary t) := by
  rw [(stepCube s).differential_eq]; rfl

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
