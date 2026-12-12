import OAI.Geometry.Skein.Lee.HomogeneousProjection
import OAI.Geometry.Skein.TangleMovie.FoamPairing

/-!
Rescaling the cube of resolutions identifies equivariant movie maps with ordinary maps. The
comparison respects chain homotopy, horizontal tensor products and vertical composition.
-/

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {n : ℕ}
open Foam

namespace Saddle
variable (i : Position n) (e : Bool) (x : Orientations (n+2))

def positive := CrossingStates.isolatedResolution i e x

def splits := positive i e x

def horizontal : Bool := decide (CrossingStates.Parallel i x)

def white := decide (horizontal i x = checkerboard (Position.top i))

def charge : Charge :=
  ⟨ 1 - (if splits i e x then 2 else 1),
    1 - (if splits i e x then 1 else 0),
    if white i x then 1 - (if splits i e x then 1 else 0) else 0, 0 ⟩

def scalar : ℂ := (charge i e x).phase / sqrtTwo

@[simp] lemma scalar_ne_zero : scalar i e x ≠ 0 :=
  div_ne_zero (Charge.phase_ne_zero _) sqrtTwo_ne_zero

lemma scalar_eq :
    scalar i e x =
       (if splits i e x then -Complex.I
           else (if white i x then -Complex.I else Complex.I)) /sqrtTwo := by
  unfold scalar Charge.phase Charge.facetPhase charge
  cases white i x <;> cases splits i e x <;> norm_num

variable {C : Type} [Fintype C]

def weightedDisk (b : ((crossingResolution i e false).pairSystem
        (crossingResolution i e true)).Coordinates C) :=
   dottedDisks b (charge i e x) (undotted C)

lemma thin_eq_saddle_aux (b : ((Diagram.identityResolution (n+2)).pairSystem
        (turnback i)).Coordinates C) :
    minimalMap b = saddleMatrix i _ _ := by
  ext j k
  rw [saddleMatrix_apply]
  split
  next h => exact SaddleColoring.minimalMap_apply i b ⟨_, _, h.1, h.2⟩
  exact entry_zero_of_incompatible (minimalMap_filtered _) ‹_›

lemma thin_eq_saddle (b : ((crossingResolution i e false).pairSystem
        (crossingResolution i e true)).Coordinates C) :
    minimalMap b = saddleMatrix i _ _ := by
   cases e
   · exact thin_eq_saddle_aux i b
   change ColoringSystem.Coordinates ((turnback i).pairSystem (Diagram.identityResolution _)) C at b
   let a := swapCoordinates b
   have := thin_eq_saddle_aux i a
   ext j k
   rw [saddleMatrix_apply]
   by_cases h : SameEnds k j
   · let r : CompatiblePair _ _ Bool := ⟨_, _, h.1, h.2⟩
     rw [ite_eq_left h, ((aligned_iff _ _).mp h).1]
     refine Eq.trans (show _ = minimalMap a k j from ?_) (SaddleColoring.minimalMap_apply i a
         (swapBoundary r))
     simp only [minimalMap]; rw (transparency := .default) [extendByZero_apply h, extendByZero_apply h.symm]
     simp only [h.1]
     rfl
   rw [ite_eq_right h];exact entry_zero_of_incompatible (minimalMap_filtered _) h

lemma card_boundary (b : ((crossingResolution i e false).pairSystem
        (crossingResolution i e true)).Coordinates C) :
    Fintype.card (boundary (n+2)).Points = Fintype.card C + 1 := by
  have q : 1 = minimalDegree (boundary (n+2)).Points C := by
    cases e
    · exact SaddleColoring.minimalDegree_eq_one i b
    exact SaddleColoring.minimalDegree_eq_one i (swapCoordinates b)
  unfold minimalDegree at q
  omega

lemma degree (b : ((crossingResolution i e false).pairSystem
        (crossingResolution i e true)).Coordinates C) :
    (weightedDisk i e x b).degree = 1 := by
  rw [weightedDisk, degree_dottedDisks, DiskBasis.degree, degree_undotted, card_boundary i e b]
  omega

theorem render (b : ((crossingResolution i e false).pairSystem
        (crossingResolution i e true)).Coordinates C) :
    (weightedDisk i e x b).matrix = scalar i e x • saddleMatrix i _ _ := by
  rw [weightedDisk, matrix_dottedDisks, ←thin_eq_saddle i e b]
  congr 1
  simp [diskFactor, Foam.dotCount, undotted, card_boundary i e b, pow_succ, scalar]
  field_simp

def scale (s : Bool) : ℂ :=
  if s = positive i e x then 1 else
     if s then (scalar i e x)⁻¹ else scalar i e x

@[simp] lemma scale_positive :
   scale i e x (positive i e x) = 1 := ite_eq_left rfl

/-- The gauge times ρ^-h, a unit phase. -/
lemma scale_pow_four (s : Bool) :
   (sqrtTwo ^ (- (homologicalShift (CrossingStates.crossingShift i e x) s)) *
       scale i e x s) ^ 4 = 1 := by
   unfold scale homologicalShift CrossingStates.crossingShift
   rw [scalar_eq]
   unfold splits positive
   cases s <;> cases CrossingStates.isolatedResolution i e x <;> simp
   all_goals cases white i x <;> norm_num <;> field_simp <;> simp [Complex.I_pow_four]

end Saddle

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

/-!
## Web data and comparison diagonal β

Whole-cube structure except the differential.
-/

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {A B C D : OrientedBoundary}
open Foam

abbrev resolutionCube (x : Word A B) := x.basedComplex.complex.gradedSum

abbrev Vertex (x : Word A B) := (resolutionCube x).Vertex

abbrev height (x : Word A B) := (resolutionCube x).h

abbrev shift (x : Word A B) := (resolutionCube x).q

abbrev shape (x : Word A B) := (resolutionCube x).resolution

/-- Preferred smooth sector. Recursion given below. -/
abbrev positiveState (x : Word A B) : x.State := x.basedComplex.baseState.val

abbrev orientedVertex (x : Word A B) := (positiveState x).1

abbrev allPlus (x : Word A B) : (shape x (orientedVertex x)).State := (positiveState x).2

section plus
variable (x : Word A B) (y : Word B C)

lemma positiveState_cat :
    positiveState (x.cat y) = x.glueStates y (positiveState x) (positiveState y)
    (x.basedComplex.right.trans y.basedComplex.left.symm) := by
   let e := x.concatEquiv y
   exact ((congrArg Subtype.val e.basedEquiv.map_baseState).symm.trans (e.map_isolated _))

lemma positiveState_left :
   x.firstState y (positiveState (x.cat y)) = positiveState x := by rw [positiveState_cat, Word.first_glueStates]

lemma positiveState_right :
   x.secondState y (positiveState (x.cat y)) = positiveState y := by rw [positiveState_cat, Word.second_glueStates]

lemma orientedVertex_cross {n} (i : Position n) (e : Bool) (x y : Orientations (n+2)) (h) :
    (Step.cross i e x y h).basedComplex.baseState.val.fst = Saddle.positive i e x :=
  let g := (Step.cross i e x y h).basedComplex
  ((CrossingStates.isolated_directions i e (CrossingStates.crossingShift i e x) g.baseState).2.trans
      (congrArg _ ((colour _).eq_symm_apply.mp g.left)))

lemma height_orientedVertex : height x (orientedVertex x) = 0 := Word.baseDegreeZero x

def stepWrithe {A B : OrientedBoundary} : Step A B → ℤ
  | .cross i e a .. => 2 * CrossingStates.crossingShift i e a - 1
  | .cap .. | .cup .. => 0

def writhe {A B : OrientedBoundary} : Word A B → ℤ
  | .nil _ => 0
  | .cons s x => stepWrithe s + writhe x

end plus

abbrev positiveStep (s : Step A B) := s.basedComplex.baseState.val

def stepScale (s : Step A B) : s.complex.gradedSum.Vertex → ℂ := match s with
  | .cross i e a .. => Saddle.scale i e a
  | .cap .. | .cup .. => fun _=>1

lemma stepScale_oriented (s : Step A B) :
    stepScale s (positiveStep s).1 = 1 := by
  cases s
  · rfl
  · rfl
  rename_i i e a b h
  change Saddle.scale i e a _ = _
  rw [show (positiveStep _).1 = _ from orientedVertex_cross i e a b h, Saddle.scale_positive]

def vertexScale {A B:OrientedBoundary} (x:Word A B) : Vertex x → ℂ := match x with
  | .nil _ => fun _=>1
  | .cons f w => fun v => stepScale f v.1 * vertexScale w v.2

abbrev stateScale (x : Word A B) (u : x.State) := vertexScale x u.1

abbrev localStateScale (p : LocalState) := stepScale p.step p.state.1

@[simp] lemma vertexScale_oriented (x : Word A B) : vertexScale x (orientedVertex x) = 1 := by
   induction x with
   | nil => rfl
   | cons s x ih =>
      rw [vertexScale]
      change stepScale s (positiveStep _).1 * vertexScale x (orientedVertex x) = _
      rw [stepScale_oriented, ih, mul_one]

lemma stepScale_pow_four (s : Step A B) (b : s.complex.gradedSum.Vertex) :
    (sqrtTwo ^ (-s.complex.gradedSum.h b) * stepScale s b) ^ 4 = 1 := by
   cases s
   · exact (by show (sqrtTwo ^ (-0 : ℤ) * 1) ^ 4 = 1; simp)
   · exact (by show (sqrtTwo ^ (-0 : ℤ) * 1) ^ 4 = 1; simp)
   exact Saddle.scale_pow_four _ _ _ _

lemma vertexScale_pow_four (x : Word A B) (v : Vertex x) :
    (sqrtTwo ^ (-height x v) * vertexScale x v) ^ 4 = 1 := by
   induction x with
   | nil =>
      change (sqrtTwo ^ (-0 : ℤ) * 1) ^ 4 = _
      simp
   | cons s x ih =>
      rw [vertexScale, show height _ v = s.complex.gradedSum.h v.1 + height x v.2 from rfl]
      rw [show ∀a b : ℤ, -(a+b) = -a + -b from by intros; omega]
      erw [zpow_add₀ sqrtTwo_ne_zero, mul_mul_mul_comm, mul_pow, stepScale_pow_four, ih, mul_one]

lemma vertexScale_ne_zero (x : Word A B) (v : Vertex x) : vertexScale x v ≠ 0 :=
   fun h =>
     (by have := vertexScale_pow_four x v; simp [h] at this)

@[simp] lemma stateScale_ne_zero (x : Word A B) (j : x.State) : stateScale x j ≠ 0 :=
  vertexScale_ne_zero _ _

@[simp] lemma stateScale_positive (x : Word A B) : stateScale x (positiveState x) = 1 :=
  vertexScale_oriented _

lemma stateScale_eq_prod (x : Word A B) (v : x.State) :
    stateScale x v = ((x.localStates v).map localStateScale).prod := by
   induction x with
   | nil => rfl
   | cons s x ih =>
      rw [Word.localStates, List.map_cons, List.prod_cons, ←ih]
      rfl

lemma stateScale_cat (x : Word A B) (y : Word B C) (u : (x.cat y).State) :
    stateScale (x.cat y) u = stateScale x (x.firstState y u) * stateScale y
      (x.secondState y u) := by
   simp only [stateScale_eq_prod, (Word.pair_components x y u).2.2, List.map_append,
       List.prod_append]

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {A B C D : OrientedBoundary}
open Foam

abbrev WordMaps (x y : Word A B) := (resolutionCube x).Maps (resolutionCube y)

variable {x y z : Word A B}

def HasDegree (h q : ℤ) (f : WordMaps x y) : Prop :=
   (resolutionCube x).HasHomologicalDegree (resolutionCube y) h f ∧ ∀ j i,
      GradedSum.row f j i ∈ Foam.foamSpan _ _ (q + shift x i - shift y j)

open Lee.ModFour Lee.ModFour.GradedSum

lemma hasDegree_iff (h q : ℤ) (f : WordMaps x y) :
   HasDegree h q f ↔ f ∈ x.basedComplex.complex.filteredMaps y.basedComplex.complex h q ∧
     BlockHomogeneous q f := by
  rw [HasDegree, GradedSum.mem_filteredMaps_iff]
  simp_rw [mem_foamSpan_iff, isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)]
  exact ⟨fun ⟨r, t⟩ => ⟨⟨r, fun j i => (t j i).1⟩, fun j i => (t j i).2⟩,
         fun h => ⟨h.1.homological, fun j i => ⟨h.1.filtered j i, h.2 j i⟩⟩⟩

namespace HasDegree
variable {h k q r : ℤ} {f f' : WordMaps x y} {g : WordMaps y z}

lemma zero (x y : Word A B) (h q) : HasDegree h q (0 : WordMaps x y) :=
   (hasDegree_iff ..).mpr ⟨Submodule.zero_mem _, BlockHomogeneous.zero _ _ _⟩

lemma one (x : Word A B)[DecidableEq (resolutionCube x).State] :
    HasDegree 0 0 (1 : WordMaps x x) :=
   (hasDegree_iff ..).mpr ⟨GradedSum.one_filtered, BlockHomogeneous.one _⟩

lemma smul (v : HasDegree h q f) (c : ℂ) :
    HasDegree h q (c • f) :=
   ⟨fun j i r=> by rw [GradedSum.row_smul,v.1 _ _ r,smul_zero],
    fun j i => Submodule.smul_mem _ c (v.2 j i)⟩

lemma add (v : HasDegree h q f) (w : HasDegree h q f') : HasDegree h q (f+f') := by
   rw [hasDegree_iff] at *
   exact ⟨Submodule.add_mem _ v.1 w.1, v.2.add w.2⟩

lemma sub (v : HasDegree h q f) (w : HasDegree h q f') : HasDegree h q (f-f') := by
   rw [hasDegree_iff] at *
   exact ⟨Submodule.sub_mem _ v.1 w.1, v.2.sub w.2⟩

lemma mul (v : HasDegree k r g) (w : HasDegree h q f) : HasDegree (k+h) (r+q) (g*f) := by
   rw [hasDegree_iff] at *
   exact ⟨GradedSum.mul_filtered v.1 w.1, w.2.mul v.2⟩

lemma row_degree {j i} (v : HasDegree h q f) :
    IsPolynomialAt (q + shift x i - shift y j) (GradedSum.row f j i) :=
   mem_foamSpan_iff.mp (v.2 j i)

lemma mem_graded (v : HasDegree h q f) :
    f ∈ x.basedComplex.complex.filteredMaps y.basedComplex.complex h q :=
   ((hasDegree_iff ..).mp v).1

lemma equivariant (v : HasDegree h q f) : BlockHomogeneous q f :=
   ((hasDegree_iff ..).mp v).2

end HasDegree

def rescale (x y : Word A B) (f : WordMaps x y) : WordMaps x y :=
    Matrix.of fun j i => stateScale y j / stateScale x i * f j i

def unscale (x y : Word A B) (f : WordMaps x y) : WordMaps x y :=
    Matrix.of fun j i => stateScale x i / stateScale y j * f j i

def basisChange (x y : Word A B) : WordMaps x y ≃ₗ[ℂ] WordMaps x y where
  toFun := rescale x y
  invFun := unscale x y
  left_inv f := by ext;simp only [rescale,unscale,Matrix.of_apply];field_simp
  right_inv f := by ext;simp only [rescale,unscale,Matrix.of_apply];field_simp
  map_add' f g := Matrix.ext fun _ _ => mul_add ..
  map_smul' c f := Matrix.ext fun j i => mul_left_comm ..

def toOrdinary (f : WordMaps x y) := basisChange x y f

def fromOrdinary (f : WordMaps x y) := (basisChange x y).symm f

lemma toOrdinary_fromOrdinary (f : WordMaps x y) : toOrdinary (fromOrdinary f) = f :=
  LinearEquiv.apply_symm_apply ..

lemma fromOrdinary_toOrdinary (f : WordMaps x y) : fromOrdinary (toOrdinary f) = f :=
  LinearEquiv.symm_apply_apply ..

lemma toOrdinary_apply (f : WordMaps x y) (j i) :
    toOrdinary f j i = stateScale y j / stateScale x i * f j i := rfl

lemma fromOrdinary_apply (f : WordMaps x y) (j i) :
    fromOrdinary f j i = stateScale x i / stateScale y j * f j i := rfl

lemma toOrdinary_injective {f g : WordMaps x y} (h : toOrdinary f = toOrdinary g) : f = g :=
  (basisChange x y).injective h

lemma toOrdinary_one [DecidableEq (resolutionCube x).State] :
    toOrdinary (1 : WordMaps x x) = 1 := by
  ext j i; rw [toOrdinary_apply, Matrix.one_apply]
  split
  next h => rw [h, div_self (stateScale_ne_zero _ _), mul_one]
  exact mul_zero _

lemma toOrdinary_mul (g : WordMaps y z) (f : WordMaps x y) :
    toOrdinary (g*f) = toOrdinary g * toOrdinary f := by
   ext j i; rw [toOrdinary_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
   refine Finset.sum_congr rfl fun u _ => ?_
   rw [toOrdinary_apply, toOrdinary_apply]; field_simp

lemma toOrdinary_zero (x y : Word A B) : toOrdinary (0 : WordMaps x y) = 0 := map_zero _

lemma toOrdinary_add (f g : WordMaps x y) : toOrdinary (f+g) = toOrdinary f + toOrdinary g :=
  map_add _ _ _

lemma toOrdinary_smul (c : ℂ) (f : WordMaps x y) : toOrdinary (c • f) = c • toOrdinary f :=
  map_smul (basisChange x y) _ _

lemma toOrdinary_sub (f g : WordMaps x y) : toOrdinary (f-g) = toOrdinary f - toOrdinary g :=
  map_sub _ _ _

variable {h q : ℤ} {f : WordMaps x y}

lemma row_toOrdinary (f : WordMaps x y) (j i) : GradedSum.row (toOrdinary f) j i =
    (vertexScale y j / vertexScale x i) • GradedSum.row f j i := rfl

lemma HasDegree.toOrdinary (e : HasDegree h q f) : HasDegree h q (Equivariant.toOrdinary f) :=
  ⟨fun i j w => by rw [row_toOrdinary, e.1 _ _ w, smul_zero], fun i j => by rw[row_toOrdinary];exact Submodule.smul_mem _ _ (e.2 i j)⟩

lemma row_fromOrdinary (f : WordMaps x y) (j i) : GradedSum.row (fromOrdinary f) j i =
    (vertexScale x i / vertexScale y j) • GradedSum.row f j i := rfl

lemma HasDegree.fromOrdinary (e : HasDegree h q f) : HasDegree h q (Equivariant.fromOrdinary f) :=
   ⟨fun i j w => by rw [row_fromOrdinary, e.1 _ _ w, smul_zero], fun i j => by rw[row_fromOrdinary];exact Submodule.smul_mem _ _ (e.2 i j)⟩

lemma hasDegree_toOrdinary : HasDegree h q (toOrdinary f) ↔ HasDegree h q f :=
   ⟨fun e => fromOrdinary_toOrdinary f ▸ HasDegree.fromOrdinary e, HasDegree.toOrdinary⟩

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

/-! ## Open chain complexes -/

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {A B C D : OrientedBoundary}
open Foam

variable {x y z : Word A B}

section raw

def d (x : Word A B) : WordMaps x x := fromOrdinary x.basedComplex.complex.d

lemma toOrdinary_d (x : Word A B) : toOrdinary (d x) = x.basedComplex.complex.d :=
  toOrdinary_fromOrdinary _

lemma hasDegree_d (x : Word A B) : HasDegree 1 0 (d x) :=
   ((hasDegree_iff ..).mpr ⟨x.basedComplex.complex.d_filtered, homogeneous_word _⟩).fromOrdinary

lemma d_nil (A : OrientedBoundary) : d (.nil A) = 0 :=
  toOrdinary_injective (by rw[toOrdinary_d, toOrdinary_zero];rfl)

end raw

def diff (h : ℤ) (f : WordMaps x y) :=
    d y * f - χ h • (f * d x)

/-- Open maps of cochain degree h (use 0 in movies). -/
structure Cycle (h q : ℤ) (f : WordMaps x y) : Prop where
  degree : HasDegree h q f
  closed : diff h f = 0

def Homotopic (h q : ℤ) (f g : WordMaps x y) : Prop :=
    ∃ k : WordMaps x y, HasDegree (h-1) q k ∧ f-g = diff (h-1) k

open Lee.ModFour Lee.Complexes.ChainComplex
variable {h p q r : ℤ} {f g : WordMaps x y}

lemma toOrdinary_diff (h : ℤ) (f : WordMaps x y) :
   toOrdinary (diff h f) =
      x.basedComplex.complex.homDifferential y.basedComplex.complex h (toOrdinary f) := by
   simp only [diff, toOrdinary_sub, toOrdinary_smul, toOrdinary_mul, toOrdinary_d,
       ChainComplex.homDifferential_apply]

lemma cycle_iff : Cycle h q f ↔
    toOrdinary f ∈ x.basedComplex.complex.Hom y.basedComplex.complex h q ∧
      GradedSum.BlockHomogeneous q (toOrdinary f) := by
   rw [mem_hom_iff]
   exact
      ⟨fun e => ⟨⟨e.degree.toOrdinary.mem_graded, by rw [←toOrdinary_diff, e.closed, toOrdinary_zero]⟩,
                   e.degree.toOrdinary.equivariant⟩,
       fun e => ⟨hasDegree_toOrdinary.mp ((hasDegree_iff ..).mpr ⟨e.1.1, e.2⟩),
              toOrdinary_injective (by rw [toOrdinary_diff,e.1.2,toOrdinary_zero])⟩⟩

lemma Cycle.toOrdinary_mem (e : Cycle h q f) :
   toOrdinary f ∈ x.basedComplex.complex.Hom y.basedComplex.complex h q := (cycle_iff.mp e).1

lemma Cycle.one (x : Word A B)[DecidableEq (resolutionCube x).State] :
    Cycle 0 0 (1 : WordMaps x x) :=
   ⟨HasDegree.one _, by simp [diff]⟩

lemma Cycle.mul {k : WordMaps y z} (v : Cycle p r k) (w : Cycle h q f) : Cycle (p+h) (r+q) (k*f) :=
   cycle_iff.mpr ⟨by rw [toOrdinary_mul]; exact ChainComplex.mul_mem_hom v.toOrdinary_mem w.toOrdinary_mem,
                  (v.degree.mul w.degree).toOrdinary.equivariant⟩

lemma homotopic_iff_strict : Equivariant.Homotopic h q f g ↔
   HomogeneousHomotopy x.basedComplex.complex y.basedComplex.complex h q (toOrdinary f)
     (toOrdinary g) := by
   constructor
   · rintro ⟨k, b, e⟩
     exact ⟨toOrdinary k, b.toOrdinary.mem_graded, b.toOrdinary.equivariant,
       by rw [←toOrdinary_sub,e,toOrdinary_diff]⟩
   rintro ⟨k, w, v, t⟩
   exact ⟨fromOrdinary k,((hasDegree_iff ..).mpr ⟨w,v⟩).fromOrdinary,toOrdinary_injective <| by
          rw [toOrdinary_sub, t, toOrdinary_diff, toOrdinary_fromOrdinary]⟩

theorem homotopic_iff_ordinary (v : HasDegree h q f) (w : HasDegree h q g) :
    Equivariant.Homotopic h q f g ↔ x.basedComplex.complex.Homotopic y.basedComplex.complex h q
      (toOrdinary f) (toOrdinary g) := by
   rw [homotopic_iff_strict]
   refine ⟨?_, ChainComplex.exists_homogeneous_homotopy (homogeneous_word x)
       (homogeneous_word y) v.toOrdinary.equivariant w.toOrdinary.equivariant⟩
   exact fun ⟨k, a, _, p⟩ => ⟨k, a, p⟩

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

/-! ## Horizontal on words, including the open homological signs -/

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {A B C D : OrientedBoundary}
open Foam

variable {x a : Word A B} {y b : Word B C}
open Lee.ModFour

def gradedTensor (n : ℤ) (f : WordMaps x a) (g : WordMaps y b) :
    WordMaps (x.cat y) (a.cat b) :=
   Matrix.of fun j i => χ (n * height x (x.firstState y i).1) *
      (f (a.firstState b j) (x.firstState y i) * g (a.secondState b j) (x.secondState y i))

lemma gradedTensor_zero_apply (f : WordMaps x a) (g : WordMaps y b) (j i) :
    gradedTensor 0 f g j i = f (a.firstState b j) (x.firstState y i) * g (a.secondState b j)
      (x.secondState y i) := by
   simp [gradedTensor]

lemma toOrdinary_gradedTensor (n : ℤ) (f : WordMaps x a) (g : WordMaps y b) :
    toOrdinary (gradedTensor n f g) = gradedTensor n (toOrdinary f) (toOrdinary g) := by
   ext j i
   rw [toOrdinary_apply, stateScale_cat, stateScale_cat]
   simp only [gradedTensor, Matrix.of_apply, toOrdinary_apply]
   ring

def tensorMap (n : ℤ)
   (f : x.basedComplex.complex.Matrices a.basedComplex.complex)
     (g : y.basedComplex.complex.Matrices b.basedComplex.complex) :
   (x.basedComplex ⋆ y.basedComplex).complex.Matrices (a.basedComplex ⋆ b.basedComplex).complex :=
 Tangle.tensorMap n f g

lemma tensorMap_eq_gradedTensor (n : ℤ) (f : WordMaps x a) (g : WordMaps y b) :
   let L := (a.concatEquiv b).basedEquiv.homotopyEquiv.forward
   let R := (x.concatEquiv y).basedEquiv.homotopyEquiv.inverse
   L * (Equivariant.tensorMap n f g * R) = gradedTensor n f g := by
  ext i j
  rw [←Matrix.mul_assoc, (Word.concatEquiv ..).inverse_permutation.last]
  let v := Word.concatEquiv a b
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (v.equiv.symm i) (Finset.mem_univ _)]
  · rw [v.forward_permutation.entry_eq, ite_eq_left (by show v.equiv _ = _;exact v.equiv.apply_symm_apply _), one_mul]
    rfl
  intro z _ e
  rw [v.forward_permutation.entry_eq, ite_eq_right (fun h => e (v.equiv.eq_symm_apply.mpr h)),
      zero_mul]

variable {h q p r : ℤ} {f : WordMaps x a} {g : WordMaps y b}

lemma HasDegree.gradedTensor (u : HasDegree h q f) (t : HasDegree p r g) :
    HasDegree (h+p) (q+r) (Equivariant.gradedTensor p f g) := by
   rw [hasDegree_iff, ←tensorMap_eq_gradedTensor]
   have v : Equivariant.tensorMap p f g ∈
      (x.basedComplex ⋆ y.basedComplex).complex.filteredMaps (a.basedComplex ⋆ b.basedComplex).complex (h+p) (q+r) :=
        (A.basedBoundary.toBoundary.gluing ..).tensor_filtered u.mem_graded t.mem_graded
   have w : GradedSum.BlockHomogeneous (q+r) (Equivariant.tensorMap p f g) :=
     Composition.homogeneous_tensorMap (gluing_addsGrades A.basedBoundary.toBoundary B.basedBoundary.toBoundary C.basedBoundary.toBoundary) u.mem_graded t.mem_graded u.equivariant t.equivariant
   exact ⟨by simpa using! GradedSum.mul_filtered (a.concatEquiv b).forward_permutation.chain.1
                      (GradedSum.mul_filtered v (x.concatEquiv y).inverse_permutation.chain.1),
          by simpa using! ((Word.homogeneous_concat_inverse x y).mul w).mul (Word.homogeneous_concat a b)⟩

lemma Cycle.gradedTensor (u : Cycle h q f) (t : Cycle p r g) :
    Cycle (h+p) (q+r) (Equivariant.gradedTensor p f g) :=
  cycle_iff.mpr ⟨by
    rw [toOrdinary_gradedTensor, ←tensorMap_eq_gradedTensor]
    have v : Equivariant.tensorMap p (Equivariant.toOrdinary f) (Equivariant.toOrdinary g) ∈
      (x.basedComplex ⋆ y.basedComplex).complex.Hom (a.basedComplex ⋆ b.basedComplex).complex (h+p) (q+r) :=
      (A.basedBoundary.toBoundary.gluing ..).tensor_mem_hom u.toOrdinary_mem t.toOrdinary_mem
    simpa using! ChainComplex.mul_mem_hom (a.concatEquiv b).forward_permutation.chain
      (ChainComplex.mul_mem_hom v (x.concatEquiv y).inverse_permutation.chain),
    (u.degree.gradedTensor t.degree).toOrdinary.equivariant⟩

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {A B C D : OrientedBoundary}
open Foam

structure MovieMap (A B : OrientedBoundary) where
  source : Word A B
  target : Word A B
  quantumDegree : ℤ
  matrix : WordMaps source target
  isCycle : Cycle 0 quantumDegree matrix

namespace MovieMap
variable (p i : Equivariant.MovieMap A B) (s : Equivariant.MovieMap B C)
  (t : Equivariant.MovieMap C D)

inductive Equivalent : Equivariant.MovieMap A B → Equivariant.MovieMap A B → Prop where
  | mk {u v:Word A B} {k f g m n}
      (e : Homotopic 0 k f g) :
     MovieMap.Equivalent ⟨u, v, k, f, m⟩ ⟨u, v, k, g, n⟩

def ordinary : Diagram.MovieMap A B :=
  ⟨p.source, p.target, p.quantumDegree, toOrdinary p.matrix, p.isCycle.toOrdinary_mem⟩

variable {p i s t}

theorem equivalent_iff_ordinary : p.Equivalent i ↔ p.ordinary.Homotopic i.ordinary := by
  constructor
  · intro h
    cases h;rename_i x y _ f g m n w
    exact .mk ((homotopic_iff_ordinary m.degree n.degree).mp w)
  intro w
  cases p;cases i
  cases w
  rename_i x y f g h k m n
  exact .mk ((homotopic_iff_ordinary f.degree k.degree).mpr n)

variable (p i s t)

def id (x : Word A B) : Equivariant.MovieMap A B := ⟨x, x, 0, 1, Cycle.one _⟩

def horizontal : Equivariant.MovieMap A C :=
  ⟨p.source.cat s.source, p.target.cat s.target, p.quantumDegree+s.quantumDegree,
   gradedTensor 0 p.matrix s.matrix, p.isCycle.gradedTensor s.isCycle⟩

def vertical (h : p.target = i.source) : Equivariant.MovieMap A B := by
  let m : WordMaps p.source i.source := h ▸ p.matrix
  have u : Cycle 0 p.quantumDegree m := by
     cases p;cases i;cases h; exact (by unfold m; exact (mk ..).isCycle)
  exact ⟨p.source, i.target, p.quantumDegree+i.quantumDegree, i.matrix * m,
      (add_comm i.quantumDegree p.quantumDegree ▸ i.isCycle.mul u)⟩

@[simp] lemma ordinary_id (x : Word A B) : ordinary (id x) = MovieMap.identity x :=
   MovieMap.eq_mk rfl toOrdinary_one

@[simp] lemma ordinary_horizontal :
    (p.horizontal s).ordinary = p.ordinary.horizontalComp s.ordinary := by
  apply MovieMap.eq_mk rfl
  exact (toOrdinary_gradedTensor 0 p.matrix s.matrix).trans (tensorMap_eq_gradedTensor _ _ _).symm

@[simp] lemma ordinary_vertical (h) : (p.vertical i h).ordinary = p.ordinary.vcomp i.ordinary := by
  cases p;cases i;cases h
  unfold ordinary
  rw [MovieMap.vcomp_mk]
  exact MovieMap.eq_mk rfl (toOrdinary_mul ..)

end MovieMap

end

end OAI.Geometry.Skein.TangleMovie.Equivariant

/-! ## The simple/preferred projection -/

namespace OAI.Geometry.Skein.TangleMovie.Equivariant

noncomputable section
open scoped Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open Classical

attribute [-simp] sign_of_ne

variable {A B C D : OrientedBoundary}
open Foam

variable {n : ℕ}

variable {x y : Word A B}

abbrev orientedShape (x : Word A B) := shape x (Equivariant.orientedVertex x)

abbrev throughCobordism (x y : Word A B) :
    CompatiblePair (orientedShape x) (orientedShape y) Bool where
  source := allPlus x
  target := allPlus y
  left_eq := (aligned x y).1
  right_eq := (aligned x y).2
 where
   aligned (x y : Word A B) : SameEnds (allPlus x) (allPlus y) :=
       (sameEnds_iff ..).mpr
         ⟨x.basedComplex.left.trans y.basedComplex.left.symm, x.basedComplex.right.trans y.basedComplex.right.symm⟩

abbrev orientedComponent (f : WordMaps x y) :=
  GradedSum.row f (Equivariant.orientedVertex y) (Equivariant.orientedVertex x)

/-- Isolated (even at chain level) on the all preferred sector. -/
lemma isolated_allPlus (x : Word A B) : Contraction.Isolated (d x) (positiveState x) := by
   constructor
   · intro j
     rw [d, fromOrdinary_apply, x.basedComplex.baseState.prop.1 j, mul_zero]
   intro j
   rw [d, fromOrdinary_apply, x.basedComplex.baseState.prop.2 j, mul_zero]

/-- Whole preferred projection on specialization. Equivalently project complexes to their
1-dimensional summands. -/
abbrev preferredProbe (x y : Word A B) := Preferred.matrixUnit (throughCobordism x y)
       (Matching.orbitCoordinates _ _)

/-- Normalized on simple resolutions, **before** comparison. -/
def Normalized (f : WordMaps x y) : Prop :=
   projector _ (allPlus y) * orientedComponent f * projector _ (allPlus x) =
        preferredProbe x y

lemma normalized_iff (f : WordMaps x y) :
    Normalized f ↔ f (positiveState y) (positiveState x) = 1 := by
  have t := Preferred.projection_eq_smul_iff (throughCobordism x y) (orientedComponent f)
       (Matching.orbitCoordinates _ _) 1
  rw [one_smul, Preferred.pairingCoeff_eq_entry] at t
  exact t

lemma normalized_iff_ordinary (f : WordMaps x y) :
    Normalized f ↔ toOrdinary f (positiveState y) (positiveState x) = 1 := by
   rw [normalized_iff, toOrdinary_apply, stateScale_positive, stateScale_positive];simp

end

end OAI.Geometry.Skein.TangleMovie.Equivariant
