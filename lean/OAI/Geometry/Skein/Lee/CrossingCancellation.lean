import OAI.Geometry.Skein.Lee.Bigon
import OAI.Geometry.Skein.Lee.Turnbacks

/-!
A crossing gives a two-term complex. Its two-crossing square admits cancellation, and adjacent caps
slide through braid strands.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex Complexes.GradedSum

abbrev DiagramComplex (m n) := TangleComplex (boundary m) (boundary n)

def crossingResolution (i : Position n) (hnd b : Bool) : Diagram.Resolution (n+2) (n+2) :=
  if hnd = b then identityResolution _ else turnback i

variable (i : Position n) (e : Bool)

/-- #positive corrections made separately via k. No framing correction yet. -/
@[simp] def homologicalShift (k : ℤ) (b : Bool) : ℤ := (if b then 1 else 0)-k

def quantumShift (k : ℤ) (b : Bool) : ℤ := (2*k-1)-homologicalShift k b

def crossingTerms (k : ℤ) : ChainGroups (boundary (n+2)) (boundary (n+2)) :=
 ⟨Bool, crossingResolution i e, homologicalShift k, quantumShift k⟩

def saddleMatrix (X Y : Diagram.Resolution (n+2) (n+2)) : X.StateMatrix Y :=
  Matrix.of fun t s =>
    if SameEnds s t then leeRoot (Diagram.sourceColors s (Position.top i)) else 0

lemma saddleMatrix_apply (X Y) (s t) :
    saddleMatrix i X Y t s = if SameEnds s t then leeRoot (Diagram.sourceColors s (Position.top i))
      else 0 := rfl

lemma saddle_filtered :
    saddleMatrix i (identityResolution _) (turnback i) ∈ Matching.filteredMaps _ _ 1 := by
  let p := Matching.orbitCoordinates (identityResolution _) (turnback i)
  rw [SaddleColoring.minimalDegree_eq_one i p, show saddleMatrix i (identityResolution _)
      (turnback i) = minimalMap p from ?_]
  · exact minimalMap_filtered _
  ext s t; rw [saddleMatrix_apply]
  split
  · rename_i e; exact (SaddleColoring.minimalMap_apply i p ⟨t, s, e.1, e.2⟩).symm
  exact Eq.symm (entry_zero_of_incompatible (minimalMap_filtered _) ‹_›)

lemma reverse_saddle_filtered :
    saddleMatrix i (turnback i) (identityResolution _) ∈ Matching.filteredMaps _ _ 1 := by
  rw [show saddleMatrix i (turnback i) (identityResolution _) =
      (saddleMatrix i (identityResolution _) (turnback i))ᵀ from ?_]
  · exact transpose_filtered (saddle_filtered i)
  ext s t; rw [saddleMatrix_apply, Matrix.transpose_apply, saddleMatrix_apply]
  split <;>rename_i h
  · rw [ite_eq_left h.symm, ((aligned_iff _ _).mp h).1]
  rw [ite_eq_right (fun e => h e.symm)]

lemma crossing_saddle_filtered :
    saddleMatrix i (crossingResolution i e false) (crossingResolution i e true) ∈
      Matching.filteredMaps _ _ 1 := by
  cases e
  exacts [saddle_filtered i, reverse_saddle_filtered i]

variable (k : ℤ)

def crossingDifferential : Maps (crossingTerms i e k) (crossingTerms i e k) :=
  Matrix.of fun t s => if s.fst = false ∧ t.fst = true then
     saddleMatrix i (crossingResolution i e s.fst) (crossingResolution i e t.fst) t.snd s.snd else 0

lemma differential_filtered : crossingDifferential i e k ∈ GradedSum.filteredMaps _ _ 1 0 := by
  have r : row (crossingDifferential i e k) (true : Bool) (false : Bool) = saddleMatrix i _ _ :=
    Matrix.ext fun _ _ => ite_eq_left ⟨rfl, rfl⟩
  have d : ∀ (j l : Bool),¬(l = false ∧ j = true) → row (crossingDifferential i e k) j l = 0 :=
      fun j l w => Matrix.ext fun _ _ => ite_eq_right w
  constructor
  · intro j l h
    apply d; rintro ⟨rfl, rfl⟩
    apply h; simp [crossingTerms]; ring
  intro j l
  by_cases t : l = false ∧ j = true
  · obtain ⟨rfl, rfl⟩ := t
    rw [r]
    simp [crossingTerms, quantumShift, show 2*k-1+k-(2*k-1-(1-k)) = 1 by ring]
    exact crossing_saddle_filtered i e
  rw [d _ _ t]
  exact Submodule.zero_mem _

def shiftedCrossing : DiagramComplex (n+2) (n+2) := {
 gradedSum := crossingTerms i e k
 d := crossingDifferential i e k
 d_filtered := differential_filtered i e k
 d_sq_zero := by
   ext x y; refine Finset.sum_eq_zero fun j _ => ?_
   unfold crossingDifferential; simp only [Matrix.of_apply]; split_ifs<;>grind }

set_option backward.isDefEq.respectTransparency false in
lemma differential_ne_zero_iff (x y : (shiftedCrossing i e k).States) :
  (shiftedCrossing i e k).d x y ≠ 0 ↔ y.fst = false ∧ x.fst = true ∧ SameEnds y.snd x.snd := by
  unfold shiftedCrossing crossingDifferential saddleMatrix
  simp only [Matrix.of_apply]; split_ifs <;> simp [*]; first|assumption|omega|solve_by_elim|grind

abbrev crossing (i : Position n) (e : Bool) := shiftedCrossing i e (0 : ℤ)

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex Complexes.GradedSum

/-- M is N[h,q], in the homotopy category. -/
def ShiftEquivalent {I J : Boundary} (M N : TangleComplex I J) (h q : ℤ) :=
   Nonempty (HomotopyEquiv N M h q)

namespace ShiftEquivalent
variable {I J K L : Boundary} {M N P : TangleComplex I J} {U V : TangleComplex J K} {a b d e : ℤ}

lemma refl (M : TangleComplex I J) : ShiftEquivalent M M 0 0 := ⟨HomotopyEquiv.refl _⟩

lemma inverse (h : ShiftEquivalent M N a b) : ShiftEquivalent N M (-a) (-b) :=
   h.elim fun f => ⟨f.symm⟩

lemma cast (h : ShiftEquivalent M N a b) (i : a = d) (j : b = e) :
    ShiftEquivalent M N d e := i ▸ j ▸ h

lemma symm (h : ShiftEquivalent M N 0 0) : ShiftEquivalent N M 0 0 := h.inverse.cast rfl rfl

lemma comp (h : ShiftEquivalent M N a b) (i : ShiftEquivalent N P d e) :
   ShiftEquivalent M P (d+a) (e+b) :=
   h.elim fun f => i.elim fun g => ⟨g.trans f⟩

lemma go (h : ShiftEquivalent M N 0 0) (i : ShiftEquivalent N P a b) :
   ShiftEquivalent M P a b := (h.comp i).cast (add_zero _) (add_zero _)

lemma stop (h : ShiftEquivalent M N a b) (i : ShiftEquivalent N P 0 0) :
   ShiftEquivalent M P a b := (h.comp i).cast (zero_add _) (zero_add _)

lemma tensor (h : ShiftEquivalent M N a b) (i : ShiftEquivalent U V d e) :
  ShiftEquivalent (M◇U) (N◇V) (a+d) (b+e) :=
  h.elim fun f => i.elim fun g => ⟨(I.gluing ..).pairHomotopyEquiv f g⟩

lemma append (h : ShiftEquivalent M N a b) (U : TangleComplex J K) :
  ShiftEquivalent (M◇U) (N◇U) a b := (h.tensor (refl _)).cast (add_zero _) (add_zero _)

lemma prepend (h : ShiftEquivalent U V a b) (M : TangleComplex I J) :
  ShiftEquivalent (M◇U) (M◇V) a b := ((refl _).tensor h).cast (zero_add _) (zero_add _)

lemma assoc (M : TangleComplex I J) (U : TangleComplex J K) (W : TangleComplex K L) :
    ShiftEquivalent ((M◇U)◇W) (M◇U◇W) 0 0 := symm ⟨associator ..⟩

lemma left_unit (M : TangleComplex I J) : ShiftEquivalent ((identityComplex I)◇M) M 0 0 :=
  symm ⟨leftUnitor _⟩

lemma right_unit (M : TangleComplex I J) : ShiftEquivalent (M◇identityComplex J) M 0 0 :=
  symm ⟨rightUnitor _⟩

lemma orient (i : Position n) (e : Bool) (k : ℤ) :
    ShiftEquivalent (shiftedCrossing i e k) (crossing i e) (-k) (3*k) := by
  let r : GradedEquiv (crossing i e).gradedSum (shiftedCrossing i e k).gradedSum (-k) (3*k) :=
   {vertexEquiv := Equiv.refl Bool
    localEquiv _ := ColoringEquiv.refl _
    degree b:= by change homologicalShift k b=homologicalShift 0 b+_; unfold homologicalShift; ring
    quantumDegree b:= by change quantumShift k b=quantumShift 0 b+_; unfold quantumShift homologicalShift; ring
    scale b := χ ((if (b : Bool) = true then 1 else 0)*k)
    scale_ne_zero b := left_ne_zero_of_mul (ne_zero_of_eq_one (χ_flat _))}
  refine ⟨r.homotopyEquiv (GradedEquiv.forward_mem_hom (U := crossing i e)
        (V := shiftedCrossing i e k) r ?_)⟩
  intro x y
  change (crossing i e).d x y*χ ((if (y.1 : Bool) = true then 1 else 0)*k) =
    χ (-k)*(χ ((if (x.1 : Bool) = true then 1 else 0)*k)*(crossing i e).d x y)
  by_cases h : (crossing i e).d x y = 0
  · simp [h]
  obtain ⟨g, j, _⟩ := (differential_ne_zero_iff ..).mp h
  rw [j, g, χ_neg]
  simp [←mul_assoc]; exact fun h => (h rfl).elim

lemma rename {m n} {x y : Diagram.Resolution m n} (u : ColoringEquiv x y) :
   ShiftEquivalent (unshifted x) (unshifted y) 0 0 :=
   (@ShiftEquivalent.symm _ _ _ _ ⟨((SingleTerm.shiftedTerm y 0 0).along u.symm).homotopyEquiv⟩)
-- Shift to a pure resolved assembly.
structure ReducesToMatching {m n} (M : DiagramComplex m n) (h q : ℤ) (z : CountingMatrix m n) :
    Prop where
  exists_resolution : ∃x : Diagram.Resolution m n, ShiftEquivalent M (unshifted x) h q ∧ counts x = z

namespace ReducesToMatching
variable {m n k : ℕ}
variable {S T : DiagramComplex m n}

lemma unshifted (x : Diagram.Resolution m n) :
    ReducesToMatching (ChainComplex.unshifted x) 0 0 (counts x) :=
 ⟨x, refl _, rfl⟩

lemma single (x : Diagram.Resolution m n) (a b) :
    ReducesToMatching (shifted x a b) a b (counts x) :=
 ⟨x, ⟨(SingleTerm.shiftedTerm x a b).homotopyEquiv⟩, rfl⟩

lemma pair {x y} {R : DiagramComplex n k}
   (u : ReducesToMatching S a b x) (v : ReducesToMatching R d e y) :
    ReducesToMatching (S◇R) (a+d) (b+e) (x*y) :=
 let ⟨p, j, s⟩ := u.exists_resolution; let ⟨q, k, t⟩ := v.exists_resolution
 ⟨p◆q, (j.tensor k).stop
   ⟨(SingleTerm.tensor (Boundary.gluing ..) p q 0 0 0 0).homotopyEquiv⟩,
   by rw [counts_comp,s,t]⟩

lemma join {z} (u : ReducesToMatching S a b z) (v : ReducesToMatching T d e z)
    (h : MultiplicityFree z) : ShiftEquivalent S T (a-d) (b-e) := by
  obtain ⟨x, q, r⟩ := u.exists_resolution; obtain ⟨y, s, t⟩ := v.exists_resolution
  obtain ⟨w⟩ := exists_coloringEquiv (r ▸ h) (r.trans t.symm)
  exact ((q.stop (ShiftEquivalent.rename w)).comp s.inverse).cast (by ring) (by ring)

end ReducesToMatching
end ShiftEquivalent

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open BasedTangle
open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex Complexes.GradedSum Complexes.ChainComplex.Vertex
variable {I J K : Boundary} {M : TangleComplex I J} {U : TangleComplex J K}
variable {i j : Index M}

abbrev PositiveEnds (x : BasedTangle.State M) :=
  leftColors x = (fun _ => true) ∧ rightColors x = (fun _ => true)

lemma positiveEnds_color (i : Index M) :
    PositiveEnds (⟨i, positiveColoring _⟩ : BasedTangle.State M) :=
  ⟨funext (by rintro (_|_)<;>rfl), funext (by rintro (_|_)<;>rfl)⟩

structure PositiveEdgeData (i j : Index M) where
 x : BasedTangle.State M
 y : BasedTangle.State M
 source_vertex : x.fst = i
 target_vertex : y.fst = j
 source_positive : PositiveEnds x
 target_positive : PositiveEnds y
 entry_ne_zero : M.d y x ≠ 0
 unique_target (w : BasedTangle.State M) : w.fst = j→M.d w x ≠ 0→w = y
 unique_source (w : BasedTangle.State M) : w.fst = i→M.d y w ≠ 0→w = x

def PositiveEdge (i j : Index M) := Nonempty (PositiveEdgeData i j)

namespace PositiveEdge

lemma middle_eq {x} {y} (p : PositiveEnds (M := M) x) (q : PositiveEnds (M := U) y) :
    rightColors x = leftColors y :=
 p.2.trans q.1.symm

lemma join {x y} (p : PositiveEnds (M := M) x) (q : PositiveEnds (M := U) y) :
    PositiveEnds (glueStates x y (middle_eq p q)) :=
  ⟨by rw [(colors_comp _).1, first_glueStates];exact p.1, by rw [(colors_comp _).2, second_glueStates];exact q.2⟩

lemma left (u : PositiveEdge i j) (k : Index U) :
    PositiveEdge (M := (M◇U)) (i, k) (j, k) := by
  obtain ⟨⟨x, y, a, b, l, r, h, f, g⟩⟩ := u
  have nr : j ≠ i := (by have s := (GradedSum.preserves M.d_filtered h).height; rw [a, b] at s; intro w; rw [w] at s;omega)
  let d : BasedTangle.State U := ⟨k, positiveColoring _⟩
  refine ⟨⟨glueStates x d (middle_eq l (positiveEnds_color k)), glueStates y d
        (middle_eq r (positiveEnds_color k)),
    Prod.ext a rfl, Prod.ext b rfl, join l (positiveEnds_color _), join r (positiveEnds_color _),
    (BasedTangle.differential_ne_zero_iff ..).mpr (Or.inl ⟨by simp;exact h,by simp⟩),fun s p q=>?_,fun s p q=>?_⟩⟩
  · rcases ((BasedTangle.differential_ne_zero_iff ..).mp q) with ⟨q,v⟩|⟨q,v⟩
    · rw [first_glueStates] at q; rw [second_glueStates] at v
      exact BasedTangle.state_ext ((f _ (congrArg Prod.fst p) q).trans (first_glueStates ..).symm)
          (v.trans (second_glueStates ..).symm)
    rw [first_glueStates] at v
    exact False.elim (nr ((congrArg Prod.fst p).symm.trans ((congrArg Sigma.fst v).trans a)))
  · rcases ((BasedTangle.differential_ne_zero_iff ..).mp q) with ⟨q,v⟩|⟨q,v⟩
    · rw [first_glueStates] at q; rw [second_glueStates] at v
      exact BasedTangle.state_ext ((g _ (congrArg Prod.fst p) q).trans (first_glueStates ..).symm)
          (v.symm.trans (second_glueStates ..).symm)
    rw [first_glueStates] at v
    exact False.elim (nr (b.symm.trans ((congrArg Sigma.fst v).trans (congrArg Prod.fst p))))

lemma right {i j : Index U} (u : PositiveEdge i j) (k : Index M) :
    PositiveEdge (M := (M◇U)) (k, i) (k, j) := by
  obtain ⟨⟨x, y, a, b, l, r, h, f, g⟩⟩ := u
  have nr : j≠i := by have s :=(GradedSum.preserves U.d_filtered h).height; rw [a,b] at s; intro w; rw [w] at s;omega
  let d : BasedTangle.State M := ⟨k, positiveColoring _⟩
  refine ⟨⟨glueStates d x (middle_eq (positiveEnds_color k) l), glueStates d y
        (middle_eq (positiveEnds_color k) r),
    Prod.ext rfl a, Prod.ext rfl b, join (positiveEnds_color _) l, join (positiveEnds_color _) r,
    (BasedTangle.differential_ne_zero_iff ..).mpr (Or.inr ⟨by simp;exact h,by simp⟩),fun s p q=>?_,fun s p q=>?_⟩⟩
  · rcases ((BasedTangle.differential_ne_zero_iff ..).mp q) with ⟨q,v⟩|⟨q,v⟩
    · rw [second_glueStates] at v
      exact False.elim (nr ((congrArg Prod.snd p).symm.trans ((congrArg Sigma.fst v).trans a)))
    rw [second_glueStates] at q; rw [first_glueStates] at v
    exact BasedTangle.state_ext (v.trans (first_glueStates ..).symm)
        ((f _ (congrArg Prod.snd p) q).trans (second_glueStates ..).symm)
  · rcases ((BasedTangle.differential_ne_zero_iff ..).mp q) with ⟨q,v⟩|⟨q,v⟩
    · rw [second_glueStates] at v
      exact False.elim (nr (b.symm.trans ((congrArg Sigma.fst v).trans (congrArg Prod.snd p))))
    rw [second_glueStates] at q; rw [first_glueStates] at v
    exact BasedTangle.state_ext (v.symm.trans (first_glueStates ..).symm)
        ((g _ (congrArg Prod.snd p) q).trans (second_glueStates ..).symm)

lemma start (i : Position n) (e k) : PositiveEdge (M := shiftedCrossing i e k) false true := by
  have s (a : Bool) : ∃π, Nonempty (ThroughMatching (crossingResolution i e a) π) := exists_throughMatching (by unfold crossingResolution; split; rw [counts_identity]; exact multiplicityFree_identity _;rw [counts_turnback];exact multiplicityFree_turnback _)
  refine ⟨⟨_, _, rfl, rfl, positiveEnds_color (M := shiftedCrossing i e k) false,
        positiveEnds_color (M := shiftedCrossing i e k) true,
    (differential_ne_zero_iff ..).mpr ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩⟩
  · rintro ⟨_, w⟩ rfl t
    obtain ⟨π, ⟨v⟩⟩ := s true
    exact congrArg (fun b => (⟨true, b⟩ : BasedTangle.State (shiftedCrossing i e k)))
      (v.unique (((differential_ne_zero_iff ..).mp t).2.2.1).symm)
  rintro ⟨_, w⟩ rfl t
  obtain ⟨π, ⟨v⟩⟩ := s false
  exact congrArg (fun b => (⟨false, b⟩ : BasedTangle.State (shiftedCrossing i e k)))
    (v.unique (((differential_ne_zero_iff ..).mp t).2.2.1))

lemma singleton_column (u : PositiveEdge i j) : HasSingletonColumn i j := by
  obtain ⟨⟨⟨_, x⟩, ⟨_, y⟩, rfl, rfl, _, _, h, f, g⟩⟩ := u
  exact ⟨x, y, h, fun y' d => by_contra fun e => d
      ((eq_of_heq (Sigma.mk.inj (f ⟨_, y'⟩ rfl e)).2).symm)⟩

lemma singleton_row (u : PositiveEdge i j) : HasSingletonRow i j := by
  obtain ⟨⟨⟨_, x⟩, ⟨_, y⟩, rfl, rfl, _, _, h, f, g⟩⟩ := u
  exact ⟨x, y, h, fun x' d => by_contra fun e => d
      ((eq_of_heq (Sigma.mk.inj (g ⟨_, x'⟩ rfl e)).2).symm)⟩

end PositiveEdge

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex Complexes.GradedSum Complexes.ChainComplex.Vertex ShiftEquivalent

abbrev countsAtVertex {m n} {T : DiagramComplex m n} (i : Index T) : CountingMatrix m n :=
   counts (shape i)

namespace ReidemeisterOne
variable {m : ℕ} {T : DiagramComplex m n} {z : CountingMatrix m n} {x : Diagram.Resolution m n}

def shift (e : Bool) : ℤ := if e then 0 else 1

lemma remove {i j : Index T} (u : PositiveEdge i j)
    (l : ∀t, t = i ∨ t = j)
    (a : h i = 0) (b : q i = -1) (c : h j = 1) (d : q j = -2)
    (v : MultiplicityFree z) (r : counts x = z)
    {e : Bool}
    (wi : countsAtVertex i = if e then (2 : ℕ) • z else z)
    (wj : countsAtVertex j = if e then z else (2 : ℕ) • z) :
    ShiftEquivalent T (unshifted x) (shift e) (-3*shift e) := by
  unfold countsAtVertex at wi wj
  obtain ⟨π, ⟨p⟩⟩ := exists_throughMatching (r ▸ v)
  let t : ShiftEquivalent (unshifted (through π)) (unshifted x) 0 0 := ShiftEquivalent.rename
        ((Components.throughComponents _ Empty).ofLoopEquiv p (Equiv.refl _))
  cases e
  · simp only [Bool.false_eq_true, ite_false] at wi wj
    obtain ⟨v0⟩ := exists_components p (V := Empty) (y := shape i) (by rw [r, wi];simp)
    obtain ⟨w⟩ := exists_components p (V := Unit) (y := shape j) (by rw [r, wj];simp)
    have g : ShiftEquivalent (Vertex.lower π j) (unshifted (through π)) (h j) (q j - 1) :=
      ⟨(SingleTerm.shiftedTerm ..).homotopyEquiv⟩
    exact ((ShiftEquivalent.symm (positive_curl l v0 w (by omega) (by omega) u.singleton_column)).go
      (g.stop t)).cast c (d ▸ by
        decide)
  simp only [ite_true] at wi wj
  obtain ⟨v0⟩ := exists_components p (V := Empty) (y := shape j) (by rw [r, wj];simp)
  obtain ⟨w⟩ := exists_components p (V := Unit) (y := shape i) (by rw [r, wi];simp)
  have g : ShiftEquivalent (higher π i) (unshifted (through π)) (h i) (q i+1) :=
    ⟨(SingleTerm.shiftedTerm ..).homotopyEquiv⟩
  exact ((ShiftEquivalent.symm (negative_curl l v0 w (by omega) (by omega) u.singleton_row)).go
      (g.stop t)).cast
    a (by rw [b];decide)

end ReidemeisterOne

namespace ReidemeisterTwo
variable {m : ℕ} {T : DiagramComplex m n}

structure ResolutionSquare (T : DiagramComplex m n) where
 index : Bool → Bool → Index T
 cover (x : Index T) : ∃i j, x = index i j
 inject (x y) : index x y ≠ index (!x) (!y)
 horizontal (j) : PositiveEdge (index false j) (index true j)
 vertical (i) : PositiveEdge (index i false) (index i true)
 homological (i j) : h (index i j) = homologicalShift 0 i+homologicalShift 0 j
 quantum (i j) : q (index i j) = quantumShift 0 i+quantumShift 0 j

lemma remove (f : ResolutionSquare T) (e : Bool) {x : Diagram.Resolution m n}
    {z : CountingMatrix m n}
    (u : MultiplicityFree z) (y : MultiplicityFree (counts x))
    (r : countsAtVertex (f.index false false) = z)
    (s : countsAtVertex (f.index true true) = z)
    (b : countsAtVertex (f.index e (!e)) = (2 : ℕ)•z)
    (c : countsAtVertex (f.index (!e) e) = counts x) :
    ShiftEquivalent T (unshifted x) 1 (-3) := by
  unfold countsAtVertex at b r s c
  let j := f.index true true
  let k := f.index e (!e)
  let l := f.index (!e) e
  obtain ⟨π, ⟨v⟩⟩ := exists_throughMatching (r ▸ u)
  obtain ⟨w⟩ := exists_components v (V := Unit) (y := shape k)
    (by dsimp only [k];rw [b, r];simp)
  obtain ⟨t⟩ := exists_components v (V := Empty) (y := shape j)
    (by dsimp only [j];rw [s, r];simp)
  have g : ShiftEquivalent T (term l) 0 0 := by
    apply ShiftEquivalent.symm
    refine bigon ?_ ?_ v w t ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have := f.inject e (!e); rw [Bool.not_not] at this; exact this
    · intro x; obtain ⟨p, q, rfl⟩ := f.cover x
      cases e <;> cases p <;> cases q <;> simp [j, k, l]
    · simp only [k, f.homological];cases e <;>decide
    · simp only [k, f.quantum];cases e <;>decide
    · simp only [j, k, f.homological];cases e <;>decide
    · simp only [j, k, f.quantum];cases e <;>decide
    · simp only [l, k, f.homological];cases e <;>decide
    · cases e; exact (f.vertical _).singleton_column; exact (f.horizontal _).singleton_column
    cases e; exact (f.horizontal _).singleton_row; exact (f.vertical _).singleton_row
  have d : ShiftEquivalent (term l) (unshifted (shape l)) (h l) (q l) :=
    ⟨(singleTerm l).homotopyEquiv⟩
  exact ((g.go d).stop (ShiftEquivalent.rename (Classical.choice (exists_coloringEquiv (by dsimp only [l]; rw [c];exact y) c)))).cast
   (by change h (f.index _ _) = _; rw [f.homological]; cases e<;>decide)
   (by change q (f.index _ _) = _; rw [f.quantum]; cases e<;>decide)

end ReidemeisterTwo

abbrev Cup (i : Position n) := unshifted (cupResolution i)

abbrev Cap (i : Position n) := unshifted (capResolution i)

@[simp] lemma counts_crossingResolution (i : Position n) (e b) :
    counts (crossingResolution i e b) = if e = b then 1 else turnbackMatrix i := by
      unfold crossingResolution;split
      · exact counts_identity _
      exact counts_turnback _

lemma cup_curl (i : Position n) (e : Bool) :
   ShiftEquivalent (Cup i◇crossing i e) (Cup i) (ReidemeisterOne.shift e)
     (-3*ReidemeisterOne.shift e) := by
  refine ReidemeisterOne.remove (i := ((), false)) (j := ((), true)) ?_ ?_ rfl rfl rfl rfl
   (multiplicityFree_cup i) (counts_cup _) ?_ ?_
  · exact (PositiveEdge.start i e 0).right (M := Cup i) ()
  · rintro ⟨_,_|_⟩; exact Or.inl rfl; exact Or.inr rfl
  · change counts (cupResolution i◆crossingResolution i e false) = _
    rw [counts_comp]
    cases e <;> simp [turnbackMatrix, ←Matrix.mul_assoc, bubble, Matrix.add_mul, two_smul]
  change counts (cupResolution i◆crossingResolution i e true) = _
  rw [counts_comp]
  cases e <;> simp [turnbackMatrix, ←Matrix.mul_assoc, bubble, Matrix.add_mul, two_smul]

lemma cap_curl (i : Position n) (e : Bool) :
   ShiftEquivalent (crossing i e◇Cap i) (Cap i) (ReidemeisterOne.shift e)
     (-3*ReidemeisterOne.shift e) := by
  refine ReidemeisterOne.remove (i := (false, ())) (j := (true, ())) ?_ ?_ rfl rfl rfl rfl
   (x := capResolution i) (z := capMatrix i) (fun _ _ => multiplicityFree_cup i _ _) (counts_cap _) ?_ ?_
  · exact (PositiveEdge.start i e 0).left (U := Cap i) ()
  · rintro ⟨_|_,_⟩; exact Or.inl rfl; exact Or.inr rfl
  · change counts (crossingResolution i e false◆capResolution i) = _
    rw [counts_comp]
    cases e <;> simp [turnbackMatrix, Matrix.mul_assoc, bubble, Matrix.mul_add, two_smul]
  change counts (crossingResolution i e true◆capResolution i) = _
  rw [counts_comp]
  cases e <;> simp [turnbackMatrix, Matrix.mul_assoc, bubble, Matrix.mul_add, two_smul]

def twoCrossingSquare (i j : Position n) (e d : Bool) :
    ReidemeisterTwo.ResolutionSquare (crossing i e◇crossing j d) where
 index x y := (x, y)
 cover x := ⟨x.1, x.2, rfl⟩
 inject x y:=fun t=>by have := congrArg Prod.fst t; change x=(!x) at this; cases x <;> contradiction
 horizontal y := (PositiveEdge.start i e 0).left (U := crossing j d) y
 vertical x := (PositiveEdge.start j d 0).right (M := crossing i e) x
 homological _ _ := rfl
 quantum _ _ := rfl

lemma cancel_crossings (i : Position n) (e : Bool) :
    ShiftEquivalent (crossing i e◇crossing i (!e)) (identityComplex _) 1 (-3) := by
  refine ReidemeisterTwo.remove (twoCrossingSquare i i e (!e)) (!e)
    (x := identityResolution _) (multiplicityFree_turnback i)
    (counts_identity _ ▸ multiplicityFree_identity _) ?_ ?_ ?_ ?_
  all_goals
    change counts (crossingResolution i e _ ◆ crossingResolution i (!e) _) = _
    rw [counts_comp]
    simp only [twoCrossingSquare, Bool.not_not]
  · cases e <;> simp
  · cases e <;> simp
  · simp [turnbackMatrix]
    rw [←Matrix.mul_assoc, Matrix.mul_assoc (capMatrix _), bubble]
    simp [two_smul, Matrix.add_mul, Matrix.mul_add, two_mul]
  simp

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Position ReidemeisterTwo Complexes.ChainComplex Complexes.GradedSum
  Complexes.ChainComplex.Vertex ShiftEquivalent

def cupSquare (i j : Position n) (e : Bool) :
    ReidemeisterTwo.ResolutionSquare (Cup i◇crossing j e◇crossing i e) where
 index x y := ((), x, y)
 cover x := ⟨x.2.1, x.2.2, rfl⟩
 inject x y:=fun h=>by have :=congrArg Prod.fst (congrArg Prod.snd h); change x=(!x) at this; cases x<;>contradiction
 horizontal y := ((twoCrossingSquare j i e e).horizontal y).right (M := Cup i) ()
 vertical x := ((twoCrossingSquare j i e e).vertical x).right (M := Cup i) ()
 homological _ _ := zero_add _
 quantum _ _ := zero_add _

lemma cup_braid_slide {i j : Position n} (h : Near i j) (e : Bool) :
   ShiftEquivalent (Cup i◇crossing j e◇crossing i e) (Cup j) 1 (-3) := by
 refine ReidemeisterTwo.remove (cupSquare i j e) e (x := cupResolution j) (multiplicityFree_cup i)
    ((counts_cup _) ▸ multiplicityFree_cup j) ?_ ?_ ?_ ?_
 all_goals
    change counts (cupResolution i◆crossingResolution j e _◆crossingResolution i e _) = _
    simp only [cupSquare, counts_comp, counts_cup]
 all_goals cases e<;>simp [turnbackMatrix, ←Matrix.mul_assoc, bubble, Matrix.add_mul, two_smul, cup_cap_cancel h, cup_cap_cancel h.symm]

def capSquare (i j : Position n) (e : Bool) :
    ReidemeisterTwo.ResolutionSquare ((crossing i e◇crossing j e)◇Cap i) where
 index x y := ((x, y), ())
 cover x := ⟨x.1.1, x.1.2, rfl⟩
 inject x y:=fun h=>by have :=congrArg Prod.fst (congrArg Prod.fst h); change x=(!x) at this; cases x<;>contradiction
 horizontal y := ((twoCrossingSquare i j e e).horizontal y).left (U := Cap i) ()
 vertical x := ((twoCrossingSquare i j e e).vertical x).left (U := Cap i) ()
 homological _ _ := add_zero _
 quantum _ _ := add_zero _

lemma multiplicityFree_cap (i : Position n) : MultiplicityFree (capMatrix i) :=
  fun _ _ => multiplicityFree_cup i _ _

lemma cap_braid_slide {i j : Position n} (h : Near i j) (e : Bool) :
   ShiftEquivalent ((crossing i e◇crossing j e)◇Cap i) (Cap j) 1 (-3) := by
 refine ReidemeisterTwo.remove (capSquare i j e) (!e) (x := capResolution j)
   (multiplicityFree_cap i)
    ((counts_cap _) ▸ multiplicityFree_cap j) ?_ ?_ ?_ ?_
 all_goals
    change counts ((crossingResolution i e _◆crossingResolution j e _)◆capResolution i) = _
    simp only [capSquare, counts_comp, counts_cap]
 all_goals cases e<;>simp [turnbackMatrix, Matrix.mul_assoc, bubble, Matrix.mul_add, two_smul, cup_cap_cancel h, cup_cap_cancel h.symm]

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex

lemma transfer_simplicity {I J : Boundary} {A B C D : TangleComplex I J} {a b}
 (h : UniqueUpToScalar C D a b)
 (i : ShiftEquivalent A C 0 0)
 (j : ShiftEquivalent B D 0 0) : UniqueUpToScalar A B a b :=
   UniqueUpToScalar.pre (Classical.choice i) (UniqueUpToScalar.post (Classical.choice j.symm) (by simp;exact h))

def TensorInvertible {I J : Boundary} (U : TangleComplex I J) : Prop :=
  ∃V : TangleComplex J I, ShiftEquivalent (U◇V) (identityComplex I) 0 0 ∧ ShiftEquivalent (V◇U)
    (identityComplex J) 0 0

namespace TensorInvertible

lemma comp {I J K : Boundary} {U : TangleComplex I J} {V : TangleComplex J K}
    (h : TensorInvertible U) (q : TensorInvertible V) :
    TensorInvertible (U◇V) := by
  have w {I J K : Boundary} {U : TangleComplex I J} {V : TangleComplex J K} {Z : TangleComplex J I}
      {Y : TangleComplex K J}
     (a : ShiftEquivalent (U◇Z) (identityComplex I) 0 0) (b : ShiftEquivalent (V◇Y) (identityComplex J) 0 0) :
     ShiftEquivalent ((U◇V)◇(Y◇Z)) (identityComplex _) 0 0 :=
     ((ShiftEquivalent.assoc ..).go ((ShiftEquivalent.assoc V Y Z).symm.prepend _)).go
     ((((b.append _).stop (ShiftEquivalent.left_unit _)).prepend U).stop a)
  obtain ⟨Z, u, v⟩ := h; obtain ⟨Y, w', y⟩ := q
  exact ⟨_, w u w', w y v⟩

lemma crossing (i : Position n) (e : Bool) : TensorInvertible (Diagram.crossing i e) := by
  refine ⟨shiftedCrossing i (!e) 1, ?_, ?_⟩
  · exact (((ShiftEquivalent.orient i _ 1).prepend _).comp (cancel_crossings i _)).cast rfl
      (by decide)
  have := cancel_crossings i (!e); rw [Bool.not_not] at this
  exact (((ShiftEquivalent.orient i _ 1).append _).comp this).cast rfl (by decide)

lemma simple_append {I J K : Boundary} {M N : TangleComplex I J} {U : TangleComplex J K} {h q}
   (u : TensorInvertible U) (k : UniqueUpToScalar M N h q) :
    UniqueUpToScalar (M◇U) (N◇U) h q := by
  obtain ⟨V, r, s⟩ := u
  exact Tangle.reflectsSimple (Classical.choice s.symm) (transfer_simplicity k
    ((ShiftEquivalent.assoc ..).go ((r.prepend M).go (ShiftEquivalent.right_unit _)))
    ((ShiftEquivalent.assoc ..).go ((r.prepend N).go (ShiftEquivalent.right_unit _))))

lemma essential_append {I J K : Boundary} {M N : TangleComplex I J} {U : TangleComplex J K}
   (u : TensorInvertible U) {f : Matrices M N} (p : f ∈ M.Hom N 1 0)
    (s : NonNullHomotopic M N 1 0 f) :
    NonNullHomotopic (M◇U) (N◇U) 1 0 (tensorMap 0 f 1) := by
  obtain ⟨V, r, _⟩ := u
  intro h
  apply s
  apply Tangle.reflects_homotopy (Classical.choice r.symm) p (Submodule.zero_mem _)
  simpa

lemma essential_prepend {I J K : Boundary} {M N : TangleComplex I J} {U : TangleComplex K I}
   (u : TensorInvertible U) {f : Matrices M N} (p : f ∈ M.Hom N 1 0)
    (s : NonNullHomotopic M N 1 0 f) :
    NonNullHomotopic (U◇M) (U◇N) 1 0 (tensorMap 1 1 f) := by
  obtain ⟨V, _, r⟩ := u
  intro h
  apply s
  apply Tangle.Prepend.reflects_homotopy (Classical.choice r.symm) p (Submodule.zero_mem _)

  rwa [show Tangle.Prepend.prepend 1 U (0 : Matrices M N) = 0 from
   map_zero (Tangle.Prepend.attach U|>.map M N _)]

end TensorInvertible

end

end OAI.Geometry.Skein.Lee.Diagram
