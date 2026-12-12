import OAI.CategoryTheory.TwistedComplex.TensorFrames
import OAI.Geometry.Skein.SignedDisk.LeastDegree
import OAI.Geometry.Skein.SignedDisk.MovieEvaluation

/-!
Frames give matrix blocks for web maps and differentials, with local color constraints for the
elementary smoothings.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open TangleMovie TangleMovie.Foam

variable {a b c d m n : BoundaryDegree} {t : Base}

variable {x x' x'' : Web a b} {y y' : Web b c} {z z' : Web c d}

lemma exists_matrixClass {f : (WebCategory t a b).homComplex x x'} {p} (h : Homogeneous p f) :
    f = 0 ∨ ∃ (q : ℤ) (M : x.Matrix x') (h : IsPolynomialAt q M), p = qDegree q ∧ matrixClass t h =
      f :=
  exists_homClass (S := webModel a b) h

lemma hom_concentrated : ConcentratedInZero ((WebCategory t a b).homComplex x x') := by
  intro _ _ hf hn
  obtain ⟨_, _, _, rfl, _⟩ := (exists_matrixClass hf).resolve_left hn
  rfl

lemma d_webCategory (f : (WebCategory t a b).homComplex x x') : ∂₀ f = 0 :=
  d_gradedCategory (S := webModel a b) _

def Admissible (p : Degree) (M : x.Matrix x') := (p.1 ≠ 0 → M = 0) ∧ IsPolynomialAt p.2 M

def evalWebMap : (WebCategory .formal a b).homComplex x x' →ₗ[ℂ] x.Matrix x' :=
  evaluate (S := webModel a b)

lemma evalWebMap_matrixClass {q} {M : x.Matrix x'} (h : IsPolynomialAt q M) :
    evalWebMap (matrixClass .formal h) = M := evaluate_ofMatrix (S := webModel a b) h

lemma evalWebMap_e : evalWebMap (unit _ x) = 1 := evaluate_e (S := webModel a b)

lemma evalWebMap_mul (f : (WebCategory .formal a b).homComplex x' x'')
    (g : (WebCategory .formal a b).homComplex x x') :
    evalWebMap (f ⊚₀ g) = evalWebMap f * evalWebMap g := evaluate_mul (S := webModel a b) _ _

lemma evalWebMap_loc {f : (WebCategory .formal a b).homComplex x x'} {p} (h : Homogeneous p f) :
    ResolutionCube.Admissible p (evalWebMap f) := evaluate_loc (S := webModel a b) h

lemma evalWebMap_inj {f g : (WebCategory .formal a b).homComplex x x'} {p}
    (h : Homogeneous p f) (h' : Homogeneous p g) (e : evalWebMap f = evalWebMap g) : f = g :=
  evaluate_inj (S := webModel a b) h h' e

lemma evalWebMap_surj {M : x.Matrix x'} {p} (h : ResolutionCube.Admissible p M) :
    ∃ f : (WebCategory .formal a b).homComplex x x', Homogeneous p f ∧ evalWebMap f = M :=
  evaluate_surj (S := webModel a b) h

lemma reduction_full : Function.Surjective (map reduceBase (x := x) (y := x')) :=
  specialize_surj (S := webModel a b)

lemma reduction_evalWebMap {f : (WebCategory .formal a b).homComplex x x'} {p}
    (h : Homogeneous p f) :
    map reduceBase f = 0 ↔ ResolutionCube.Admissible (p - qDegree 4) (evalWebMap f) :=
  specialize_zero_iff (S := webModel a b) h

lemma evalWebMap_X (f : (WebCategory .formal a b).homComplex x x')
    (g : (WebCategory .formal b c).homComplex y y') :
    evalWebMap (map (stackBase .formal) (f ⊗₀ g)) = stackMatrix (evalWebMap f) (evalWebMap g) := by
  induction f using matrixClass_ind with
  | add => simp only [map_add, LinearMap.add_apply, *]
  | polynomialMatrixClass =>
    induction g using matrixClass_ind with
    | add => simp only [map_add, *]
    | polynomialMatrixClass => rw [stackBase_matrixClass,evalWebMap_matrixClass,evalWebMap_matrixClass,evalWebMap_matrixClass]

lemma evalWebMap_Y (l : m = a+c) (r : n = b+d) (f : (WebCategory .formal a b).homComplex x x')
    {g : (WebCategory .formal c d).homComplex z z'} {p} (h : Homogeneous p g) :
    evalWebMap (map (sideBase l r .formal) (f ⊗₀ g)) = sideMatrix l r p.2 (evalWebMap f)
      (evalWebMap g) := by
  rcases exists_matrixClass h with rfl | ⟨q,M,hM,rfl,rfl⟩
  · simp
  induction f using matrixClass_ind with
  | add => simp only [map_add, LinearMap.add_apply, *]
  | polynomialMatrixClass => rw [sideBase_matrixClass,evalWebMap_matrixClass,evalWebMap_matrixClass,evalWebMap_matrixClass]; rfl

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

open TangleMovie TangleMovie.Foam

variable {a b c d m n : BoundaryDegree} {t : Base}

variable {J K L N : Type} [Fintype J] [Fintype K] [Fintype L] [Fintype N]
  {p : J → Degree} {q : K → Degree} {r : L → Degree} {s : N → Degree}
  {u v w : WebComplexes .formal a b}
  {x : J → Web a b} {y : K → Web a b} {z : L → Web a b}
  (A : TermFrame u x p) (B : TermFrame v y q) (C : TermFrame w z r)

def blockMatrix (k : K) (j : J) :
    (WebComplexes .formal a b).homComplex u v →ₗ[ℂ] (x j).Matrix (y k) :=
  evalWebMap.comp (component A B k j)

def differentialBlock (k j : J) : (x j).Matrix (x k) := evalWebMap (twist A k j)

lemma blockMatrix_eq (k j) (f : (WebComplexes .formal a b).homComplex u v) :
    blockMatrix A B k j f = evalWebMap (component A B k j f) := rfl

lemma blockMatrix_mul (l j) (f : (WebComplexes .formal a b).homComplex v w)
    (g : (WebComplexes .formal a b).homComplex u v) :
    blockMatrix A C l j (f ⊚₀ g) = ∑ k, blockMatrix B C l k f * blockMatrix A B k j g := by
  simp_rw [blockMatrix_eq, component_mul A B C, map_sum, evalWebMap_mul]

lemma blockMatrix_e (j) : blockMatrix A A j j (unit _ _) = 1 := by
  rw [blockMatrix_eq, component_unit, evalWebMap_e]

lemma blockMatrix_e_ne {k j} (h : k ≠ j) : blockMatrix A A k j (unit _ _) = 0 := by
  rw [blockMatrix_eq, component_unit_ne A h, map_zero]

lemma blockMatrix_d (k j) {f : (WebComplexes .formal a b).homComplex u v} {g}
    (h : Homogeneous g f) :
    blockMatrix A B k j (∂₀ f) =
      (∑ i, differentialBlock B k i * blockMatrix A B i j f) -
      sign ℂ g • (∑ i, blockMatrix A B k i f * differentialBlock A i j) := by
  simp_rw [blockMatrix_eq, component_d A B k j h, d_webCategory, smul_zero, add_zero, map_sub,
    map_smul, map_sum, evalWebMap_mul, differentialBlock]

lemma blockMatrix_loc (k j) {f : (WebComplexes .formal a b).homComplex u v} {g}
    (h : Homogeneous g f) :
    ResolutionCube.Admissible (g + p j - q k) (blockMatrix A B k j f) :=
  evalWebMap_loc ((homogeneous_component_iff A B).mp h k j)

lemma blockMatrix_ext {f f' : (WebComplexes .formal a b).homComplex u v} {g} (h : Homogeneous g f)
    (h' : Homogeneous g f')
    (e : ∀ k j, blockMatrix A B k j f = blockMatrix A B k j f') : f = f' :=
  component_ext A B (fun k j =>
    evalWebMap_inj ((homogeneous_component_iff A B).mp h k j) ((homogeneous_component_iff A B).mp h' k j) (e k j))

lemma blockMatrix_surj (M : ∀ k j, (x j).Matrix (y k)) {g}
    (h : ∀ k j, ResolutionCube.Admissible (g + p j - q k) (M k j)) :
    ∃ f, Homogeneous g f ∧ ∀ k j, blockMatrix A B k j f = M k j := by
  choose t ht et using fun k j => evalWebMap_surj (h k j)
  refine ⟨assemble A B t, (homogeneous_component_iff A B).mpr (fun k j => ?_), fun k j => ?_⟩
  · rw [component_assemble]; exact ht ..
  · rw [blockMatrix_eq, component_assemble, et]

lemma pin_R (k j) (f : (WebComplexes .formal a b).homComplex u v) :
    component (reduceFrame A) (reduceFrame B) k j (map reductionFunctor f) =
      map reduceBase (component A B k j f) :=
  component_map A B reduceBase ..

lemma reduction_blockMatrix {f : (WebComplexes .formal a b).homComplex u v} {g}
    (h : Homogeneous g f) :
    map reductionFunctor f = 0 ↔ ∀ k j, ResolutionCube.Admissible (g - qDegree 4 + p j - q k)
      (blockMatrix A B k j f) := by
  have :
      map reductionFunctor f = 0 ↔ ∀ k j, component (reduceFrame A) (reduceFrame B) k j
        (map reductionFunctor f) = 0 :=
    ⟨by intro e; rw [e]; simp, fun e => component_ext (reduceFrame A) (reduceFrame B)
       (fun k j => by rw [e,map_zero])⟩
  rw [this]
  refine forall_congr' fun k => forall_congr' fun j => ?_
  rw [pin_R, reduction_evalWebMap ((homogeneous_component_iff A B).mp h k j), blockMatrix_eq]
  rw [show g + p j - q k - qDegree 4 = g - qDegree 4 + p j - q k by abel]

include A B in
lemma full_R : Function.Surjective (map reductionFunctor (x := u) (y := v)) := by
  intro f
  choose t ht using fun k j => reduction_full (component (reduceFrame A) (reduceFrame B) k j f)
  exact ⟨assemble A B t, component_ext (reduceFrame A) (reduceFrame B)
    (fun k j => by rw [pin_R,component_assemble,ht])⟩

section
variable {w₁ w₂ : WebComplexes .formal b c} {z₁ : L → Web b c} {z₂ : N → Web b c}
  (D : TermFrame w₁ z₁ r) (E : TermFrame w₂ z₂ s)

lemma blockMatrix_X (k : K × N) (j : J × L) (f : (WebComplexes .formal a b).homComplex u v)
    {g : (WebComplexes .formal b c).homComplex w₁ w₂} {i} (h : Homogeneous i g) :
    blockMatrix (stackFrame A D) (stackFrame B E) k j (map (stackFunctor .formal) (f ⊗₀ g)) =
      koszulSign i (p j.1) • stackMatrix (blockMatrix A B k.1 j.1 f) (blockMatrix D E k.2 j.2 g) :=
  (congrArg evalWebMap (component_box (stackBase .formal) A B D E k j f h hom_concentrated)).trans
    (by
    rw [map_smul, evalWebMap_X]; rfl)

lemma differentialBlock_X (k j : J × L) :
    differentialBlock (stackFrame A D) k j =
      stackMatrix (differentialBlock A k.1 j.1) (blockMatrix D D k.2 j.2 (unit _ _)) +
      sign ℂ (p j.1) • stackMatrix (blockMatrix A A k.1 j.1 (unit _ _))
        (differentialBlock D k.2 j.2) :=
  (congrArg evalWebMap (twist_box (stackBase .formal) A D k j hom_concentrated)).trans (by
    rw [map_add, map_smul, evalWebMap_X, evalWebMap_X]; rfl)

end

variable {w₁ w₂ : WebComplexes .formal c d} {z₁ : L → Web c d} {z₂ : N → Web c d}
  (D : TermFrame w₁ z₁ r) (E : TermFrame w₂ z₂ s)
  (l : m = a+c) (o : n = b+d)

lemma blockMatrix_Y (k : K × N) (j : J × L) (f : (WebComplexes .formal a b).homComplex u v)
    {g : (WebComplexes .formal c d).homComplex w₁ w₂} {i} (h : Homogeneous i g) :
    blockMatrix (sideFrame l o A D) (sideFrame l o B E) k j (map (sideFunctor l o .formal)
        (f ⊗₀ g)) =
      koszulSign i (p j.1) • sideMatrix l o (i + r j.2 - s k.2).2
        (blockMatrix A B k.1 j.1 f) (blockMatrix D E k.2 j.2 g) :=
  (congrArg evalWebMap (component_box (sideBase l o .formal) A B D E k j f h
        hom_concentrated)).trans (by
    rw [map_smul, evalWebMap_Y l o _ ((homogeneous_component_iff D E).mp h _ _)]; rfl)

private lemma local_pin_id (k j) : Homogeneous 0 (component A A k j (unit _ _)) := by
  by_cases h : k = j
  · subst k; rw [component_unit]; exact homogeneous_unit ..
  · rw [component_unit_ne A h]; exact Submodule.zero_mem _

lemma differentialBlock_Y (k j : J × L) :
    differentialBlock (sideFrame l o A D) k j =
      sideMatrix l o 0 (differentialBlock A k.1 j.1) (blockMatrix D D k.2 j.2 (unit _ _)) +
      sign ℂ (p j.1) • sideMatrix l o (step + r j.2 - r k.2).2
        (blockMatrix A A k.1 j.1 (unit _ _)) (differentialBlock D k.2 j.2) :=
  (congrArg evalWebMap (twist_box (sideBase l o .formal) A D k j hom_concentrated)).trans (by
    rw [map_add, map_smul, evalWebMap_Y l o _ (local_pin_id D _ _), evalWebMap_Y l o _
        (homogeneous_twist D _ _)]
    rfl)

structure FrameIso (A : TermFrame u x p) (B : TermFrame v y q) where
  reindex : J ≃ K
  degree_eq : ∀ j, p j = q (reindex j)
  webIso : ∀ j, WebIso (x j) (y (reindex j))
  differential_eq : ∀ j i t s, differentialBlock A j i t s = differentialBlock B (reindex j) (reindex i) ((webIso j).colorEquiv t) ((webIso i).colorEquiv s)

namespace FrameIso
variable {A B} (C : FrameIso A B)

private def target : TermFrame v x p :=
  ((B.reindex C.reindex).refit C.degree_eq).rebase (fun j => label _ (C.webIso j))

private lemma frameIso (j i) : A.twist j i = C.target.twist j i := by
  have eq : matrixClass .formal (C.webIso j).inDegree ⊚₀ twist A j i =
      twist B (C.reindex j) (C.reindex i) ⊚₀ matrixClass .formal (C.webIso i).inDegree := by
    apply evalWebMap_inj (homogeneous_mul (matrixClass_gr _) (homogeneous_twist A j i))
    · rw [add_comm, C.degree_eq, C.degree_eq]
      exact homogeneous_mul (homogeneous_twist B _ _) (matrixClass_gr _)
    · rw [evalWebMap_mul, evalWebMap_mul, evalWebMap_matrixClass, evalWebMap_matrixClass,
          WebIso.tensorMatrix_iff]
      exact C.differential_eq _ _
  unfold target
  rw [Decomposition.twist_rebase]
  change _ = _ ⊚₀ B.twist (C.reindex j) (C.reindex i) ⊚₀ _
  rw [label_val, ← inclusionMap_twist A, ← inclusionMap_twist B, ← inclusionMap_mul, ← eq,
      inclusionMap_mul, ← label_val,
    ChainIso.inv_val_assoc]

def layout : ChainIso (WebComplexes .formal a b) u v := A.lift _ C.frameIso

lemma leg (j) : C.layout.val ⊚₀ A.incl j = B.incl (C.reindex j) ⊚₀ (label _ (C.webIso j)).val :=
  A.lift_incl _ C.frameIso j

end FrameIso

variable {v' : WebComplexes .formal a b} {y' : N → Web a b}
  (F : TermFrame v' y' s)

lemma blockMatrix_square (j k l m)
    (p : WebIso (x j) (z l)) (q : WebIso (y k) (y' m))
    {L : (WebComplexes .formal a b).homComplex u w}
    {R : (WebComplexes .formal a b).homComplex v v'}
    (leg : L ⊚₀ A.incl j = C.incl l ⊚₀ (label _ p).val)
    (back : F.proj m ⊚₀ R = (label _ q).val ⊚₀ B.proj k)
    {f : (WebComplexes .formal a b).homComplex u v}
    {g : (WebComplexes .formal a b).homComplex w v'}
    (h : R ⊚₀ f = g ⊚₀ L) (t s) :
    blockMatrix A B k j f t s = blockMatrix C F m l g (q.colorEquiv t) (p.colorEquiv s) := by
  have he :
      matrixClass .formal q.inDegree ⊚₀ component A B k j f =
        component C F m l g ⊚₀ matrixClass .formal p.inDegree := by
    apply inclusionMap_bij.1
    rw [inclusionMap_mul, inclusionMap_mul, inclusionMap_component, inclusionMap_component,
        Decomposition.entry_eq, Decomposition.entry_eq,
      ← label_val, ← label_val, ← assoc, ← back, assoc, ← assoc R, h]
    simp_rw [assoc, leg]
  have := congrArg evalWebMap he
  rw [evalWebMap_mul, evalWebMap_mul, evalWebMap_matrixClass, evalWebMap_matrixClass,
      WebIso.tensorMatrix_iff] at this
  exact this ..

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

inductive SmoothingType
  | cup | cap | straight | bent

def removePair (k : ℕ) (w : List Bool) := w.take k ++ w.drop (k+2)

def Dyad (k : ℕ) (w : List Bool) :=
  k+2 ≤ w.length ∧ w[k]? = w[k+1]?

def Fits (k : ℕ) : SmoothingType → List Bool → List Bool → Prop
  | .cup, w, e => Dyad k e ∧ removePair k e = w
  | .cap, w, e => Dyad k w ∧ removePair k w = e
  | .straight, w, e => w = e
  | .bent, w, e => Dyad k w ∧ Dyad k e ∧ removePair k w = removePair k e

def localBit (k : ℕ) : SmoothingType → List Bool → Bool
  | .cup, e | .bent, e => e[k]?.getD false
  | _, _ => false

variable {k : ℕ} {w e e' : List Bool} {p : SmoothingType}

lemma getElem?_append {α : Type*} (u v : List α) (k : ℕ) :
    (u ++ v)[u.length + k]? = v[k]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

lemma Dyad.lo (h : Dyad k w) (u) : Dyad k (w ++ u) :=
  let hl := h.1
  ⟨by rw [List.length_append]; omega, by
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), h.2]⟩

lemma Dyad.hi (h : Dyad k w) (u : List Bool) : Dyad (u.length+k) (u ++ w) :=
  let hl := h.1
  ⟨by rw [List.length_append]; omega, by rw [add_assoc, getElem?_append, getElem?_append, h.2]⟩

lemma Dyad.removePair_lo (h : Dyad k w) (u) : removePair k (w ++ u) = removePair k w ++ u := by
  unfold removePair
  have := h.1
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length h.1,
    List.append_assoc]

lemma removePair_hi (u w : List Bool) :
    removePair (u.length+k) (u ++ w) = u ++ removePair k w := by
  induction u with
  | nil => simp
  | cons a u ih =>
    unfold removePair at *
    simp only [List.length_cons, List.cons_append, Nat.succ_add,
      List.take_succ_cons, List.drop_succ_cons, ih]

lemma Fits.lo (h : Fits k p w e) (u) : Fits k p (w ++ u) (e ++ u) := by
  cases p
  · exact ⟨h.1.lo _, by rw [h.1.removePair_lo, h.2]⟩
  · exact ⟨h.1.lo _, by rw [h.1.removePair_lo, h.2]⟩
  · exact congrArg (· ++ u) h
  · exact ⟨h.1.lo _, h.2.1.lo _, by rw [h.1.removePair_lo, h.2.1.removePair_lo, h.2.2]⟩

lemma Fits.hi (h : Fits k p w e) (u : List Bool) :
    Fits (u.length+k) p (u ++ w) (u ++ e) := by
  cases p
  · exact ⟨h.1.hi _, by rw [removePair_hi, h.2]⟩
  · exact ⟨h.1.hi _, by rw [removePair_hi, h.2]⟩
  · exact congrArg (u ++ ·) h
  · exact ⟨h.1.hi _, h.2.1.hi _, by rw [removePair_hi, removePair_hi, h.2.2]⟩

lemma Fits.resolution_lo (h : Fits k p w e) (u) : localBit k p (e ++ u) = localBit k p e := by
  cases p
  · have := h.1.1
    rw [localBit, localBit, List.getElem?_append_left (by omega)]
  · rfl
  · rfl
  · have := h.2.1.1
    rw [localBit, localBit, List.getElem?_append_left (by omega)]

lemma resolution_hi (u : List Bool) :
    localBit (u.length+k) p (u ++ e) = localBit k p e := by
  cases p <;> simp [localBit, getElem?_append]

lemma Dyad.unique (h : Dyad k e) (g : Dyad k e')
    (peek : e[k]?.getD false = e'[k]?.getD false) (r : removePair k e = removePair k e') :
    e = e' := by
  induction k generalizing e e' with
  | zero =>
    match e, e' with
    | [],_ | [_],_ => simp [Dyad] at h
    | _,[] | _,[_] => simp [Dyad] at g
    | _::_::_,_::_::_ =>
      simp [Dyad] at h g peek
      simp [removePair] at r
      simp [← h, ← g, peek, r]
  | succ k ih =>
    match e,e' with
    | [],_ => simp [Dyad] at h
    | _,[] => simp [Dyad] at g
    | _::_, _::_ =>
      simp [Dyad] at h g peek
      simp [removePair] at r
      rw [r.1, ih h g peek r.2]

lemma Fits.unique (h : Fits k p w e) (g : Fits k p w e')
    (b : localBit k p e = localBit k p e') : e = e' := by
  cases p
  · exact h.1.unique g.1 b (h.2.trans g.2.symm)
  · exact h.2.symm.trans g.2
  · exact (Eq.symm h).trans g
  · exact h.2.1.unique g.2.1 b (h.2.2.symm.trans g.2.2)

variable {m n : ℕ}

lemma removePair_ofFn (i : Position n) (x : Orientations (n+2)) :
    removePair i.val (List.ofFn x) = List.ofFn (x ∘ i.skipPair) := by
  have h := i.isLt
  unfold removePair
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]
    omega
  intro j h₁ h₂
  rw [List.getElem_ofFn, Function.comp_apply]
  by_cases hj : j < i.val
  · rw [List.getElem_append_left (by rw [List.length_take, List.length_ofFn]; omega),
      List.getElem_take, List.getElem_ofFn]
    congr 1
    exact Fin.ext (ite_eq_left hj).symm
  · rw [List.getElem_append_right (by rw [List.length_take, List.length_ofFn]; omega),
      List.getElem_drop, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [Position.skipPair, List.length_take, List.length_ofFn, ite_eq_right hj]
    omega

lemma getElem?_ofFn {α : Type} (x : Fin n → α) (j : Fin n) :
    (List.ofFn x)[j.val]? = some (x j) := by
  rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]

lemma dyad_ofFn (i : Position n) (x : Orientations (n+2)) :
    Dyad i.val (List.ofFn x) ↔ x i.top = x i.bot := by
  rw [Dyad, List.length_ofFn, and_iff_right (by have := i.isLt; omega),
    show (List.ofFn x)[i.val]? = some (x i.top) from getElem?_ofFn x i.top,
    show (List.ofFn x)[i.val+1]? = some (x i.bot) from getElem?_ofFn x i.bot,
    Option.some.injEq]

structure HasSmoothingType (k : ℕ) (p : SmoothingType) (X : Diagram.Resolution m n) : Prop where
  flat : MultiplicityFree (counts X)
  support : ∀ x y, 0 < counts X x y ↔ Fits k p (List.ofFn x) (List.ofFn y)

lemma straight_id (k n) : HasSmoothingType k .straight (Diagram.identityResolution n) where
  flat := by rw [counts_identity]; exact multiplicityFree_identity _
  support x y := by
    rw [counts_identity, Matrix.one_apply, Fits, List.ofFn_inj]
    split <;> simp [*]

lemma fits_up (i : Position n) (x y) :
    0 < cupMatrix i x y ↔ Fits i.val .cup (List.ofFn x) (List.ofFn y) := by
  rw [cupMatrix_apply, Fits, dyad_ofFn, removePair_ofFn, List.ofFn_inj]
  simp only [exists_extension_iff]
  split <;> simp_all

lemma hasSmoothingType_arc (i : Position n) : HasSmoothingType i.val .cup (cupResolution i) where
  flat := by rw [counts_cup]; exact multiplicityFree_cup _
  support x y := by rw [counts_cup,fits_up]

lemma hasSmoothingType_cap (i : Position n) : HasSmoothingType i.val .cap (capResolution i) where
  flat := by rw [counts_cap]; exact fun _ _ => multiplicityFree_cup _ _ _
  support x y := by rw [counts_cap]; exact fits_up i y x

lemma hasSmoothingType_bend (i : Position n) : HasSmoothingType i.val .bent (turnback i) where
  flat := by rw [counts_turnback]; exact multiplicityFree_turnback _
  support x y := by
    rw [counts_turnback, turnbackMatrix_pos_iff, Fits, dyad_ofFn, dyad_ofFn, removePair_ofFn,
        removePair_ofFn, List.ofFn_inj]

lemma HasSmoothingType.fits {X : Diagram.Resolution m n} (h : HasSmoothingType k p X)
    (s : X.State) :
    Fits k p (leftBoundary s) (rightBoundary s) :=
  (h.support _ _).mp (counts_pos_of_state s)

variable {a b : BoundaryDegree} {x y : Web a b}

lemma HasSmoothingType.thin (h : HasSmoothingType k p x.diagram) : CircleFree x := by
  intro s t a
  obtain ⟨w, e⟩ := (Diagram.aligned_iff _ _).mp a
  exact congrArg Subtype.val (Fintype.card_le_one_iff.mp
    ((counts_apply x.diagram (Diagram.sourceColors s) (Diagram.targetColors s)) ▸ h.flat _ _)
    (⟨s, rfl, rfl⟩ : StatesWithEnds x.diagram (Diagram.sourceColors s) (Diagram.targetColors s))
    ⟨t, w.symm, e.symm⟩)

lemma HasSmoothingType.colors_injective (h : HasSmoothingType k p x.diagram) {s t : x.BinaryColoring}
    (w : leftBoundary s = leftBoundary t) (b : localBit k p (rightBoundary s) =
        localBit k p (rightBoundary t)) : s = t :=
  h.thin ((WebSector.aligned_iff ..).mpr
    ⟨w, (h.fits s).unique (w.symm ▸ h.fits t) b⟩)

lemma HasSmoothingType.runs (h : HasSmoothingType k p y.diagram)
    (f : ∀ s : x.BinaryColoring, Fits k p (leftBoundary s) (rightBoundary s)) : ExtendsColors x y := by
  intro s
  obtain ⟨⟨t, w, e⟩⟩ :=
    counts_pos_iff.mp ((h.support (Diagram.sourceColors s) (Diagram.targetColors s)).mpr (f s))
  exact ⟨t, (Diagram.aligned_iff ..).mpr ⟨w.symm, e.symm⟩⟩

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
