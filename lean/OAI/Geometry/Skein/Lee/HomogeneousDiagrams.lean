import OAI.Geometry.Skein.DiagramComposition
import OAI.Geometry.Skein.Lee.QuarterTurn

/-!
Projection onto a fixed degree modulo four produces homogeneous homotopies. Horizontal composition
adds degrees, so the grading extends to words of elementary diagrams.
-/

/-! ## Lifting from ξ-shear to T-weight for **open** objects -/

namespace OAI.Geometry.Skein.Lee.ModFour

open Function Matrix Finset Equiv Fintype
open scoped Matrix BigOperators
noncomputable section

open Classical
open Complexes Complexes.Matching Complexes.GradedSum GradedSum Complexes.ChainComplex
variable {A B : Type} [Fintype A] [Finite B] [DecidableEq A]
variable {P Q R : Complexes.ChainComplex A B}

def HomogeneousDifferential (P : Complexes.ChainComplex A B) : Prop := BlockHomogeneous 0 P.d

abbrev HomogeneousHomotopy (P Q : Complexes.ChainComplex A B) (h q : ℤ) (f g : P.Matrices Q) :=
  ∃ k, k ∈ P.filteredMaps Q (h-1) q ∧ BlockHomogeneous q k ∧ f-g = P.homDifferential Q (h-1) k

namespace ChainComplex

variable {p q h : ℤ} {f : P.Matrices Q} {g : Q.Matrices R} {f' : P.Matrices Q}
variable (a : HomogeneousDifferential P) (b : HomogeneousDifferential Q)
include a b
lemma projectBlocks_diff {v : ℤ} {f : P.Matrices Q} (h : ℤ) :
    projectBlocks v (P.homDifferential Q h f) = P.homDifferential Q h (projectBlocks v f) := by
 rw [homDifferential_apply, homDifferential_apply, projectBlocks_sub, projectBlocks_smul]
 congr 1
 · simpa using projectBlocks_right (b := v) (m := f) b
 simpa using congrArg (χ h • ·) (projectBlocks_left (a := v) (n := f) a)

lemma projectBlocks_mem_hom {k : P.Matrices Q} (u : k ∈ P.Hom Q h q) (i : ℤ) :
    projectBlocks i k ∈ P.Hom Q h q := by
 refine ⟨projectBlocks_filtered u.1 i, ?_⟩
 change P.homDifferential Q h _ = 0
 rw [← projectBlocks_diff a b h, show P.homDifferential Q h k = 0 from u.2]
 apply GradedSum.by_row; intro i j; rw [row_zero, block_projectBlocks, row_zero, _root_.map_zero]

/-- Every sheared homotopic-equation homotopy of polynomial maps, including outside homogeneous
shift constraints in homological direction, can be strictly within that ℂ[T]-Hom. -/
theorem exists_homogeneous_homotopy (u : BlockHomogeneous q f) (v : BlockHomogeneous q f')
    (w : Homotopic P Q h q f f') :
    HomogeneousHomotopy P Q h q f f' := by
 obtain ⟨k, t, e⟩ := w; refine ⟨projectBlocks q k, projectBlocks_filtered t q, homogeneous_projectBlocks t q, ?_⟩
 rw [← projectBlocks_diff a b _, ← e, projectBlocks_sub, projectBlocks_eq_self u,
     projectBlocks_eq_self v]

end ChainComplex

end

end OAI.Geometry.Skein.Lee.ModFour

namespace OAI.Geometry.Skein.Lee.ModFour

open Function Finset Equiv Fintype Matrix
open scoped BigOperators Matrix
noncomputable section

open Complexes Complexes.Matching Complexes.GradedSum ColoringSystem
open Classical
open Equiv Equiv.Perm Sum Complexes.OrbitColoring
open ColorReversal
namespace ColorReversal
variable {C D : ColoringSystem} {A B : Type} [Fintype A] [Fintype B]

lemma invariant_under_reindex (k : NaturalEquiv C D) (p : C.Coordinates A) (v : D.Coordinates B)
    (q : ℤ) (f : Amplitude (D.Colorings Bool)) : ReversalLaw q p (f ∘ k.equiv Bool) ↔
      ReversalLaw q v f := by
 rw [pullback_iff]; exact ⟨reversalLaw_change_coordinates _ _, reversalLaw_change_coordinates _ _⟩

end ColorReversal
namespace Closure
variable {A B W : Type} (M N : Matching (A⊕ W) (B⊕ W)) [Fintype W]

private abbrev originalEndpoints := Endpoints M N

private abbrev tracedEndpoints := Endpoints M.traceMatching N.traceMatching

private def reassociate : Closure.originalEndpoints M N≃ Closure.tracedEndpoints M N :=
  sumCongr (sumAssoc A W M.Interior) (sumAssoc B W N.Interior)

private def swapTracePoints (a : Closure.originalEndpoints M N) := match a with
  | .inl (.inl (.inr u)) => targetPoint M N (inr u)
  | .inr (.inl (.inr u)) => sourcePoint M N (inr u)
  | other => other

private def tracedPermutation : Perm (Closure.originalEndpoints M N) :=
  permCongr ((Closure.reassociate M N).symm) (Matching.closurePermutation M.traceMatching
      N.traceMatching)

private lemma tracedPermutation_apply (x) :
    Closure.tracedPermutation M N x = Closure.swapTracePoints M N
      (Matching.closurePermutation M N x) := by
  rcases x with x|x
  · change (Closure.reassociate M N).symm (Matching.closurePermutation M.traceMatching N.traceMatching (inl ((sumAssoc A W M.Interior) x)))=_; erw [closurePermutation_left,strands_trace,closurePermutation_left]; rcases M.strands x with (a|a)|a <;> rfl
  obtain ⟨x, rfl⟩ := N.strands.surjective x
  change (Closure.reassociate M N).symm (Matching.closurePermutation M.traceMatching N.traceMatching (inr ((sumAssoc B W N.Interior) (N.strands x))))=_; erw [closurePermutation_right,← strands_trace N, Equiv.symm_apply_apply,closurePermutation_right,Equiv.symm_apply_apply]; rcases x with (a|a)|a <;> rfl

private abbrev leftTracePoint (x : W) := sourcePoint M N (inr x)

private abbrev rightTracePoint (x : W) := targetPoint M N (inr x)

private lemma disjoint_trace_swaps :
    DisjointSwaps (Matching.closurePermutation M N) (Closure.tracedPermutation M N) Finset.univ
      (Closure.leftTracePoint M N) (Closure.rightTracePoint M N) where
  move w _ := by rw [Closure.tracedPermutation_apply,apply_symm_apply];rfl
  return_ w _ := by rw [Closure.tracedPermutation_apply,apply_symm_apply];rfl
  stay x z := by rw [Closure.tracedPermutation_apply,apply_symm_apply]; rcases x with ((a|w)|t)|((b|w)|t) <;> first|rfl|exact False.elim ((z w (by simp)).1 rfl)|exact False.elim ((z w (by simp)).2 rfl)

omit [Fintype W] in
private lemma injective_tracePoints :
    Injective (Sum.elim (Closure.leftTracePoint M N) (Closure.rightTracePoint M N)) := by
  rintro (a|a) (b|b) t <;> simp [Closure.leftTracePoint,Closure.rightTracePoint,sourcePoint,targetPoint] at t <;> rw [t]

private def traceCoordinates :
    NaturalEquiv (M.traceMatching.pairSystem N.traceMatching)
      (system (Closure.tracedPermutation M N)) :=
  NaturalEquiv.trans (orbitEquiv M.traceMatching N.traceMatching) {
    equiv X := {
      toFun t := ⟨t.val ∘ Closure.reassociate M N, fun i => by
        change t.val ((Closure.reassociate M N) ((Closure.reassociate M N).symm
              (Matching.closurePermutation M.traceMatching N.traceMatching
                (Closure.reassociate M N i)))) = _
        rw [apply_symm_apply]; exact t.prop _⟩
      invFun t := ⟨t.val ∘ (Closure.reassociate M N).symm, fun i => by
        obtain ⟨i, rfl⟩ := (Closure.reassociate M N).surjective i; exact (t.prop i).trans ((congrArg t.val ((Closure.reassociate M N).symm_apply_apply _)).symm)⟩
      left_inv _ := Subtype.ext (funext fun i => congrArg _ ((Closure.reassociate M N).apply_symm_apply i))
      right_inv _ := Subtype.ext (funext fun i => congrArg _ ((Closure.reassociate M N).symm_apply_apply i)) }
    natural _ _ := rfl }

variable {M N}
variable [Fintype A] [Finite B]

omit [Finite B] in
private lemma multiSaddle_trace {f : StateMatrix M N} (h : f ∈ supportedMaps M N) :
    MultiSaddleMap (Matching.closurePermutation M N) (Closure.tracedPermutation M N) Finset.univ
      (Closure.leftTracePoint M N) (Closure.rightTracePoint M N)
    (normalizedEntry f ∘ ((orbitEquiv M N).equiv Bool).symm) (normalizedEntry (traceMatrix f) ∘
        ((Closure.traceCoordinates M N).equiv Bool).symm) where
  miss b t := by
    obtain ⟨i, rfl⟩ := ((Closure.traceCoordinates M N).equiv _).surjective b
    erw [Function.comp_apply, Equiv.symm_apply_apply]; unfold normalizedEntry
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    apply h
    rintro m; obtain ⟨w, _, v⟩ := t; exact v (congrFun m.1 (inr w))
  same i j u e := by
    obtain ⟨a, rfl⟩ := ((Closure.traceCoordinates M N).equiv _).surjective j; obtain ⟨j, rfl⟩ := ((orbitEquiv M N).equiv _).surjective i
    erw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have h (w) :
        a.source.inside (Sum.inl w : W⊕ M.Interior) = a.target.inside (Sum.inl w : W⊕ N.Interior) :=
      u w (by simp)
    have v (x : Closure.tracedEndpoints M N) :
        j.colors ((Closure.reassociate M N).symm x) = a.colors x := by
      obtain ⟨x, rfl⟩ := (Closure.reassociate M N).surjective x; rw [Equiv.symm_apply_apply]; exact congrFun e x
    have l : j.source.L = (M.untraceColoring a.source).L := funext <| by rintro (b|b); exacts [v (sourcePoint _ _ b),v (leftInterior _ _ (show M.traceMatching.Interior from inl b))]
    have p : j.target.R= (N.untraceColoring a.target).R := funext <| by rintro (b|b); exacts [v (targetPoint _ _ b),v (rightInterior _ _ (show N.traceMatching.Interior from inl b))]
    have L : j.source=M.untraceColoring a.source := Coloring.ext_of_eq (congrFun l) (fun b : B ⊕ W => by rw [j.right_eq,p]; rcases b with b|b; exacts [(congrFun a.right_eq b).symm,(h b).symm]) (fun b=>v (leftInterior _ _ (show M.traceMatching.Interior from inr b)))
    have R : j.target=N.untraceColoring a.target := Coloring.ext_of_eq (fun b : A⊕ W=> by rw [← j.left_eq,l]; rcases b with b|b; exacts [congrFun a.left_eq b,h b]) (congrFun p) (fun b=> v (rightInterior _ _ (show N.traceMatching.Interior from inr b)))
    unfold normalizedEntry; rw [L, R]
    have t :
        boundaryFactor (M.untraceColoring a.source).L = boundaryFactor a.source.L*boundaryFactor
          (a.source.inside ∘ (inl : W→ W⊕ M.Interior)) :=
      Fintype.prod_sum_type (fun i => leeRoot ((M.untraceColoring a.source).L i))
    rw [t]; change f _ _ / _ = boundaryFactor (a.source.inside ∘(inl : W→ W⊕ M.Interior))*_; field_simp

variable [DecidableEq A] [DecidableEq W]

theorem homogeneous_trace (P : Decomposition M) (Q : Decomposition N)
    (P' : Decomposition M.traceMatching) (Q' : Decomposition N.traceMatching)
    {q} {f : StateMatrix M N} (w : f ∈ Matching.filteredMaps M N q) (e : Homogeneous P Q q f) :
    Homogeneous P' Q' q (traceMatrix f) := by
 apply (reversalLaw_of_grade P' Q' (Matching.mem_filteredMaps_iff.mp (traceMatrix_filtered w)).1).mp
 let Y := OrbitColoring.orbitCoordinates (Closure.tracedPermutation M N)
 erw [← invariant_under_reindex (Closure.traceCoordinates M N).symm Y
     (ClosedColoring.componentCoordinates ..) (q-Fintype.card A)]
 have h :=
   multiSaddle_homogeneous (Closure.injective_tracePoints M N) (disjoint_trace_swaps M N)
     (Closure.multiSaddle_trace (Matching.mem_filteredMaps_iff.mp w).1)
    ((invariant_under_reindex (orbitEquiv M N).symm (OrbitColoring.orbitCoordinates (Matching.closurePermutation M N)) (ClosedColoring.componentCoordinates ..) _ _).mpr
      ((reversalLaw_of_grade P Q (Matching.mem_filteredMaps_iff.mp w).1).mpr e))
 rw [Fintype.card_sum, Nat.cast_add, Finset.card_univ] at h
 rw [show q - ((Fintype.card A : ℤ) + Fintype.card W) + Fintype.card W = q -
     Fintype.card A by omega] at h
 exact h

end Closure
namespace TensorProduct
variable {A B C D : Type} [Fintype A] [Fintype C] [Finite B] [Finite D]
             [DecidableEq A] [DecidableEq C]
variable {M K : Matching A B} {N L : Matching C D}

omit [DecidableEq A] [DecidableEq C] in
lemma pairing {Y Z : ColoringSystem} {p q : ℤ} (A' : Y.Coordinates A) (C' : Z.Coordinates C)
    {f g} (h : ReversalLaw p A' f) (k : ReversalLaw q C' g) :
    ReversalLaw (p+q) (ColoringSystem.prodCoordinates A' C') (fun x :
        (ColoringSystem.prod Y Z).Colorings Bool => f x.1 * g x.2) := by
 intro t
 let i : Colors A := t ∘ inl
 let j : Colors C := t ∘ inr
 change A'.pull f (Bool.not∘ i) * C'.pull g (Bool.not∘ j) = _ * (A'.pull f i*C'.pull g j)
 rw [h i, k j, phase_add, show ModFour.signProduct t = ModFour.signProduct i*ModFour.signProduct
     j from Fintype.prod_sum_type (fun x => sign (t x))]
 ring

lemma pairing' (P : Decomposition M) (S : Decomposition N) (R : Decomposition K)
    (T : Decomposition L)
    (V : Decomposition (M.union N)) (U : Decomposition (K.union L)) {q p}
    {f : StateMatrix M K} {g : StateMatrix N L} (w : f ∈ Matching.filteredMaps M K p)
    (y : g ∈ Matching.filteredMaps N L q) (i : Homogeneous P R p f) (j : Homogeneous S T q g) :
    Homogeneous V U (p+q) (tensorMatrix f g) := by
 apply (reversalLaw_of_grade V U (Matching.mem_filteredMaps_iff.mp
       (Matching.tensor_filtered w y)).1).mp
 erw [← invariant_under_reindex (unionPairEquiv (M := M) (K := K) (N := N) (L := L))
     (ColoringSystem.prodCoordinates (ClosedColoring.componentCoordinates P R)
       (ClosedColoring.componentCoordinates S T)) (ClosedColoring.componentCoordinates V U)]
 have h :
     Matching.normalizedEntry (tensorMatrix f g) ∘ unionPairEquiv.equiv Bool =
       (fun c : (prod (pairSystem M K) (pairSystem N L)).Colorings Bool => Matching.normalizedEntry
         f c.1*Matching.normalizedEntry g c.2) := by
    ext c
    change tensorMatrix f g ((unionEquiv K L _) _) ((unionEquiv M N _) _) / boundaryFactor _ = _*_
    rw [tensor_get]; have l : boundaryFactor (unionColoring M N c.1.source c.2.source).L = boundaryFactor c.1.source.L*boundaryFactor c.2.source.L := Fintype.prod_sum_type (fun i => leeRoot ((unionColoring M N c.1.source c.2.source).L i))
    exact (congrArg (_/·) l).trans (div_mul_div_comm ..).symm
 erw [h, Fintype.card_sum, Nat.cast_add, show p+q-(↑(@Fintype.card A _) +↑(@Fintype.card C _)) =
     p-card A+(q-card C) by abel]
 exact pairing _ _ ((reversalLaw_of_grade P R (Matching.mem_filteredMaps_iff.mp w).1).mpr i)
   ((reversalLaw_of_grade S T (Matching.mem_filteredMaps_iff.mp y).1).mpr j)

end TensorProduct
namespace Renaming
variable {A B C D : Type} [Fintype A] [Finite B] [Fintype C] [Finite D]
             [DecidableEq A] [DecidableEq C]
variable {M K : Matching A B} {N L : Matching C D}

omit [Finite B] [Finite D] [DecidableEq A] [DecidableEq C] in
private lemma boundaryFactor_reindex {a : A≃C} {b:B≃ D} (f : M.BoundaryReindex N a b) (d : M.State) : boundaryFactor ((f.colorEquiv Bool d).L)=boundaryFactor d.L := Eq.symm <| Eq.trans
 (show boundaryFactor d.L = ∏ i, leeRoot ((f.colorEquiv Bool d).L (a i)) from Finset.prod_congr rfl
     fun _ _ => congrArg leeRoot (f.left_eq d _).symm)
 (a.prod_comp fun i => leeRoot ((f.colorEquiv Bool d).L i))

omit [Finite D] in
theorem homogeneous_reindex (P : Decomposition M) (S : Decomposition N) (R : Decomposition K)
    (T : Decomposition L)
    {a : A ≃ C} {b : B ≃ D} (f : M.BoundaryReindex N a b)(g : K.BoundaryReindex L a b)
    {x : StateMatrix N L} {q} (h : x ∈ Matching.filteredMaps N L q) (v : Homogeneous S T q x) :
    Homogeneous P R q (f.pullback g x) := by
  apply (reversalLaw_of_grade P R (Matching.mem_filteredMaps_iff.mp (f.pullback_filtered g h)).1).mp
  have i :
      Matching.normalizedEntry (f.pullback g x) = Matching.normalizedEntry x ∘
        (f.pairEquiv g).equiv Bool :=
    funext fun d => by
    change _/boundaryFactor d.source.L = x _ _ / boundaryFactor (f.colorEquiv Bool d.source).L; rw [boundaryFactor_reindex f];rfl
  erw [i]; erw [invariant_under_reindex (f.pairEquiv g) (ClosedColoring.componentCoordinates P R) (ClosedColoring.componentCoordinates S T), card_congr a]; exact (reversalLaw_of_grade S T (Matching.mem_filteredMaps_iff.mp h).1).mpr v

end Renaming

variable {A B C D E F A' C' : Type} [Fintype A][Finite B][Fintype C][Finite D][Fintype E][Finite F]
  [Fintype A'][Finite C']
variable [DecidableEq A][DecidableEq C][DecidableEq E][DecidableEq A']

def PreservesGrade (U : MatchingOperation A B C D) : Prop :=
  ∀ {M N : Matching A B} {x : M.StateMatrix N} {q} ,
    x ∈ Matching.filteredMaps M N q→Homogeneous (Decomposition.choose M)
      (Decomposition.choose N) q x→ Homogeneous (Decomposition.choose (U.obj M))
      (Decomposition.choose (U.obj N)) q (U.restrictMatrix x)

def AddsGrades (U : TensorOperation A B C D E F) : Prop :=
  ∀ {M N : Matching A B} {X Y : Matching C D} {x : M.StateMatrix N} {y : X.StateMatrix Y} {q p},
    x ∈ Matching.filteredMaps M N q→y ∈ Matching.filteredMaps X Y p →
      Homogeneous (Decomposition.choose M) (Decomposition.choose N) q x →
      Homogeneous (Decomposition.choose X) (Decomposition.choose Y) p y →
      Homogeneous (Decomposition.choose _) (Decomposition.choose _) (q+p) (U.lift _ _ _ _ x y)

lemma trace_preservesGrade (W : Type) [Fintype W] [DecidableEq W] :
    PreservesGrade (MatchingOperation.trace A B W) := by
  intro _ _ _ _ w t; exact  Closure.homogeneous_trace _ _ _ _ w t

lemma rename_preservesGrade (a : A≃C) (b : B ≃ D) :
    PreservesGrade (MatchingOperation.rename a b) := by
  intro M N x _ w t; exact  Renaming.homogeneous_reindex (Decomposition.choose (Matching.rename _ _ _)) (Decomposition.choose M) (Decomposition.choose (Matching.rename _ _ _)) (Decomposition.choose N) (M.renameEquiv a b).symm (N.renameEquiv a b).symm w t

lemma comp_preservesGrade {U : MatchingOperation A B C D} {V : MatchingOperation C D E F}
    (u : PreservesGrade U) (v : PreservesGrade V) :
    PreservesGrade (U.comp V) := by
  intro _ _ _ _ w t; exact  v (U.filtered w) (u w t)

lemma tensor_addsGrades : AddsGrades (TensorOperation.disjointUnion A B C D) := by
  intro M N X Y x y _ _ w i g q; exact  TensorProduct.pairing' _ _ _ _ _ _ w i g q

lemma postcompose_addsGrades {U : TensorOperation A B C D E F} {V : MatchingOperation E F A' C'}
    (u : AddsGrades U) (v : PreservesGrade V) :
    AddsGrades (TensorOperation.postcompose U V) := by
  intro _ _ _ _ _ _ _ _ w i k g; exact  v (U.filtered w i) (u w i k g)

end

end OAI.Geometry.Skein.Lee.ModFour

namespace OAI.Geometry.Skein.Lee.Diagram

open Function Equiv Equiv.Perm Matrix Finset Fintype
open scoped Matrix BigOperators
noncomputable section

open Complexes Complexes.Matching ModFour ModFour.GradedSum Complexes.GradedSum
  Complexes.ChainComplex ModFour.ColorReversal
open Classical
open Tangle Tangle.Boundary
section
variable {A B : Type} [DecidableEq A][Fintype A][Finite B]
variable {M N : Matching A B} {P Q : Complexes.ChainComplex A B}

omit [Finite B] in
lemma homogeneous_matching {V : Type} [Fintype V] (k : (M.pairSystem N).Coordinates V)
    {p : StateMatrix M N} (h : p ∈ Matching.filteredMaps M N (Matching.minimalDegree A V)) :
    Homogeneous (Decomposition.choose _) (Decomposition.choose _) (Matching.minimalDegree A V)
      p := by
 have := sub_project_filtered (Decomposition.choose _) (Decomposition.choose _) h
 have s : p = project _ _ (Matching.minimalDegree A V) p :=
   sub_eq_zero.mp (Matching.eq_zero_below_minimum k (by omega) this)
 exact Eq.mp (congrArg (Homogeneous _ _ _) s.symm) <| homogeneous_project _ _ (Matching.mem_filteredMaps_iff.mp h).1

lemma homogeneous_zeroDifferential (M : Complexes.GradedSum A B) :
    HomogeneousDifferential (zeroDifferential M) := by
  change BlockHomogeneous 0 (0 : M.Maps M); apply BlockHomogeneous.zero

end

namespace Composition
variable {A B C D E F : Type} [Fintype A][Finite B][Fintype C][Finite D][Fintype E][Finite F]
variable [DecidableEq A][DecidableEq C][DecidableEq E]

omit [Finite B] in
lemma smul {M N : Matching A B} (P : Decomposition M) (Q : Decomposition N) (s : ℂ)
    {g : StateMatrix M N} {p : ℤ}(h : Homogeneous P Q p g) : Homogeneous P Q p (s•g) := by
 rw [Homogeneous, map_smul, h]; exact smul_comm ..

variable {Z : TensorOperation A B C D E F} {M N : Complexes.GradedSum A B}
  {X Y : Complexes.GradedSum C D}

lemma homogeneous_tensorMap (t : AddsGrades Z) {h p q b}
    {f : M.Maps N} {g : X.Maps Y}
    (i : f ∈ M.filteredMaps N h p) (j : g ∈ X.filteredMaps Y b q) (w : BlockHomogeneous p f)
      (k : BlockHomogeneous q g) : BlockHomogeneous (p+q) (Z.gradedTensorMap b f g) := by
 rintro ⟨x, y⟩ ⟨z, v⟩
 erw [Z.row_mix]

 apply smul
 convert t ?_ ?_ (w x z) (k y v) using 1 <;>  first | apply ((GradedSum.mem_filteredMaps_iff.mp i).filtered) | apply ((GradedSum.mem_filteredMaps_iff.mp j).filtered) | solve | (simp only [TensorOperation.gradedTensor]; abel_nf) -- Orientation indices reversed.
lemma homogeneous_id {P : Complexes.ChainComplex A B} [DecidableEq P.gradedSum.State] :
    BlockHomogeneous 0 (1 : P.Matrices P) :=
  BlockHomogeneous.one _

lemma homogeneous_tensorComplex {M : Complexes.ChainComplex A B} {X : Complexes.ChainComplex C D}
    (t : AddsGrades Z) (w : HomogeneousDifferential M) (h : HomogeneousDifferential X) :
    HomogeneousDifferential (Z.tensorComplex M X) := by
  unfold HomogeneousDifferential; rw [TensorOperation.tensor_d]
  change GradedSum.BlockHomogeneous (M := Z.gradedTensor M.gradedSum X.gradedSum)
    (N := Z.gradedTensor M.gradedSum X.gradedSum) 0 _
  exact GradedSum.BlockHomogeneous.add
    (by simpa only [Int.reduceAdd] using homogeneous_tensorMap t M.d_filtered one_filtered w (homogeneous_id (P := X)))
    (by simpa only [Int.reduceAdd] using homogeneous_tensorMap t one_filtered X.d_filtered (homogeneous_id (P := M)) h)

end Composition

variable {n : ℕ}

lemma homogeneous_crossing (i : Position n) (e : Bool) (k : ℤ) :
    HomogeneousDifferential (shiftedCrossing i e k) := by
  let S := crossingTerms i e k
  let Z := (shiftedCrossing i e k)
  have ξ : ∀ u v : Z.gradedSum.Vertex, ¬(u = false ∧ v = true) → row Z.d v u = 0 := by
    intro u v p; apply Matrix.ext; intro x y; exact ite_eq_right p
  intro x y
  by_cases h : y = false ∧ x = true; swap
  · rw [ξ _ _ h]; simpa only [GradedSum.row_zero] using BlockHomogeneous.zero Z.gradedSum Z.gradedSum 0 x y
  obtain ⟨rfl, rfl⟩ := h
  have m := (GradedSum.mem_filteredMaps_iff.mp Z.d_filtered).filtered true false
  let V := Z.gradedSum.resolution
  let P := Matching.orbitCoordinates (V false) (V true)
  change Homogeneous (Decomposition.choose _) (Decomposition.choose _) _
    (GradedSum.row Z.d true false)
  have t : (0:ℤ) + Z.gradedSum.q false - Z.gradedSum.q true = 1 := by dsimp [Z,Diagram.shiftedCrossing]; simp [crossingTerms,quantumShift]
  have ℓ :
      1 = minimalDegree (boundary (n+2)).Points (OrbitColoring.Orbits
          (Matching.closurePermutation (V false) (V true))) := by
    cases e
    · exact SaddleColoring.minimalDegree_eq_one i P
    · let R :
          CircleCoordinates (V false) (V true) (minimalDegree (boundary (n+2)).Points
              (OrbitColoring.Orbits (Matching.closurePermutation (V false) (V true)))) :=
            ⟨_, P, rfl⟩
      let K := R.reverse.coordinates
      exact SaddleColoring.minimalDegree_eq_one i K
  rw [t, ℓ]
  apply homogeneous_matching P; rw [← ℓ, ← t]; exact m

variable {I J K : Boundary}

lemma homogeneous_comp {M : TangleComplex I J} {N : TangleComplex J K}
    (v : HomogeneousDifferential M) (w : HomogeneousDifferential N) :
    HomogeneousDifferential (M◇N) := by
 refine Composition.homogeneous_tensorComplex ?_ v w
 unfold Boundary.gluing
 exact postcompose_addsGrades (@tensor_addsGrades (I.incoming ⊕ J.outgoing) (J.incoming ⊕ I.outgoing) (J.incoming ⊕ K.outgoing) (K.incoming⊕J.outgoing) _ _ _ _ _ _) <| comp_preservesGrade (rename_preservesGrade (inputEquiv I J K) (outputEquiv I J K)) (trace_preservesGrade J.Points)

lemma homogeneous_step {A0} {B0} (i : Step A0 B0) :
    HomogeneousDifferential i.basedComplex.complex := by
 cases i with
 | cap => exact homogeneous_zeroDifferential _
 | cup => exact homogeneous_zeroDifferential _
 | cross j e _ _ _ => exact homogeneous_crossing j e _

lemma homogeneous_word {A0} {B0} (x : Word A0 B0) :
    HomogeneousDifferential x.basedComplex.complex := by
 induction x with
 | nil => exact homogeneous_zeroDifferential _
 | cons i t ih => exact homogeneous_comp (homogeneous_step i) ih

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee

open Function Equiv Fintype Matrix Finset Set
open scoped Matrix BigOperators _root_.Topology Classical
noncomputable section
namespace ModFour
open Complexes Complexes.Matching Complexes.Matching.ColoringEquiv GradedSum ColorReversal
  Complexes.GradedSum
open Classical
namespace GradedEquiv
variable {A B : Type} [Fintype A] [DecidableEq A] [Finite B]

private def reindex {M N : Matching A B} (e : M.ColoringEquiv N) :
    M.BoundaryReindex N (Equiv.refl A) (Equiv.refl B) where
 key := e.key
 left_eq {_U} s i := (congrFun (e.align s).1 i).symm
 right_eq {_U} s i := (congrFun (e.align s).2 i).symm

lemma homogeneous_permutation {y z : Matching A B} (e : y.ColoringEquiv z) :
   Homogeneous (Decomposition.choose y) (Decomposition.choose z) 0 (WeightedEmbedding.matrix
       (show y.State ↪ z.State from e.val.toEmbedding) (fun _ => 1)) := by
 let r : z.ColoringEquiv z := ColoringEquiv.refl _
 convert Renaming.homogeneous_reindex (Decomposition.choose _) (Decomposition.choose _) (Decomposition.choose _) (Decomposition.choose _) (reindex e) (reindex r) (identity_filtered) (show Homogeneous (Decomposition.choose z) (Decomposition.choose z) 0 1 from by rw [Homogeneous, quarterTurn_one, phase_zero, one_smul]) using 1
 ext x y
 rw [WeightedEmbedding.matrix_comp]; change (if e.val y = x then 1 else 0) = (1 : Matrix z.State z.State ℂ) x (e.val y)
 erw [Matrix.one_apply]; split <;> rename_i h
 exacts [(ite_eq_left h.symm).symm, (ite_eq_right (Ne.symm h)).symm]

variable {M N : Complexes.GradedSum A B} {h q : ℤ}

theorem homogeneous_forward (z : Complexes.GradedEquiv M N h q) :
    BlockHomogeneous q z.forwardMap := by

 have away {a b} (t : a ≠ z.vertexEquiv b) :
     GradedSum.row (F := M) (G := N) z.forwardMap a b = 0 := by
   ext i j; exact z.forward_eq_zero _ _ (fun e => t (congrArg Sigma.fst e))
 intro i j; by_cases s : i = z.vertexEquiv j; swap
 · rw [away s, Homogeneous, _root_.map_zero, smul_zero]
 subst i; let e : (M.resolution j).State≃ (N.resolution (z.vertexEquiv j)).State := (z.localEquiv j).val
 have v :
     row z.forwardMap (z.vertexEquiv j) j = z.scale j • WeightedEmbedding.matrix e.toEmbedding
       (fun _ => 1) := by
   ext x y; change z.forwardMap ⟨_, x⟩ ⟨_, y⟩ = z.scale j • WeightedEmbedding.matrix e.toEmbedding _ x y; unfold GradedEquiv.forwardMap; rw [WeightedEmbedding.matrix_comp, WeightedEmbedding.matrix_comp]
   simp only [Equiv.coe_toEmbedding]; rw [z.stateEquiv_apply]
   split <;> rename_i t <;> first | simp [show e y=x from eq_of_heq (Sigma.mk.inj t).2] | simp [show e y≠x from fun u=>t (congrArg (Sigma.mk (z.vertexEquiv j)) u)]
 rw [v, z.quantumDegree, add_comm q, sub_self]; exact Diagram.Composition.smul _ _ _ (homogeneous_permutation (z.localEquiv j))

lemma homogeneous_inverse {M N : Complexes.GradedSum A B} [DecidableEq M.State][DecidableEq N.State]
    {F : M.Maps N} {G : N.Maps M} (e : F*G = 1) (i : G*F = 1)
     {b h} (v : BlockHomogeneous b F) (g : G ∈ N.filteredMaps M (-h) (-b)) :
       BlockHomogeneous (-b) G := by
 suffices G = projectBlocks (-b) G by rw [this]; exact homogeneous_projectBlocks (m:=G) g _
 have k := projectBlocks_right (m := G) (b := -b) v
 rw [e, add_neg_cancel, projectBlocks_eq_self (BlockHomogeneous.one _)] at k
 calc G=G*(1:N.Maps N):= (Matrix.mul_one _).symm
      _=_ := by rw [k,←Matrix.mul_assoc,i,Matrix.one_mul]

end GradedEquiv
end ModFour
namespace Diagram
open ModFour ModFour.GradedSum Complexes Complexes.Matching Complexes.GradedSum Tangle
  Tangle.Boundary Complexes.ChainComplex
open Classical
variable {I J K : BasedTangle.BasedBoundary} {M N L : BasedTangle.BasedComplex I J}

abbrev HomogeneousEquiv (m : StateEquiv M N) :=
  BlockHomogeneous 0 m.basedEquiv.homotopyEquiv.forward

private lemma homogeneous_inverse (m : StateEquiv M N) (h : HomogeneousEquiv m) :
    BlockHomogeneous 0 m.basedEquiv.homotopyEquiv.inverse := by
 have g : m.basedEquiv.homotopyEquiv.forward *m.basedEquiv.homotopyEquiv.inverse = 1 := by

   exact m.symm.inverse_identities
 simpa using GradedEquiv.homogeneous_inverse g m.inverse_identities h
   m.basedEquiv.homotopyEquiv.inverse_mem.1

private lemma homogeneous_leftUnitor (M : BasedTangle.BasedComplex I J) : HomogeneousEquiv (.leftUnitor M) :=
   GradedEquiv.homogeneous_forward Tangle.gradedLeftUnitor

private lemma homogeneous_assoc {D} (M : BasedTangle.BasedComplex I J) (U : BasedTangle.BasedComplex J K)
    (T : BasedTangle.BasedComplex K D) :
    HomogeneousEquiv (.assoc M U T) :=
   GradedEquiv.homogeneous_forward (Tangle.gradedAssoc M.complex U.complex T.complex)

lemma gluing_addsGrades (I J K : Boundary) : AddsGrades (Boundary.gluing I J K) := by
 unfold Boundary.gluing
 exact postcompose_addsGrades (@tensor_addsGrades (I.incoming ⊕ J.outgoing) (J.incoming ⊕ I.outgoing) (J.incoming ⊕ K.outgoing) (K.incoming⊕J.outgoing) _ _ _ _ _ _) <|
    comp_preservesGrade (rename_preservesGrade (inputEquiv I J K) (outputEquiv I J K)) (trace_preservesGrade J.Points)

private lemma homogeneous_tensor {U V : BasedTangle.BasedComplex J K} {a : StateEquiv M N} {b : StateEquiv U V}
    (i : HomogeneousEquiv a)(j : HomogeneousEquiv b) : HomogeneousEquiv (a.pair b) := by
 change BlockHomogeneous 0 ((I.toBoundary.gluing ..).gradedTensorMap 0 _ _)
 exact Composition.homogeneous_tensorMap (gluing_addsGrades _ _ _)
   a.basedEquiv.homotopyEquiv.forward_mem.1 b.basedEquiv.homotopyEquiv.forward_mem.1 i j

private lemma homogeneous_trans {a : StateEquiv M N} {b : StateEquiv N L} (i : HomogeneousEquiv a)
    (j : HomogeneousEquiv b) :
    HomogeneousEquiv (a.trans b) := i.mul j

private lemma homogeneous_refl (M : BasedTangle.BasedComplex I J) : HomogeneousEquiv (.refl M) :=
  BlockHomogeneous.one _

lemma Word.homogeneous_concat {A B C : OrientedBoundary} (x : Word A B) (y : Word B C) :
    HomogeneousEquiv (Word.concatEquiv x y) := by
 induction x
 · exact homogeneous_leftUnitor _
 case cons u v h => exact homogeneous_trans (homogeneous_assoc _ _ _) (homogeneous_tensor (homogeneous_refl _) (h _))

lemma Word.homogeneous_concat_inverse {A B C : OrientedBoundary} (x : Word A B) (y : Word B C) :
    BlockHomogeneous 0 (Word.concatEquiv x y).basedEquiv.homotopyEquiv.inverse :=
  homogeneous_inverse _ (homogeneous_concat x y)

end Diagram

end

end OAI.Geometry.Skein.Lee

/-!
## Horizontal coherence of the color factors

From the horizontal weight theorem for wind.
-/

namespace OAI.Geometry.Skein.Lee.QuarterTurnSigns

noncomputable section
open Function Equiv Fintype Matrix Finset Set
open scoped Matrix BigOperators _root_.Topology Classical

open Lee Complexes Complexes.Matching Complexes.GradedSum Complexes.ChainComplex
  Complexes.WeightedEmbedding
open Tangle Tangle.Boundary
open scoped Tangle
open ModFour ModFour.Orientation ModFour.ClosedColoring
open Classical
section clear
variable {A B : Type}[Fintype A][DecidableEq A][Finite B] {M N : Matching A B}

omit [Finite B] in
lemma exists_homogeneous_nonzero_entry (P : Decomposition M) (Q : Decomposition N) (x : M.State)
    (y : N.State) (e : SameEnds x y) :
    ∃ q : ℤ, ∃ m : M.StateMatrix N, m ∈ Matching.filteredMaps M N q ∧ ModFour.Homogeneous P Q q m ∧
      m y x ≠ 0 := by
  let a : ClosedComponents P Q→Bool := fun _ => false
  let m := ModFour.ofValues P Q (monomial a)
  refine ⟨_, m, monomial_filtered P Q a, ?_, ?_⟩
  · exact quarterTurn_monomial P Q a
  let d := CompatiblePair.mk x y e.1 e.2
  have i :=
    restore_entry P Q ((componentCoordinates P Q).equiv Bool |>.symm d) d (show _ =
        _ from ((componentCoordinates P Q).equiv Bool).apply_symm_apply d) (f := m)
  change m d.target d.source ≠ 0
  rw [i, normalizedValues_ofValues]; exact mul_ne_zero (boundaryFactor_ne_zero _) (monomial_ne_zero _ _)

omit [Finite B] in
lemma entry_turn {P : Decomposition M} {Q : Decomposition N} {q : ℤ} {f : StateMatrix M N}
    (h : ModFour.Homogeneous P Q q f) (x : M.State) (y : N.State) :
    correctionSign P x * correctionSign Q y * f (ModFour.flipColoring N y)
      (ModFour.flipColoring M x) = phase q * f y x := congrFun (congrFun h y) x

end clear

variable {I J K : Boundary}
variable (M M' : Resolution I J) (N N' : Resolution J K)

lemma sign_product_horizontal (a : (M◆N).State) (b : (M'◆N').State)
    (l : SameEnds (Boundary.components a).1 (Boundary.components b).1)
      (r : SameEnds (Boundary.components a).2 (Boundary.components b).2) :
    correctionSign (Decomposition.choose (M◆N)) a * correctionSign (Decomposition.choose (M'◆N'))
      b =
      correctionSign (Decomposition.choose M) (Boundary.components a).1 *
        correctionSign (Decomposition.choose M') (Boundary.components b).1 *
        (correctionSign (Decomposition.choose N) (Boundary.components a).2 *
            correctionSign (Decomposition.choose N') (Boundary.components b).2) := by
  let P := I.gluing J K
  obtain ⟨q, f, v, h, g⟩ :=
    exists_homogeneous_nonzero_entry (Decomposition.choose _) (Decomposition.choose _) _ _ l
  obtain ⟨p, m, w, j, u⟩ :=
    exists_homogeneous_nonzero_entry (Decomposition.choose _) (Decomposition.choose _) _ _ r
  let x := ModFour.flipColoring _ a
  let y := ModFour.flipColoring _ b
  have i :
      ModFour.Homogeneous (Decomposition.choose _) (Decomposition.choose _) (q+p)
        (P.lift _ _ _ _ f m) :=
    Diagram.gluing_addsGrades I J K v w h j
  let Z := P.lift _ _ _ _ f m
  let e :=
    correctionSign (Decomposition.choose (M◆N)) a * correctionSign (Decomposition.choose (M'◆N')) b
  let E :=
    correctionSign (Decomposition.choose M) (Boundary.components a).1 * correctionSign
      (Decomposition.choose M') (Boundary.components b).1
  let D :=
    correctionSign (Decomposition.choose N) (Boundary.components a).2 * correctionSign
      (Decomposition.choose N') (Boundary.components b).2
  have a₀ := entry_turn i a b
  have b₀ := entry_turn h (Boundary.components a).1 (Boundary.components b).1
  have c₀ := entry_turn j (Boundary.components a).2 (Boundary.components b).2
  have κ : Z y x ≠ 0 := fun n => by
    change e * Z y x = _*Z b a at a₀
    exact (mul_ne_zero (show phase _ ≠ 0 from zpow_ne_zero _ Complex.I_ne_zero)
        (show Z b a ≠ 0 from mul_ne_zero g u)) (a₀.symm.trans (by rw [n, mul_zero]))
  apply mul_right_cancel₀ κ
  refine a₀.trans ?_
  have W :
      Z y x = f (ModFour.flipColoring _ (Boundary.components b).1)
        (ModFour.flipColoring _ (Boundary.components a).1) *
        m (ModFour.flipColoring _ (Boundary.components b).2) (ModFour.flipColoring _
          (Boundary.components a).2) := by
    change f (Boundary.components (b.recolor Bool.not)).1 (Boundary.components
        (a.recolor Bool.not)).1 * m (Boundary.components (b.recolor _)).2
      (Boundary.components (a.recolor _)).2 = _
    rw [Tangle.components_recolor, Tangle.components_recolor]; rfl
  change _ = E*D* Z y x
  rw [W, phase_add, mul_mul_mul_comm E D, show E * _ = _ from b₀, show D * _ = _ from c₀]
  change phase q * phase p * (f ((Boundary.components b).1) ((Boundary.components a).1) *
      m ((Boundary.components b).2) ((Boundary.components a).2)) = _
  ring

end

end OAI.Geometry.Skein.Lee.QuarterTurnSigns
