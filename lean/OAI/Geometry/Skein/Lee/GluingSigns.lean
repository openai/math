import OAI.Geometry.Skein.Lee.BraidEquivalence

/-!
The associator identifies the two ways of gluing three colored states. Parity of mixed terms
controls the degree of concatenation.
-/

namespace OAI.Geometry.Skein.Lee.Diagram
open BasedTangle

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex
variable {I J K : Boundary}

structure PermutationChainMap {M N : TangleComplex I J} (f : Matrices M N)
    (p : BasedTangle.State M→BasedTangle.State N) :
    Prop where
 entry_eq (x y) : f y x = if p x = y then 1 else 0
 chain : f ∈ Hom M N 0 0

namespace PermutationChainMap
variable {M N L : TangleComplex I J} {U V : TangleComplex J K}
  {p : BasedTangle.State M→BasedTangle.State N} {f : Matrices M N}

theorem last (e : PermutationChainMap f p) {g : Matrices N L} (x y) :
   (g*f) y x=g y (p x) := by simp [Matrix.mul_apply,e.entry_eq]

theorem preserves (e : PermutationChainMap f p) (x) : GradedSum.Allows 0 x (p x) :=
  hom_support e.chain (by rw [e.entry_eq, ite_eq_left rfl]; norm_num)

theorem preserves_ends (e : PermutationChainMap f p) (x) :
    BasedTangle.leftColors x = BasedTangle.leftColors (p x) ∧ rightColors x = rightColors (p x) :=
 (sameEnds_iff ..).mp (e.preserves _).ends

theorem one (M : TangleComplex I J) : PermutationChainMap (1 : Matrices M M) id :=
  ⟨fun x y => by simp [Matrix.one_apply, eq_comm], ChainComplex.one_mem_hom⟩

theorem comp {q : BasedTangle.State N→BasedTangle.State L} {g : Matrices N L}
    (e : PermutationChainMap f p) (d : PermutationChainMap g q) : PermutationChainMap (g*f) (q∘p) :=
   ⟨fun _ _ => by rw [e.last, d.entry_eq];rfl, ChainComplex.mul_mem_hom d.chain e.chain⟩

def horizontalMap {r : BasedTangle.State U→BasedTangle.State V} {g : Matrices U V}
     (e : PermutationChainMap f p) (d : PermutationChainMap g r) (x : BasedTangle.State (M◇U)) :
    BasedTangle.State (N◇V) :=
 glueStates (p (firstState x)) (r (secondState x)) ((e.preserves_ends _).2.symm.trans
     ((middle_eq _).trans (d.preserves_ends _).1))

lemma tensor {r : BasedTangle.State U→BasedTangle.State V} {g : Matrices U V}
     (e : PermutationChainMap f p) (d : PermutationChainMap g r) :
    PermutationChainMap (tensorMap 0 f g) (horizontalMap e d) := by
 refine ⟨fun x y => ?_, (I.gluing ..).tensor_mem_hom e.chain d.chain⟩
 rw [tensorMap_at, e.entry_eq, d.entry_eq]
 change _*((if p (firstState x) = firstState y then 1 else 0)*(if r (secondState x) =
       secondState y then 1 else 0)) = _
 by_cases h : horizontalMap e d x = y
 · subst y; simp only [horizontalMap, first_glueStates, second_glueStates];simp
 rw [ite_eq_right h, zero_mul, χ_zero, one_mul]
 contrapose! h
 split_ifs at h <;>simp at h
 apply BasedTangle.state_ext
 · rwa [horizontalMap, first_glueStates]
 rwa [horizontalMap, second_glueStates]

lemma cert {e g : TangleComplex I J}
    (r : GradedEquiv e.gradedSum g.gradedSum 0 0)
    (h : r.forwardMap ∈ Hom e g 0 0)
    (t : ∀i, r.scale i = 1) :
   PermutationChainMap (r.homotopyEquiv h).forward r.stateEquiv ∧ PermutationChainMap
     (r.homotopyEquiv h).inverse r.stateEquiv.symm := by
  refine ⟨⟨?_, h⟩, ⟨?_, (r.homotopyEquiv h).inverse_mem⟩⟩
  · intro x y; change r.forwardMap _ _ = _; simp [GradedEquiv.forwardMap, WeightedEmbedding.matrix_comp, t]
  intro x y; change r.inverseMap _ _ = _; simp [GradedEquiv.inverseMap, WeightedEmbedding.matrix_comp, t]

end PermutationChainMap

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram
open BasedTangle

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Complexes.ChainComplex
variable {I J K : BasedBoundary}

structure StateEquiv (M N : BasedComplex I J) where
 basedEquiv : BasedTangle.BasedEquiv M N
 equiv : BasedTangle.State M.complex ≃ BasedTangle.State N.complex
 forward_permutation : PermutationChainMap basedEquiv.homotopyEquiv.forward equiv
 inverse_permutation : PermutationChainMap basedEquiv.homotopyEquiv.inverse equiv.symm

namespace StateEquiv
variable {M N L : BasedComplex I J} {U V : BasedComplex J K}
variable (e : StateEquiv M N)

def symm : StateEquiv N M :=
 ⟨e.basedEquiv.symm, e.equiv.symm, e.inverse_permutation, e.forward_permutation⟩

def trans (d : StateEquiv N L) : StateEquiv M L :=
 ⟨e.basedEquiv.trans d.basedEquiv, e.equiv.trans d.equiv,
     e.forward_permutation.comp d.forward_permutation, d.inverse_permutation.comp
     e.inverse_permutation⟩

def refl (M : BasedComplex I J) : StateEquiv M M :=
 ⟨BasedTangle.BasedEquiv.refl _, Equiv.refl _, PermutationChainMap.one _, PermutationChainMap.one _⟩

def pair (d : StateEquiv U V) : StateEquiv (M⋆U) (N⋆V) := by
  refine ⟨e.basedEquiv.horizontalComp d.basedEquiv,
      ⟨e.forward_permutation.horizontalMap d.forward_permutation,
        e.inverse_permutation.horizontalMap d.inverse_permutation, ?_, ?_⟩,
          e.forward_permutation.tensor d.forward_permutation, (show (e.basedEquiv.horizontalComp d.basedEquiv).homotopyEquiv.inverse = tensorMap 0 e.basedEquiv.homotopyEquiv.inverse d.basedEquiv.homotopyEquiv.inverse by
            change χ (0*0) • tensorMap (-0) _ _ = _;simp) ▸ (e.inverse_permutation.tensor d.inverse_permutation)⟩
  all_goals
    intro x; apply BasedTangle.state_ext <;>simp [PermutationChainMap.horizontalMap]

def assoc {H : BasedBoundary} (M : BasedComplex I J) (U : BasedComplex J K) (T : BasedComplex K H) :
   StateEquiv ((M⋆U)⋆T) (M⋆U⋆T) := by
  let f := BasedTangle.associator M U T
  have := PermutationChainMap.cert (e := ((M⋆U)⋆T).complex) (g := (M⋆U⋆T).complex)
    (gradedAssoc M.complex U.complex T.complex) f.homotopyEquiv.forward_mem (fun _ => rfl)
  exact ⟨f, (gradedAssoc ..).stateEquiv, this.1, this.2⟩

def leftUnitor (M : BasedComplex I J) :
    StateEquiv (unit I⋆M) M := by
  let f := BasedTangle.leftUnitor M
  have := PermutationChainMap.cert (e := (unit I⋆M).complex) (g := M.complex)
    gradedLeftUnitor f.homotopyEquiv.forward_mem (fun _ => rfl)
  exact ⟨f, gradedLeftUnitor.stateEquiv, this.1, this.2⟩

def rightUnitor (M : BasedComplex I J) :
    StateEquiv (M⋆unit J) M := by
  let f := BasedTangle.rightUnitor M
  have := PermutationChainMap.cert (e := (M⋆unit J).complex) (g := M.complex)
    gradedRightUnitor f.homotopyEquiv.forward_mem (fun _ => rfl)
  exact ⟨f, gradedRightUnitor.stateEquiv, this.1, this.2⟩

lemma map_isolated (x : M.IsolatedState) : (e.basedEquiv.equiv x).val = e.equiv x.val := by
  have t := e.basedEquiv.nonzero x
  rw [e.forward_permutation.entry_eq] at t
  split at t
  · exact Eq.symm ‹_›
  contradiction

lemma inverse_identities :
    e.basedEquiv.homotopyEquiv.inverse*e.basedEquiv.homotopyEquiv.forward = 1 := by
  ext x y
  rw [e.forward_permutation.last, e.inverse_permutation.entry_eq, e.equiv.symm_apply_apply, Matrix.one_apply];simp [eq_comm]

end StateEquiv

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram
open BasedTangle

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

structure LocalState where
 source : OrientedBoundary
 target : OrientedBoundary
 step : Step source target
 state : BasedTangle.State step.complex

namespace Word
variable {A B C D : OrientedBoundary}

abbrev State (x : Word A B) := BasedTangle.State x.basedComplex.complex

def localStates {A B} : (x : Word A B)→ x.State → List LocalState
 | nil _,_=>[]
 | cons f y, p=>LocalState.mk _ _ f (BasedTangle.firstState p) :: localStates y (BasedTangle.secondState p)

def len {A B} : Word A B → ℕ
 | nil _=>0
 | cons _ y=>len y + 1

theorem length_localStates (x : Word A B) (i : x.State) : (x.localStates i).length = x.len := by
 induction x with
 | nil => rfl
 | cons _ _ h => simp [localStates,len,h]

theorem state_ext (x : Word A B) {i j : x.State} (a : leftColors i = leftColors j)
    (b : x.localStates i = x.localStates j) :
    i = j := by
 induction x with
 | nil => exact identity_state_eq_iff.mpr a
 | cons f y g =>
    simp only [localStates, List.cons.injEq, LocalState.mk.injEq, heq_eq_eq, true_and] at b
    exact BasedTangle.state_ext b.1 (g ((middle_eq _).symm.trans ((congrArg rightColors b.1).trans
            (middle_eq _))) b.2)

def concatEquiv {A B C} : (x : Word A B) → (y : Word B C) →
    StateEquiv (x.basedComplex⋆y.basedComplex) (x.cat y).basedComplex
 | nil _,y=>StateEquiv.leftUnitor y.basedComplex
 | cons f x,y=> (StateEquiv.assoc ..).trans ((StateEquiv.refl f.basedComplex).pair (concatEquiv x y))

variable (x : Word A B) (y : Word B C)

lemma localStates_concat (v : BasedTangle.State (x.basedComplex⋆y.basedComplex).complex) :
   (x.cat y).localStates ((concatEquiv x y).equiv v) = x.localStates
     (BasedTangle.firstState v)++y.localStates (BasedTangle.secondState v) := by
  induction x with
  | nil => rfl
  | cons f x ih =>
    let r := StateEquiv.assoc f.basedComplex x.basedComplex y.basedComplex
    have o :=
      gradedAssoc_apply (M := f.basedComplex.complex) (N := x.basedComplex.complex)
        (K := y.basedComplex.complex) v
    have a :
        BasedTangle.firstState (r.equiv v) = BasedTangle.firstState (BasedTangle.firstState v) :=
      congrArg Prod.fst o
    have b :
        BasedTangle.firstState (BasedTangle.secondState (r.equiv v)) = BasedTangle.secondState
          (BasedTangle.firstState v) :=
      congrArg (fun g => g.2.1) o
    have c :
        BasedTangle.secondState (BasedTangle.secondState (r.equiv v)) = BasedTangle.secondState v :=
      congrArg (fun g => g.2.2) o
    let w := ((StateEquiv.refl f.basedComplex).pair (concatEquiv x y)).equiv (r.equiv v)
    have l : BasedTangle.firstState w = BasedTangle.firstState (r.equiv v) :=
      BasedTangle.first_glueStates ..
    have g :
        BasedTangle.secondState w = (concatEquiv x y).equiv (BasedTangle.secondState (r.equiv v)) :=
      BasedTangle.second_glueStates ..
    change LocalState.mk _ _ f (BasedTangle.firstState w) :: (x.cat y).localStates
      (BasedTangle.secondState w) = _
    rw (transparency := .default) [l, g, a, ih, b, c, localStates, List.cons_append]
    rfl

-- Signature splitting criterion.
def Pair (v : x.State) (w : y.State) (i : (x.cat y).State) :=
   rightColors v = leftColors w ∧ leftColors i = leftColors v ∧ (x.cat y).localStates i =
     x.localStates v++y.localStates w

def glueStates (i : x.State) (j : y.State) (e : rightColors i = leftColors j) : (x.cat y).State :=
 (x.concatEquiv y).equiv (BasedTangle.glueStates i j e)

def firstState (i : (x.cat y).State) := BasedTangle.firstState ((concatEquiv x y).equiv.symm i)

def secondState (i : (x.cat y).State) := BasedTangle.secondState ((concatEquiv x y).equiv.symm i)

lemma shared (i : (cat x y).State) :
    rightColors (x.firstState y i) = leftColors (x.secondState y i) := middle_eq _

lemma first (i:(cat x y).State) :
    leftColors i = leftColors (x.firstState y i) :=
   ((concatEquiv x y).inverse_permutation.preserves_ends _).1.trans (colors_comp _).1

lemma second (i : (cat x y).State) :
    rightColors i = rightColors (x.secondState y i) :=
   ((concatEquiv x y).inverse_permutation.preserves_ends _).2.trans (colors_comp _).2

lemma pair_components (i : (cat x y).State) : Pair x y (x.firstState y i) (x.secondState y i) i :=
   ⟨shared ..,first ..,by
                          conv => lhs; rw [← (concatEquiv x y).equiv.apply_symm_apply i, localStates_concat]
                          rfl⟩

lemma split_unique {v : x.State} {w : y.State} {i : (cat x y).State} (p : x.Pair y v w i) :
   x.firstState y i = v ∧ x.secondState y i = w := by
  have u := (pair_components _ _ i).2.2.symm.trans p.2.2
  have s : x.localStates (x.firstState y i) = x.localStates v := by
    simpa only [List.take_of_length_le (show _ ≤ x.len from le_of_eq (x.length_localStates _)),
        List.take_append_of_le_length (show x.len ≤ _ from le_of_eq
          (x.length_localStates _).symm)] using congrArg (List.take x.len) u
  have e:= x.state_ext ((x.first y i).symm.trans p.2.1) s
  rw [e] at u
  exact ⟨e, y.state_ext ((x.shared y i).symm.trans ((congrArg rightColors e).trans p.1))
      (List.append_cancel_left u)⟩

lemma first_glueStates (i : x.State) (j : y.State) (e : rightColors i = leftColors j) :
    x.firstState y (glueStates x y i j e) = i := by
 unfold firstState glueStates; erw [Equiv.symm_apply_apply, BasedTangle.first_glueStates]

lemma second_glueStates (i : x.State) (j : y.State) (e : rightColors i = leftColors j) :
    x.secondState y (glueStates x y i j e) = j := by
 unfold secondState glueStates; erw [Equiv.symm_apply_apply, BasedTangle.second_glueStates]

lemma pair_glueStates (i : x.State) (j : y.State) (e : rightColors i = leftColors j) :
    Pair x y i j (glueStates x y i j e) := by
  simpa only [first_glueStates, second_glueStates] using pair_components x y (glueStates x y i j e)

lemma right_glueStates (i : x.State) (j : y.State) (e : rightColors i = leftColors j) :
    rightColors (glueStates x y i j e) = rightColors j := by
  rw [second, second_glueStates]

lemma left_glueStates (i : x.State) (j : y.State) (e : rightColors i = leftColors j) :
    leftColors (glueStates x y i j e) = leftColors i :=
  (pair_glueStates ..).2.1

end Word

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram.Word
open BasedTangle

noncomputable section

variable {A D B C : OrientedBoundary} {x x' : Word A B}

def Similar (i : x.State) (j : x'.State) :=
  leftColors i = leftColors j ∧ x.localStates i = x'.localStates j

lemma sim (i : x.State) (e : x = x') : ∃j : x'.State, Similar i j :=
  e ▸ ⟨i, rfl, rfl⟩

variable (x) (y : Word B C) (z : Word C D)

lemma assoc {i : ((x.cat y).cat z).State} {j : (x.cat (y.cat z)).State} (e : Similar i j) :
   x.firstState y ((x.cat y).firstState z i) = x.firstState (y.cat z) j ∧
   x.secondState y ((x.cat y).firstState z i) = y.firstState z (x.secondState (y.cat z) j) ∧
   (x.cat y).secondState z i = y.secondState z (x.secondState (y.cat z) j) := by
  set a := x.firstState y _
  set b := x.secondState y _
  set c := (x.cat y).secondState z _
  have d : rightColors b = leftColors c := (x.second y _).symm.trans (shared ..)
  obtain ⟨u, v⟩ := (x.split_unique (y.cat z)
     (i := j) (v := a) (w := glueStates y z b c d) ⟨(shared ..).trans (left_glueStates ..).symm,
       e.1.symm.trans ((first ..).trans (first ..)),
       e.2.symm.trans (((pair_components ..).2.2).trans (by rw [(pair_glueStates ..).2.2, ←List.append_assoc,(pair_components ..).2.2]))⟩)
  rw [v, first_glueStates, second_glueStates, u];simp

lemma tail_same {i : (x.cat (nil B)).State} {j : x.State} (e : Similar i j) :
   x.firstState (nil B) i = j :=
  x.state_ext ((first ..).symm.trans e.1)
   (by conv => rhs; rw [←e.2, (pair_components ..).2.2, localStates, List.append_nil])

lemma head_same (i : x.State) :
   secondState (nil A) x i = i := by
     change (Tangle.components (Tangle.gradedLeftUnitor.stateEquiv.symm i)).2 = _
     exact Tangle.gradedLeftUnitor.stateEquiv.apply_symm_apply _

end

end OAI.Geometry.Skein.Lee.Diagram.Word

namespace OAI.Geometry.Skein.Lee.Diagram
open BasedTangle

noncomputable section

open Position
open scoped Classical

def Step.mixed {A B} (p : Step A B) : Orientations A.n → ℤ :=
 match p with
 | .cross i e x ..=>fun y=> if (y (top i)=x (top i) ↔ y (bot i)=x (bot i)) then 0
                                 else if CrossingStates.isolatedResolution i e x then 1 else -1
 | _=> fun _=>0

variable {n : ℕ}

def rotation (j : Fin n) (a b : Bool) : ℤ := if a = b then 0 else if checkerboard j then 1 else -1

def trace (x y : Orientations n) : ℤ:=∑j, rotation j (x j) (y j)

lemma trace_split (i : Position n) (x y : Orientations (n+2)) :
 trace x y = trace (x∘skipPair i) (y∘skipPair i)
          + (rotation (top i) (x (top i)) (y (top i)) +rotation (bot i) (x (bot i))
              (y (bot i))) := by
 unfold trace
 rw [← Equiv.sum_comp (insertPairEquiv i), Fintype.sum_sum_type]
 congr 1
 · apply Fintype.sum_congr; intro j;exact show rotation (skipPair i j) _ _=rotation j _ _ by unfold rotation; simp; rfl
 simp
 rfl

lemma trace_cup (i : Position n) {x y x' y'} (m : CupDirections i x y) (l : CupDirections i x' y') :
   trace y y' = trace x x' := by
 rw [trace_split i, m.2, l.2]
 simp [rotation, m.1, l.1, edge_opp]
 split_ifs <;> grind

variable {A B : OrientedBoundary}

set_option backward.isDefEq.respectTransparency false in
lemma crossing_congruence (i : Position n) (e : Bool) (x y : Orientations (n+2)) :
 let d : Step ⟨_, x⟩ _ := Step.cross i e x (x ∘ Permutation.swap i) rfl
 let m := d.mixed y
 4 ∣ 2*m - (trace x y - trace (x∘Permutation.swap i) (y∘Permutation.swap i))
  ∧ m = CrossingStates.crossingShift i e x-CrossingStates.crossingShift i e y := by
 rw [trace_split i x y, trace_split i _ _]
 simp [Step.mixed, rotation, edge_opp, Function.comp_assoc, CrossingStates.crossingShift,
     CrossingStates.isolatedResolution, CrossingStates.Parallel]
 rw [show ⇑(Permutation.swap i) ∘ skipPair i = skipPair i by ext; simp, add_sub_add_left_eq_sub]
 generalize x i.top = a;generalize x i.bot = b;generalize y i.top = c;generalize y i.bot = d;generalize checkerboard i.top = f
 revert a b c d e f;decide +kernel

lemma step_congruence (p : Step A B) (u : p.basedComplex.IsolatedState) :
   let m := p.mixed (sourceDirections u.val)
   (4 ∣ 2*m - (trace A.directions (sourceDirections u.val) - trace B.directions
         (targetDirections u.val))) ∧
    m = -(homologicalDegree p.complex u.val) := by
 have v := p.orientationData.directions_mem u
 cases p with
 | cup i x y h=> dsimp only [Step.mixed]; rw[trace_cup _ h v];simp; rfl
 | cap i x y h=> dsimp only [Step.mixed]; rw[trace_cup _ h v];simp; rfl
 | cross i e x y d=>
   subst y
   have v := CrossingStates.isolated_directions i e (CrossingStates.crossingShift i e x) u
   rw [v.1]
   let c := crossing_congruence i e x (sourceDirections u.val)
   exact ⟨c.1,c.2.trans <| show _ = -homologicalShift _ _ from by rw [v.2]; simp[homologicalShift, CrossingStates.crossingShift]⟩

def mixedContribution (p : LocalState) : ℤ := p.step.mixed (sourceDirections p.state)

def mixedSum (w : Word A B) (u : w.State) : ℤ := ((w.localStates u).map mixedContribution).sum

lemma add_congruences (a b c x y : ℤ) (h : 4∣2*x-(a-b)) (m : 4∣2*y-(b-c)) : 4∣2*(x+y)-(a-c) := by
  omega

lemma mixedSum_congruence (w : Word A B) (u : w.basedComplex.IsolatedState) :
   (4 ∣ 2*mixedSum w u.val-(trace A.directions (sourceDirections u.val)-trace B.directions
         (targetDirections u.val))) ∧
   mixedSum w u.val = -(homologicalDegree w.basedComplex.complex u.val) := by
 induction w with
 | nil D=>
   have a := congrArg (colour D.n) (Tangle.identity_state_colors u.val)
   rw[show sourceDirections u.val = targetDirections u.val from a]
   exact ⟨by simp [mixedSum, Word.localStates], rfl⟩
 | cons p x ih=>
   obtain ⟨m, d⟩ := step_congruence p (p.basedComplex.fst x.basedComplex u)
   obtain ⟨h, s⟩ := ih (p.basedComplex.snd x.basedComplex u)
   have j : sourceDirections u.val = sourceDirections (firstState u.val) :=
     congrArg (colour _) (colors_comp u.val).1
   have k : targetDirections u.val = targetDirections (secondState u.val) :=
     congrArg (colour _) (colors_comp u.val).2
   have t : targetDirections (firstState u.val) = sourceDirections (secondState u.val) :=
     congrArg (colour _) (middle_eq u.val)
   rw[show mixedSum _ u.val = p.mixed (sourceDirections (firstState u.val))+mixedSum x
       (secondState u.val) by
       simp only [mixedSum, Word.localStates, List.map_cons, List.sum_cons];rfl, j, k]
   rw [show targetDirections _ = _ from t] at m
   exact ⟨add_congruences _ _ _ _ _ m h, by rw[d, s];exact (neg_add ..).symm⟩

lemma closed_even {A B} (a : A.n = 0) (b : B.n = 0) (p : Word A B)
    (u : p.basedComplex.IsolatedState) :
    2∣homologicalDegree p.basedComplex.complex u.val := by
 obtain ⟨w, e⟩ := mixedSum_congruence p u
 have tr {i} (a:i=0) (x y:Orientations i):trace x y=0:=by subst i; simp [trace]
 rw[tr a, tr b, e] at w
 omega

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram
open BasedTangle

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}
open Complexes.ChainComplex

namespace GradedMatching
open Contraction

variable {A B C : OrientedBoundary} {X : Word A B} {Y : Word B C}

lemma differential_concat (a b : BasedTangle.State (X.basedComplex⋆Y.basedComplex).complex) :
   (X.basedComplex⋆Y.basedComplex).complex.d a b =
   (X.cat Y).basedComplex.complex.d ((X.concatEquiv Y).equiv a) ((X.concatEquiv Y).equiv b) := by
  let f := X.concatEquiv Y
  let h := hom0_comm f.forward_permutation.chain
  have := congrFun (congrFun h (f.equiv a)) b
  rw [f.forward_permutation.last, Matrix.mul_apply, Finset.sum_eq_single_of_mem a
      (Finset.mem_univ _),
     f.forward_permutation.entry_eq, ite_eq_left rfl, one_mul] at this
  · exact this.symm
  intro y _ e
  rw [f.forward_permutation.entry_eq, ite_eq_right (f.equiv.injective.ne e), zero_mul]

lemma splits (a b : (X.cat Y).State) :
   (X.cat Y).basedComplex.complex.d a b ≠ 0 ↔
   X.basedComplex.complex.d (X.firstState Y a) (X.firstState Y b) ≠ 0 ∧ X.secondState Y a =
     X.secondState Y b ∨
   Y.basedComplex.complex.d (X.secondState Y a) (X.secondState Y b) ≠ 0 ∧ X.firstState Y a =
     X.firstState Y b := by
  let f := X.concatEquiv Y
  obtain ⟨a, rfl⟩ := f.equiv.surjective a
  obtain ⟨b, rfl⟩ := f.equiv.surjective b
  unfold Word.firstState Word.secondState
  rw [show f = X.concatEquiv Y from rfl]
  simp only [←differential_concat, Equiv.symm_apply_apply]
  exact BasedTangle.differential_ne_zero_iff b a

variable {P : Type}
variable {a' : X.State→P} {c' : Y.State→P} {p : (X.cat Y).State→P}

abbrev gradedDifferential (z : X.State→P) := gradedPart z z X.basedComplex.complex.d

lemma gradedDifferential_ne_zero_iff {y x : X.State} :
  gradedDifferential a' y x ≠ 0 ↔ X.basedComplex.complex.d y x ≠ 0 ∧ a' y = a' x := by
   by_cases t : a' y = a' x<;> simp [gradedPart, gradedDifferential, t]

lemma differential_support {y x : X.State} (n : gradedDifferential a' y x ≠ 0) :
   (y ≠ x ∧ ¬Isolated (gradedDifferential a') x) ∧ ¬ Isolated (gradedDifferential a') y ∧
     leftColors x = leftColors y ∧ rightColors x = rightColors y :=
   let z := BasedTangle.differential_support (gradedDifferential_ne_zero_iff.mp n).1
   ⟨⟨z.1.1, fun r => n (r.1 _)⟩, fun r => n (r.2 _), z.2.2⟩

def CompositeGrade (a : X.State→P) (c : Y.State→P) (p : (X.cat Y).State→P) :=
  ∀i j, p i = p j ↔ a (X.firstState Y i) = a (X.firstState Y j) ∧ c (X.secondState Y i) =
    c (X.secondState Y j)

lemma equal {x y : (X.cat Y).State}
   (a : X.firstState Y x = X.firstState Y y) (b : X.secondState Y x = X.secondState Y y) :
   x = y := (X.concatEquiv Y).equiv.symm.injective (BasedTangle.state_ext a b)

variable (zoo : CompositeGrade a' c' p)

include zoo in
lemma differential_ne_zero_iff (y x : (X.cat Y).State) :
   gradedDifferential p y x ≠ 0 ↔
   gradedDifferential a' (X.firstState Y y) (X.firstState Y x) ≠ 0 ∧ X.secondState Y y =
     X.secondState Y x ∨
   gradedDifferential c' (X.secondState Y y) (X.secondState Y x) ≠ 0 ∧ X.firstState Y y =
     X.firstState Y x := by
 rw [gradedDifferential_ne_zero_iff, splits, zoo, gradedDifferential_ne_zero_iff, gradedDifferential_ne_zero_iff]; grind

include zoo in
private lemma isolated_comp (x : (X.cat Y).State) (a : Isolated (gradedDifferential a')
      (X.firstState Y x)) (b : Isolated (gradedDifferential c') (X.secondState Y x)) :
    Isolated (gradedDifferential p) x := by
  constructor
  · intro i; by_contra h
    rcases (GradedMatching.differential_ne_zero_iff zoo ..).1 h with h|h; exacts [h.1 (a.1 _),h.1 (b.1 _)]
  · intro i; by_contra h
    rcases (GradedMatching.differential_ne_zero_iff zoo ..).1 h with h|h; exacts [h.1 (a.2 _),h.1 (b.2 _)]

private abbrev Incident (a' : X.State→P) (g : Bool) (x y : X.State) :=
  if g then (gradedDifferential a') y x ≠ 0 else (gradedDifferential a') x y ≠ 0

include zoo in
private lemma lift_incidence_left (g : Bool) (x : (X.cat Y).State) (y : X.State)
    (h : Incident a' g (X.firstState Y x) y) :
    ∃ z, Incident p g x z ∧ X.firstState Y z = y ∧ X.secondState Y z = X.secondState Y x := by
  have a : rightColors y=rightColors (X.firstState Y x) := by cases g; exacts [(differential_support h).2.2.2,(differential_support h).2.2.2.symm]
  let z :=  X.glueStates Y y (X.secondState Y x) (a.trans (X.shared Y x))
  refine ⟨z, ?_, X.first_glueStates .., X.second_glueStates ..⟩
  cases g <;> simp only [Incident, GradedMatching.differential_ne_zero_iff zoo, z, X.first_glueStates, X.second_glueStates] at * <;> tauto

include zoo in
private lemma lift_incidence_right (g : Bool) (x : (X.cat Y).State) (y : Y.State)
    (h : Incident c' g (X.secondState Y x) y) :
    ∃ z, Incident p g x z ∧ X.firstState Y z = X.firstState Y x ∧ X.secondState Y z = y := by
  have a : leftColors (X.secondState Y x)=leftColors y := by cases g; exacts [(differential_support h).2.2.1.symm,(differential_support h).2.2.1]
  let z :=  X.glueStates Y (X.firstState Y x) y ((X.shared Y x).trans a)
  refine ⟨z, ?_, X.first_glueStates .., X.second_glueStates ..⟩
  cases g <;> simp only [Incident, GradedMatching.differential_ne_zero_iff zoo, z, X.first_glueStates, X.second_glueStates] at * <;> tauto

include zoo in
lemma isolated_comp_iff {x : (X.cat Y).State} : Isolated (gradedDifferential p) x ↔
    Isolated (gradedDifferential a') (X.firstState Y x) ∧ Isolated (gradedDifferential c')
      (X.secondState Y x) := by
  refine ⟨fun h => ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩⟩,
      fun h => isolated_comp zoo x h.1 h.2⟩
  all_goals by_contra v
  · obtain ⟨z, w, _⟩ := lift_incidence_left zoo true x i v; exact w (h.1 _)
  · obtain ⟨z, w, _⟩ := lift_incidence_left zoo false x i v; exact w (h.2 _)
  · obtain ⟨z, w, _⟩ := lift_incidence_right zoo true x i v; exact w (h.1 _)
  obtain ⟨z, w, _⟩ := lift_incidence_right zoo false x i v; exact w (h.2 _)

include zoo in
private theorem incident_comp (b : Bool) (x y : (X.cat Y).State) (h : Incident p b x y) :
    Incident a' b (X.firstState Y x) (X.firstState Y y) ∧ X.secondState Y x = X.secondState Y y ∨
    Incident c' b (X.secondState Y x) (X.secondState Y y) ∧ X.firstState Y x =
      X.firstState Y y := by
  cases b <;> simp [Incident, GradedMatching.differential_ne_zero_iff zoo] at * <;> simp [eq_comm] at * <;> assumption

private lemma not_isolated (b : Bool) {x y : X.State} (t : Incident a' b x y) :
    ¬ Isolated (gradedDifferential a') x ∧ ¬Isolated (gradedDifferential a') y := by
  cases b
  · exact ⟨(differential_support t).2.1, (differential_support t).1.2⟩
  · exact ⟨(differential_support t).1.2, (differential_support t).2.1⟩

private lemma exists_unique_match {l : X.State→Prop} (h : PerfectMatching (gradedDifferential a') l)
    (b : Bool)
    (x) (a : l x ↔ b) (n:¬Isolated (gradedDifferential a') x) :
    ∃! y, (l y ↔ ¬ b) ∧ Incident a' b x y := by
  cases b
  · simp at a; simpa [Incident] using h.incoming x a n
  simp at a; simpa [Incident] using h.outgoing x a n

include zoo in
theorem matched_comp (h : Matched (gradedDifferential a')) (g : Matched (gradedDifferential c')) :
    Matched (gradedDifferential p) := by
  obtain ⟨l, h⟩ := h; obtain ⟨r, g⟩ := g
  let L (x : (X.cat Y).State) :=
    if Isolated (gradedDifferential a') (X.firstState Y x) then r (X.secondState Y x) else l
      (X.firstState Y x)
  suffices E : ∀ b x, (L x ↔ b = true) → ¬Isolated (gradedDifferential p) x →
                      ∃! y, (L y ↔ ¬ b = true) ∧ Incident p b x y by
    exact ⟨L,
        fun x a
        t => by simpa [Incident] using E true x (by simp [a]) t, fun x a t => by simpa [Incident] using E false x (by simp [a]) t⟩
  intro b x c t
  have w : ¬(b = true ↔ ¬b = true) := iff_not_self
  by_cases q : Isolated (gradedDifferential a') (X.firstState Y x)
  · obtain ⟨y, ⟨v, d⟩, f⟩ := exists_unique_match g b (X.secondState Y x) (by simpa [L, q] using c)
           (fun k => t ((isolated_comp_iff zoo).mpr ⟨q, k⟩))
    obtain ⟨z, k, zx, zy⟩ := lift_incidence_right zoo b x y d
    refine ⟨z, ⟨?_, k⟩, fun a ⟨a1, a2⟩ => ?_⟩
    · simpa only [L, zx, ite_eq_left q, zy]
    rcases incident_comp zoo b x a a2 with h|h
    · exact ((not_isolated b h.1).1 q).elim
    exact equal (h.2.symm.trans zx.symm)
      ((f _ ⟨by simpa only [L, ←h.2, ite_eq_left q] using a1, h.1⟩).trans zy.symm)
  obtain ⟨y, ⟨v, d⟩, f⟩ := exists_unique_match h b (X.firstState Y x) (by simpa [L, q] using c) q
  obtain ⟨z, k, zx, zy⟩ := lift_incidence_left zoo b x y d
  refine ⟨z, ⟨?_, k⟩, fun a ⟨a1, a2⟩ => ?_⟩
  · simpa only [L, zx, ite_eq_right (not_isolated b d).2]
  rcases incident_comp zoo b x a a2 with h|h
  · exact equal ((f _ ⟨by simpa only [L, ite_eq_right (not_isolated b h.1).2] using a1, h.1⟩).trans
        zx.symm)
        (h.2.symm.trans zy.symm)
  simp only [L, ←h.2, ite_eq_right q] at a1 c
  exact (w (c.symm.trans a1)).elim

lemma degree_concat (x : (X.cat Y).State) :
   Diagram.homologicalDegree _ x = Diagram.homologicalDegree _
     (X.firstState Y x)+Diagram.homologicalDegree _ (X.secondState Y x) :=
   (zero_add _).symm.trans ((X.concatEquiv Y).inverse_permutation.preserves x).height.symm

end GradedMatching

end

end OAI.Geometry.Skein.Lee.Diagram
