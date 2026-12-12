import OAI.Geometry.ExoticSphere.MeridianTrace.ThroughAction

/-!
Left and right exterior dots restrict to the chosen generators of a cyclic action.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

namespace CyclicAction
variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

open OAI.CategoryTheory.DG.WordTerm
open OAI.CategoryTheory.DG.VertexString (BarTerms)
variable {x y : TermContext s.Color}

section
variable {l m : VertexString s.Node}

def substitute (P : BarTerms x l) (t : Tuple y x) : BarTerms y l where
  run i j h := (P.run i j h).sub t
  back i j := (P.back i j).sub t
  unit _ := by rw [P.unit,unit_sub]
  stack _ _ _ _ _ := by rw [← stack_sub,P.stack]
  left _ _ _ _ := by rw [← left_sub,P.left]
  right _ _ _ _ := by rw [← right_sub,P.right]

lemma sub_castColor {a b : s.Color} (v : WordTerm x a) (t : Tuple y x) (e : a = b) :
    (v.castColor e).sub t = (v.sub t).castColor e := by cases e; rfl

lemma substTerms_toTuple (P : BarTerms x l) (t : Tuple y x) :
    substTerms P.toTuple t = (substitute P t).toTuple := by
  funext i
  unfold substTerms
  induction i using Fin.lastCases with
  | last => rw [P.toTuple_top, (substitute P t).toTuple_top,sub_castColor]; rfl
  | cast => rw [P.toTuple_gap,(substitute P t).toTuple_gap,sub_castColor]; rfl

abbrev substituteCycle (l : VertexString s.Node) (t : Tuple x l.barContext) :=
  substitute l.universalTerms t

lemma toTuple_substituteCycle (t : Tuple x l.barContext) :
    (substituteCycle l t).toTuple = t := by
  rw [substituteCycle, ← substTerms_toTuple, l.toTuple_universalTerms]
  exact funext (fun _ => var_sub ..)

lemma cycle_phrase (P : BarTerms x l) : substituteCycle l P.toTuple = P :=
  VertexString.BarTerms.toTuple_injective _ _ (toTuple_substituteCycle _)

lemma induction_toTuple {motive : Tuple x l.barContext → Prop} (h : ∀ P : BarTerms x l, motive P.toTuple) :
    ∀ t, motive t := fun t => toTuple_substituteCycle t ▸ h _

lemma cohomologyMap_phrase (P : BarTerms x l) (f : l ⟶ m) :
    BarGluing.subst (VertexString.barMap f) P.toTuple = (P.along f).toTuple := by
  induction f using VertexString.selection
  rename_i r hr
  rw [VertexString.barMap, subst_act, substTerms_toTuple]
  exact congrArg (fun P => (P.along (l.select r hr)).toTuple) (cycle_phrase P)

end

abbrev Cycles := VertexString Unit

abbrev one : Cycles := VertexString.one ()

abbrev two : Cycles := tune⟦(), ()⟧

variable {l m : Cycles}

abbrev indexDiagram (p : s.Node) : Cycles ⥤ VertexString s.Node where
  obj l := ⟨l.n, fun _ => p⟩
  map f := ⟨_, f.mono, fun _ => rfl⟩

abbrev indexList (p : s.Node) (l : Cycles) := (indexDiagram p).obj l

abbrev cycleRow (p : s.Node) (l : Cycles) := (indexList p l).barContext

abbrev indexMap (p : s.Node) (f : l ⟶ m) := VertexString.barMap ((indexDiagram p).map f)

abbrev Cycle (p : s.Node) (x : TermContext s.Color) (l : Cycles) := BarTerms x (indexList p l)

lemma cycle_ext {P Q : Cycle p x l}
    (h : ∀ (i j : l.Pos) (e), P.run i j e = Q.run i j e)
    (k : ∀ (i : l.Pos), P.back i 0 = Q.back i 0) :
    P = Q := VertexString.BarTerms.unique (fun _ => h ..) (k _)

abbrev leftInput (d : Bool) (v : WordTerm x (arrow p p)) := if d then .unit x p else v

abbrev rightInput (d : Bool) (v : WordTerm x (arrow p p)) := if d then v else .unit x p

section
variable (d : Bool) (v : WordTerm x (arrow p p)) (P : Cycle p x l)

def modifyMaps (i j : l.Pos) (h : i ≤ j) : WordTerm x (arrow p p) :=
  if i = 0 ∧ j ≠ 0 then (leftInput d v).stack (P.run i j h) else P.run i j h

def modifyBasepoint (i : l.Pos) : WordTerm x (bimodule p p) :=
  (if i = 0 then (leftInput d v).left (P.back i 0) else P.back i 0).right (rightInput d v)

lemma relay_unit (i : l.Pos) : modifyMaps d v P i i le_rfl = .unit x p := by
  rw [modifyMaps, ite_eq_right (fun h => h.2 h.1), P.unit]

lemma relay_stack (i j k : l.Pos) (h : i ≤ j) (g : j ≤ k) :
    (modifyMaps d v P i j h).stack (modifyMaps d v P j k g) =
      modifyMaps d v P i k (h.trans g) := by
  by_cases hj : j = 0
  · have : i = j := le_antisymm h (hj ▸ Fin.zero_le _)
    subst i
    rw [relay_unit, unit_stack]
  have hk : k ≠ 0 := fun hk => hj (le_antisymm (hk ▸ g) (Fin.zero_le _))
  unfold modifyMaps
  rw [ite_eq_right (show ¬(j = 0 ∧ k ≠ 0) from fun h => hj h.1)]
  by_cases hi : i = 0
  · rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left ⟨hi, hk⟩, stack_assoc, P.stack]
  · rw [ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1), P.stack]

lemma hinge_left (i j : l.Pos) (h : i ≤ j) :
    (modifyMaps d v P i j h).left (modifyBasepoint d v P j) = modifyBasepoint d v P i := by
  by_cases hj : j = 0
  · have : i = j := le_antisymm h (hj ▸ Fin.zero_le _)
    subst i
    rw [relay_unit, unit_left]
  unfold modifyBasepoint modifyMaps
  rw [ite_eq_right hj, ← right_left]
  by_cases hi : i = 0
  · rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left hi, ← left_left, P.left]
  · rw [ite_eq_right (fun h => hi h.1), ite_eq_right hi, P.left]

def insertOperation : Cycle p x l where
  run := modifyMaps d v P
  back i j := (modifyBasepoint d v P i).right (modifyMaps d v P 0 j (Fin.zero_le _))
  unit := relay_unit d v P
  stack := relay_stack d v P
  left _ _ _ _ := by rw [← right_left,hinge_left]
  right _ _ _ _ := by rw [right_right,relay_stack]

lemma insertOperation_hinge (i : l.Pos) :
    (insertOperation d v P).back i 0 = modifyBasepoint d v P i := by
  unfold insertOperation
  dsimp
  rw [relay_unit, right_unit]

lemma insertOperation_load : (insertOperation d v P).occurrences = v.vars + P.occurrences := by
  unfold VertexString.BarTerms.occurrences
  rw [insertOperation_hinge, modifyBasepoint, ite_eq_left rfl]
  cases d
  · simp [leftInput, rightInput]
  · simp [leftInput, rightInput, add_comm]

lemma insertOperation_sub (t : Tuple y x) :
    substitute (insertOperation d v P) t = insertOperation d (v.sub t) (substitute P t) := by
  apply cycle_ext
  · intro i j h
    change (modifyMaps ..).sub t = modifyMaps ..
    unfold modifyMaps
    split
    · rw [stack_sub]
      cases d
      · rfl
      · rw [leftInput, ite_eq_left rfl, unit_sub]
        rfl
    · rfl
  · intro i
    change ((insertOperation d v P).back i 0).sub t = _
    rw [insertOperation_hinge, insertOperation_hinge]
    unfold modifyBasepoint
    cases d <;> split <;> simp [rightInput, leftInput, substitute, left_sub, right_sub]

abbrev transportAlong (f : l ⟶ m) (Q : Cycle p x l) := Q.along ((indexDiagram p).map f)

lemma insertOperation_along (f : l ⟶ m) (hf : ∀ i, f i = 0 ↔ i = 0) :
    transportAlong f (insertOperation d v P) = insertOperation d v (transportAlong f P) := by
  apply cycle_ext
  · intro i j h
    change modifyMaps d v P (f i) (f j) _ = modifyMaps d v (transportAlong f P) i j h
    simp only [modifyMaps, ne_eq, hf]
    rfl
  · intro i
    rw [insertOperation_hinge]
    change (insertOperation d v P).back (f i) (f 0) =
      (if i = 0 then (leftInput d v).left (P.back (f i) (f 0)) else P.back (f i) (f 0)).right (rightInput d v)
    rw [(hf 0).mpr rfl, insertOperation_hinge]
    simp only [modifyBasepoint, hf]

lemma insertOperation_across (f : l ⟶ m) (hf : ∀ i, f i ≠ 0) :
    transportAlong f (insertOperation false v P) = transportAlong f (insertOperation true v P) := by
  apply cycle_ext
  · intro i j h
    change modifyMaps false v P (f i) (f j) _ = modifyMaps true v P (f i) (f j) _
    simp only [modifyMaps, hf, false_and, ite_false]
  · intro i
    change ((modifyBasepoint false v P (f i)).right (modifyMaps false v P 0 (f 0) _)) =
      (modifyBasepoint true v P (f i)).right (modifyMaps true v P 0 (f 0) _)
    simp [modifyBasepoint, modifyMaps, hf, rightInput, leftInput, right_right]

lemma insertOperation_unit : insertOperation d (.unit x p) P = P := by

  apply cycle_ext
  · intro i j h
    change modifyMaps _ _ _ i j h = _
    simp [modifyMaps, leftInput]
  · intro i
    simp [insertOperation_hinge, modifyBasepoint, rightInput, leftInput]

end

def tailVars (x : TermContext s.Color) (a : s.Color) : Tuple (x.cons a) x :=
  fun i => WordTerm.var (x.cons a) i.succ

lemma total_split_vars (x : TermContext s.Color) (a : s.Color) :
    (WordTerm.var (x.cons a) 0).vars + WordTerm.occurrences (tailVars x a) = Finset.univ.val := by
  rw [← occurrences_cons, show WordTerm.cons (WordTerm.var _ 0) (tailVars x a) =
      WordTerm.var (x.cons a) from funext (Fin.cases rfl (fun _ => rfl)),
    occurrences_bind]
  exact (Multiset.bind_singleton _ id).trans (Multiset.map_id _)

/-- Acting on the edge immediately to the right of vertex zero (when false), respectively on its
incoming edge. -/
def endpointAction (p : s.Node) (l : Cycles) (d : Bool) :
    BarGluing.ActiveMap ((cycleRow p l).cons (arrow p p)) (cycleRow p l) :=
  WordTerm.activeMap (insertOperation d (WordTerm.var ((cycleRow p l).cons (arrow p p)) 0)
    (substituteCycle (indexList p l) (tailVars _ _))).toTuple
    (by rw [VertexString.BarTerms.total_toTuple,insertOperation_load,← VertexString.BarTerms.total_toTuple,
         toTuple_substituteCycle, total_split_vars])

lemma cohomologyMap_endpointAction (d : Bool) (v : WordTerm x (arrow p p)) (P : Cycle p x l) :
    BarGluing.subst (endpointAction p l d) (WordTerm.cons v P.toTuple) =
      (insertOperation d v P).toTuple := by
  have h :
      substitute (substituteCycle (indexList p l) (tailVars _ _)) (WordTerm.cons v P.toTuple) =
        P := by
    apply VertexString.BarTerms.toTuple_injective
    rw [← substTerms_toTuple, toTuple_substituteCycle]
    exact funext fun i => var_sub (WordTerm.cons v P.toTuple) i.succ
  rw [endpointAction, subst_act, substTerms_toTuple, insertOperation_sub, var_sub, h]
  rfl

lemma endpointAction_unit (c : NullaryArrow p p) (l : Cycles) (d : Bool) :
    atGenerator (endpointAction p l d) (letter c .zero) = 𝟙 _ :=
  BarGluing.subst_ext (induction_toTuple fun _ => by
    rw [subst_atGenerator, cohomologyMap_letter, nil_unit, head_cons, cohomologyMap_endpointAction, insertOperation_unit, BarGluing.subst_id])

lemma endpointAction_along (p : s.Node) (d : Bool) (f : l ⟶ m) (hf : ∀ i, f i = 0 ↔ i = 0) :
    endpointAction p l d ≫ indexMap p f = BarGluing.consMap (𝟙 _) (indexMap p f) ≫
      endpointAction p m d :=
  BarGluing.subst_ext (tuple_cons fun _ => induction_toTuple fun _ => by
    rw [BarGluing.subst_comp, BarGluing.subst_comp, subst_consMap, BarGluing.subst_id, head_cons,
        cohomologyMap_endpointAction, indexMap, cohomologyMap_phrase, cohomologyMap_phrase, cohomologyMap_endpointAction]
    exact congrArg VertexString.BarTerms.toTuple (insertOperation_along _ _ _ _ hf))

lemma endpointAction_across (p : s.Node) (f : l ⟶ m) (hf : ∀ i, f i ≠ 0) :
    endpointAction p l false ≫ indexMap p f = endpointAction p l true ≫ indexMap p f :=
  BarGluing.subst_ext (tuple_cons fun _ => induction_toTuple fun _ => by
    rw [BarGluing.subst_comp, BarGluing.subst_comp, cohomologyMap_endpointAction,
        cohomologyMap_endpointAction, indexMap, cohomologyMap_phrase, cohomologyMap_phrase]
    exact congrArg VertexString.BarTerms.toTuple (insertOperation_across _ _ _ hf))

/-! Vertex and edge calculations. -/

lemma toTuple_one (P : Cycle p x CyclicAction.one) : P.toTuple = vt⟦P.back 0 0⟧ :=
  funext (Fin.cases rfl (fun i => Fin.elim0 i))

lemma toTuple_two (P : Cycle p x two) : P.toTuple = vt⟦P.edgeTerm (0 : Fin 1), P.last⟧ :=
  funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))

lemma endpointAction_vertexL (p : s.Node) : endpointAction p CyclicAction.one false = ℓμ p :=
  BarGluing.subst_ext (tuple_cons fun _ => induction_toTuple fun _ => by
    rw [cohomologyMap_endpointAction, toTuple_one, toTuple_one, ℓμ, subst_left, insertOperation_hinge,
        modifyBasepoint, ite_eq_left rfl]
    simp [rightInput, leftInput])

lemma endpointAction_vertexR (p : s.Node) : endpointAction p CyclicAction.one true = ρμ p :=
  BarGluing.subst_ext (tuple_cons fun _ => induction_toTuple fun _ => by
    rw [cohomologyMap_endpointAction, toTuple_one, toTuple_one, ρμ, subst_right, insertOperation_hinge,
        modifyBasepoint, ite_eq_left rfl]
    simp [rightInput, leftInput])

abbrev cyclicActionLine (P : Cycle p x two) := P.edgeTerm (0 : Fin 1)

lemma cohomologyMap_endpointAction_two (d : Bool) (v w : WordTerm x (arrow p p))
    (u : WordTerm x (bimodule p p)) :
    BarGluing.subst (endpointAction p two d) vt⟦v, w, u⟧ =
      vt⟦(leftInput d v).stack w, u.right (rightInput d v)⟧ := by
  let P := substituteCycle (indexList p two) vt⟦w, u⟧
  have h : P.toTuple = vt⟦w, u⟧ := toTuple_substituteCycle _
  have h₁ : cyclicActionLine P = w := congrFun h (0 : Fin 2)
  have h₂ : P.last = u := congrFun h (1 : Fin 2)
  rw [← h, cohomologyMap_endpointAction, toTuple_two, ← h₁, ← h₂]
  congr 1
  rw [VertexString.BarTerms.last, insertOperation_hinge]
  rfl

lemma endpointAction_pairValueL (c : NullaryArrow p p) (a : Multiplicity) :
    BarGluing.consMap (𝟙 _) (insertOp (letter c a) (ModuleContext p)) ≫ endpointAction p two false =
      BarGluing.consMap (rσ c a) (𝟙 _) :=
  BarGluing.subst_ext (tuple_cons fun _ => tuple_cons fun _ => tuple_nil (by
    rw [BarGluing.subst_comp, subst_consMap, BarGluing.subst_id, subst_insertOp,
        cohomologyMap_letter,
        head_cons, head_cons, cohomologyMap_endpointAction_two, subst_consMap, cohomologyMap_rσ, head_cons, BarGluing.subst_id]
    simp [leftInput, rightInput]))

lemma endpointAction_pairValueR (c : NullaryArrow p p) (a : Multiplicity) :
    BarGluing.consMap (𝟙 _) (insertOp (letter c a) (ModuleContext p)) ≫ endpointAction p two true =
      ρμ p ≫ insertOp (letter c a) (ModuleContext p) :=
  BarGluing.subst_ext (tuple_cons fun _ => tuple_cons fun _ => tuple_nil (by
    rw [BarGluing.subst_comp, subst_consMap, BarGluing.subst_id, subst_insertOp,
        cohomologyMap_letter,
        head_cons, head_cons, cohomologyMap_endpointAction_two, BarGluing.subst_comp, ρμ, subst_right, subst_insertOp, cohomologyMap_letter]
    simp [head_cons, leftInput, rightInput]))

abbrev takeFirst : two ⟶ one := (VertexString.first ()).app CyclicAction.one

abbrev dropFirst : two ⟶ one := (VertexString.drop ()).app CyclicAction.one

lemma indexMap_takeFirst (p : s.Node) : indexMap p takeFirst = ℓμ p :=
  BarGluing.subst_ext (induction_toTuple fun P => by
    rw [indexMap, cohomologyMap_phrase, toTuple_one, toTuple_two, ℓμ, subst_left]
    have h : (cyclicActionLine P).left P.last = P.back 0 0 := P.left 0 (1 : Fin 2) 0 (Fin.zero_le _)
    exact congrArg (fun v => vt⟦v⟧) h.symm)

lemma indexMap_dropFirst (p : s.Node) : indexMap p dropFirst = ρμ p :=
  BarGluing.subst_ext (induction_toTuple fun P => by
    rw [indexMap, cohomologyMap_phrase, toTuple_one, toTuple_two, ρμ, subst_right]
    have h : P.last.right (cyclicActionLine P) = P.back (1 : Fin 2) (1 : Fin 2) :=
      P.right (1 : Fin 2) 0 (1 : Fin 2) (Fin.zero_le _)
    exact congrArg (fun v => vt⟦v⟧) h.symm)

end CyclicAction
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam.Color
open OAI.CategoryTheory.DG.Seam (NullaryArrow)
open CupCap CupCap.Diagram

namespace CyclicAction
variable {s : Seam.{0}} {p : s.Node} {F : SplitDiagram (TermContext s.Color) DGCat}

open OAI.CategoryTheory.DG.WordTerm

abbrev evaluateOperation {y : TermContext s.Color} (f : BarGluing.ActiveMap (ModuleContext p) y) :=
  BarGluing.subst f (WordTerm.var (ModuleContext p))

lemma evaluateOperation_inj {y : TermContext s.Color} {f g : BarGluing.ActiveMap
      (ModuleContext p) y}
    (h : evaluateOperation f = evaluateOperation g) : f = g := by
  rw [evaluateOperation, BarGluing.subst, mapTerms_var, evaluateOperation, BarGluing.subst,
      mapTerms_var] at h
  exact ActiveCat.Hom.ext (arrow_ext (congrFun h))

namespace HochschildChains

variable (c : NullaryArrow p p) (x : ModuleObject p F)

def RepresentsUnit {j : s.Color} (v : WordTerm (ModuleContext p) j) :=
  ∃ (e : j = arrow p p) (a : Multiplicity), v.castColor e = unitAt c a

def RepresentsEnd {j : s.Color} (v : WordTerm (ModuleContext p) j) :=
  ∃ (e : j = bimodule p p) (f : BarGluing.ActiveMap (ModuleContext p) (ModuleContext p)),
    evaluateOperation f = vt⟦v.castColor e⟧ ∧ ActionComparison.GeneratedUpToIso c x
      ((F.act f).obj x)

def ConcentratedHomsPair {y : TermContext s.Color} (t u : Tuple (ModuleContext p) y) :=
  ∃ (f g : BarGluing.ActiveMap (ModuleContext p) y), evaluateOperation f = t ∧ evaluateOperation g =
    u ∧
    ConcentratedInZero (HomAt F ((F.act f).obj x) ((F.act g).obj x))

variable {c x} {B : GeneratorData F c} (r : ActionComparison B x)
include r

lemma concentratedHoms_last {j : s.Color} {v w : WordTerm (ModuleContext p) j}
    (hv : RepresentsEnd c x v) (hw : RepresentsEnd c x w) : ConcentratedHomsPair x vt⟦v⟧ vt⟦w⟧ := by
  obtain ⟨rfl, f, hv, hf⟩ := hv
  obtain ⟨_, g, hw, hg⟩ := hw
  exact ⟨f, g, hv, hw, r.concentratedInZero_of_generated hf hg⟩

omit r in
lemma concentratedHoms_cons (B : GeneratorData F c) {j : s.Color}
    {v w : WordTerm (ModuleContext p) j}
    {y : TermContext s.Color} {t u : Tuple (ModuleContext p) y}
    (hv : RepresentsUnit c v) (hw : RepresentsUnit c w) (h : ConcentratedHomsPair x t u) :
    ConcentratedHomsPair x (cons v t) (cons w u) := by
  obtain ⟨rfl, a, hv⟩ := hv
  obtain ⟨_, b, hw⟩ := hw
  rw [castColor_refl] at hv hw
  obtain ⟨f, g, rfl, rfl, h⟩ := h
  refine ⟨f ≫ insertOp (letter c a) y, g ≫ insertOp (letter c b) y, ?_, ?_, ?_⟩
  · rw [hv, evaluateOperation, BarGluing.subst_comp, subst_insertOp, cohomologyMap_letter,
        head_cons]
  · rw [hw, evaluateOperation, BarGluing.subst_comp, subst_insertOp, cohomologyMap_letter,
        head_cons]
  · rw [act_seq, act_seq]
    exact ConcentratedInZero.above (f := peelOne F _ _) (B.seg _).1 (plug_peel ..) (plug_peel ..)
      (ConcentratedInZero.tensorPair (B.concentratedHoms a b) h)

lemma concentratedHoms_pack {n : ℕ} (f : Fin (n+1) → s.Color)
    (t u : Tuple (ModuleContext p) (TermContext.pack _ f)) :
    (∀ i : Fin n, RepresentsUnit c (t i.castSucc)) → RepresentsEnd c x (t (Fin.last n)) →
    (∀ i : Fin n, RepresentsUnit c (u i.castSucc)) → RepresentsEnd c x (u (Fin.last n)) →
    ConcentratedHomsPair x t u := by
  induction n with
  | zero =>
    revert t u
    change ∀ (t u : Tuple (ModuleContext p) ctx⟦f 0⟧), _
    exact tuple_cons fun _ => tuple_nil (tuple_cons fun _ => tuple_nil fun _ hv _ hw =>
      concentratedHoms_last r hv hw)
  | succ n ih =>
    revert t u
    let g (i : Fin (n+1)) := f i.succ
    change ∀ (t u : Tuple (ModuleContext p) ((TermContext.pack _ g).cons (f 0))), _
    exact tuple_cons fun _ t => tuple_cons fun _ u ht ht' hu hu' =>
      concentratedHoms_cons B (ht 0) (hu 0) (ih g t u (fun i => ht i.succ) ht' (fun i => hu i.succ) hu')

omit r

variable (c x) {l m : Cycles}

structure liftCycle (P : Cycle p (ModuleContext p) l) : Prop where
  compatiblePath (i j : l.Pos) (h) : RepresentsUnit c (P.run i j h)
  back (i j : l.Pos) (h : j ≤ i) : RepresentsEnd c x (P.back i j)

variable {c x} {P Q : Cycle p (ModuleContext p) l}

lemma liftCycle.moves (h : liftCycle c x P) (f : l ⟶ m) :
    liftCycle c x (transportAlong f P) :=
  ⟨fun _ _ _ => h.compatiblePath _ _ _, fun _ _ e => h.back _ _ (f.mono e)⟩

lemma liftCycle.compatible_successor (h : liftCycle c x P) (i : l.Gap) :
    RepresentsUnit c (P.toTuple i.castSucc) := by
  rw [P.toTuple_gap]
  obtain ⟨_, a, e⟩ : RepresentsUnit c (P.edgeTerm i) := h.compatiblePath _ _ _
  refine ⟨(indexList p l).barContext_gap i, a, ?_⟩
  rw [castColor_trans]
  exact e

lemma liftCycle.terminal_comparison (h : liftCycle c x P) :
    RepresentsEnd c x (P.toTuple (indexList p l).top) := by
  rw [P.toTuple_top]
  obtain ⟨_, f, e, hf⟩ : RepresentsEnd c x P.last := h.back _ _ (Fin.zero_le _)
  refine ⟨(indexList p l).barContext_top, f, ?_, hf⟩
  rw [castColor_trans]
  exact e

include r in
lemma concentratedHoms_commutingRightModule (h : liftCycle c x P) (g : liftCycle c x Q) :
    ConcentratedHomsPair x P.toTuple Q.toTuple :=
  concentratedHoms_pack r (indexList p l).barColor _ _ h.compatible_successor h.terminal_comparison
    g.compatible_successor g.terminal_comparison

variable (c x) in
def HasIntervalRealization (l : Cycles) (y : (F.obj (cycleRow p l)).Obj) :=
  ∃ (f : BarGluing.ActiveMap (ModuleContext p) (cycleRow p l)) (P : Cycle p (ModuleContext p) l),
    liftCycle c x P ∧ evaluateOperation f = P.toTuple ∧ y = (F.act f).obj x

variable {y z : (F.obj (cycleRow p l)).Obj}

include r in
lemma concentratedHoms (h : HasIntervalRealization c x l y) (g : HasIntervalRealization c x l z) :
    ConcentratedInZero (HomAt F y z) := by
  obtain ⟨_, _, h, h₀, rfl⟩ := h; obtain ⟨_, _, g, g₀, rfl⟩ := g
  obtain ⟨_, _, a, b, e⟩ := concentratedHoms_commutingRightModule r h g
  rw [evaluateOperation_inj (h₀.trans a.symm), evaluateOperation_inj (g₀.trans b.symm)]
  exact e

lemma comparison_of_action (h : HasIntervalRealization c x l y) (f : l ⟶ m) :
    HasIntervalRealization c x m ((F.act (indexMap p f)).obj y) := by
  obtain ⟨g, P, h, h₀, rfl⟩ := h
  refine ⟨g ≫ indexMap p f, transportAlong f P, h.moves f, ?_, (act_seq ..).symm⟩
  rw [evaluateOperation, BarGluing.subst_comp, ← evaluateOperation, h₀, indexMap,
      cohomologyMap_phrase]

lemma fin_two_cases {motive : Fin 2 → Prop} (h : motive 0) (g : motive 1) :
    ∀ i, motive i :=
  Fin.cases h (Fin.cases g fun i => Fin.elim0 i)

lemma mkCommutingRightModule (P : Cycle p (ModuleContext p) two)
    (n : RepresentsUnit c (cyclicActionLine P))
    (h₁ : RepresentsEnd c x (P.back 0 0)) (h₂ : RepresentsEnd c x P.last)
    (h₃ : RepresentsEnd c x (P.back (1 : Fin 2) (1 : Fin 2))) : liftCycle c x P := by
  have u (i : Fin 2) : RepresentsUnit c (P.run i i le_rfl) :=
    ⟨rfl, .zero, by rw [castColor_refl, P.unit, nil_unit]⟩
  have no : ¬ ((1 : Fin 2) ≤ 0) := by decide
  constructor
  · exact fin_two_cases (fin_two_cases (fun _ => u _) (fun _ => n))
      (fin_two_cases (fun h => (no h).elim) (fun _ => u _))
  · exact fin_two_cases (fin_two_cases (fun _ => h₁) (fun h => (no h).elim))
      (fin_two_cases (fun _ => h₂) (fun _ => h₃))

include r in
lemma base (z : Diagram × Diagram) : HasIntervalRealization c x two (markedPair c x z) := by
  let f :=
    rightInsertion c (multiplicity z.2) ≫ insertOp (letter c (multiplicity z.1)) (ModuleContext p)
  let P := substituteCycle (indexList p two) (evaluateOperation f)
  have e : evaluateOperation f = P.toTuple :=
    (toTuple_substituteCycle (l := indexList p two) (evaluateOperation f)).symm
  have et : (F.act f).obj x = markedPair c x z := by unfold f; rw [act_seq,reach_rn]
  refine ⟨f, P, ?_, e, et.symm⟩
  have eh :
      cons (unitAt c (multiplicity z.1)) (evaluateOperation (rightInsertion c (multiplicity z.2))) =
        P.toTuple := by
    rw [← e]
    unfold f; rw [evaluateOperation, evaluateOperation, BarGluing.subst_comp, subst_insertOp, cohomologyMap_letter, head_cons]
  apply mkCommutingRightModule
  · exact ⟨rfl, multiplicity z.1, (congrFun eh (0 : Fin 2)).symm⟩
  · refine ⟨rfl, f ≫ indexMap p takeFirst, ?_, ?_⟩
    · rw [evaluateOperation, BarGluing.subst_comp, ← evaluateOperation, e, indexMap, cohomologyMap_phrase, toTuple_one]; rfl
    · rw [act_seq, et, indexMap_takeFirst]
      exact r.generatedUpToIso_blend z.1 z.2
  · refine ⟨rfl, rightInsertion c (multiplicity z.2), ?_, ?_⟩
    · exact funext (Fin.cases (congrFun eh (1 : Fin 2)) (fun i => Fin.elim0 i))
    · rw [reach_rn]
      exact ActionComparison.generatedUpToIso _

  · refine ⟨rfl, f ≫ indexMap p dropFirst, ?_, ?_⟩
    · rw [evaluateOperation, BarGluing.subst_comp, ← evaluateOperation, e, indexMap, cohomologyMap_phrase, toTuple_one]; rfl
    · rw [act_seq, et, indexMap_dropFirst]
      have e' :
          (F.act (ρμ p)).obj (markedPair c x z) = rightAction c x (pairMultiplicity z.2 z.1) :=
        ActionComparison.flip_obj B x z
      rw [e']
      exact ActionComparison.generatedUpToIso _

end HochschildChains

def GeneratedObjects (c : NullaryArrow p p) (x : ModuleObject p F) (l : Cycles)
    (y : (F.obj (cycleRow p l)).Obj) :=
  ∃ (z : Diagram × Diagram) (f : two ⟶ l), (F.act (indexMap p f)).obj (markedPair c x z) = y

variable {c : NullaryArrow p p} {x : ModuleObject p F} {l m : Cycles}
  {y w : (F.obj (cycleRow p l)).Obj}

lemma GeneratedObjects.moves (h : GeneratedObjects c x l y) (f : l ⟶ m) :
    GeneratedObjects c x m ((F.act (indexMap p f)).obj y) := by
  obtain ⟨z, g, rfl⟩ := h
  refine ⟨z, g ≫ f, ?_⟩
  have e := (indexDiagram p ⋙ F.barDiagram).map_comp g f
  exact congrArg (fun d => d.obj (markedPair c x z)) e

lemma generatedObjects_keys (z : Diagram × Diagram) : GeneratedObjects c x two (markedPair c x z) :=
  ⟨z, 𝟙 _, congrArg (fun d => d.obj (markedPair c x z)) ((indexDiagram p ⋙ F.barDiagram).map_id
        two)⟩

lemma generatedObjects_initial : GeneratedObjects c x one x := by
  refine ⟨(through, through), dropFirst, ?_⟩
  rw [indexMap_dropFirst]
  change (F.act (ρμ p)).obj ((F.act (insertOp (letter c .zero) (ModuleContext p))).obj x) = _
  rw [← act_seq]
  exact reach_rn c x .zero

lemma ActionComparison.concentratedHoms_generatedObjects {B : GeneratorData F c}
    (r : ActionComparison B x)
    (h : GeneratedObjects c x l y) (g : GeneratedObjects c x l w) : ConcentratedInZero
      (HomAt F y w) := by
  obtain ⟨_, _, rfl⟩ := h; obtain ⟨_, _, rfl⟩ := g
  exact HochschildChains.concentratedHoms r (HochschildChains.comparison_of_action
      (HochschildChains.base r _) _) (HochschildChains.comparison_of_action
      (HochschildChains.base r _) _)

end CyclicAction
end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
