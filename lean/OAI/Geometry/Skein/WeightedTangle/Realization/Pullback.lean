import OAI.Geometry.Skein.WeightedTangle.OppositeTransport

/-!
A fully faithful comparison lifts a restricted action and its transport along a factorization of the
term map.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function FramedFamily PhasedTangle _root_.CategoryTheory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace PullbackAction

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {s : Site M} {t : Site N}
variable {X Y Z : Labels} {C : Interpretation X} {E : Interpretation Y} {F : TermMap X Y True}
variable {d : Prop}

def ResolvedTangle (R : InterpretationMap C E F) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x y : ClosedTerm X True s),
    Bijective (R.map (x := x) (y := y))

variable {R : InterpretationMap C E F}

lemma recover (h : PullbackAction.ResolvedTangle R) {u v : Arrow C s} (src : u.src = v.src)
    (tgt : u.tgt = v.tgt) (k : R.mapArrow u = R.mapArrow v) : u = v := by
  obtain ⟨_, _, r⟩ := u
  obtain ⟨_, _, r'⟩ := v
  cases src; cases tgt
  exact congrArg (C.arrow _ _) ((h _ _).1 (E.arrow_injective _ _ k))

lemma canLift (h : PullbackAction.ResolvedTangle R) (a b : ClosedTerm X True s)
    {a' b' : ClosedTerm Y True (F.site s)}
    (u : F.mapRegular a = a') (v : F.mapRegular b = b') {K : Cochain}
      (f : Morita.CohomologyMap K (E.complex a' b')) :
    ∃ g : Morita.CohomologyMap K (C.complex a b), ∀ r, R.mapArrow (C.arrow a b (g r)) =
      E.arrow a' b' (f r) := by
  cases u; cases v
  exact ⟨(R.map.inv (h a b)).comp f, fun _ => congrArg (E.arrow _ _)
      (R.map.apply_inv (h := h a b) _)⟩

variable (h : PullbackAction.ResolvedTangle R) (p : PlacementMap F) (D : RestrictedTransport E d)

def contextAction : ContextAction C where
  act {_ _ _ _} A {x y} := (canLift h _ _ (p.fill A x) (p.fill A y)
    ((D.act (F.context A)).comp (R.map (x := x) (y := y)))).choose

lemma contextAction_over (A : Context X True t s) (u : Arrow C t) :
    R.mapArrow ((contextAction h p D).applyContext A u) = D.applyContext (F.context A)
      (R.mapArrow u) :=
  (canLift h _ _ (p.fill A u.src) (p.fill A u.tgt)
    ((D.act (F.context A)).comp (R.map (x := u.src) (y := u.tgt)))).choose_spec u.val

variable {s₀ : P → Site M} {t₀ : P → Site N} {l r : P}

def halfGerm (x y : ClosedPath X True s₀ l r) :
    Morita.CohomologyMap (C.complex x.lo y.lo) (C.complex x.hi y.hi) :=
  (R.map.inv (h _ _)).comp ((D.move (F.closedPath x) (F.closedPath y)).comp
      (R.map (x := x.lo) (y := y.lo)))

lemma halfGerm_map (x y : ClosedPath X True s₀ l r) (u : C.homology x.lo y.lo) :
    R.map (PullbackAction.halfGerm h D x y u) = D.move (F.closedPath x) (F.closedPath y)
      (R.map (x := x.lo) (y := y.lo) u) :=
  R.map.apply_inv (h := h _ _) _

variable {p} (j : p.HoldsHasFiniteFibers False d)

include j in
lemma hasFiniteFibers_over (u : Arrow C s) : (R.mapArrow u).HasFiniteFibers d :=
  ⟨j.preservesFiniteness u.src.hasFiniteFibers_false,
      j.preservesFiniteness u.tgt.hasFiniteFibers_false⟩

include j in
lemma hasFiniteFibers_closedPath (x : ClosedPath X True s₀ l r) :
    (F.closedPath x).HasFiniteFibers d :=
  fun i => j.preservesFiniteness ((x.atP i).hasFiniteFibers_false)

lemma pathMove {x x' y y' : ClosedPath Y True (fun i => F.site (s₀ i)) l r}
    (ex : x = x') (ey : y = y') {u : E.homology x.lo y.lo} {v : E.homology x'.lo y'.lo}
    (e : E.arrow x.lo y.lo u = E.arrow x'.lo y'.lo v) :
    E.arrow x.hi y.hi (D.move x y u) = E.arrow x'.hi y'.hi (D.move x' y' v) := by
  cases ex; cases ey
  rw [E.arrow_injective _ _ e]

include j in
lemma applies (m : MovingContext X True t₀ s₀ l r)
    (x y : ClosedPath X True t₀ l r) (u : C.homology x.lo y.lo) :
    PullbackAction.halfGerm h D (m.fill x) (m.fill y) ((contextAction h p D).act (x := x.lo)
        (y := y.lo) m.lo u) =
      (contextAction h p D).act (x := x.hi) (y := y.hi) m.hi
        (PullbackAction.halfGerm h D x y u) := by
  apply (h (m.fill x).hi (m.fill y).hi).1
  apply E.arrow_injective _ _
  rw [halfGerm_map]
  refine (pathMove D (p.movingContext_fill m x) (p.movingContext_fill m y)
    (contextAction_over h p D _ (C.arrow x.lo y.lo u))).trans ?_

  refine Eq.trans ?_ (contextAction_over h p D m.hi (C.arrow x.hi y.hi
        (PullbackAction.halfGerm h D x y u))).symm
  refine congrArg (E.arrow _ _) ?_
  refine (D.move_act (p.movingContext m) (F.closedPath x) (F.closedPath y)
      (R.map (x := x.lo) (y := y.lo) u)
    (fun i => j.context (m.atP i).hasFiniteFibers_false)
    (hasFiniteFibers_closedPath j x) (hasFiniteFibers_closedPath j y)).trans ?_
  exact congrArg _ (halfGerm_map h D x y u).symm

def take : RestrictedTransport C False where
  toContextAction := contextAction h p D
  applyContext_idArrow A x ha hx := recover h rfl rfl (by
    rw [contextAction_over, R.mapArrow_idArrow, R.mapArrow_idArrow, p.fill]
    exact D.applyContext_idArrow _ _ (j.context ha) (j.preservesFiniteness hx))
  applyContext_mul A u v eq ha _ _ := recover h rfl rfl (by
    rw [contextAction_over, R.mapArrow_mul _ _ eq, R.mapArrow_mul _ _ (congrArg A.fill eq),
      contextAction_over, contextAction_over]
    exact D.applyContext_mul _ _ _ (congrArg F.mapRegular eq) (j.context ha) (hasFiniteFibers_over j u) (hasFiniteFibers_over j v))
  applyContext_id u _ := recover h (Context.fill_id _) (Context.fill_id _) (by
    rw [contextAction_over, p.context_id]
    exact D.applyContext_id _ (hasFiniteFibers_over j u))
  applyContext_pre A B u ha hb _ := recover h (Context.fill_pre ..) (Context.fill_pre ..) (by
    rw [contextAction_over, contextAction_over, contextAction_over, p.pre]
    exact D.applyContext_pre _ _ _ (j.context ha) (j.context hb) (hasFiniteFibers_over j u))

  swap A x y i k ne rest u v sx sy tx ty b a gu gv ha hx hy := by
    apply recover h
    · change (A.partialSubstitution x k).fill v.src = (A.partialSubstitution x i).fill u.src
      rw [tx, sx, Term.fill_partialSubstitution, Term.fill_partialSubstitution]
    · change (A.partialSubstitution y i).fill u.tgt = (A.partialSubstitution y k).fill v.tgt
      rw [sy, ty, Term.fill_partialSubstitution, Term.fill_partialSubstitution]
    let W := contextAction h p D
    rw [R.mapArrow_smul, R.mapArrow_mul _ _ (W.applyContext_join A x y ne rest u v sx ty),
      R.mapArrow_mul _ _ (W.applyContext_join A x y ne.symm (fun k a b => rest k b a) v u tx sy)]
    rw [contextAction_over h p D, contextAction_over h p D, contextAction_over h p D,
        contextAction_over h p D,
      p.partialSubstitution, p.partialSubstitution, p.partialSubstitution, p.partialSubstitution]
    exact D.swap _ _ _ ne (fun k a b => congrArg F.mapRegular (rest k a b))
      _ _ (congrArg F.mapRegular sx) (congrArg F.mapRegular sy) (congrArg F.mapRegular tx) (congrArg F.mapRegular ty)
      (R.grade_mapArrow gu) (R.grade_mapArrow gv)
      (j.term ha) (fun i => j.preservesFiniteness (hx i)) (fun i => j.preservesFiniteness (hy i))
  move := PullbackAction.halfGerm h D
  move_one x _ := by
    apply (h x.hi x.hi).1
    rw [halfGerm_map, R.map_one, R.map_one]
    exact D.move_one (F.closedPath x) (hasFiniteFibers_closedPath j x)
  move_mul x y z u v _ _ _ := by
    apply (h x.hi z.hi).1
    rw [halfGerm_map, R.map_mul, R.map_mul, halfGerm_map, halfGerm_map]
    exact D.move_mul (F.closedPath x) (F.closedPath y) (F.closedPath z) _ _
      (hasFiniteFibers_closedPath j x) (hasFiniteFibers_closedPath j y)
      (hasFiniteFibers_closedPath j z)
  move_act m x y u _ _ _ := applies h D j m x y u

  move_self x y u _ _ := by
    apply (h x.hi y.hi).1
    rw [halfGerm_map]
    exact D.move_self (F.closedPath x) (F.closedPath y) _ (hasFiniteFibers_closedPath j x)
      (hasFiniteFibers_closedPath j y)
  move_split x y r a b u _ _ := by
    apply (h x.hi y.hi).1
    rw [halfGerm_map h D x y]
    refine (halfGerm_map h D (x.back r a) (y.back r b) _).trans ?_
    refine (congrArg _ (halfGerm_map h D (x.front r a) (y.front r b) u)).trans ?_
    exact D.move_split (F.closedPath x) (F.closedPath y) r (F.disjointWeights _ a)
      (F.disjointWeights _ b) _
      (hasFiniteFibers_closedPath j x) (hasFiniteFibers_closedPath j y)
  move_pull f _ _ x y u _ _ := by
    apply (h x.hi y.hi).1
    rw [halfGerm_map h D x y]
    refine (halfGerm_map h D (x.pull f) (y.pull f) _).trans ?_
    exact D.move_pull f (F.closedPath x) (F.closedPath y) _ (hasFiniteFibers_closedPath j x)
      (hasFiniteFibers_closedPath j y)

lemma law : PreservesRestrictedTransport (R.restrictedHomMap False) (take h D j) D where
  preservesFiniteness := j.preservesFiniteness
  context := j.context
  action A u _ _ := contextAction_over h p D A u
  closedPath x y u _ _ := halfGerm_map h D x y u

def set {a b : Prop} {I : Interpretation Z} {G : TermMap Y Z True}
    {A : RestrictedTransport C a} {B : RestrictedTransport E b} {J : RestrictedTransport I d}
    (r : RestrictedMap A B F) (v : RestrictedMap B J G) :
    RestrictedMap A J (F.compose G) where
  map := fun { _ _ x y } => v.map.comp (r.map (x := x) (y := y))
  map_one x hx := (congrArg v.map (r.map_one x hx)).trans
    (v.map_one _ (r.sets.preservesFiniteness hx))
  map_mul u w hx hy hz := (congrArg v.map (r.map_mul u w hx hy hz)).trans
    (v.map_mul _ _ (r.sets.preservesFiniteness hx) (r.sets.preservesFiniteness hy) (r.sets.preservesFiniteness hz))
  sets := {
    preservesFiniteness h := v.sets.preservesFiniteness (r.sets.preservesFiniteness h)
    context h := v.sets.context (r.sets.context h)
    action A u ha hu := (congrArg v.mapArrow (r.sets.action A u ha hu)).trans
      (v.sets.action _ _ (r.sets.context ha) ⟨r.sets.preservesFiniteness hu.1, r.sets.preservesFiniteness hu.2⟩)
    closedPath x y u hx hy := (congrArg v.map (r.sets.closedPath x y u hx hy)).trans
      (v.sets.closedPath (F.closedPath x) (F.closedPath y) _
        (fun i => r.sets.preservesFiniteness (hx i)) (fun i => r.sets.preservesFiniteness (hy i)))
  }

variable {I : Interpretation Z} {G : TermMap Y Z True}
  {A : RestrictedTransport C False} {B : RestrictedTransport E False} {J : RestrictedTransport I d}

namespace Factor

variable (g : RestrictedMap B J G) (ff : PullbackAction.ResolvedTangle g.interpretationMap)
  (r : RestrictedMap A J (F.compose G))

def climb {x y : ClosedTerm X True s} :
    Morita.CohomologyMap (C.complex x y) (E.complex (F.mapRegular x) (F.mapRegular y)) :=
  (g.map.inv (ff _ _)).comp (r.map (x := x) (y := y))

lemma lift {x y : ClosedTerm X True s} (u : C.homology x y) :
    g.map (climb (x := x) (y := y) g ff r u) = r.map (x := x) (y := y) u :=
  g.map.apply_inv (h := ff _ _) _

def cylinder : RestrictedHomMap C E F False where
  map := climb g ff r
  map_one x hx := by
    apply (ff (F.mapRegular x) (F.mapRegular x)).1
    exact (lift g ff r _).trans ((r.map_one x hx).trans (g.interpretationMap.map_one _).symm)
  map_mul {_ _ x y z} u v hx hy hz := by
    apply (ff (F.mapRegular x) (F.mapRegular z)).1
    refine (lift g ff r _).trans ((r.map_mul u v hx hy hz).trans ?_)
    refine Eq.trans ?_ (g.interpretationMap.map_mul (y := F.mapRegular y) _ _).symm
    rw [← lift g ff, ← lift g ff]
    rfl

lemma reach (u : Arrow C s) :
    g.mapArrow ((cylinder g ff r).mapArrow u) = r.mapArrow u :=
  congrArg (I.arrow _ _) (lift g ff r _)

def descend (p : PlacementMap F) : RestrictedMap A B F where
  toRestrictedHomMap := cylinder g ff r
  sets := {
    preservesFiniteness _ := False.elim
    context _ := False.elim
    action K u a b := by
      refine recover ff (p.fill K u.src) (p.fill K u.tgt) ?_
      refine (reach g ff r _).trans ((r.sets.action K u a b).trans ?_)
      refine Eq.trans ?_ (g.sets.action (F.context K) _
        (Term.hasFiniteFibers_false _) (Arrow.hasFiniteFibers_false _)).symm
      exact congrArg (J.applyContext _) (reach ..).symm
    closedPath x y u hx hy := by
      apply (ff (F.mapRegular x.hi) (F.mapRegular y.hi)).1
      refine (lift g ff r _).trans ((r.sets.closedPath x y u hx hy).trans ?_)
      refine Eq.trans ?_ (g.sets.closedPath (F.closedPath x) (F.closedPath y) _
        (TermPath.hasFiniteFibers_false _) (TermPath.hasFiniteFibers_false _)).symm
      exact congrArg (J.move _ _) (lift g ff r (x := x.lo) (y := y.lo) u).symm
  }

end Factor

lemma lift_restrictedMap {Q : TermMap X Z True} (p : PlacementMap F)
    (g : RestrictedMap B J G) (ff : PullbackAction.ResolvedTangle g.interpretationMap)
    (r : RestrictedMap A J Q) (eq : F.compose G = Q) :
    ∃ f : RestrictedMap A B F, ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
      {x y : ClosedTerm X True s},
      HEq (g.map.comp (f.map (x := x) (y := y))) (r.map (x := x) (y := y)) := by
  cases eq
  exact ⟨Factor.descend g ff r p, heq_of_eq (DFunLike.ext _ _ (Factor.lift g ff r))⟩

end PullbackAction

end

end OAI.Geometry.Skein.WeightedTangle.Realization
