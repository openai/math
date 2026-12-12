import OAI.Geometry.Skein.WeightedTangle.ParallelArrows
import OAI.Geometry.Skein.WeightedTangle.RestrictedTransport

/-!
Passing to the opposite interpretation reverses graded arrows and restricted transport. Lifting
isomorphisms controls comparisons before and after this change.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {X Y Z : Labels} {g d e f : Prop} {s : WeightedTangle.Site M}
  {t : ∀ i, WeightedTangle.Site (L i)} {a : WeightedTangle.Site N} {C : Interpretation X}
    {E : Interpretation Y}

def Interpretation.op (C : Interpretation X) : Interpretation X where
  category t := (C.category t).op
  eval := C.eval

lemma op_mul {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {i j k : S}
    {x : S.cohomology j i} {y : S.cohomology k j} {p q}
    (hx : CategoryTheory.BigradedDG.Morita.Homogeneous p x)
      (hy : CategoryTheory.BigradedDG.Morita.Homogeneous q y) :
    S.underlying.op.mul y x = CategoryTheory.BigradedDG.koszulSign p q • (x ⋄ y) :=
  (S.underlying.compPair ..).braided_H hx hy

lemma op_map_mul {S T : CategoryTheory.BigradedDG.Morita.BundledCategory} {i j k : S} {v w z : T}
    (L : CategoryTheory.BigradedDG.Morita.CohomologyMap (S.homComplex k j) (T.homComplex z w))
    (R : CategoryTheory.BigradedDG.Morita.CohomologyMap (S.homComplex j i) (T.homComplex w v))
    (F : CategoryTheory.BigradedDG.Morita.CohomologyMap (S.homComplex k i) (T.homComplex z v))
    (h : ∀ x y, F (x ⋄ y) = R x ⋄ L y) (x y) :
    F (S.underlying.op.mul x y) = T.underlying.op.mul (L x) (R y) := by
  induction x using (S.homComplex k j).coh.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hx =>
    induction y using (S.homComplex j i).coh.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ hy =>
      rw [op_mul hy hx, map_smul, h, op_mul (R.map_degree hy) (L.map_degree hx)]

namespace Arrow

def op (u : Arrow C s) : Arrow C.op s :=
  ⟨u.tgt, u.src, u.val⟩

def unop (u : Arrow C.op s) : Arrow C s :=
  ⟨u.tgt, u.src, u.val⟩

lemma unop_injective : Injective (unop : Arrow C.op s → Arrow C s) :=
  (show LeftInverse op (unop : Arrow C.op s → Arrow C s) from fun _ => rfl).injective

lemma unop_mul {u v : Arrow C.op s} (he : u.src = v.tgt)
    {p q} (gu : u.grade p) (gv : v.grade q) :
    (u * v).unop = CategoryTheory.BigradedDG.koszulSign p q • (v.unop * u.unop) := by
  obtain ⟨j, k, x⟩ := u
  obtain ⟨i, _, y⟩ := v
  cases he
  change (C.op.arrow j k x * C.op.arrow i j y).unop =
    _ • (C.arrow j i y * C.arrow k j x)
  rw [← Interpretation.arrow_mul, ← Interpretation.arrow_mul,
      CategoryTheory.BigradedDG.koszulSign_comm]
  exact congrArg (C.arrow k i) (op_mul (S := C.category s) (x := y) (y := x) gv gu)

lemma unop_smul (u : Arrow C.op s) (k : ℂ) :
    (k • u).unop = k • u.unop := rfl

lemma HasFiniteFibers.unop {u : Arrow C.op s} (h : u.HasFiniteFibers d) :
    u.unop.HasFiniteFibers d := ⟨h.2, h.1⟩

end Arrow

lemma Term.fill_diagonal (A : Term X g t s)
    (x y : ∀ i, ClosedTerm X g (t i)) {i j : I} (ne : i ≠ j)
    (rest : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    (A.partialSubstitution y i).fill (x i) = (A.partialSubstitution x j).fill (y j) := by
  classical
  let z k := if k = i then x k else y k

  rw [← show z i = x i by simp [z], ← show z j = y j by simp [z, ne.symm]]
  rw [A.fill_partialSubstitution_at _ _ z fun _ h => ite_eq_right h,
      A.fill_partialSubstitution_at _ _ z]
  intro k hk
  by_cases e : k = i
  · exact ite_eq_left e
  exact (ite_eq_right e).trans (rest k e hk).symm

lemma ContextAction.applyContext_join (W : ContextAction C)
    (A : Term X True t s)
    (x y : ∀ i, ClosedTerm X True (t i)) {i j : I} (ne : i ≠ j)
    (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (u : Arrow C (t i)) (v : Arrow C (t j))
    (sx : u.src = x i) (ty : v.tgt = y j) :
    (W.applyContext (A.partialSubstitution y i) u).src =
      (W.applyContext (A.partialSubstitution x j) v).tgt := by
  rw [W.src_applyContext, W.tgt_applyContext, sx, ty]
  exact A.fill_diagonal x y ne rest

lemma RestrictedTransport.act_mul (D : RestrictedTransport C d) {A : Context X True a s}
    {x y z : ClosedTerm X True a} (h : A.HasFiniteFibers d)
    (hx : x.HasFiniteFibers d) (hy : y.HasFiniteFibers d) (hz : z.HasFiniteFibers d)
    (u : C.homology y z) (v : C.homology x y) :
    D.act A (u ⋄ v) = D.act A u ⋄ D.act A v := by
  apply C.arrow_injective (A.fill x) (A.fill z)
  rw [Interpretation.arrow_mul]
  change D.applyContext _ (C.arrow _ _ (u ⋄ v)) = D.applyContext _ (C.arrow _ _ u) *
    D.applyContext _ (C.arrow _ _ v)
  rw [Interpretation.arrow_mul]
  exact D.applyContext_mul _ _ _ rfl h ⟨hy, hz⟩ ⟨hx, hy⟩

def ContextAction.op (W : ContextAction C) : ContextAction C.op where
  act {_ _ _ _} A {x y} := W.act (x := y) (y := x) A

def RestrictedTransport.op (D : RestrictedTransport C d) : RestrictedTransport C.op d where
  toContextAction := D.toContextAction.op
  applyContext_idArrow A x h k := Arrow.unop_injective (D.applyContext_idArrow A x h k)
  applyContext_mul A u v eq h hu hv := by
    obtain ⟨j, k, x⟩ := u; obtain ⟨i, _, y⟩ := v; cases eq
    let W := D.toContextAction.op
    change W.applyContext A (C.op.arrow j k x * C.op.arrow i j y) =
      C.op.arrow _ _ (W.act (x := j) (y := k) A x) * C.op.arrow _ _ (W.act (x := i) (y := j) A y)
    rw [← Interpretation.arrow_mul, ← Interpretation.arrow_mul]
    refine congrArg (C.op.arrow _ _) ?_
    exact op_map_mul (D.act (x := k) (y := j) A) (D.act (x := j) (y := i) A)
      (D.act (x := k) (y := i) A) (D.act_mul h hu.2 hu.1 hv.1) x y
  applyContext_id u h := Arrow.unop_injective (D.applyContext_id u.unop h.unop)
  applyContext_pre A B u a b h := Arrow.unop_injective (D.applyContext_pre A B u.unop a b h.unop)
  swap A x y i j ne rest u v sx sy tx ty p q gu gv h hx hy := by
    let W := D.toContextAction.op
    apply Arrow.unop_injective
    rw [Arrow.unop_smul,
      Arrow.unop_mul (W.applyContext_join A x y ne rest u v sx ty) (W.grade_applyContext _ gu) (W.grade_applyContext _ gv),
      Arrow.unop_mul (W.applyContext_join A x y ne.symm (fun k a b => rest k b a) v u tx sy)
        (W.grade_applyContext _ gv) (W.grade_applyContext _ gu)]
    exact congrArg (CategoryTheory.BigradedDG.koszulSign p q • ·) (D.swap A y x ne.symm
      (fun k a b => (rest k b a).symm)
      v.unop u.unop ty tx sy sx gv gu h hy hx)
  move x y := D.move y x
  move_one x := D.move_one x
  move_mul x y z u v hx hy hz :=
    op_map_mul (D.move z y) (D.move y x) (D.move z x)
      (fun _ _ => D.move_mul z y x _ _ hz hy hx) u v
  move_act m x y u a b c := D.move_act m y x u a c b
  move_self x y u a b := D.move_self y x u b a
  move_split x y r i j u a b := D.move_split y x r j i u b a
  move_pull j _ _ x y u a b := D.move_pull j y x u b a

variable {F : TermMap X Y True} {W : FunctorialAction C} {V : FunctorialAction E}

def RestrictedHomMap.op (R : RestrictedHomMap C E F d) : RestrictedHomMap C.op E.op F d where
  map {_ _ x y} := R.map (x := y) (y := x)
  map_one x := R.map_one x
  map_mul {_ _ x y z} u v a b c := op_map_mul (R.map (x := z) (y := y)) (R.map (x := y) (y := x)) _
    (fun _ _ => R.map_mul _ _ c b a) u v

lemma PreservesRestrictedTransport.op {R : RestrictedHomMap C E F d} {D : RestrictedTransport C d}
    {G : RestrictedTransport E e}
    (h : PreservesRestrictedTransport R D G) : PreservesRestrictedTransport R.op D.op G.op where
  preservesFiniteness := h.preservesFiniteness
  context := h.context
  action A u a b := Arrow.unop_injective (h.action A u.unop a b.unop)
  closedPath x y u a b := h.closedPath y x u b a

def RestrictedMap.op {D : RestrictedTransport C d} {G : RestrictedTransport E e}
    (R : RestrictedMap D G F) :
    RestrictedMap D.op G.op F where
  toRestrictedHomMap := R.toRestrictedHomMap.op
  sets := R.sets.op

def Transport.functorialActionOp (D : Transport W True) : FunctorialAction C.op :=
  (D.restrictedTransport False).op.functorialAction

def Transport.op (D : Transport W True) : Transport D.functorialActionOp True :=
  (D.restrictedTransport False).op.transport

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Function
open FramedFamily PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
  {X Y Z : Labels} {d e : Prop} {s : Site M}
  {t : ∀ i, Site (L i)} {a : Site N} {C : Interpretation X} {E : Interpretation Y}
  {F : TermMap X Y True}

variable {u v w : Arrow C s} {x y z : ClosedTerm X True s}

namespace Arrow

lemma mul_pt (h : u.src = x) : u * C.idArrow x = u := by
  subst x; exact Interpretation.mul_idArrow _

lemma pt_mul (h : u.tgt = x) : C.idArrow x * u = u := by
  subst x; exact Interpretation.idArrow_mul _

lemma grade_zero_mul (h : u.grade 0) (k : v.grade 0) : (u * v).grade 0 :=
  by simpa only [zero_add] using grade_mul h k

lemma Route.hasFiniteFibers (h : u.Route x y) (hx : x.HasFiniteFibers d)
    (hy : y.HasFiniteFibers d) :
    u.HasFiniteFibers d :=
  ⟨h.1.symm ▸ hx, h.2.symm ▸ hy⟩

lemma HasFiniteFibers.point (h : x.HasFiniteFibers d) : (C.idArrow x).HasFiniteFibers d := ⟨h, h⟩

lemma HasFiniteFibers.mul (hu : u.HasFiniteFibers d) (hv : v.HasFiniteFibers d) :
    (u * v).HasFiniteFibers d := ⟨hv.1, hu.2⟩

lemma HasFiniteFibers.applyContext {A : Context X True s a} (hu : u.HasFiniteFibers d)
    (h : A.HasFiniteFibers d) (W : ContextAction C) :
    (W.applyContext A u).HasFiniteFibers d :=
   ⟨h.fill hu.1, h.fill hu.2⟩

structure InversePair (u v : Arrow C s) : Prop where
  grade : u.grade 0
  grade' : v.grade 0
  route : v.Route u.tgt u.src
  cancel : u * v = C.idArrow u.tgt
  cancel' : v * u = C.idArrow u.src

def IsIso (u : Arrow C s) : Prop := ∃ v, u.InversePair v

lemma InversePair.symm (h : u.InversePair v) : v.InversePair u :=
  ⟨h.grade', h.grade, ⟨h.route.2.symm, h.route.1.symm⟩,
   h.route.2.symm ▸ h.cancel', h.route.1.symm ▸ h.cancel⟩

lemma InversePair.unique (h : u.InversePair v) (k : u.InversePair w) : v = w := by
  calc
    _ = v * (u * w) := by rw [k.cancel,h.route.before]
    _ = w := by rw [← mul_assoc,h.cancel',k.route.after]

lemma IsIso.spec (h : u.IsIso) :
    ∃ i : C.homology u.tgt u.src, u.InversePair (C.arrow u.tgt u.src i) := by
  obtain ⟨v, p⟩ := h
  obtain ⟨i, e⟩ := p.route.write
  exact ⟨i, e.symm ▸ p⟩

open scoped Classical in
def reverseOrZero (u : Arrow C s) : Arrow C s :=
  C.arrow u.tgt u.src (if h : u.IsIso then h.spec.choose else 0)

lemma Route.reverseOrZero (h : u.Route x y) : u.reverseOrZero.Route y x := ⟨h.2, h.1⟩

namespace IsIso

lemma pair (h : u.IsIso) : u.InversePair u.reverseOrZero := by
  rw [Arrow.reverseOrZero, dite_eq_left h]
  exact h.spec.choose_spec

lemma grade (h : u.IsIso) : u.grade 0 := h.pair.grade

lemma cancel (h : u.IsIso) : u * u.reverseOrZero = C.idArrow u.tgt := h.pair.cancel

lemma cancel' (h : u.IsIso) : u.reverseOrZero * u = C.idArrow u.src := h.pair.cancel'

lemma reverseOrZero (h : u.IsIso) : u.reverseOrZero.IsIso := ⟨_, h.pair.symm⟩

lemma mono (h : u.IsIso) (kv : u.src = v.tgt) (kw : u.src = w.tgt)
    (p : u * v = u * w) : v = w := by
  have := congrArg (u.reverseOrZero * ·) p
  rwa [← mul_assoc, ← mul_assoc _ _ w, h.cancel', pt_mul kv.symm, pt_mul kw.symm] at this

lemma epi (h : u.IsIso) (kv : v.src = u.tgt) (kw : w.src = u.tgt)
    (p : v * u = w * u) : v = w := by
  have := congrArg (· * u.reverseOrZero) p
  rwa [mul_assoc, mul_assoc, h.cancel, mul_pt kv, mul_pt kw] at this

lemma point_inversePair (C : Interpretation X) (x : ClosedTerm X True s) :
    (C.idArrow x).InversePair (C.idArrow x) :=
  ⟨C.grade_idArrow _, C.grade_idArrow _, Arrow.route _, C.mul_idArrow _, C.mul_idArrow _⟩

lemma point (C : Interpretation X) (x : ClosedTerm X True s) : (C.idArrow x).IsIso :=
  ⟨_, point_inversePair ..⟩

lemma inversePair_mul (h : u.IsIso) (k : v.IsIso) (e : u.src = v.tgt) :
    (u * v).InversePair (v.reverseOrZero * u.reverseOrZero) := by
  refine ⟨grade_zero_mul h.grade k.grade, grade_zero_mul k.reverseOrZero.grade
      h.reverseOrZero.grade, ⟨rfl, rfl⟩, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc v, k.cancel, pt_mul (show u.reverseOrZero.tgt = _ from e), h.cancel,
        tgt_mul]
  · rw [mul_assoc, ← mul_assoc u.reverseOrZero, h.cancel', pt_mul e.symm, k.cancel', src_mul]

lemma mul (h : u.IsIso) (k : v.IsIso) (e : u.src = v.tgt) :
    (u * v).IsIso := ⟨_, h.inversePair_mul k e⟩

end IsIso

lemma InversePair.reverseOrZero_eq (h : u.InversePair v) : u.reverseOrZero = v :=
  (show u.IsIso from ⟨_, h⟩).pair.unique h

end Arrow

namespace Interpretation

/-- `Arrow` from a fixed isomorphism with endpoints. -/
abbrev isoArrow (C : Interpretation X) (x y : ClosedTerm X True s) (i : C.iso x y) : Arrow C s :=
  C.arrow x y i.val

lemma route_isoArrow (C : Interpretation X) (x y : ClosedTerm X True s) (i : C.iso x y) :
    (C.isoArrow x y i).Route x y := Arrow.route _

lemma pair_isoArrow (C : Interpretation X) (x y : ClosedTerm X True s) (i : C.iso x y) :
    (C.isoArrow x y i).InversePair (C.arrow y x i.inv) := by
  refine ⟨i.degree, i.inv_degree, ⟨rfl, rfl⟩, ?_, ?_⟩
  · rw [isoArrow, ← arrow_mul, i.inverse_laws.1]
  · rw [isoArrow, ← arrow_mul, i.inverse_laws.2]

lemma iso_isoArrow (C : Interpretation X) (x y : ClosedTerm X True s) (i : C.iso x y) :
    (C.isoArrow x y i).IsIso := ⟨_, C.pair_isoArrow ..⟩

end Interpretation

lemma Arrow.IsIso.write (h : u.IsIso) (r : u.Route x y) :
    ∃ i : C.iso x y, C.isoArrow x y i = u := by
  obtain ⟨f, rfl⟩ := r.write
  obtain ⟨b, p⟩ := h.spec
  refine ⟨⟨f, p.grade, b, p.grade', ?_, ?_⟩, rfl⟩
  · exact C.arrow_injective y y ((Interpretation.arrow_mul ..).trans p.cancel)
  · exact C.arrow_injective x x ((Interpretation.arrow_mul ..).trans p.cancel')

/-- Assemble isomorphism in a particular hom. -/
def Arrow.IsIso.asIso (h : u.IsIso) (r : u.Route x y) : C.iso x y :=
  (h.write r).choose

lemma Arrow.IsIso.isoArrow_asIso (h : u.IsIso) (r : u.Route x y) :
    C.isoArrow x y (h.asIso r) = u :=
  (h.write r).choose_spec

namespace RestrictedHomMap
variable (R : RestrictedHomMap C E F d)

lemma src_mapArrow (u : Arrow C s) : (R.mapArrow u).src = F.mapRegular u.src := rfl

lemma tgt_mapArrow (u : Arrow C s) : (R.mapArrow u).tgt = F.mapRegular u.tgt := rfl

lemma grade_mapArrow {b} (h : u.grade b) : (R.mapArrow u).grade b :=
  (R.map (x := u.src) (y := u.tgt)).map_degree h

lemma mapArrow_idArrow (x : ClosedTerm X True s) (hx : x.HasFiniteFibers d) :
    R.mapArrow (C.idArrow x) = E.idArrow (F.mapRegular x) :=
  congrArg (E.arrow _ _) (R.map_one x hx)

lemma mapArrow_arrow (x y : ClosedTerm X True s) (f : C.homology x y) :
    R.mapArrow (C.arrow x y f) = E.arrow _ _ (R.map (x := x) (y := y) f) := rfl

lemma mapArrow_mul (u v : Arrow C s) (eq : u.src = v.tgt) (hu : u.HasFiniteFibers d)
    (hv : v.HasFiniteFibers d) :
    R.mapArrow (u * v) = R.mapArrow u * R.mapArrow v := by
  rcases u with ⟨y, z, h⟩
  rcases v with ⟨x, _, k⟩
  cases eq
  change R.mapArrow (C.arrow y z h * C.arrow x y k) =
    R.mapArrow (C.arrow y z h) * R.mapArrow (C.arrow x y k)
  rw [← Interpretation.arrow_mul, mapArrow_arrow, mapArrow_arrow, mapArrow_arrow,
    R.map_mul _ _ hv.1 hu.1 hu.2, Interpretation.arrow_mul]

end RestrictedHomMap

namespace Arrow

lemma Route.mapRestricted (h : u.Route x y) (R : RestrictedHomMap C E F d) :
    (R.mapArrow u).Route (F.mapRegular x) (F.mapRegular y) :=
  ⟨congrArg F.mapRegular h.1, congrArg F.mapRegular h.2⟩

lemma InversePair.mapRestricted (p : u.InversePair v) (R : RestrictedHomMap C E F d)
    (fu : u.HasFiniteFibers d) :
    (R.mapArrow u).InversePair (R.mapArrow v) := by
  have fv := p.route.hasFiniteFibers fu.2 fu.1
  refine ⟨R.grade_mapArrow p.grade, R.grade_mapArrow p.grade', p.route.mapRestricted R, ?_, ?_⟩
  · rw [← R.mapArrow_mul _ _ p.route.2.symm fu fv, p.cancel, R.mapArrow_idArrow _ fu.2]
    rfl
  · rw [← R.mapArrow_mul _ _ p.route.1 fv fu, p.cancel', R.mapArrow_idArrow _ fu.1]
    rfl

lemma IsIso.mapRestricted (h : u.IsIso) (R : RestrictedHomMap C E F d) (fu : u.HasFiniteFibers d) :
    (R.mapArrow u).IsIso :=
  ⟨_, h.pair.mapRestricted R fu⟩

lemma IsIso.mapRestricted_reverseOrZero (h : u.IsIso) (R : RestrictedHomMap C E F d)
    (fu : u.HasFiniteFibers d) :
    R.mapArrow u.reverseOrZero = (R.mapArrow u).reverseOrZero :=
      (h.pair.mapRestricted R fu).reverseOrZero_eq.symm

lemma IsIso.mapArrow (h : u.IsIso) (R : InterpretationMap C E F) :
    (R.mapArrow u).IsIso := h.mapRestricted (R.restrictedHomMap False) u.hasFiniteFibers_false

end Arrow

namespace Arrow

structure Square (p q u v : Arrow C s) : Prop where
  top : u.Route p.src q.src
  bot : v.Route p.tgt q.tgt
  comm : q * u = v * p

/-- Conjugation from bottom to top. -/
def ascend (p q v : Arrow C s) : Arrow C s := q.reverseOrZero * (v * p)

/-- Conjugation from top to bottom. -/
def descend (p q u : Arrow C s) : Arrow C s := q * (u * p.reverseOrZero)

variable {p q r : Arrow C s}

namespace Square

lemma transpose (h : Square p q u v) : Square u v p q :=
  ⟨⟨h.top.1.symm, h.bot.1.symm⟩, ⟨h.top.2.symm, h.bot.2.symm⟩, h.comm.symm⟩

lemma point (p : Arrow C s) : Square p p (C.idArrow p.src) (C.idArrow p.tgt) :=
  ⟨route _, route _, by rw [C.mul_idArrow, C.idArrow_mul]⟩

lemma refl (u : Arrow C s) : Square (C.idArrow u.src) (C.idArrow u.tgt) u u :=
  (point u).transpose

lemma of_point_point (h : Square (C.idArrow x) (C.idArrow y) u v) : u = v :=
  h.top.after.symm.trans (h.comm.trans h.bot.before)

lemma mul (h : Square q r u v) {a b} (k : Square p q a b) :
    Square p r (u * a) (v * b) :=
  ⟨h.top.mul k.top, h.bot.mul k.bot, by rw [← mul_assoc, h.comm, mul_assoc, k.comm, mul_assoc]⟩

lemma stack (h : Square p q u v) {a b} (k : Square a b v w) :
    Square (a * p) (b * q) u w :=
  (k.transpose.mul h.transpose).transpose

lemma smul (h : Square p q u v) (c : ℂ) : Square p q (c • u) (c • v) :=
  ⟨h.top.smul _, h.bot.smul _, by rw [smul_right, h.comm, smul_left]⟩

lemma top_unique (h : Square p q u v) (k : Square p q w v)
    (hq : q.IsIso) : u = w :=
  hq.mono h.top.2.symm k.top.2.symm (h.comm.trans k.comm.symm)

lemma bot_unique (h : Square p q u v) (k : Square p q u w)
    (hp : p.IsIso) : v = w :=
  hp.epi h.bot.1 k.bot.1 (h.comm.symm.trans k.comm)

lemma up (rv : v.Route p.tgt q.tgt) (hq : q.IsIso) :
    Square p q (ascend p q v) v := by
  refine ⟨⟨rfl, rfl⟩, rv, ?_⟩
  rw [ascend, ← mul_assoc, hq.cancel, pt_mul (rv.mul p.route).2]

lemma down (ru : u.Route p.src q.src) (hp : p.IsIso) :
    Square p q u (descend p q u) := by
  refine ⟨ru, ⟨rfl, rfl⟩, ?_⟩
  rw [descend, mul_assoc, mul_assoc, hp.cancel', ru.before]

lemma top_eq (h : Square p q u v) (hq : q.IsIso) :
    u = ascend p q v := h.top_unique (up h.bot hq) hq

lemma bot_eq (h : Square p q u v) (hp : p.IsIso) :
    v = descend p q u := h.bot_unique (down h.top hp) hp

lemma grade_iff (h : Square p q u v) (hp : p.IsIso) (hq : q.IsIso) {b} :
    u.grade b ↔ v.grade b := by
  constructor
  · intro g
    rw [h.bot_eq hp]
    simpa only [descend, zero_add, add_zero] using grade_mul hq.grade
      (grade_mul g hp.reverseOrZero.grade)
  intro g
  rw [h.top_eq hq]
  simpa only [ascend, zero_add, add_zero] using grade_mul hq.reverseOrZero.grade
    (grade_mul g hp.grade)

lemma mapRestricted (h : Square p q u v) (R : RestrictedHomMap C E F d)
    (fp : p.HasFiniteFibers d) (fq : q.HasFiniteFibers d) :
    Square (R.mapArrow p) (R.mapArrow q) (R.mapArrow u) (R.mapArrow v) := by
  refine ⟨h.top.mapRestricted R, h.bot.mapRestricted R, ?_⟩
  rw [← R.mapArrow_mul _ _ h.top.2.symm fq (h.top.hasFiniteFibers fp.1 fq.1), h.comm,
    R.mapArrow_mul _ _ h.bot.1 (h.bot.hasFiniteFibers fp.2 fq.2) fp]

lemma mapArrow (h : Square p q u v) (R : InterpretationMap C E F) :
    Square (R.mapArrow p) (R.mapArrow q) (R.mapArrow u) (R.mapArrow v) :=
  h.mapRestricted (R.restrictedHomMap False) p.hasFiniteFibers_false q.hasFiniteFibers_false

end Square

def InducedByHomMap (x y : ClosedTerm X True s) (b c : ClosedTerm Y True a)
    (r : Arrow C s → Arrow E a → Prop) : Prop :=
  ∃ f : Morita.CohomologyMap (C.complex x y) (E.complex b c), ∀ g : C.homology x y,
    r (C.arrow x y g) (E.arrow b c (f g))

namespace InducedByHomMap

variable {b c : ClosedTerm Y True a} {r : Arrow C s → Arrow E a → Prop}
  {H : Manifold.Collars.CollaredPiece 2} {t : Site H} {B : Interpretation Z}
    {j k : ClosedTerm Z True t}

def lift (h : InducedByHomMap x y b c r) :
    Morita.CohomologyMap (C.complex x y) (E.complex b c) := h.choose

lemma lift_rel (h : InducedByHomMap x y b c r) (g : C.homology x y) :
    r (C.arrow x y g) (E.arrow b c (h.lift g)) := h.choose_spec g

lemma imply (h : InducedByHomMap x y b c r) {r' : Arrow C s → Arrow E a → Prop}
    (m : ∀ u v, u.Route x y → v.Route b c → r u v → r' u v) :
    InducedByHomMap x y b c r' :=
  ⟨h.lift, fun g => m _ _ (route _) (route _) (h.lift_rel g)⟩

lemma compose (h : InducedByHomMap x y b c r)
    {r' : Arrow E a → Arrow B t → Prop}
    (h' : InducedByHomMap b c j k r') :
    InducedByHomMap x y j k (fun u w => ∃ v, r u v ∧ r' v w) :=
  ⟨h'.lift.comp h.lift, fun g => ⟨_, h.lift_rel g, h'.lift_rel _⟩⟩

lemma applyContext (W : ContextAction C) (A : Context X True s a) (x y) :
    InducedByHomMap x y (A.fill x) (A.fill y) (fun u v => v = W.applyContext A u) :=
  ⟨W.act (x := x) (y := y) A, fun _ => rfl⟩

lemma mapRestricted (R : RestrictedHomMap C E F d) (x y : ClosedTerm X True s) :
    InducedByHomMap x y (F.mapRegular x) (F.mapRegular y) (fun u v => v = R.mapArrow u) :=
  ⟨R.map (x := x) (y := y), fun _ => rfl⟩

lemma after (x : ClosedTerm X True s) (p : Arrow C s) (hp : p.grade 0) :
    InducedByHomMap x p.src x p.tgt (fun u v => v = p * u) :=
  ⟨Morita.CohomologyMap.atLeft ((C.category s).underlying.compPair ..) hp,
      fun g => Interpretation.arrow_mul p.val g⟩

lemma before (p : Arrow C s) (y : ClosedTerm X True s) (hp : p.grade 0) :
    InducedByHomMap p.tgt y p.src y (fun u v => v = u * p) :=
  ⟨Morita.CohomologyMap.atRight ((C.category s).underlying.compPair ..) hp,
      fun g => Interpretation.arrow_mul g p.val⟩

lemma up (hp : p.IsIso) (hq : q.IsIso) :
    InducedByHomMap p.tgt q.tgt p.src q.src (fun v u => Square p q u v) := by
  apply ((before p q.tgt hp.grade).compose (after p.src q.reverseOrZero
        hq.reverseOrZero.grade)).imply
  rintro v u rv _ ⟨_, rfl, rfl⟩
  exact Square.up rv hq

lemma down (hp : p.IsIso) (hq : q.IsIso) :
    InducedByHomMap p.src q.src p.tgt q.tgt (Square p q) := by
  apply ((before p.reverseOrZero q.src hp.reverseOrZero.grade).compose
      (after p.tgt q hq.grade)).imply
  rintro u v ru _ ⟨_, rfl, rfl⟩
  exact Square.down ru hp

end InducedByHomMap
end Arrow

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
variable {X Y Z : Labels} {a : WeightedTangle.Site N} {s : WeightedTangle.Site M}
variable {C : Interpretation X} {E : Interpretation Y} {V : Interpretation Z}
variable {F : TermMap X Y True} {G : TermMap Y Z True}
variable {x y : ClosedTerm X True s}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

def LiftsIsomorphisms (T : InterpretationMap C E F) (x y : ClosedTerm X True s) : Prop :=
  ∀ i : E.iso (F.mapRegular x) (F.mapRegular y),
    ∃ w : C.iso x y,
      T.map (x := x) (y := y) w.val = i.val ∧
      ∀ z : C.iso x y, T.map (x := x) (y := y) z.val = i.val → z.val = w.val

namespace LiftsIsomorphisms

variable {T : InterpretationMap C E F} {u v : Arrow C s}

lemma arrow (h : LiftsIsomorphisms T x y)
    {a : Arrow E (F.site s)} (r : a.Route (F.mapRegular x) (F.mapRegular y))
    (g : a.IsIso) :
    ∃ b : Arrow C s, b.Route x y ∧ b.IsIso ∧ T.mapArrow b = a := by
  obtain ⟨i, rfl⟩ := g.write r
  obtain ⟨w, e, _⟩ := h i
  exact ⟨_, C.route_isoArrow x y w, C.iso_isoArrow x y w, congrArg (E.arrow _ _) e⟩

lemma detect (h : LiftsIsomorphisms T x y)
    (r : u.Route x y) (s : v.Route x y) (gu : u.IsIso) (gv : v.IsIso)
    (e : T.mapArrow u = T.mapArrow v) :
    u = v := by
  obtain ⟨i, k⟩ := (gu.mapArrow T).write (r.mapRestricted (T.restrictedHomMap False))
  obtain ⟨w, _, unique⟩ := h i
  obtain ⟨a, rfl⟩ := gu.write r
  obtain ⟨b, rfl⟩ := gv.write s
  exact congrArg (C.arrow x y) ((unique a (E.arrow_injective _ _ k.symm)).trans
    (unique b (E.arrow_injective _ _ (k.trans e).symm)).symm)

lemma detect_post (h : LiftsIsomorphisms T x y)
    {z : ClosedTerm X True s} {p : Arrow C s} (rp : p.Route z y) (gp : p.IsIso)
    (r : u.Route x z) (s : v.Route x z) (gu : u.IsIso) (gv : v.IsIso)
    (e : T.mapArrow u = T.mapArrow v) :
    u = v := by
  refine gp.mono (rp.join r) (rp.join s) ?_
  refine h.detect (rp.mul r) (rp.mul s)
    (gp.mul gu (rp.join r)) (gp.mul gv (rp.join s)) ?_
  rw [T.mapArrow_mul p u (rp.join r), T.mapArrow_mul p v (rp.join s), e]

end LiftsIsomorphisms

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport
