import OAI.CategoryTheory.DG.ConstantInsertion
import OAI.Geometry.Skein.Collar.PairedMarks

/-!
Fixing one input of a binary placement or two inputs of a ternary placement produces a unary
expression.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Set
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SubstitutionSystem EnhancedSewing PhasedTangle
  SeamGrammar.Inset

variable {h : PhaseMode} {a b c : BoundaryColor h}

theorem geometricArrow_inj {x : TermContext (BoundaryColor h)} {t u : Expression x.color a}
    (e : geometricArrow t = geometricArrow u) : t = u :=
  (geometricArrow_eq ..).mp e

theorem geometricPair_eq {m : ClosedExpression a} {n : ClosedExpression b}
    {f : geometricContext ctx⟦⟧ ⟶ geometricContext ctx⟦a, b⟧}
    (l : m = f.term (0 : Fin 2)) (r : n = f.term (1 : Fin 2)) :
    geometricPair m n = f :=
  TermContext.hom_ext (Fin.cases l (Fin.cases r (fun i => Fin.elim0 i)))

theorem classPair_eq (m : Term ctx⟦⟧ a) (n : Term ctx⟦⟧ b) :
    classPair m n = constantPair m n := rfl

namespace ClosedExpression

def weaken (m : ClosedExpression a) (x : TermContext (BoundaryColor h)) : Expression x.color a :=
  m.sub (fun i => Fin.elim0 i) (fun {i} => Fin.elim0 i)

variable (m : ClosedExpression a) (x : TermContext (BoundaryColor h))

theorem release_used : (m.weaken x).used = ∅ := by
  rw [weaken, Expression.used_sub]
  exact eq_empty_of_forall_notMem (fun _ ⟨i, _⟩ => Fin.elim0 i)

private def toEmpty : geometricContext x ⟶ geometricContext ctx⟦⟧ :=
  ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩

theorem sub_weaken_closed {x : TermContext (BoundaryColor h)} (f : geometricContext ctx⟦⟧ ⟶
      geometricContext x) :
    (weaken m x).sub f.term f.apart = m := by
  change substitute (substitute (c := GeometricColor.mk a) m (toEmpty x)) f = m
  rw [←substitute_comp, show f ≫ toEmpty x = 𝟙 _ from TermContext.hom_ext (fun i => Fin.elim0 i),
      substitute_id]

theorem release_erase :
    (weaken m x).erase = weakenClosed (c := a) x m.erase := by
  change (erase h).term (x := geometricContext x) (c := GeometricColor.mk a)
    (substitute m (toEmpty x)) = _
  refine Eq.trans ((erase h).substitution m _ (toEmpty x).apart ((erase h).arrow (toEmpty x)).apart)
    ?_
  change substitute (c := a) (a := ctx⟦⟧) (b := x) m.erase
      ((erase h).arrow (toEmpty x)) = _
  rw [weakenClosed]
  apply congrArg (substitute (c := a) (a := ctx⟦⟧) (b := x) m.erase)
  exact TermContext.hom_ext (fun i => Fin.elim0 i)

end ClosedExpression

private def identityExpression (a : BoundaryColor h) : Expression ctx⟦a⟧.color a :=
  Expression.var _ (0 : Fin 1)

private theorem identityExpression_used : (identityExpression a).used = univ := by
  rw [identityExpression, Expression.used_var]
  exact Set.eq_univ_of_forall (fun i => Subsingleton.elim (α := Fin 1) i 0)

private theorem identityExpression_has :
    (identityExpression a).HasLeg (.v (0 : Fin 1)) (.refl _) := by
  rw [identityExpression, ← Placement.expression_var]
  exact (Placement.var ctx⟦a⟧.color (0 : Fin 1)).has (i := (0 : Fin 1)) rfl

private def includePair (x : TermContext (BoundaryColor h))
    (m : Expression x.color a) (n : Expression x.color b)
    (d : Disjoint m.used n.used) :
    geometricContext x ⟶ geometricContext ctx⟦a, b⟧ where
  term := BinaryExpression.includePair m n
  apart := by
    intro i j k
    fin_cases i <;> fin_cases j
    · exact fun _ _ => rfl
    · exact fun h g => (disjoint_left.mp d h g).elim
    · exact fun h g => (disjoint_left.mp d g h).elim
    · exact fun _ _ => rfl

def prepend (m : ClosedExpression a) (b : BoundaryColor h) :
    geometricContext ctx⟦b⟧ ⟶ geometricContext ctx⟦a, b⟧ :=
  includePair _ (m.weaken ctx⟦b⟧) (identityExpression b) (by simp [ClosedExpression.release_used])

def appendClosedExpression (a : BoundaryColor h) (m : ClosedExpression b) :
    geometricContext ctx⟦a⟧ ⟶ geometricContext ctx⟦a, b⟧ :=
  includePair _ (identityExpression a) (m.weaken ctx⟦a⟧) (by simp [ClosedExpression.release_used])

theorem active_prepend (m : ClosedExpression a) (b : BoundaryColor h) :
    Active (prepend m b) :=
  (TermContext.active_iff _).mpr (fun i =>
    ⟨(1 : Fin 2), show i ∈ (identityExpression b).used from identityExpression_used ▸ mem_univ i⟩)

theorem active_append (a : BoundaryColor h) (m : ClosedExpression b) :
    Active (appendClosedExpression a m) :=
  (TermContext.active_iff _).mpr (fun i =>
    ⟨(0 : Fin 2), show i ∈ (identityExpression a).used from identityExpression_used ▸ mem_univ i⟩)

theorem erase_prepend (m : ClosedExpression a) (b : BoundaryColor h) :
    (erase h).raw.map (prepend m b) = prependConstant (a := a) m.erase b :=
  TermContext.hom_ext (Fin.cases (m.release_erase ctx⟦b⟧)
    (Fin.cases rfl (fun i => Fin.elim0 i)))

theorem erase_append (a : BoundaryColor h) (m : ClosedExpression b) :
    (erase h).raw.map (appendClosedExpression a m) = appendConstant (b := b) a m.erase :=
  TermContext.hom_ext (Fin.cases rfl
    (Fin.cases (m.release_erase ctx⟦a⟧) (fun i => Fin.elim0 i)))

theorem geometricArrow_prepend (m : ClosedExpression a) (n : ClosedExpression b) :
    geometricArrow n ≫ prepend m b = geometricPair m n :=
  (geometricPair_eq (m.sub_weaken_closed (geometricArrow n)).symm
    (substitute_var (0 : Fin 1) (geometricArrow n)).symm).symm

theorem geometricArrow_append (m : ClosedExpression a) (n : ClosedExpression b) :
    geometricArrow m ≫ appendClosedExpression a n = geometricPair m n :=
  (geometricPair_eq
    (substitute_var (0 : Fin 1) (geometricArrow m)).symm
    (n.sub_weaken_closed (geometricArrow m)).symm).symm

/-- Build a `UnaryExpression` from a singleton active arrow. -/
def UnaryExpression.ofArrow (f : geometricContext ctx⟦a⟧ ⟶ geometricContext ctx⟦b⟧)
    (hf : Active f) :
    UnaryExpression a b where
  expression := f.term (0 : Fin 1)
  uses := eq_univ_of_forall (fun i => by
    obtain ⟨j, h⟩ := (TermContext.active_iff _).mp hf i
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    exact h)

namespace BinaryExpression
variable (t : BinaryExpression a b c)

def left (m : ClosedExpression a) : UnaryExpression b c :=
  .ofArrow _ ((active_prepend m b).comp t.active)

def right (m : ClosedExpression b) : UnaryExpression a c :=
  .ofArrow _ ((active_append a m).comp t.active)

theorem geometricArrow_left (m : ClosedExpression a) :
    geometricArrow (t.left m).expression = prepend m b ≫ geometricArrow t.expression :=
  (geometricArrow_eq ..).mpr rfl

theorem geometricArrow_right (m : ClosedExpression b) :
    geometricArrow (t.right m).expression = appendClosedExpression a m ≫
      geometricArrow t.expression :=
  (geometricArrow_eq ..).mpr rfl

theorem erased_left (m : ClosedExpression a) :
    termArrow (x := ctx⟦b⟧) (c := c) (t.left m).expression.erase =
      prependConstant (a := a) m.erase b ≫ termArrow (x := ctx⟦a, b⟧)
        (c := c) t.expression.erase := by
  rw [←erase_geometricArrow, geometricArrow_left, Functor.map_comp]
  rw [erase_prepend, erase_geometricArrow]

theorem erased_right (m : ClosedExpression b) :
    termArrow (x := ctx⟦a⟧) (c := c) (t.right m).expression.erase =
      appendConstant (b := b) a m.erase ≫ termArrow (x := ctx⟦a, b⟧)
        (c := c) t.expression.erase := by
  rw [←erase_geometricArrow, geometricArrow_right, Functor.map_comp]
  rw [erase_append, erase_geometricArrow]

theorem left_act (m : ClosedExpression a) (n : ClosedExpression b) :
    (t.left m).act n = t.act m n :=
  geometricArrow_inj (x := ctx⟦⟧) (by
    rw [UnaryExpression.geometricArrow_act, geometricArrow_left, ←assoc, geometricArrow_prepend, geometricArrow_act])

theorem right_act (m : ClosedExpression a) (n : ClosedExpression b) :
    (t.right n).act m = t.act m n :=
  geometricArrow_inj (x := ctx⟦⟧) (by
    rw [UnaryExpression.geometricArrow_act, geometricArrow_right, ←assoc, geometricArrow_append, geometricArrow_act])

theorem left_obj (m : ClosedExpression a) (x : EnhancedSewing.PhasedTangle b.site) :
    (t.left m).uno.obj x = t.two.obj m.wire x := by
  obtain ⟨n, rfl⟩ := ClosedExpression.wire_surj b x
  rw [← UnaryExpression.act_wire, left_act, act_wire]

theorem right_obj (m : ClosedExpression b) (x : EnhancedSewing.PhasedTangle a.site) :
    (t.right m).uno.obj x = t.two.obj x m.wire := by
  obtain ⟨n, rfl⟩ := ClosedExpression.wire_surj a x
  rw [← UnaryExpression.act_wire, right_act, act_wire]

theorem left_expression (m : ClosedExpression a) :
    (t.left m).expression =
      t.expression.sub (prepend m b).term (prepend m b).apart := rfl

theorem right_expression (m : ClosedExpression b) :
    (t.right m).expression =
      t.expression.sub (appendClosedExpression a m).term (appendClosedExpression a m).apart := rfl

theorem left_e (m : ClosedExpression a) : (t.left m).uno.embedding = t.two.rightEmbedding := by
  obtain ⟨g, hg⟩ : (1 : Fin 2) ∈ t.expression.used := t.uses ▸ mem_univ _
  rw [t.two_r g hg]
  apply UnaryExpression.uno_e
  rw [left_expression, Expression.has_sub]
  exact ⟨_, g, hg, _, identityExpression_has, Embedding.refl_seq _⟩

theorem right_e (m : ClosedExpression b) : (t.right m).uno.embedding = t.two.leftEmbedding := by
  obtain ⟨g, hg⟩ : (0 : Fin 2) ∈ t.expression.used := t.uses ▸ mem_univ _
  rw [t.two_l g hg]
  apply UnaryExpression.uno_e
  rw [right_expression, Expression.has_sub]
  exact ⟨_, g, hg, _, identityExpression_has, Embedding.refl_seq _⟩

end BinaryExpression

end

end OAI.Geometry.Skein.Collar

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

namespace CategoryTheory.DG
open SubstitutionSystem OAI.Geometry.Skein.SeamGrammar.Inset

universe u u'
variable {C : Type u} [SubstitutionSystem C] {a b c : C}

def appendConstants (a : C) (x : Term ctx⟦⟧ b) (y : Term ctx⟦⟧ c) :
    ctx⟦a⟧ ⟶ ctx⟦a, b, c⟧ :=
  pair id a (var ctx⟦a⟧ (0 : Fin 1)) (pairArrow (weakenClosed _ x) (weakenClosed _ y)
      (by simp [weakenClosed_used]))
    (by
      refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
      · change Disjoint _ (used (weakenClosed _ x))
        simp [weakenClosed_used]
      · change Disjoint _ (used (weakenClosed _ y))
        simp [weakenClosed_used])

variable {D : Type u'} [SubstitutionSystem D] {p : C → D}

omit [SubstitutionSystem C] in
private theorem comp_pair_head (f : ((ctx⟦a⟧).post p) ⟶ ((ctx⟦b, c⟧).post p)) (h)
    {w : TermContext D} (g : w ⟶ ((ctx⟦a⟧).post p)) :
    (g ≫ pair p a (var (ctx⟦a⟧.post p) (0 : Fin 1)) f h).term (0 : Fin 3) =
      g.term (0 : Fin 1) :=
  substitute_var (0 : Fin 1) g

lemma SubstitutionMap.map_appendConstants (R : SubstitutionMap p)
    (a : C) (x : Term ctx⟦⟧ b) (y : Term ctx⟦⟧ c) :
    R.functor.map (appendConstants a x y) =
    appendConstants (p a) (R.normalizedTerm x) (R.normalizedTerm y) := by
  refine TermContext.hom_ext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => Fin.elim0 i)))
  · exact (R.map_component (appendConstants a x y) (0 : Fin 3)).trans (R.normalizedTerm_var ..)
  · exact (R.map_component (appendConstants a x y) (1 : Fin 3)).trans
      (R.normalizedTerm_constantTerm _ x)
  · exact (R.map_component (appendConstants a x y) (2 : Fin 3)).trans
      (R.normalizedTerm_constantTerm _ y)

end CategoryTheory.DG

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SubstitutionSystem
  OAI.Geometry.Skein.SeamGrammar.Inset Set OAI.Geometry.Skein.EnhancedSewing
namespace Geometry.Skein.Collar.TernaryPlacement

variable {h : PhaseMode} {a b c m : BoundaryColor h}

variable (a) (x : ClosedExpression b) (y : ClosedExpression c)

private def lastInsertion : geometricContext ctx⟦a⟧ ⟶ geometricContext ctx⟦c⟧ :=
  geometricArrow (y.weaken ctx⟦a⟧)

private def pairInsertion : geometricContext ctx⟦a⟧ ⟶ geometricContext ctx⟦b, c⟧ :=
  pair GeometricColor.mk b (x.weaken ctx⟦a⟧) (lastInsertion a y) (fun _ => by
    change Disjoint (x.weaken _).used _
    simp [ClosedExpression.release_used])

def setup : geometricContext ctx⟦a⟧ ⟶ geometricContext ctx⟦a, b, c⟧ :=
  pair GeometricColor.mk a (var (geometricContext ctx⟦a⟧) (0 : Fin 1)) (pairInsertion a x y) (by
    refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))
    · change Disjoint _ (x.weaken _).used
      simp [ClosedExpression.release_used]
    · change Disjoint _ (y.weaken _).used
      simp [ClosedExpression.release_used])

lemma erased_setup :
    (erase h).raw.map (setup a x y) =
    appendConstants (b := b) (c := c) a x.erase y.erase :=
  TermContext.hom_ext (Fin.cases rfl (Fin.cases (x.release_erase _) (Fin.cases
    (y.release_erase _) fun i => Fin.elim0 i)))

lemma active_setup : Active (setup a x y) := by
  refine (TermContext.active_iff _).mpr fun i => ⟨(0 : Fin 3), ?_⟩
  change i ∈ used (var (geometricContext ctx⟦a⟧) (0 : Fin 1))
  rw [used_var]
  exact Subsingleton.elim (α := Fin 1) ..

variable {a} (t : Placement ctx⟦a, b, c⟧.color m) (ht : ∀ i, i ∈ t.used)
include ht

lemma active : Active (geometricArrow (x := ctx⟦a, b, c⟧) t.expression) :=
  active_geometricArrow _ (t.used_expression.trans (eq_univ_of_forall ht))

def fill : UnaryExpression a m :=
  .ofArrow _ ((active_setup a x y).comp (active t ht))

lemma geometricArrow_fill :
    geometricArrow (fill x y t ht).expression =
    setup a x y ≫ geometricArrow t.expression :=
  (geometricArrow_eq ..).mpr rfl

lemma erased_fill :
    termArrow (x := ctx⟦a⟧) (c := m) (fill x y t ht).expression.erase =
    appendConstants (b := b) (c := c) a x.erase y.erase ≫ termArrow (c := m) t.erase := by
  rw [← erase_geometricArrow, geometricArrow_fill, Functor.map_comp, erased_setup,
      erase_geometricArrow]
  rfl

lemma slot :
    (fill x y t ht).uno.embedding = (t.leg (ht (0 : Fin 3))).ambient := by
  apply UnaryExpression.uno_e
  rw [show (fill x y t ht).expression =
    t.expression.sub _ (setup a x y).apart from rfl, Expression.has_sub]
  let v := Placement.var ctx⟦a⟧.color (0 : Fin 1)
  refine ⟨_, _, t.has (ht (0 : Fin 3)), _, ?_, Embedding.refl_seq _⟩
  change (Expression.var ctx⟦a⟧.color (0 : Fin 1)).HasLeg _ _
  rw [← Placement.expression_var]
  exact v.has (i := (0 : Fin 1)) rfl

variable (z : ClosedExpression a)

omit ht in
def tripleObject : geometricContext ctx⟦⟧ ⟶ geometricContext ctx⟦a, b, c⟧ :=
  ⟨Fin.cases z (Fin.cases x (Fin.cases y (fun i => Fin.elim0 i))), fun {_ _ i} => Fin.elim0 i⟩

omit ht in
lemma podium_eq :
    geometricArrow z ≫ setup a x y = tripleObject x y z := by
  refine TermContext.hom_ext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => Fin.elim0 i)))
  · unfold setup
    exact comp_pair_head _ _ (geometricArrow z)
  · exact x.sub_weaken_closed (geometricArrow z)
  · exact y.sub_weaken_closed (geometricArrow z)

lemma act :
    (fill x y t ht).act z = t.expression.sub _ (tripleObject x y z).apart := by
  have e := (fill x y t ht).geometricArrow_act z
  rw [geometricArrow_fill, ← assoc, podium_eq] at e
  exact (geometricArrow_eq ..).mp e

lemma steps {W : Type} (l) (f : _ → W) :
    Expression.restrictionsAlong ((fill x y t ht).act z) l f =
      Expression.restrictionsAlong z l (f ∘ (t.leg (ht (0 : Fin 3))).ambient.f) ∪
      Expression.restrictionsAlong x l (f ∘ (t.leg (ht (1 : Fin 3))).ambient.f) ∪
      Expression.restrictionsAlong y l (f ∘ (t.leg (ht (2 : Fin 3))).ambient.f) := by
  rw [act, Expression.steps_sub]
  apply le_antisymm
  · refine iUnion_subset ?_
    rintro ⟨i, hi⟩
    fin_cases i
    · exact fun _ h => .inl (.inl h)
    · exact fun _ h => .inl (.inr h)
    · exact subset_union_right

  · exact union_subset (union_subset
      (fun _ h => mem_iUnion.mpr ⟨⟨(0 : Fin 3), ht _⟩, h⟩)
      (fun _ h => mem_iUnion.mpr ⟨⟨(1 : Fin 3), ht _⟩, h⟩))
      (fun _ h => mem_iUnion.mpr ⟨⟨(2 : Fin 3), ht _⟩, h⟩)

end Geometry.Skein.Collar.TernaryPlacement

end

end OAI
