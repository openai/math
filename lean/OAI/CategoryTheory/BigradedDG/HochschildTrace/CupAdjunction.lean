import OAI.CategoryTheory.BigradedDG.HochschildTrace.AdjointOnGenerators

/-!
Dot decompositions and saddle maps give the two shifted adjunctions between cup and cap. Compatible
squares of cups induce squares of twists.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

variable {I J : Type} {A : PositiveCategory I} {B : PositiveCategory J} {C : BasedCompletion A}
  {D : BasedCompletion B}

namespace CentralDot
variable (X : CentralDot C.cat)

def dot (x : C) : hom x x := app X.val x

lemma mark (x : C) : ClosedHom (intShift 2) (X.dot x) := X.property.app x

lemma dot_natural {x z : C} (a : hom x z) : X.dot z ◆ a = a ◆ X.dot x :=
  X.property.homogeneous.natQ a

def neg : CentralDot C.cat := ⟨-X.val, X.property.neg⟩

lemma neg_twice : X.neg.neg = X := Subtype.ext (neg_neg _)

def CommutesStrictly (X : CentralDot C.cat) (Y : CentralDot D.cat) (U : DGFunctor C D) :=
  ∀ x, U.map (X.dot x) = Y.dot (U x)

end CentralDot

open Function

/-- Binary Hom test. -/
def DotDecomposition (U : DGFunctor C D) (X : CentralDot D.cat) (x z : C) :=
  (∀ a b : hom x z, U.map a + X.dot (U z) ◆ U.map b = 0 → a = 0 ∧ b = 0) ∧
  (∀ f : hom (U x) (U z), ∃ a b, U.map a + X.dot (U z) ◆ U.map b = f)

structure SaddleMaps (U : DGFunctor C D) (X Y : CentralDot D.cat) (x : C) (y : D) where
  forward : hom (U x) y
  reverse : hom y (U x)
  deg_forward : Homogeneous (intShift 1) forward
  deg_reverse : Homogeneous (intShift 1) reverse
  universal : Universal U forward
  factorThroughReverse : ∀ i (f : hom y (U (C.generator i))), ∃ g : hom x (C.generator i), f = U.map g ◆ reverse
  reverse_forward : ∃ g, reverse ◆ forward = X.dot (U x) + U.map g
  forward_reverse : forward ◆ reverse = X.dot y + Y.dot y

structure CupCriterion (U : DGFunctor C D) (X Y : CentralDot D.cat) : Prop where
  preservesConcentration : PreservesConcentration U
  dots_agree : ∀ i, X.dot (U (C.generator i)) = Y.dot (U (C.generator i))
  dot_sq : ∀ i, X.dot (U (C.generator i)) ◆ X.dot (U (C.generator i)) = 0
  splitHoms : ∀ i j, DotDecomposition U X (C.generator i) (C.generator j)
  generatorCases : ∀ j,
    (∃ i, Nonempty (ShiftedIso 0 (D.generator j) (U (C.generator i)))) ∨
    (∃ i, Nonempty (SaddleMaps U X Y (C.generator i) (D.generator j)))

variable {U : DGFunctor C D} {X Y : CentralDot D.cat} {x z : C} {y : D}

lemma DotDecomposition.any_end (h : ∀ i, DotDecomposition U X x (C.generator i)) :
    DotDecomposition U X x z := by
  let t := (C.presentation z).decomposition
  constructor
  · intro a b e
    have v k : t.p k ◆ a = 0 ∧ t.p k ◆ b = 0 := by
      apply (h _).1
      rw [map_comp, map_comp, more% (X.dot_natural (U.map (t.p k))), ←comp_add, e, comp_zero]
    exact ⟨t.ext_hom (fun k => by rw [(v k).1, comp_zero]),
      t.ext_hom (fun k => by rw [(v k).2,comp_zero])⟩
  intro f
  choose a b e using fun k => (h _).2 (U.map (t.p k) ◆ f)
  refine ⟨∑ k, t.i k ◆ a k, ∑ k, t.i k ◆ b k, ?_⟩
  rw [fmap_sum, fmap_sum, comp_sum, ←Finset.sum_add_distrib]
  refine Eq.trans ?_ ((t.map U).openL f)
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_comp, map_comp, more% (X.dot_natural (U.map (t.i k))), ←comp_add, e]; rfl

namespace CupCriterion

variable (H : CupCriterion U X Y)
include H

lemma dots_agree_obj (x : C) : X.dot (U x) = Y.dot (U x) := by
  apply ((C.presentation x).decomposition.map U).hom_ext
  intro k
  rw [X.dot_natural, Y.dot_natural, H.dots_agree]

lemma dot_sq_obj (x : C) : X.dot (U x) ◆ X.dot (U x) = 0 := by
  apply ((C.presentation x).decomposition.map U).hom_ext
  intro k
  rw [comp_assoc, X.dot_natural, comp_assoc]
  rw [more% (X.dot_natural (((C.presentation x).decomposition.map U).i k)), H.dot_sq, comp_zero,
      zero_comp]

lemma universal_on_cup (x : C) :
    ∃ (z : C) (b : GradedSum x x z (intShift 2)) (f : hom (U z) (U x)),
      Homogeneous 0 f ∧ Universal U f ∧
      f ◆ U.map b.i = id _ ∧ f ◆ U.map b.j = X.dot (U x) := by
  obtain ⟨z, ⟨b⟩⟩ := C.gradedSum x x (intShift 2)
  let f := U.map b.p + X.dot (U x) ◆ U.map b.q
  have fi : f ◆ U.map b.i = id _ := by
    unfold f
    rw [add_comp, ←map_comp, comp_assoc, ←map_comp, b.pi, b.qi]; simp
  have fj : f ◆ U.map b.j = X.dot (U x) := by
    unfold f
    rw [add_comp, ←map_comp, comp_assoc, ←map_comp, b.pj, b.qj]; simp
  refine ⟨z, b, f, (b.deg_p.map U).add (((X.mark _).homogeneous.comp (b.deg_q.map U)).retag
        (by decide)),
    Universal.of_vertex ?_, fi, fj⟩
  intro i
  have pair : DotDecomposition U X (C.generator i) x := DotDecomposition.any_end (H.splitHoms i)
  constructor
  · intro a d e
    have h : f ◆ U.map (a-d) = 0 := by rw [fmap_sub,comp_sub]; exact sub_eq_zero.mpr e
    obtain ⟨l, r⟩ := pair.1 (b.p ◆ (a-d)) (b.q ◆ (a-d))
      (by rw [map_comp, map_comp, ←comp_assoc (X.dot _), ←add_comp]; exact h)
    exact sub_eq_zero.mp (b.ext_hom (by rw [l, comp_zero]) (by rw [r, comp_zero]))
  intro u
  obtain ⟨a, d, l⟩ := pair.2 u
  exact ⟨b.i ◆ a + b.j ◆ d, by
    beta_reduce
    rw [fmap_add, map_comp, map_comp, comp_add, more% fi, more% fj, l]⟩

lemma find_cap :
    ∃ R : DGFunctor D C, PreservesConcentration R ∧ Nonempty (ShiftedAdjunction U R 0) := by
  apply exists_rightAdjoint H.preservesConcentration
  intro j
  rcases H.generatorCases j with ⟨i,⟨r⟩⟩|⟨i,⟨s⟩⟩
  · obtain ⟨z, b, f, c, rada, _⟩ := H.universal_on_cup (C.generator i)
    exact ⟨z, r.i ◆ f, (C.concentrated i).gradedSum (C.concentrated i) b,
      (r.closed_i.homogeneous.comp c).retag (by abel),rada.post r.two_i⟩
  obtain ⟨z, hz, ⟨r⟩⟩ := (C.concentrated i).shift 1
  exact ⟨z, s.forward ◆ U.map r.p, hz, (s.deg_forward.comp (r.closed_p.homogeneous.map U)).retag
      (by decide),
    s.universal.change.mpr r.two_p⟩

end CupCriterion

structure CupAdjunction (U : DGFunctor C D) (R : DGFunctor D C) (X Y : CentralDot D.cat) where
  criterion : CupCriterion U X Y
  preservesConcentration : PreservesConcentration R
  adj : ShiftedAdjunction U R 0
  split : ∀ x, GradedSum x x (R (U x)) (intShift 2)
  inclusion_eq_unit (x : C) : (split x).i = adj.η x
  inclusion_eq_mate_dot (x : C) : (split x).j = adj.mate (X.dot (U x))

lemma CupCriterion.cupAdjunction (H : CupCriterion U X Y) :
    ∃ R, Nonempty (CupAdjunction U R X Y) := by
  obtain ⟨R, s, ⟨P⟩⟩ := H.find_cap
  have ex (x) : ∃ b : GradedSum x x (R (U x)) (intShift 2),
      b.i = P.η x ∧ b.j = P.mate (X.dot (U x)) := by
    obtain ⟨z, b, f, c, r, e, e'⟩ := H.universal_on_cup x
    have t := P.mate_iff.mp r
    have mt : Homogeneous 0 (P.mate f) := P.mate_homogeneous c
    obtain ⟨g, u, v⟩ := _root_.id t
    refine ⟨b.ofIso mt ((t.homogeneous_inv v mt).retag (by abel)) u v,
      (P.universal _).post_injective (a := P.mate f ◆ b.i) ?_,
      (P.universal _).post_injective (a := P.mate f ◆ b.j) ?_⟩
    · rw [map_comp, more% (P.unmate f), e, P.zig]
    · rw [map_comp, more% (P.unmate f), e', P.unmate]
  choose b i j using ex
  exact ⟨R, ⟨⟨H, s, P, b, i, j⟩⟩⟩

namespace CupAdjunction
variable {R : DGFunctor D C} (t : CupAdjunction U R X Y)
include t

lemma counit_inclusion (x) : t.adj.ε (U x) ◆ U.map (t.split x).i = id _ := by
  rw [t.inclusion_eq_unit, t.adj.zig]

lemma counit_shiftedInclusion (x) : t.adj.ε (U x) ◆ U.map (t.split x).j = X.dot (U x) := by
  rw [t.inclusion_eq_mate_dot, t.adj.unmate]

lemma nat_i (a : hom x z) : R.map (U.map a) ◆ (t.split x).i = (t.split z).i ◆ a := by
  rw [t.inclusion_eq_unit, t.inclusion_eq_unit, t.adj.incoming]

lemma nat_j (a : hom x z) : R.map (U.map a) ◆ (t.split x).j = (t.split z).j ◆ a := by
  apply (t.adj.universal _).post_injective
  rw [map_comp, map_comp, more% (t.adj.outgoing (U.map a)), t.counit_shiftedInclusion,
    more% (t.counit_shiftedInclusion z), X.dot_natural]

lemma nat_p (a : hom x z) : (t.split z).p ◆ R.map (U.map a) = a ◆ (t.split x).p := by
  apply (t.split x).hom_ext
  · rw [comp_assoc, t.nat_i, more% (t.split z).pi, comp_assoc, (t.split x).pi, comp_id]
  · rw [comp_assoc, t.nat_j, more% (t.split z).pj, comp_assoc, (t.split x).pj, comp_zero]

lemma nat_q (a : hom x z) : (t.split z).q ◆ R.map (U.map a) = a ◆ (t.split x).q := by
  apply (t.split x).hom_ext
  · rw [comp_assoc, t.nat_i, more% (t.split z).qi, comp_assoc, (t.split x).qi, comp_zero]
  · rw [comp_assoc, t.nat_j, more% (t.split z).qj, comp_assoc, (t.split x).qj, comp_id]

def gradedLoop :
    GradedSum (asFunctorObj (idFunctor C)) (asFunctorObj (idFunctor C)) (asFunctorObj (R ◇ U))
      (intShift 2) where
  i x := (t.split x).i
  j x := (t.split x).j
  p x := (t.split x).p
  q x := (t.split x).q
  deg_i := ⟨fun x => (t.split x).deg_i, by
    intro x z w a _; rw [koszulSign_zero, one_smul]; exact (t.nat_i a).symm⟩
  deg_j := ⟨fun x => (t.split x).deg_j, by
    intro x z w a _; rw [koszulSign_qp, one_smul]; exact (t.nat_j a).symm⟩
  deg_p := ⟨fun x => (t.split x).deg_p, by
    intro x z w a _; rw [koszulSign_zero, one_smul]; exact t.nat_p a⟩
  deg_q := ⟨fun x => (t.split x).deg_q, by
    intro x z w a _; rw [koszulSign_neg, koszulSign_qp, one_smul]; exact t.nat_q a⟩
  pi := funext fun x => (t.split x).pi
  qj := funext fun x => (t.split x).qj
  pj := funext fun x => (t.split x).pj
  qi := funext fun x => (t.split x).qi
  span := funext fun x => (t.split x).span

lemma composite_preservesConcentration : PreservesConcentration (R ◇ U) :=
  t.preservesConcentration.compFunctor t.criterion.preservesConcentration

def loop :
    DirectSum (asFunctorObj (idFunctor C)) (asFunctorObj (idFunctor C)) (asFunctorObj (R ◇ U))
      (intShift 2) where
  toGradedSum := t.gradedLoop
  di := (t.gradedLoop.deg_i.closedHom (PreservesConcentration.idFunctor _) t.composite_preservesConcentration).closed
  dj := (t.gradedLoop.deg_j.closedHom (PreservesConcentration.idFunctor _) t.composite_preservesConcentration).closed
  dp := (t.gradedLoop.deg_p.closedHom t.composite_preservesConcentration (PreservesConcentration.idFunctor _)).closed
  dq := (t.gradedLoop.deg_q.closedHom t.composite_preservesConcentration (PreservesConcentration.idFunctor _)).closed

def reverseMate (f : hom y (U x)) := (t.split x).q ◆ R.map f

lemma reverseMate_natural (f : hom y (U x)) (a : hom x z) :
    t.reverseMate (U.map a ◆ f) = a ◆ t.reverseMate f := by
  rw [reverseMate, reverseMate, map_comp, more% (t.nat_q a)]

lemma reverseMate_dot (x) : t.reverseMate (X.dot (U x)) = (t.split x).p := by
  have low : R.map (X.dot (U x)) ◆ (t.split x).i = (t.split x).j := by
    rw [t.inclusion_eq_unit, t.inclusion_eq_mate_dot]; rfl
  apply (t.split x).hom_ext
  · rw [reverseMate, comp_assoc, low, (t.split x).qj, (t.split x).pi]
  · rw [reverseMate, comp_assoc, ←low, ←comp_assoc (R.map _), ←map_comp, t.criterion.dot_sq_obj,
        fmap_zero, zero_comp,
        comp_zero, low, (t.split x).pj]

lemma reverseMate_pair (a b : hom x z) :
    t.reverseMate (U.map a + X.dot (U z) ◆ U.map b) =
      a ◆ (t.split x).q + b ◆ (t.split x).p := by
  rw [X.dot_natural, reverseMate, fmap_add, comp_add, t.nat_q, ←reverseMate, t.reverseMate_natural,
      t.reverseMate_dot]

lemma back (s : SaddleMaps U X Y x y) :
    t.reverseMate s.reverse ◆ t.adj.mate s.forward = id _ := by
  obtain ⟨g, e⟩ := s.reverse_forward
  have v : t.reverseMate (s.reverse ◆ s.forward) = g ◆ (t.split x).q + (t.split x).p := by
    rw [e, add_comm]
    simpa using t.reverseMate_pair g (id x)
  rw [reverseMate, ShiftedAdjunction.mate, ←t.inclusion_eq_unit, comp_assoc, ←comp_assoc (R.map _),
    ←map_comp, ←comp_assoc, ←reverseMate, v]
  simp [(t.split x).qi, (t.split x).pi]

lemma reverseMate_cup (i : I) (z : C) :
    Bijective (t.reverseMate (x := z) (y := U (C.generator i))) := by
  constructor
  · intro f g e
    have van : t.reverseMate (f-g) = 0 := by
      rw [reverseMate, fmap_sub, comp_sub, ←reverseMate, ←reverseMate, e, sub_self]
    obtain ⟨a, b, d⟩ := (DotDecomposition.any_end (t.criterion.splitHoms i)).2 (f-g)
    rw [←d, t.reverseMate_pair] at van
    have e1 := more% van (t.split _).i
    have e2 := more% van (t.split _).j
    simp [(t.split _).qi, (t.split _).pi] at e1
    simp [(t.split _).qj, (t.split _).pj] at e2
    exact sub_eq_zero.mp (by rw [←d, e1, e2]; simp)
  intro a
  let r := t.split (C.generator i)
  refine ⟨_, (t.reverseMate_pair (a ◆ r.j) (a ◆ r.i)).trans ?_⟩
  rw [add_comm, comp_assoc, comp_assoc, ←comp_add]
  exact (congrArg (fun b => a ◆ b) r.span).trans (comp_id _)

lemma reverseMate_generator (j : J) (i : I) :
    Bijective (t.reverseMate (x := C.generator i) (y := D.generator j)) := by
  rcases t.criterion.generatorCases j with ⟨k,⟨r⟩⟩|⟨k,⟨s⟩⟩
  · have e : t.reverseMate (x := C.generator i) (y := D.generator j) =
        (fun f => f ◆ R.map r.p) ∘ t.reverseMate ∘ (fun f => f ◆ r.i) := by
      funext f
      simp only [comp_apply, reverseMate, map_comp, comp_assoc]
      rw [←map_comp R r.i r.p, r.right_inv, map_id, comp_id]
    rw [e]
    exact ((r.two_p.map R).pre _).comp ((t.reverseMate_cup k _).comp (r.two_i.pre _))
  constructor
  · intro f g e
    obtain ⟨a, rfl⟩ := s.factorThroughReverse i f
    obtain ⟨b, rfl⟩ := s.factorThroughReverse i g
    rw [t.reverseMate_natural, t.reverseMate_natural] at e
    have e' := more% e (t.adj.mate s.forward)
    rw [t.back, comp_id, comp_id] at e'
    rw [e']
  have m := t.adj.mate_iff.mp s.universal
  intro a
  refine ⟨U.map (a ◆ t.adj.mate s.forward) ◆ s.reverse, ?_⟩
  rw [t.reverseMate_natural]
  apply (m.pre _).1
  beta_reduce
  rw [comp_assoc, t.back, comp_id]

lemma exists_reverseAdj :
    ∃ W : ShiftedAdjunction R U 2, W.counit = t.loop.q :=
  pair_universal t.preservesConcentration t.criterion.preservesConcentration t.loop.deg_q
    (fun i => Universal.of_vertex (fun j => t.reverseMate_generator j i))

variable (W : ShiftedAdjunction R U 2) (wt : W.counit = t.loop.q)
include wt

lemma reverseUnit_unique (f : hom y (U (R y))) (e : t.reverseMate f = id _) : W.η y = f := by
  apply (W.universal _).post_injective
  rw [W.zig]
  unfold ShiftedAdjunction.ε
  rw [wt]
  exact e.symm

lemma reverseUnit_cup (x) :
    W.η (U x) = U.map (t.split x).j + X.dot (U (R (U x))) ◆ U.map (t.split x).i :=
  t.reverseUnit_unique W wt _ (by rw [t.reverseMate_pair, add_comm, (t.split x).span])

lemma counit_reverseUnit_cup (x) :
    t.adj.ε (U x) ◆ W.η (U x) = X.dot (U x) + Y.dot (U x) := by
  rw [t.reverseUnit_cup W wt, X.dot_natural, comp_add, t.counit_shiftedInclusion,
      more% (t.counit_inclusion x), t.criterion.dots_agree_obj]

lemma counit_reverseUnit_generator (j) :
    t.adj.ε (D.generator j) ◆ W.η (D.generator j) = X.dot (D.generator j) +
      Y.dot (D.generator j) := by
  rcases t.criterion.generatorCases j with ⟨i,⟨r⟩⟩|⟨i,⟨s⟩⟩
  · apply (r.two_i.pre _).1
    beta_reduce
    rw [comp_assoc, W.incoming, more% (t.adj.outgoing r.i), t.counit_reverseUnit_cup W wt,
      comp_add, add_comp, X.dot_natural r.i, Y.dot_natural r.i]
  have h : W.η (D.generator j) = U.map (t.adj.mate s.forward) ◆ s.reverse := by
    apply t.reverseUnit_unique W wt
    apply ((t.adj.mate_iff.mp s.universal).pre _).1
    beta_reduce
    rw [t.reverseMate_natural, comp_assoc, t.back, comp_id, id_comp]
  rw [h, more% (t.adj.unmate s.forward), s.forward_reverse]

lemma slide_close : X.val + Y.val = t.adj.counit ◆ W.unit :=
  (X.property.homogeneous.add Y.property.homogeneous).trans_ext
    ((t.adj.counit_closed.homogeneous.comp W.unit_closed.homogeneous).retag (by decide))
    (fun j => (t.counit_reverseUnit_generator W wt j).symm)

lemma slide_open_at (y) :
    W.η y ◆ t.adj.ε y =
      U.map (R.map (X.dot y)) + X.dot (U (R y)) := by
  have u : R.map (t.adj.ε y) ◆ (t.split (R y)).j = R.map (X.dot y) := by
    rw [t.inclusion_eq_mate_dot, ShiftedAdjunction.mate, ←comp_assoc, ←map_comp, ←X.dot_natural,
        map_comp,
      comp_assoc, t.adj.zag, comp_id]
  rw [W.incoming, t.reverseUnit_cup W wt, X.dot_natural, comp_add,
      ←map_comp, u, t.inclusion_eq_unit, ←comp_assoc, ←map_comp, t.adj.zag, map_id, id_comp]

omit W wt in
lemma slide_swap (y) : R.map (X.dot y) = R.map (Y.dot y) := by
  apply (t.adj.universal y).post_injective
  rw [t.adj.outgoing, t.adj.outgoing, X.dot_natural, Y.dot_natural, t.criterion.dots_agree_obj]

end CupAdjunction

namespace TwistData

variable (K : TwistData C.cat D.cat)

def loopApp (x : C) : DirectSum x x (K.cap (K.cup x)) (intShift 2) :=
  K.loop.map (evaluation x)

lemma loopApp_i (x) : (K.loopApp x).i = K.cupAdj.η x :=
  congrFun K.unit_eq_inclusion.symm x

def CompatibleDot (X : CentralDot D.cat) :=
  ∀ x, K.cupAdj.ε (K.cup x) ◆ K.cup.map (K.loopApp x).j = X.dot (K.cup x)

end TwistData

lemma CupCriterion.assemble (H : CupCriterion U X Y) :
    ∃ K : TwistData C.cat D.cat, K.cup = U ∧ PreservesConcentration K.cap ∧ K.CompatibleDot X ∧
      X.CommutesUpToHomotopy Y.neg K.twist ∧ Y.CommutesUpToHomotopy X.neg K.twist := by
  obtain ⟨R, ⟨t⟩⟩ := H.cupAdjunction
  obtain ⟨W, wt⟩ := t.exists_reverseAdj
  obtain ⟨Z, ⟨b⟩⟩ := basedCompletion_cone (F := U ◇ R) (G := idFunctor D) t.adj.counit_closed
  let K : TwistData C.cat D.cat := {
    cup := U
    cap := R
    twist := Z
    cupAdj := t.adj
    capAdj := W
    loop := t.loop
    unit_eq_inclusion := funext fun x => (t.inclusion_eq_unit x).symm
    counit_eq_projection := wt
    cone := b
  }
  refine ⟨K, rfl, t.preservesConcentration, t.counit_shiftedInclusion,
    CentralDot.homotopy_commutation K X Y.neg W.unit W.unit_closed ?_ ?_,
    CentralDot.homotopy_commutation K Y X.neg W.unit W.unit_closed ?_ ?_⟩
  · change X.val - -Y.val = t.adj.counit ◆ W.unit
    rw [sub_neg_eq_add, t.slide_close W wt]
  · apply app_ext; intro y
    change U.map (R.map (X.dot y)) - -Y.dot (U (R y)) = W.η y ◆ t.adj.ε y
    rw [sub_neg_eq_add, t.slide_open_at W wt, t.criterion.dots_agree_obj]
  · change Y.val - -X.val = t.adj.counit ◆ W.unit
    rw [sub_neg_eq_add, add_comm, t.slide_close W wt]
  · apply app_ext; intro y
    change U.map (R.map (Y.dot y)) - -X.dot (U (R y)) = W.η y ◆ t.adj.ε y
    rw [sub_neg_eq_add, t.slide_open_at W wt, t.slide_swap]

lemma CentralDot.CommutesStrictly.cap (K : TwistData C.cat D.cat) {Z : CentralDot C.cat}
    (h : Z.CommutesStrictly X K.cup) : X.CommutesStrictly Z K.cap := by
  intro y
  apply (K.cupAdj.universal _).post_injective
  rw [K.cupAdj.outgoing, X.dot_natural, h]

lemma CentralDot.CommutesStrictly.homotopyComm (K : TwistData C.cat D.cat) {Z : CentralDot C.cat}
    (h : Z.CommutesStrictly X K.cup) : X.CommutesUpToHomotopy X K.twist := by
  apply CentralDot.homotopy_commutation K _ _ 0 ClosedHom.zero (by simp)
  rw [zero_comp, sub_eq_zero]
  apply app_ext; intro y
  change K.cup.map (K.cap.map (X.dot y)) = X.dot _
  rw [h.cap K, h]

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Distant crossing by a static base-change square. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

section
variable {C D C' D' : DGCategory}

structure BeckChevalley (K : TwistData C D) (K' : TwistData C' D') (F : DGFunctor C C')
    (G : DGFunctor D D') where
  cupIso : ShiftedNatIso 0 (G ◇ K.cup) (K'.cup ◇ F)
  capIso : ShiftedNatIso 0 (K'.cap ◇ G) (F ◇ K.cap)
  counit_comm : K'.cupAdj.counit ⋘ₛ G ◆ K'.cup ⋙ₛ capIso.i =
    G ⋙ₛ K.cupAdj.counit ◆ cupIso.i ⋘ₛ K.cap

structure TwistIntertwiner (K : TwistData C D) (K' : TwistData C' D') (G : DGFunctor D D') where
  twistIso : ShiftedNatIso 0 (K'.twist ◇ G) (G ◇ K.twist)
  comm : twistIso.i ◆ G ⋙ₛ K.entrance = K'.entrance ⋘ₛ G

lemma BeckChevalley.twistIntertwiner {K : TwistData C D} {K' : TwistData C' D'}
    {F : DGFunctor C C'} {G : DGFunctor D D'} (s : BeckChevalley K K' F G) :
    Nonempty (TwistIntertwiner K K' G) := by
  let r : ShiftedNatIso 0 (K'.cup ◇ K'.cap ◇ G) (G ◇ K.cup ◇ K.cap) :=
    (s.capIso.postcompose K'.cup).trans (s.cupIso.precompose K.cap).symm
  let b := K'.cone.map (precompose G)
  let c := K.cone.map (postcompose G)
  have e : K'.cupAdj.counit ⋘ₛ G ◆ r.i = G ⋙ₛ K.cupAdj.counit := by
    change _ ◆ K'.cup ⋙ₛ s.capIso.i ◆ s.cupIso.p ⋘ₛ K.cap = _
    rw [more% s.counit_comm, ←whiskerSource_comp, s.cupIso.right_inv, whiskerSource_id, comp_id]
  exact ⟨⟨b.bridgeShiftedIso c r e, c.bridge_i b r.i⟩⟩

def ShiftedIso.app {w} {U V : DGFunctor C D} (r : ShiftedNatIso w U V) (x : C) :
    ShiftedIso w (U x) (V x) := r.map (evaluation x)

end

variable {I J : Type} {A : PositiveCategory I} {B : PositiveCategory J} {C : BasedCompletion A}
  {D : BasedCompletion B}
variable {I' J' : Type} {A' : PositiveCategory I'} {B' : PositiveCategory J'}
  {C' : BasedCompletion A'} {D' : BasedCompletion B'}
variable {K : TwistData C.cat D.cat} {K' : TwistData C'.cat D'.cat}
variable {F : DGFunctor C C'} {G : DGFunctor D D'}
open Function

lemma beckChevalley (r : ShiftedNatIso 0 (G ◇ K.cup) (K'.cup ◇ F))
    (s : PreservesConcentration (F ◇ K.cap)) (s' : PreservesConcentration (K'.cap ◇ G))
    (test : ∀ j, Universal K'.cup
      (G.map (K.cupAdj.ε (D.generator j)) ◆ app r.i (K.cap (D.generator j)))) :
    Nonempty (BeckChevalley K K' F G) := by
  let v := G ⋙ₛ K.cupAdj.counit ◆ r.i ⋘ₛ K.cap
  have cv : Homogeneous 0 v :=
    ((K.cupAdj.counit_closed.homogeneous.whiskerTarget G).comp (r.closed_i.homogeneous.whiskerSource K.cap)).retag (by decide)
  let p := K'.cupAdj.mateTrans (V := F ◇ K.cap) (W := G) v
  have cp : Homogeneous (intShift 0) p :=
    (K'.cupAdj.homogeneous_mateTrans (V := F ◇ K.cap) (W := G) cv).retag (by decide)
  obtain ⟨b, h⟩ := vertex_shiftedNatIso s s' cp
    (fun j => K'.cupAdj.mate_iff.mp (test j))
  exact ⟨⟨r, b, by rw [h]; exact K'.cupAdj.unmateTrans_mateTrans (V := F ◇ K.cap) (W := G) cv⟩⟩

lemma BeckChevalley.mate_square {L : TwistData C.cat C'.cat} {L' : TwistData D.cat D'.cat}
    (sl : BeckChevalley K K' L.cup L'.cup)
    (s : PreservesConcentration (K.cap ◇ L'.cap)) (s' : PreservesConcentration (L.cap ◇ K'.cap)) :
    Nonempty (BeckChevalley L' L K.cap K'.cap) := by
  apply beckChevalley sl.capIso s s'
  intro j x
  let y := D'.generator j
  let f := L'.cupAdj.ε y
  let e := app sl.capIso.i (L'.cap y)
  let g (a : hom x (K.cap (L'.cap y))) :=
    (K'.cap.map f ◆ e) ◆ L.cup.map a
  let k (b : hom (L.cup x) (K'.cap y)) :=
    K'.cupAdj.ε y ◆ K'.cup.map b
  suffices Bijective (k ∘ g) by
    exact ((K'.cupAdj.universal y _).of_comp_iff' g).mp this
  have eq : k ∘ g =
      (fun b => b ◆ app sl.cupIso.i x) ∘ (fun b => f ◆ L'.cup.map b) ∘
        (fun a => K.cupAdj.ε (L'.cap y) ◆ K.cup.map a) := by
    funext a
    have w : K'.cupAdj.ε _ ◆ K'.cup.map e =
        L'.cup.map (K.cupAdj.ε (L'.cap y)) ◆ app sl.cupIso.i _ :=
      congrFun sl.counit_comm (L'.cap y)
    have n : app sl.cupIso.i _ ◆ K'.cup.map (L.cup.map a) =
        L'.cup.map (K.cup.map a) ◆ app sl.cupIso.i x :=
      sl.cupIso.closed_i.homogeneous.natQ (q := 0) a
    simp only [comp_apply, k, g, map_comp, comp_assoc,
      more% (K'.cupAdj.outgoing f), more% w, n]
  rw [eq]
  exact ((sl.cupIso.app x).two_i.pre _).comp
    ((L'.cupAdj.universal y _).comp (K.cupAdj.universal _ _))

lemma gradedSum_equiv {x z u v : C} {w w'}
    (b : GradedSum x z u w) (b' : GradedSum x z v w')
    {a : hom u v} (i : a ◆ b.i = b'.i) (j : a ◆ b.j = b'.j) :
    Invertible a := by
  let p := b.i ◆ b'.p + b.j ◆ b'.q
  have l : p ◆ b'.i = b.i := by simp [p,b'.pi,b'.qi]
  have r : p ◆ b'.j = b.j := by simp [p,b'.pj,b'.qj]
  exact ⟨p, b.hom_ext (by simp [i, l]) (by simp [j, r]),
    b'.hom_ext (by simp [l,i]) (by simp [r,j])⟩

lemma TwistData.counit_loop_inclusion (K : TwistData C.cat D.cat) (x) :
    K.cupAdj.ε (K.cup x) ◆ K.cup.map (K.loopApp x).i = id _ := by rw [K.loopApp_i,K.cupAdj.zig]

lemma TwistData.universal_cup {X : CentralDot D.cat} (h : K.CompatibleDot X)
    {x z : C} {y : D}
    (b : GradedSum x x z (intShift 2)) {a : hom (K.cup x) y} (ha : Invertible a)
    {f : hom (K.cup z) y} (i : f ◆ K.cup.map b.i = a)
    (j : f ◆ K.cup.map b.j = X.dot y ◆ a) :
    Universal K.cup f := by
  obtain ⟨p, l, r⟩ := _root_.id ha
  suffices Universal K.cup (p ◆ f) by
    simpa only [more% r] using this.post ha
  rw [K.cupAdj.mate_iff]
  apply gradedSum_equiv b (K.loopApp x).toGradedSum <;> apply (K.cupAdj.universal _).post_injective
  · rw [map_comp, ←comp_assoc, K.cupAdj.unmate, K.counit_loop_inclusion, comp_assoc, i, l]
  · rw [map_comp, ←comp_assoc, K.cupAdj.unmate, h x, comp_assoc, j, X.dot_natural, more% l]

/-- Up to a shift of indicated weight, a vertex. -/
def ShiftedGenerator (w : Degree) (x : C) := ∃ i, Nonempty (ShiftedIso w x (C.generator i))

lemma ShiftedGenerator.nonnegative {w} {x : C} (s : ShiftedGenerator w x) : id x ≠ 0 := by
  obtain ⟨i, ⟨r⟩⟩ := s
  intro e
  apply C.nonnegative i
  rw [←r.left_inv, ←id_comp r.i, e, zero_comp, comp_zero]

lemma BasedCompletion.homBasisExpansion (C : BasedCompletion A) {i j : I}
    {a : hom (C.generator i) (C.generator j)} {w : Degree}
    (e : w.2 ≤ 0) (c : Homogeneous w a) (ne : a ≠ 0) :
    i = j ∧ w = 0 := by
  obtain ⟨u, rfl⟩ := C.homEquiv.surjective a
  by_contra! h
  have van : u = 0 := by
    apply SupportedOn.empty
    intro b hb
    obtain rfl := C.degreeIff.mp c b hb
    have t := le_antisymm e (A.nonneg b)
    exact h (A.homologyIso b t).symm (by ext <;> first | rfl | exact t)
  exact ne (by rw [van, map_zero])

lemma BasedCompletion.dimensionLE (C : BasedCompletion A) {i : I}
    {a : hom (C.generator i) (C.generator i)}
    (c : Homogeneous 0 a) : ∃ k : ℂ, a = k • id (C.generator i) := by
  obtain ⟨u, rfl⟩ := C.homEquiv.surjective a
  refine ⟨u (A.one i), ?_⟩
  rw [←C.map_one, ←map_smul]
  apply congrArg
  ext b
  by_cases h : A.one i = b
  · simp [h]
  have van : u b = 0 := by
    by_contra! nn
    exact h (A.unique b (congrArg Prod.snd (C.degreeIff.mp c b nn))).symm
  simp [van, basisVec_ne h]

lemma ShiftedGenerator.invertible {w} {x z : C} (s : ShiftedGenerator w x)
    (t : ShiftedGenerator w z) {f : hom x z}
    (c : Homogeneous 0 f) (ne : f ≠ 0) : Invertible f := by
  obtain ⟨i, ⟨r⟩⟩ := s
  obtain ⟨j, ⟨e⟩⟩ := t
  let a := e.p ◆ f ◆ r.i
  have ca : Homogeneous 0 a :=
    (e.closed_p.homogeneous.comp (c.comp r.closed_i.homogeneous)).retag (by abel)
  have back : e.i ◆ a ◆ r.p = f := by simp [a,r.right_inv,more% e.right_inv]
  have nz : a ≠ 0 := fun h => ne (by rw [←back, h, zero_comp, comp_zero])
  suffices Invertible a by
    rw [←back]
    exact e.two_i.comp (this.comp r.two_p)
  obtain rfl := (C.homBasisExpansion (by simp) ca nz).1
  obtain ⟨k, g⟩ := C.dimensionLE ca
  have nk : k ≠ 0 := fun h => nz (by rw [g, h, zero_smul])
  rw [g]
  exact ⟨k⁻¹ • id _, by simp [nk, smul_smul], by simp [nk, smul_smul]⟩

lemma TwistData.cup_nz (K : TwistData C.cat D.cat) {x z : C} {a : hom x z} (ne : a ≠ 0) :
    K.cup.map a ≠ 0 := by
  intro e
  apply ne
  conv => lhs; rw [←id_comp a, ←(K.loopApp z).pi]
  rw [comp_assoc, K.loopApp_i, K.cupAdj.incoming, e]; simp

namespace BeckChevalleyCriterion
variable (r : ShiftedNatIso 0 (G ◇ K.cup) (K'.cup ◇ F))

def f (y : D) : hom (K'.cup (F (K.cap y))) (G y) :=
  G.map (K.cupAdj.ε y) ◆ app r.i (K.cap y)

lemma natr {x z : C} (a : hom x z) :
    app r.i z ◆ K'.cup.map (F.map a) =
      G.map (K.cup.map a) ◆ app r.i x :=
  r.closed_i.homogeneous.natQ (q := 0) a

lemma transport {y z : D} {a : hom y z} (h : Invertible a)
    (g : Universal K'.cup (f r y)) : Universal K'.cup (f r z) := by
  obtain ⟨p, l, s⟩ := _root_.id h
  have hp : Invertible p := ⟨_, s, l⟩
  have e : f r z = G.map a ◆ f r y ◆ K'.cup.map (F.map (K.cap.map p)) := by
    rw [f, f, comp_assoc, natr, ←comp_assoc (G.map (K.cupAdj.ε y)), ←map_comp, K.cupAdj.outgoing,
      ←comp_assoc, ←map_comp, more% s]
  rw [e]
  exact (g.change.mpr ((hp.map _).map _)).post (h.map _)

lemma universal_on_cup {X : CentralDot D.cat} {X' : CentralDot D'.cat} (h : K.CompatibleDot X)
    (h' : K'.CompatibleDot X')
    (tr : X.CommutesStrictly X' G)
    {x : C} {y : D} {a : hom (K.cup x) y} (ha : Invertible a) :
    Universal K'.cup (f r y) := by
  apply transport r ha
  apply TwistData.universal_cup h' ((K.loopApp x).toGradedSum.map F) (a := app r.i x)
    (r.app x).two_i
  · change f r _ ◆ K'.cup.map (F.map (K.loopApp x).i) = _
    rw [f, comp_assoc, natr, ←comp_assoc, ←map_comp, K.counit_loop_inclusion, map_id, id_comp]
  · change f r _ ◆ K'.cup.map (F.map (K.loopApp x).j) = _
    rw [f, comp_assoc, natr, ←comp_assoc, ←map_comp, h x, tr]
    exact rfl

lemma simple {y : D} {w}
    (faith : ∀ {x z} {a : hom x z}, a ≠ 0 → G.map a ≠ 0)
    (s : ShiftedGenerator w (F (K.cap y))) (t : ShiftedGenerator w (K'.cap (G y))) :
    Universal K'.cup (f r y) := by
  rw [K'.cupAdj.mate_iff]
  have c : Homogeneous 0 (f r y) :=
    (((K.cupAdj.counitApp_closed y).homogeneous.map G).comp (r.closed_i.homogeneous.app _)).retag (by decide)
  apply s.invertible t ((K'.cupAdj.mate_homogeneous c).retag (by decide))
  have ne : K.cupAdj.ε y ≠ 0 := by
    intro e
    apply s.nonnegative
    rw [←map_id, ←K.cupAdj.zag, e]; simp
  intro van
  have eq := K'.cupAdj.unmate (f r y)
  rw [van, fmap_zero, comp_zero, f] at eq
  apply faith ne
  have d : Invertible (app r.i (K.cap y)) := (r.app _).two_i
  apply (d.pre _).1
  beta_reduce
  rw [zero_comp, eq]

end BeckChevalleyCriterion

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
