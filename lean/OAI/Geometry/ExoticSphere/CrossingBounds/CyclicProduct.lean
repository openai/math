import OAI.Geometry.ExoticSphere.CrossingBounds.LeadingAction

/-!
Cycling the first projection to the end reduces a full circuit to a product of invertible
transitions on the leading term.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds

open Manifold.Gluing Set Function Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

variable {M : AnnularWords.Models} {m : ℕ} [EvenSize m]

abbrev circuitObject (O : OrdinaryTheory) :=
  ClosedTerm O.labels True (ambientBoundary M m).forgetWeights

abbrev circuitMap (O : OrdinaryTheory) := Arrow O.interpretation (ambientBoundary M m).forgetWeights

def CyclicFactorization (O : OrdinaryTheory) (x : circuitObject (M := M) (m := m) O)
    (f : circuitMap (M := M) (m := m) O) (y : circuitObject (M := M) (m := m) O) : Prop :=
  ∃ p q, f = q * p ∧ p.Route x y ∧ q.Route y x ∧ p.grade 0 ∧
    ∀ (N : Morita.RightModule (ambientCategory O M m).underlying), VanishesOnLowerObjects O N →
      FactorsAlong N (p * q) y y

variable {O : OrdinaryTheory} {x : circuitObject (M := M) (m := m) O}
    {f : circuitMap (M := M) (m := m) O}

namespace ReducedEvaluation

variable {t : CrossingCircuit M m} (P : ReducedEvaluation O t x f)
    (b : ∀ i, CrossingSplit O i (P.factors i))

local notation "o" => first m
abbrev resolution (i : Fin m) := (t.station i).resolvedObject (b i)

def projection (i : Fin m) := (t.station i).projection (b i)

def transportedInclusion (i : Fin m) :=
  (t.transition i).span true O.transport * (t.station i).inclusion (b i)

def introStroke := P.projection b o * P.enter

lemma projection_route (i : Fin m) :
    (P.projection b i).Route ((t.station i).source O.labels true) (P.resolution b i) :=
  (t.station i).projection_route (b i)

lemma transportedInclusion_route (i : Fin m) :
    (P.transportedInclusion b i).Route (P.resolution b i)
      ((t.station (successor i)).source O.labels true) :=
  ((t.transition i).span_route true O.transport).mul ((t.station i).inclusion_route (b i))

lemma hop_factorsAlong (sh : MixedReductionBounds O t) (i : Fin m)
    {N : Morita.RightModule (ambientCategory O M m).underlying}
    (d : VanishesOnLowerObjects O N) :
    FactorsAlong N (P.projection b (successor i) * P.transportedInclusion b i)
      (P.resolution b i) (P.resolution b (successor i)) :=
  (t.transition i).transitionMap_factorsAlong (b i) (b (successor i)) (sh.silts d i)

lemma z_step (i : Fin m) :
    P.partialProduct (i.val+1) = P.transportedInclusion b i * (P.projection b i *
        P.partialProduct i.val) := by
  rw [P.succ i, (t.station i).periodOffset_split (b i), ← mul_assoc, mul_assoc]
  rfl

lemma passesTest_partialProduct (sh : MixedReductionBounds O t) (n : ℕ) (pos : 1 ≤ n) (le : n ≤ m)
    (j : Fin m) (next : j.val = if n = m then 0 else n) :
    ∃ q, P.partialProduct n = q * P.introStroke b ∧
      q.Route (P.resolution b o) ((t.station j).source O.labels true) ∧
      ∀ (N : Morita.RightModule (ambientCategory O M m).underlying), VanishesOnLowerObjects O N →
        FactorsAlong N (P.projection b j * q) (P.resolution b o) (P.resolution b j) := by
  induction n, pos using Nat.le_induction generalizing j with
  | base =>
    have e : j = successor o := Fin.ext (next.trans (val_successorIndex o).symm)
    subst j
    refine ⟨P.transportedInclusion b o, ?_, P.transportedInclusion_route b o,
        fun _ => P.hop_factorsAlong b sh o⟩
    simpa only [show (first m).val = 0 from rfl, P.zero] using! P.z_step b o
  | succ n hn ih =>
    let i : Fin m := ⟨n, le⟩
    have e : j = successor i := Fin.ext (next.trans (val_successorIndex i).symm)
    subst j
    obtain ⟨q, eq, r, w⟩ := ih (Nat.le_of_lt le) i (ite_eq_right (Nat.ne_of_lt le)).symm
    refine ⟨P.transportedInclusion b i * (P.projection b i * q), ?_,
      (P.transportedInclusion_route b i).mul ((P.projection_route b i).mul r), ?_⟩
    · change P.partialProduct (i.val + 1) = _
      rw [P.z_step b i, show i.val = n from rfl, eq, mul_assoc, mul_assoc]
    · intro N d
      rw [← mul_assoc]
      exact (P.hop_factorsAlong b sh i d).mul (w N d)

lemma lap (sh : MixedReductionBounds O t) : CyclicFactorization O x f (P.resolution b o) := by
  obtain ⟨q, e, r, w⟩ :=
    P.passesTest_partialProduct b sh m EvenSize.pos le_rfl o (ite_eq_left rfl).symm
  have lo : (P.projection b o).grade 0 := by
    have h := (t.station o).projection_grade (b o)
    rw [halfDegree, oddIndex_first] at h
    exact h
  refine ⟨P.introStroke b, P.exit * q, ?_, (P.projection_route b o).mul P.enter_route,
    P.exit_route.mul r, zero_add (0 : Degree) ▸ Arrow.grade_mul lo P.enter_degree, ?_⟩
  · exact P.finish.trans (by rw [e, mul_assoc])
  · rw [introStroke, mul_assoc, ← mul_assoc P.enter, P.cancel]
    erw [r.after]
    exact w

end ReducedEvaluation

abbrev depict (O : OrdinaryTheory) (y : DecoratedTangle (stage M (m := m))) :
    circuitObject (M := M) (m := m) O := ClosedTerm.weightZero O.labels y

namespace CyclicFactorization

lemma move (k : ClosedPath O.labels True (fun _ => (ambientBoundary M m).forgetWeights)
      (0 : Topology.Prism.interval) 1)
    (h : CyclicFactorization O x f k.lo) : CyclicFactorization O x f k.hi := by
  obtain ⟨p, q, e, r, s, g, w⟩ := h
  refine ⟨O.transport.transportId k * p, q * O.transport.transportId k.symm, ?_,
      (O.transport.route_transportId k).mul r,
    s.mul (O.transport.route_transportId k.symm), zero_add (0 : Degree) ▸ Arrow.grade_mul (O.transport.grade_transportId k) g, ?_⟩
  · rw [mul_assoc, ← mul_assoc (O.transport.transportId k.symm), O.transport.transportId_cancel,
        r.after, e]
  · intro N d
    rw [mul_assoc, ← mul_assoc p]
    exact (FactorsAlong.run O.transport k).mul ((w N d).mul (FactorsAlong.run O.transport k.symm))

lemma depict_move {y : Topology.Prism.interval → DecoratedTangle (stage M (m := m))} (pp : DecoratedTanglePlot y)
    (h : CyclicFactorization O x f (depict O (y 0))) : CyclicFactorization O x f (depict O (y 1)) :=
  move (.weightZero O.labels pp 0 1) h

end CyclicFactorization

lemma Station.resolvedObject_long {i : Fin m} (s : Station M i)
    {u : Arrow O.interpretation (CrossingBounds.site i).forgetWeights}
    (p : CrossingSplit O i u) (hi : oddIndex i = false) :
    s.resolvedObject p = depict O ((s.op 0).pack.insert (fun _ => Crossing.straight)) := by
  rw [Station.resolvedObject, p.long hi]
  exact Term.plug_weightZero (X := O.labels) (g := True) (s.op 0).pack (s.op 0).nondegenerateInputs
    (fun _ => Crossing.straight)

lemma ReducedEvaluation.cyclicFactorization {t : CrossingCircuit M m}
    (P : ReducedEvaluation O t x f) (lead : InitialAndTransitionBounds t)
    (orchard : O.CrossingTriangles) (sh : MixedReductionBounds O t) :
    ∃ y : DecoratedTangle (stage M (m := m)), y.flat.Transverse ∧ CyclicFactorization O x f
      (depict O y) := by
  let b i := ((P.admissibleCrossing i).crossingSplit orchard).some
  obtain ⟨u, v, p, q, start, e, c⟩ := lead.braid
  refine ⟨_, c, CyclicFactorization.depict_move q ?_⟩
  rw [← e]
  apply CyclicFactorization.depict_move p
  rw [start]
  exact (t.station (first m)).resolvedObject_long (b _) oddIndex_first ▸ P.lap b sh

end CrossingBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CrossingBounds

open Manifold.Gluing Set Function Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

variable {M : AnnularWords.Models} {m : ℕ} [EvenSize m]
variable {G : BareTheory} {O : OrdinaryTheory} (T : DenseEmbedding G O)

abbrev comparisonFunctor := T.enter (stage M (m := m)) ⟨through M m⟩

lemma comparisonFunctor_ff : (comparisonFunctor T (M := M) (m := m)).FullyFaithful := T.ff _ _

lemma half_encoded {i : Fin m} (life : HasIntermediateObjects M i)
    (x : DecoratedTangle (intermediateBoundary M i false).signature)
      (y : DecoratedTangle (intermediateBoundary M i true).signature) :
    (ambientCategory O M m).Isomorphic ((halfTwoSlotProfile O life).obj (O.tangleObj x,
          O.tangleObj y))
      (O.tangleObj ((joinOperation M i).insert (both x y))) := by
  let q := Term.weightZero O.labels (g := True) life ⟨through M m⟩ (joinOperation M i) (halfBig M)
  have h : q.binaryFunctor (ClosedTerm.weightZero O.labels x) (ClosedTerm.weightZero O.labels y) =
      ClosedTerm.weightZero O.labels ((joinOperation M i).insert (both x y)) := by
    refine Eq.trans ?_ (Term.plug_weightZero (X := O.labels) (g := True) (joinOperation M i)
        (halfBig M) _)
    unfold Term.binaryFunctor
    exact congrArg q.plug (funext (by rintro (_|_) <;> rfl))
  change (ambientCategory O M m).Isomorphic _ (O.interpretation.eval
      (ClosedTerm.weightZero O.labels ((joinOperation M i).insert (both x y))))
  rw [← h]
  exact ⟨(O.binary q).app _ _⟩

abbrev restrictModule (N : Morita.RightModule (G.dg (stage M (m := m)))) :
    Morita.RightModule (ambientCategory O M m).underlying :=
  N ⊚ (comparisonFunctor T).bimodule

lemma VanishesOnLowerings.vanishesOnLowerObjects {N : Morita.RightModule (G.dg (stage M (m := m)))} (h : VanishesOnLowerings N) :
    VanishesOnLowerObjects O (restrictModule T N) := by
  rintro i a ⟨life, z, e⟩
  refine VanishesAt.like ?_ e.symm
  refine VanishesAt.binary (T.gen _ (life false)) (T.gen _ (life true))
    (halfTwoSlotProfile O life) ?_ z
  intro x y
  exact VanishesAt.like (VanishesAt.ascend (N := N) (h i (both x y)) (comparisonFunctor_ff T))
    (half_encoded life x y).symm

variable {x y z : DecoratedTangle (stage M (m := m))}

abbrev toLapStroke (f : (G.dg (stage M (m := m))).cohomHom x y) :
    circuitMap (M := M) (m := m) O := T.mapArrow f

lemma toLapStroke_injective : Injective (toLapStroke T (x := x) (y := y)) :=
  (O.interpretation.arrow_injective (depict O x) (depict O y)).comp ((comparisonFunctor_ff T x y).1)

lemma toLapStroke_mul (f : (G.dg (stage M (m := m))).cohomHom y z)
    (g : (G.dg (stage M (m := m))).cohomHom x y) :
    toLapStroke T (f ⋄ g) = toLapStroke T f * toLapStroke T g :=
  (congrArg (O.interpretation.arrow (depict O x) (depict O z))
      ((comparisonFunctor T).mapCohomology_mul f g)).trans
    (Interpretation.arrow_mul _ _)

lemma toLapStroke_pull {u : circuitMap (M := M) (m := m) O} (h : u.Route (depict O x) (depict O y)) :
    ∃ p : (G.dg (stage M (m := m))).cohomHom x y, toLapStroke T p = u := by
  obtain ⟨f, rfl⟩ := h.write
  obtain ⟨p, e⟩ := (comparisonFunctor_ff T x y).2 f
  exact ⟨p, congrArg (O.interpretation.arrow _ _) e⟩

lemma CyclicFactorization.leadingFactorization {f : (G.dg (stage M (m := m))).cohomHom x x} (h : CyclicFactorization O (depict O x) (toLapStroke T f) (depict O y))
    (c : y.flat.Transverse) : LeadingFactorization f := by
  obtain ⟨u, v, e, r, s, g, w⟩ := h
  obtain ⟨p, rfl⟩ := toLapStroke_pull T r
  obtain ⟨q, rfl⟩ := toLapStroke_pull T s
  refine ⟨y, p, q, c, (comparisonFunctor T).mapCohomology.reflects_degree
      (comparisonFunctor_ff T x y).1 g,
    toLapStroke_injective T ((toLapStroke_mul T q p).trans e.symm), ?_⟩
  intro N d
  have a := (w _ (d.vanishesOnLowerObjects T)).actsBijectively
  rw [← toLapStroke_mul] at a
  exact BijectiveAction.descend (comparisonFunctor_ff T) a

theorem leadingTermCriterion (O : OrdinaryTheory) (T : DenseEmbedding G O) (t : CrossingCircuit M m)
    (lead : InitialAndTransitionBounds t) (orchard : O.CrossingTriangles)
      (sh : MixedReductionBounds O t) :
    LeadingTermCriterion O T t := by
  intro x f P
  obtain ⟨y, c, w⟩ := P.cyclicFactorization lead orchard sh
  exact CyclicFactorization.leadingFactorization T w c

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
