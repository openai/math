import OAI.Geometry.ExoticSphere.Crossing.IntegralLift
import OAI.Geometry.Skein.WeightedTangle.CrossingArrows
import OAI.Geometry.Skein.WeightedTangle.CrossingTransport
import OAI.Geometry.Skein.WeightedTangle.CrossingTriangles

/-!
Scalar endomorphisms of the reduced complex and the transformation of crossing ratios under
reflection.
-/

/-! ## Crossing passage algebra -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.WeightedTangle OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing

variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
variable {A B : OrdinaryTheory}

variable {d : Degree} {T : TwistSystem A} {z : Skein.WeightedTangle.CentralPotential A}
  {x y : ClosedTerm T.labels True s}

abbrev ReducedComplex (T : TwistSystem A) (x y : ClosedTerm T.labels True s) :=
  A.interpretation.complex (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm y)

abbrev CrossingTriangles (T : TwistSystem A) (x y : ClosedTerm T.labels True s)
    (i j : A.interpretation.category s.forgetWeights) :=
  (A.interpretation.category s.forgetWeights).Crossing (A.interpretation.eval
      (T.forgetfulLabels.closedTerm x)) (A.interpretation.eval (T.forgetfulLabels.closedTerm y)) i j

lemma CrossingBound.push {X Y : Cochain} (h : CrossingBound d X)
    {f : Morita.CohomologyMap X Y} (ff : Function.Bijective f) : CrossingBound d Y := by
  intro g u l n
  obtain ⟨_, rfl⟩ := ff.2 u
  exact h (f.reflects_degree ff.1 l) fun e => n (by rw [e, map_zero])

structure DegreeComparison (T : TwistSystem A) (x y : ClosedTerm T.labels True s) (d : Degree) :
    Prop where
  injective_reduction {u v : T.integral.homology x y} : Morita.Homogeneous d u → Morita.Homogeneous d v → T.reduceHom u = T.reduceHom v → u = v
  injective_localization {u v : T.integral.homology x y} : Morita.Homogeneous d u → Morita.Homogeneous d v → T.localizeHom u = T.localizeHom v → u = v
  surjective_localization {u : T.laurent.homology x y} : Morita.Homogeneous d u → ∃ v, Morita.Homogeneous d v ∧ T.localizeHom v = u

lemma degreeComparison (m : z.FromModel T) (h : CrossingBound d (ReducedComplex T x y)) :
    DegreeComparison T x y d := by
  obtain ⟨R, rfl, -⟩ := m
  have h' : CrossingBound d (ChainAt (R.value x) (R.value y)) :=
    h.push (R.enter_bij ..)
  refine ⟨?_, fun u v => h'.localize_eq u v, fun u => h'.localize_up u⟩
  intro u v g k e
  apply h'.reduction_eq g k
  exact (R.enter_reduceHom _).symm.trans ((congrArg (mapOnHomology (R.enter s)) e).trans
      (R.enter_reduceHom _))

variable {i j : A.interpretation.category s.forgetWeights} (K : CrossingTriangles T x y i j)
include K

omit K in
private lemma enter_ff (R : PotentialModel A) (s : Site M) :
    (Morita.toQuasiFunctor (A := (A.interpretation.category s.forgetWeights).underlying)
        (B := (R.ambient s).bundled.underlying) (R.enter s)).FullyFaithful :=
  (Morita.toQuasiFunctor_fullyFaithful_iff _).mpr (R.ff s)

lemma potential_vanishes (m : z.FromModel T) (h : z.component s i = 0) :
    z.component s j = 0 := by
  obtain ⟨R, rfl, g⟩ := m
  apply (R.enter_bij s j j).injective
  rw [g, map_zero]
  let F : A.interpretation.category s.forgetWeights ⥤₀ (R.ambient s).bundled := R.enter s
  exact TriangleReps.potential_vanishes (K.map F.toQuasiFunctor (enter_ff R.toPotentialModel s))
    (potentialPrimitive (R.value y)) ((g s i).symm.trans (by rw [h, map_zero]))

lemma localized_product_ne_zero (m : z.FromModel T) (n : z.component s i ≠ 0) :
    ∃ (f : T.integral.homology x y) (g : T.integral.homology y x),
      Morita.Homogeneous 0 f ∧ Morita.Homogeneous (Algebra.LaurentSeriesAtInfinity.degreeShift 1)
        g ∧ T.localizeHom f ⋄ T.localizeHom g ≠ 0 := by
  obtain ⟨R, rfl, jolt⟩ := m
  let F : A.interpretation.category s.forgetWeights ⥤₀ (R.ambient s).bundled := R.enter s
  obtain ⟨f, g, r, q, _, _, e⟩ :=
    exists_lifts_with_nonzero_product (x := R.value x) (y := R.value y)
    (K.map F.toQuasiFunctor (enter_ff R.toPotentialModel s)) fun u =>
      n ((R.enter_bij s i i).injective ((jolt s i).trans (u.trans (map_zero _).symm)))
  exact ⟨f, g, r, q, e⟩

omit K

namespace DegreeComparison

lemma line (q : DegreeComparison T x y d) (w : T.integral.homology x y) (g : Morita.Homogeneous d w)
    (l : ∀ b, Morita.Homogeneous d b → ∃ c : ℂ, b = c • T.reduceHom w)
    {a : T.laurent.homology x y} (h : Morita.Homogeneous d a) : ∃ c : ℂ, a =
      c • T.localizeHom w := by
  obtain ⟨b, j, rfl⟩ := q.surjective_localization h
  obtain ⟨c, e⟩ := l _ (T.reduceHom.map_degree j)
  refine ⟨c, ?_⟩
  rw [q.injective_reduction j (g.smul c) (by rw [e, map_smul]), map_smul]

lemma clears (n : ℤ) (q : DegreeComparison T x y (Algebra.LaurentSeriesAtInfinity.degreeShift n))
    {a : T.laurent.homology x y} (g : Morita.Homogeneous 0 a) (nz : a ≠ 0) :
    ∃ b, T.Clears n a b ∧ Morita.Homogeneous (Algebra.LaurentSeriesAtInfinity.degreeShift n) b ∧
      T.reduceHom b ≠ 0 := by
  have h :
      Morita.Homogeneous (Algebra.LaurentSeriesAtInfinity.degreeShift n)
        (T.laurentPower y (-n) ⋄ a) := by
    rw [show Algebra.LaurentSeriesAtInfinity.degreeShift n =
        -Algebra.LaurentSeriesAtInfinity.degreeShift (-n) + 0 by
      have := Algebra.LaurentSeriesAtInfinity.degreeShift_add (-n) n
      rw [neg_add_cancel, Algebra.LaurentSeriesAtInfinity.degreeShift_zero] at this
      rw [this, neg_add_cancel_left]]
    exact (T.grade ..).mul g
  obtain ⟨b, r, e⟩ := q.surjective_localization h
  have v : a = T.laurentPower y n ⋄ T.localizeHom b := by
    rw [e, ← Morita.cohomComp_assoc, T.laurentPower_add, add_neg_cancel, T.laurentPower_zero,
        Morita.id_cohomComp]

  refine ⟨b, v, r, fun eq => nz ?_⟩
  rw [v, q.injective_reduction r Morita.Homogeneous.zero (by rw [eq, map_zero]), map_zero, map_zero]

end DegreeComparison

structure ScalarEndomorphisms (S : Morita.BundledCategory) (x : S) : Prop where
  spans {b : S.cohomology x x} : Morita.Homogeneous 0 b → ∃ c : ℂ, b = c • S.underlying.one x
  ne : S.underlying.one x ≠ 0

abbrev HasScalarEndomorphisms (T : TwistSystem A) (x : ClosedTerm T.labels True s) : Prop :=
  ScalarEndomorphisms (T.laurent.category s) (T.laurent.eval x)

lemma scalarEndomorphisms_of_pure (m : z.FromModel T)
    (p : SimpleDegreeZeroEnd (A.interpretation.eval (T.forgetfulLabels.closedTerm x))) :
    HasScalarEndomorphisms T x := by
  have q : DegreeComparison T x x 0 := degreeComparison m (crossingBound_pure p)
  constructor
  · intro b h
    have v := q.line (T.integral.one x) (Morita.IndexedCategory.one_degree ..) (by
      intro a g
      rw [T.reduceHom_one]
      exact p.spans g) h
    rwa [T.localizeHom_one] at v
  · change T.laurent.one x ≠ 0
    intro e
    have r :=
      q.injective_localization (show Morita.Homogeneous 0
          (T.integral.one x) from Morita.IndexedCategory.one_degree ..) Morita.Homogeneous.zero
      (by rw [T.localizeHom_one, e, map_zero])
    apply p.ne
    change A.interpretation.one _ = _
    rw [← T.reduceHom_one, r, map_zero]

namespace ScalarEndomorphisms
variable {S : Morita.BundledCategory} {x y : S}

lemma nz (l : ScalarEndomorphisms S x) {b : S.cohomology x y} (i : Morita.IsInvertible b) :
    b ≠ 0 := by
  rintro rfl
  obtain ⟨_, _, k⟩ := i
  exact l.ne (k.symm.trans (map_zero _))

lemma ratio (l : ScalarEndomorphisms S x) (i : S.Iso x y) {f : S.cohomology x y}
    (g : Morita.Homogeneous 0 f) (n : f ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ f = c • i.val := by
  obtain ⟨c, e⟩ := l.spans (zero_add (0 : Degree) ▸ i.inv_degree.mul g)
  have : f = c • i.val := by
    rw [← Morita.cohomComp_id i.val, ← map_smul, ← e, ← Morita.cohomComp_assoc, i.inverse_laws.1,
        Morita.id_cohomComp]
  refine ⟨c, ?_, this⟩
  rintro rfl
  exact n (this.trans (zero_smul ..))

lemma via (l : ScalarEndomorphisms S x) (e : S.Isomorphic x y)
    {f : S.cohomology x y} (g : Morita.Homogeneous 0 f) (n : f ≠ 0) :
    ∃ i : S.Iso x y, i.val = f := by
  obtain ⟨i⟩ := e
  obtain ⟨c, w, rfl⟩ := l.ratio i g n
  refine ⟨(phaseIso x w).trans i, ?_⟩
  change i.val ⋄ (c • S.underlying.one _) = _
  rw [map_smul, Morita.cohomComp_id]

lemma connect (l : ScalarEndomorphisms S x) (r : ScalarEndomorphisms S y) {f : S.cohomology x y}
    {g : S.cohomology y x}
    (a : Morita.Homogeneous 0 f) (b : Morita.Homogeneous 0 g) (n : f ⋄ g ≠ 0) :
      S.Isomorphic x y := by
  obtain ⟨c, h⟩ := r.spans (zero_add (0 : Degree) ▸ a.mul b)
  obtain ⟨d, k⟩ := l.spans (zero_add (0 : Degree) ▸ b.mul a)
  have w : c ≠ 0 := fun e => n (h.trans (by rw [e, zero_smul]))
  have v := Morita.cohomComp_assoc f g f
  rw [h, k, map_smul, map_smul, LinearMap.smul_apply, Morita.id_cohomComp, Morita.cohomComp_id] at v
  have nz : f ≠ 0 := by rintro rfl; exact n (by rw [map_zero]; rfl)
  obtain rfl : c = d := smul_left_injective ℂ nz v
  refine ⟨⟨f, a, c⁻¹ • g, b.smul _, ?_, ?_⟩⟩
  · rw [map_smul, h, inv_smul_smul₀ w]
  · rw [map_smul, LinearMap.smul_apply, k, inv_smul_smul₀ w]

end ScalarEndomorphisms

/-! ## Summary with both pole signs -/

abbrev PassagePole (T : TwistSystem A) (x y : ClosedTerm T.labels True s) (n : ℤ) :=
  ∀ u : T.laurent.homology x y, Morita.Homogeneous 0 u → Morita.IsInvertible u →
    ∃ v, T.Clears n u v ∧ Morita.Homogeneous (Algebra.LaurentSeriesAtInfinity.degreeShift n) v ∧
      T.reduceHom v ≠ 0

/-- Transportable passage data on a term pair. -/
structure PassageBounds (T : TwistSystem A) (x y : ClosedTerm T.labels True s) : Prop where
  forward : PassagePole T x y 0
  reverse : PassagePole T y x 1
  surjective_reduction (w : A.interpretation.homology (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm y)) :
    Morita.Homogeneous 0 w → ∃ a, Morita.Homogeneous 0 a ∧ T.reduceHom a = w
  injective_reduction {a b : T.integral.homology x y} : Morita.Homogeneous 0 a → Morita.Homogeneous 0 b → T.reduceHom a = T.reduceHom b → a = b
  invertible_of_reduction_ne_zero {a : T.integral.homology x y} : Morita.Homogeneous 0 a → T.reduceHom a ≠ 0 →
    ∃ i : T.laurent.iso x y, i.val = T.localizeHom a

include K in
theorem passageBounds (m : z.FromModel T) (n : z.component s i ≠ 0) (t : LiftingAxioms T) :
    PassageBounds T x y := by
  have l := scalarEndomorphisms_of_pure m (x := x) K.pureA
  have r := scalarEndomorphisms_of_pure m (x := y) K.pureB
  have h := crossingBound_ray K.leadingClassF
  have q := degreeComparison m h
  have e : (T.laurent.category s).Isomorphic (T.laurent.eval x) (T.laurent.eval y) := by
    obtain ⟨f, g, a, b, p⟩ := localized_product_ne_zero K m n
    have c : Morita.Homogeneous 0 (T.localizeHom g ⋄ T.laurentPower y 1) :=
      add_neg_cancel (Algebra.LaurentSeriesAtInfinity.degreeShift 1) ▸ (T.localizeHom.map_degree b).mul (T.grade ..)

    refine l.connect r (T.localizeHom.map_degree a) c ?_
    rw [← Morita.cohomComp_assoc]
    intro v
    apply p
    rw [← Morita.cohomComp_id (T.localizeHom f ⋄ T.localizeHom g)]
    change _ ⋄ T.laurent.one _ = _
    rw [← T.laurentPower_zero, ← add_neg_cancel (1 : ℤ), ← T.laurentPower_add,
        ← Morita.cohomComp_assoc, v, map_zero]
    rfl
  exact
    { forward := fun _ g w => DegreeComparison.clears 0 q g (l.nz w)
      reverse := fun _ g w => DegreeComparison.clears 1 (degreeComparison m (crossingBound_ray K.leadingClassG)) g (r.nz w)
      surjective_reduction := t.lift fun i _ => h.ob i
      injective_reduction := q.injective_reduction
      invertible_of_reduction_ne_zero := fun a p => l.via e (T.localizeHom.map_degree a) fun v =>
        p (by rw [q.injective_localization a Morita.Homogeneous.zero (v.trans (map_zero _).symm),map_zero]) }

end Crossing

end

end OAI.Geometry.ExoticSphere

/-! Transporting estimates, and parallel crossing reduction. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.WeightedTangle OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing

variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
variable {A B : OrdinaryTheory}

attribute [local irreducible] Cochain.coh

variable {T : TwistedTheory A} {P : Topology.Prism}

section movement

variable {s : P → Site M} {p q : P}

section
variable {X : Labels} {C : Interpretation X} {g : Prop} {W : FunctorialAction C}
variable (D : Transport W g) (x y : ClosedPath X g s p q)

lemma move_inverts {u : C.homology x.lo y.lo} {v : C.homology y.lo x.lo}
    (i : Morita.AreInverses u v) :
    Morita.AreInverses (D.move x y u) (D.move y x v) :=
  ⟨by rw [← D.move_mul,i.1]; exact D.move_one ..,
   by rw [← D.move_mul,i.2]; exact D.move_one ..⟩

lemma move_inv {u : C.homology x.lo y.lo} (i : Morita.IsInvertible u) :
    Morita.IsInvertible (D.move x y u) :=
  i.elim fun _ h => ⟨_, move_inverts D x y h⟩

def moveIso (i : C.iso x.lo y.lo) : C.iso x.hi y.hi :=
  ⟨_, (D.move x y).map_degree i.degree, _, (D.move y x).map_degree i.inv_degree,
      move_inverts D x y i.inverse_laws⟩

end

variable (x y : ClosedPath T.labels True s p q)

lemma move_reduce_ne {u : T.integral.homology x.lo y.lo} (n : T.reduceHom u ≠ 0) :
    T.reduceHom ((T.transport false).move x y u) ≠ 0 := by
  rw [T.reduceHom_move]
  exact fun e => n ((A.transport.move_bijective ..).injective (e.trans (map_zero _).symm))

lemma PassagePole.move {n} (h : PassagePole T.toTwistSystem x.lo y.lo n) :
    PassagePole T.toTwistSystem x.hi y.hi n := by
  intro u g i
  obtain ⟨v, f, o, k⟩ := h _ (((T.transport true).move x.symm y.symm).map_degree g)
    (move_inv (T.transport true) x.symm y.symm i)
  refine ⟨_, ?_, ((T.transport false).move x y).map_degree o, move_reduce_ne x y k⟩
  apply ((T.transport true).move_bijective x.symm y.symm).injective
  erw [(T.transport true).move_mul x.symm y.symm y.symm, T.localizeHom_move]
  erw [(T.transport true).move_cancel, T.move_inversePower]
  exact f

lemma PassageBounds.move (h : PassageBounds T.toTwistSystem x.lo y.lo) :
    PassageBounds T.toTwistSystem x.hi y.hi where
  forward := h.forward.move x y
  reverse := h.reverse.move y x
  surjective_reduction w g := by
    obtain ⟨_, rfl⟩ := (A.transport.move_bijective (T.forgetfulLabels.termMap.closedPath x)
      (T.forgetfulLabels.termMap.closedPath y)).surjective w
    obtain ⟨v, o, rfl⟩ :=
      h.surjective_reduction _ (Morita.CohomologyMap.reflects_degree _
          (A.transport.move_bijective ..).1 g)
    exact ⟨_, ((T.transport false).move x y).map_degree o, T.reduceHom_move ..⟩
  injective_reduction a b e := by
    apply ((T.transport false).move_bijective x.symm y.symm).1
    apply h.injective_reduction (Morita.CohomologyMap.map_degree _ a)
      (Morita.CohomologyMap.map_degree _ b)
    erw [T.reduceHom_move x.symm y.symm, T.reduceHom_move x.symm y.symm, e]
    rfl
  invertible_of_reduction_ne_zero := by
    intro u g n
    obtain ⟨i, e⟩ :=
      h.invertible_of_reduction_ne_zero (Morita.CohomologyMap.map_degree _ g)
        (move_reduce_ne x.symm y.symm n)
    refine ⟨moveIso (T.transport true) x y i, ?_⟩
    change (T.transport true).move _ _ i.val = _
    erw [e, T.localizeHom_move x.symm y.symm]
    exact (T.transport true).move_cancel x.symm y.symm _

end movement

open Skein.WeightedTangle.Crossing

abbrev ConnectedParameters : Prop :=
  ∀ m n : Framing, ∃ (P : Topology.Prism) (p q : P) (w : P → Framing),
    FramingPlot w ∧ w p = m ∧ w q = n

structure CrossingHypotheses (T : TwistedTheory A) (z : Skein.WeightedTangle.CentralPotential A) :
    Prop where
  mobility : ConnectedParameters
  realizesPotential : z.FromModel T.toTwistSystem
  potential_ne_zero (k : Bool → ℝ) : k false ≠ k true → z.component (crossingSite k standardFraming) (A.tangleObj straight) ≠ 0
  crossing_triangles : A.CrossingTriangles

lemma reduction_eq_unsorted (T : TwistedTheory A) (k : Bool → ℝ) (m : Framing) (e : Offset)
    (n : e.val ≠ 0) :
    T.forgetfulLabels.closedTerm (regularCrossingTerm T.labels k m e n) =
      ClosedTerm.weightZero A.labels (underlyingCrossing m e n) := by
  rw [regularCrossingTerm, ForgetfulLabels.of]
  have t : (regularCrossing k m e n).all = underlyingCrossing m e n :=
    frame_ext ((regularCrossing k m e n).mergesWeights.eq.trans (resolvedCrossing k m e n).mergesWeights.eq.symm)
  exact congrArg (β := ClosedTerm A.labels True (crossingSite k m).forgetWeights)
    (fun x => ClosedTerm.weightZero A.labels x) t

namespace CrossingHypotheses
variable {z : Skein.WeightedTangle.CentralPotential A} (a : CrossingHypotheses T z) {k : Bool → ℝ}
include a

lemma bounds_standard (h : k false ≠ k true)
    (e d : Offset) (n : e.val < 0) (p : 0 < d.val) :
    PassageBounds T.toTwistSystem (regularCrossingTerm T.labels k standardFraming e n.ne)
      (regularCrossingTerm T.labels k standardFraming d p.ne') ∧
      HasScalarEndomorphisms T.toTwistSystem (regularCrossingTerm T.labels k standardFraming e
          n.ne) := by
  obtain ⟨j, ⟨K⟩⟩ := OrdinaryTheory.CrossingTriangles.standardCrossing a.crossing_triangles _ _ n p
  let k' :
      CrossingTriangles T.toTwistSystem (regularCrossingTerm T.labels k standardFraming e n.ne)
        (regularCrossingTerm T.labels k standardFraming d p.ne') (A.tangleObj straight) j := by
    rw [CrossingTriangles, reduction_eq_unsorted, reduction_eq_unsorted]
    exact K
  exact ⟨passageBounds k' a.realizesPotential (a.potential_ne_zero _ h) T.liftingAxioms,
      scalarEndomorphisms_of_pure a.realizesPotential k'.pureA⟩

lemma bounds_of_opposite_signs (h : k false ≠ k true) (m : Framing)
    (e d : Offset) (n : e.val < 0) (p : 0 < d.val) :
    PassageBounds T.toTwistSystem (regularCrossingTerm T.labels k m e n.ne)
      (regularCrossingTerm T.labels k m d p.ne') := by
  obtain ⟨_, l, r, w, b, i, rfl⟩ := a.mobility standardFraming m
  apply PassageBounds.move (regularPath _ k b (e := fun _ => e) (.const _) (fun _ => n.ne) l r)
    (regularPath _ k b (e := fun _ => d) (.const _) (fun _ => p.ne') l r)
  change PassageBounds _ (regularCrossingTerm _ k (w l) e n.ne) (regularCrossingTerm _ k
      (w l) d p.ne')
  rw [i]
  exact (a.bounds_standard h e d n p).1

lemma passage_poles : CrossingPoleOrders T := by
  intro b h m e d n p
  have w := a.bounds_of_opposite_signs h m e d n p
  exact ⟨w.forward, w.reverse⟩

lemma bounds_ordered (h : Sorted k) (m : Framing) :
    PassageBounds T.toTwistSystem (negative T.labels k m) (positive T.labels k m) :=
  a.bounds_of_opposite_signs (h.2.elim (fun v => v ▸ h.1) (·.ne')) m _ _ minus_neg plus_pos

end CrossingHypotheses

/-! ## Lifting `CrossingArrow` -/

abbrev passageClass (c : CrossingArrow A) (m : Framing) :=
  A.interpretation.arrow (ClosedTerm.weightZero A.labels (negativeTangle m))
    (ClosedTerm.weightZero A.labels (positiveTangle m)) (c.arrow m)

def LiftsPassage (c : CrossingArrow A) (k : Bool → ℝ) (m : Framing)
    (u : T.integral.homology (negative T.labels k m) (positive T.labels k m)) : Prop :=
  Morita.Homogeneous 0 u ∧ A.interpretation.arrow _ _ (T.reduceHom u) = passageClass c m

variable {z : Skein.WeightedTangle.CentralPotential A} (a : CrossingHypotheses T z)
  (c : CrossingArrow A) (k : Bool → ℝ)

lemma exists_normalized_iso (h : Sorted k) (m : Framing) (a : CrossingHypotheses T z) :
    ∃ (i : T.laurent.iso (negative T.labels k m) (positive T.labels k m)), ∃ u,
      LiftsPassage (T := T) c k m u ∧ i.val = T.localizeHom u := by
  have r : (passageClass c m).Route (T.forgetfulLabels.closedTerm (negative T.labels k m))
      (T.forgetfulLabels.closedTerm (positive T.labels k m)) :=
    ⟨(reduction_eq_unsorted ..).symm, (reduction_eq_unsorted ..).symm⟩
  obtain ⟨w, e⟩ := r.write
  obtain ⟨u, g, rfl⟩ := (a.bounds_ordered h m).surjective_reduction w
    (show (A.interpretation.arrow _ _ w).grade 0 by erw [e]; exact c.grade m)
  obtain ⟨i, l⟩ := (a.bounds_ordered h m).invertible_of_reduction_ne_zero g
    (show (A.interpretation.arrow _ _ (T.reduceHom u)).val ≠ 0 by erw [e]; exact c.ne m)
  exact ⟨i, u, ⟨g, e⟩, l⟩

variable {c k}

lemma LiftsPassage.of_framingPlot {m : P → Framing} (w : FramingPlot m) (p q : P)
    {u} (h : LiftsPassage (T := T) c k (m p) u) :
    LiftsPassage c k (m q) ((T.transport false).move
      (TermPath.reg p q (negative_plot _ k w)) (TermPath.reg p q (positive_plot _ k w)) u) := by
  let x : ClosedPath _ True _ p q := TermPath.reg p q (negative_plot T.labels k w)
  let y : ClosedPath _ True _ p q := TermPath.reg p q (positive_plot T.labels k w)
  refine ⟨((T.transport false).move x y).map_degree h.1, ?_⟩
  erw [T.reduceHom_move x y]
  apply (A.transport.parallel (T.forgetfulLabels.termMap.closedPath x)
      (T.forgetfulLabels.termMap.closedPath y) (T.reduceHom u)).unique
  erw [h.2, show T.forgetfulLabels.termMap.closedPath x = ClosedPath.weightZero _
      (negativeTangle_plot w) p q
    from TermPath.ext (funext fun _ => reduction_eq_unsorted ..),
    show T.forgetfulLabels.termMap.closedPath y = ClosedPath.weightZero _
      (positiveTangle_plot w) p q
    from TermPath.ext (funext fun _ => reduction_eq_unsorted ..)]
  exact ⟨_, rfl, congrArg (A.interpretation.arrow _ _) (c.parallel w p q)⟩

include a in
lemma LiftsPassage.unique (h : Sorted k) {m} {u v}
    (f : LiftsPassage (T := T) c k m u) (g : LiftsPassage (T := T) c k m v) :
    u = v :=
  (a.bounds_ordered h m).injective_reduction f.1 g.1 (A.interpretation.arrow_injective _ _
      (f.2.trans g.2.symm))

variable (c)

def NormalizedPassages (f : CrossingTransport (T.transport true)) : Prop :=
  ∀ k h m, ∃ u, LiftsPassage (T := T) c k m u ∧ (f.iso k h m).val = T.localizeHom u

include a in
theorem exists_normalizedPassages :
    ∃ f : CrossingTransport (T.transport true), NormalizedPassages c f := by
  choose i u hu he using fun k h m => exists_normalized_iso c k h m a
  refine ⟨⟨i, ?_⟩, fun k h m => ⟨_, hu k h m, he k h m⟩⟩
  intro P k h m w p q
  erw [he, he, ← T.localizeHom_move]
  exact congrArg T.localizeHom (((hu k h _).of_framingPlot w p q).unique a h (hu k h _))

end Crossing

end

end OAI.Geometry.ExoticSphere

/-!
## Reflection ratio

No definition of reflection on singular motion is assumed. Compare on a single sweep by full
faithfulness and the crossing line. Extend the ratio to all sweeps by prism homotopy and
regular transport along its edges.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Crossing
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.WeightedTangle OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing

variable {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
variable {A B : OrdinaryTheory}

attribute [local irreducible] Cochain.coh

open Skein.WeightedTangle.Crossing

variable {T : TwistedTheory A} {U : TwistedTheory B}

variable (W : CollisionTransport T) (F : ReflectionEquivalence T)
variable {P Q : Topology.Prism} {p q : P}

def Ratio (c : ℂ) (x : ClosedPath T.labels False (fun _ => s) p q) : Prop :=
  F.over (W.transportId x) = c • W.transportId ((F.minus.termMap False).closedPath x).symm

lemma exists_ratio (x : ClosedPath T.labels False (fun _ => s) p q)
    (l : HasScalarEndomorphisms T.toTwistSystem x.lo) :
    ∃ c, c ≠ 0 ∧ Ratio W F c x := by
  let y := ((F.minus.termMap False).closedPath x).symm
  obtain ⟨u, e⟩ := (F.ff x.lo x.hi).surjective (W.transportArrow y)
  have n : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    have h := (W.transportArrow_inverts y).1
    erw [← e, map_zero] at h
    exact l.ne ((F.ff x.lo x.lo).injective ((F.one _).trans
      (h.symm.trans (map_zero _).symm)))
  let i : T.laurent.iso x.lo x.hi :=
    ⟨_, W.transportArrow_grade x, _, W.transportArrow_grade x.symm, W.transportArrow_inverts x⟩
  obtain ⟨c, v, rfl⟩ := l.ratio i (F.map.reflects_degree (F.ff x.lo x.hi).1
    (by rw [e]; exact W.transportArrow_grade y)) n
  refine ⟨c⁻¹, inv_ne_zero v, congrArg (T.laurent.arrow _ _) ?_⟩
  change F.map i.val = c⁻¹ • W.transportArrow y
  erw [← e, map_smul, inv_smul_smul₀ v]

variable {W F} {c : ℂ}

open _root_.CategoryTheory in
lemma ratio_pull (j : P ⟶ Q)
    (x : ClosedPath T.labels False (fun _ => s) (j p) (j q)) :
    Ratio W F c (x.pull j) ↔ Ratio W F c x := by
  unfold Ratio
  rw [W.transportId_pull, ← W.transportId_pull j (l := q) (r := p)
    ((F.minus.termMap False).closedPath x).symm]
  rfl

section

variable {s : P → Site M}
    (low high : ClosedPath T.labels True s p q)

lemma reflect_transport {u v}
    (h : W.Parallel low.loosen high.loosen u v) :
    W.Parallel ((F.minus.termMap False).closedPath high.loosen)
      ((F.minus.termMap False).closedPath low.loosen) (F.over u) (F.over v) := by
  obtain ⟨u, rfl, rfl⟩ := h
  refine ⟨_, rfl, congrArg (T.laurent.arrow _ _) ?_⟩
  rw [W.move_regular low high]
  exact (W.move_regular ((F.minus.termMap True).closedPath high)
    ((F.minus.termMap True).closedPath low) _).trans (F.move low high u).symm

lemma Ratio.square {l r : Q}
    (left : ClosedPath T.labels False (fun _ => s p) l r)
    (right : ClosedPath T.labels False (fun _ => s q) l r)
    {f : (z : P.prod Q) → ClosedTerm T.labels False (s (Topology.Prism.left z))}
    (pp : TermPlot f)
    (lo : ∀ a, f (Topology.Prism.pair a l) = low.loosen.atP a)
    (hi : ∀ a, f (Topology.Prism.pair a r) = high.loosen.atP a)
    (hl : ∀ b, f (Topology.Prism.pair p b) = left.atP b)
    (hr : ∀ b, f (Topology.Prism.pair q b) = right.atP b)
    (z : Ratio W F c left) : Ratio W F c right := by
  have h := reflect_transport (F := F) low high
    (W.parallel_square low.loosen high.loosen left right pp lo hi hl hr)
  unfold Ratio at *
  rw [z] at h
  let D := F.minus.termMap False
  apply h.unique
  apply Transport.Parallel.smul
  exact W.parallel_square _ _ _ _ (D.plot pp)
    (fun _ => congrArg D.closedTerm (hi _))
    (fun _ => congrArg D.closedTerm (lo _))
    (fun _ => congrArg D.closedTerm (hl _))
    (fun _ => congrArg D.closedTerm (hr _))

end

variable {k : Bool → ℝ} (h : k false ≠ k true) {l r : Q}

lemma ratio_homotopy
    {m : P → Framing} (b : FramingPlot m)
    {e : P.prod Q → Offset} (d : OffsetPlot e)
    (n : ∀ a, (e (Topology.Prism.pair a l)).val ≠ 0)
    (w : ∀ a, (e (Topology.Prism.pair a r)).val ≠ 0) :
    Ratio W F c (sweep T.labels h (m p) (d.reindex (Topology.Prism.onRight p Q)) (n p) (w p)) →
      Ratio W F c (sweep T.labels h (m q) (d.reindex (Topology.Prism.onRight q Q)) (n q) (w q)) :=
  let u := b.reindex (Topology.Prism.fst P Q)
  Ratio.square
    (regularPath _ k b (d.reindex (Topology.Prism.onLeft P l)) n p q)
    (regularPath _ k b (d.reindex (Topology.Prism.onLeft P r)) w p q)
    _ _
    (.ofColoredTangle _ (crossingSite_plot k u) (coloredCrossing_plot k u d (fun _ => .inl h))
      (fun _ => False.elim))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma ratio_change_parameters (mob : ConnectedParameters) (m m' : Framing)
    {e : Q → Offset} (d : OffsetPlot e) (n : (e l).val ≠ 0) (w : (e r).val ≠ 0) :
    Ratio W F c (sweep T.labels h m d n w) →
      Ratio W F c (sweep T.labels h m' d n w) := by
  obtain ⟨R, a, b, v, mv, rfl, rfl⟩ := mob m m'
  exact ratio_homotopy (p := a) (q := b) h mv (d.reindex (Topology.Prism.snd R Q)) (fun _ => n)
    (fun _ => w)

open Set

/-- Linear interpolation. -/
def interpolate (t : Topology.Prism.interval) (x y : Offset) : Offset :=
  ⟨(1-t.val) * x.val + t.val * y.val, abs_le.mpr
    ((convex_Icc _ _) (abs_le.mp x.prop) (abs_le.mp y.prop)
      (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..))⟩

lemma interpolate_neg (t : Topology.Prism.interval) {x y : Offset} (hx : x.val < 0)
    (hy : y.val < 0) :
    (interpolate t x y).val < 0 :=
  convex_Iio (𝕜 := ℝ) (0 : ℝ) hx hy (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..)

lemma interpolate_pos (t : Topology.Prism.interval) {x y : Offset} (hx : 0 < x.val)
    (hy : 0 < y.val) :
    0 < (interpolate t x y).val :=
  convex_Ioi (𝕜 := ℝ) (0 : ℝ) hx hy (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel ..)

lemma time_pp : PlotScalar (fun z : Topology.Prism.interval => z.val) :=
  plotVal_coord

lemma interpolate_pp
    {t : Q → Topology.Prism.interval} (d : PlotScalar (fun b => (t b).val))
    {x y : Q → Offset} (a : OffsetPlot x) (b : OffsetPlot y) :
    OffsetPlot (fun z => interpolate (t z) (x z) (y z)) :=
  fun z => ((PlotAt.sub (PlotAt.fixed (B := Skein.FramedFamily.R) (1 : ℝ)) (d z)).mul (a z)).add
    (PlotAt.mul (d z) (b z))

lemma interpolate_zero (x y : Offset) : interpolate 0 x y = x :=
  Subtype.ext (by change (1-0)*_+0*_ = _; ring)

lemma interpolate_one (x y : Offset) : interpolate 1 x y = y :=
  Subtype.ext (by change (1-1)*_+1*_ = _; ring)

lemma sweep_congr (m : Framing) {e d : Q → Offset}
    (a : OffsetPlot e) (b : OffsetPlot d) {n : (e l).val ≠ 0} {w : (e r).val ≠ 0}
    {n' : (d l).val ≠ 0} {w' : (d r).val ≠ 0}
    (u : Ratio W F c (sweep T.labels h m a n w))
    (i : ∀ x, e x = d x) :
    Ratio W F c (sweep T.labels h m b n' w') := by
  cases funext i
  exact u

lemma ratio_change_path (m : Framing) {e d : Q → Offset}
    (a : OffsetPlot e) (b : OffsetPlot d)
    (n : (e l).val < 0) (w : 0 < (e r).val)
    (n' : (d l).val < 0) (w' : 0 < (d r).val)
    (start : Ratio W F c (sweep T.labels h m a n.ne w.ne')) :
    Ratio W F c (sweep T.labels h m b n'.ne w'.ne') := by
  have mv :=
    ratio_homotopy (W := W) (F := F) (c := c) (p := (0 : Topology.Prism.interval)) (q := 1) (l := l)
      (r := r) h (.const m)
    (interpolate_pp (t := Topology.Prism.left) (time_pp.reindex (Topology.Prism.fst _ Q))
      (a.reindex (Topology.Prism.snd _ Q)) (b.reindex (Topology.Prism.snd _ Q)))
    (fun z => (interpolate_neg z n n').ne)
    (fun z => (interpolate_pos z w w').ne')
  have step := mv (sweep_congr h m a _ start (fun _ => (interpolate_zero ..).symm))
  exact sweep_congr h m _ b step (fun _ => interpolate_one ..)

def base (z : Topology.Prism.interval) := interpolate z minus plus

lemma base_pp : OffsetPlot base :=
  interpolate_pp (t := fun z => z) time_pp (x := fun _ => minus) (y := fun _ => plus)
    (.const _) (.const _)

lemma base_neg : (base 0).val < 0 := by rw [base, interpolate_zero]; exact minus_neg

lemma base_pos : 0 < (base 1).val := by rw [base, interpolate_one]; exact plus_pos

lemma ratio_of_base (m : Framing) {e : Q → Offset}
    (a : OffsetPlot e) (n : (e l).val < 0) (w : 0 < (e r).val)
    (start : Ratio W F c (sweep T.labels h m base_pp base_neg.ne base_pos.ne')) :
    Ratio W F c (sweep T.labels h m a n.ne w.ne') := by
  apply (ratio_pull (P := Topology.Prism.interval.prod Q) (p := Topology.Prism.pair 0 l)
      (q := Topology.Prism.pair 1 r)
      (Topology.Prism.snd _ _) _).mp
  exact ratio_change_path (l := Topology.Prism.pair 0 l) (r := Topology.Prism.pair 1 r) h m
    (base_pp.reindex (Topology.Prism.fst _ Q)) (a.reindex (Topology.Prism.snd _ Q)) base_neg base_pos n w
    ((ratio_pull (p := Topology.Prism.pair 0 l) (q := Topology.Prism.pair 1 r) (Topology.Prism.fst _ Q)
      (sweep T.labels h m base_pp base_neg.ne base_pos.ne')).mpr start)

theorem reflection_ratio {z : Skein.WeightedTangle.CentralPotential A} (a : CrossingHypotheses T z)
    (W : CollisionTransport T) (F : ReflectionEquivalence T) :
    ReflectionScalar W F := by
  intro k h
  obtain ⟨c, n, g⟩ :=
    exists_ratio W F (sweep T.labels h standardFraming base_pp base_neg.ne base_pos.ne')
    ((a.bounds_standard h _ _ base_neg base_pos).2)
  refine ⟨c, n, ?_⟩
  intro m P e d p q lo hi
  exact T.laurent.arrow_injective _ _ (ratio_of_base h m d lo hi
    (ratio_change_parameters h a.mobility standardFraming m base_pp base_neg.ne base_pos.ne' g))

end Crossing

end

end OAI.Geometry.ExoticSphere
