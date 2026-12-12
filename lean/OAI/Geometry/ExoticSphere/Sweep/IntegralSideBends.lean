import OAI.Geometry.Skein.WeightedTangle.CollisionTransport
import OAI.Geometry.Skein.WeightedTangle.CrossingArrows

/-!
Track the power needed to clear a pole and the resulting reduced value as successive motions of a
bend are composed.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace SideBends
set_option backward.isDefEq.lazyProjDelta false

variable {O : OrdinaryTheory} {T : TwistedTheory O}
variable {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
  {t : WeightedTangle.Site N}
variable {P : Topology.Prism} {p q : P}

section billing

def weightPower (T : TwistedTheory O) (x : ClosedTerm T.labels True s) (n : ℤ) :
    Arrow T.laurent s :=
  T.laurent.arrow x x (T.laurentPower x n)

lemma weightPower_zero (T : TwistedTheory O) (x : ClosedTerm T.labels True s) :
    weightPower T x 0 = T.laurent.idArrow x := by rw [weightPower,T.laurentPower_zero]

lemma weightPower_add (T : TwistedTheory O) (x : ClosedTerm T.labels True s) (n m : ℤ) :
    weightPower T x n * weightPower T x m = weightPower T x (n+m) := by
  rw [weightPower, weightPower, ← Interpretation.arrow_mul, T.laurentPower_add]; rfl

lemma weightPower_left (T : TwistedTheory O) (u : Arrow T.laurent s) (n : ℤ) :
    weightPower T u.tgt n * u = u * weightPower T u.src n := by
  change _ * T.laurent.arrow _ _ u.val = T.laurent.arrow _ _ u.val * _
  rw [weightPower, weightPower, ← Interpretation.arrow_mul, ← Interpretation.arrow_mul,
      T.laurentPower_comm]

lemma draw_weightPower (T : TwistedTheory O) (a : Context T.labels True s t)
    (x : ClosedTerm T.labels True s) (n : ℤ) :
    (T.action true).applyContext a (weightPower T x n) = weightPower T (a.fill x) n :=
  congrArg (T.laurent.arrow _ _) (T.act_inversePower true ..)

def ClearsPole (T : TwistedTheory O) (n : ℤ) (u : Arrow T.laurent s)
    (v : Arrow O.interpretation s.forgetWeights) :
    Prop :=
  ∃ b : Arrow T.integral s, u = weightPower T b.tgt n * T.localizedArrow b ∧ v = T.reducedArrow b

namespace ClearsPole
variable {u u' : Arrow T.laurent s} {v v' : Arrow O.interpretation s.forgetWeights} {n n' : ℤ}

lemma of_clears {x y : ClosedTerm T.labels True s}
    {f : T.laurent.homology x y} {g : T.integral.homology x y} (h : T.Clears n f g) :
    ClearsPole T n (T.laurent.arrow _ _ f) (O.interpretation.arrow _ _ (T.reduceHom g)) :=
  ⟨T.integral.arrow x y g, by cases h; exact Interpretation.arrow_mul .., rfl⟩

lemma unzip {x y : ClosedTerm T.labels True s}
    {f : T.laurent.homology x y} (h : ClearsPole T n (T.laurent.arrow _ _ f) v) :
    ∃ g : T.integral.homology x y, T.Clears n f g ∧ v = O.interpretation.arrow _ _
      (T.reduceHom g) := by
  obtain ⟨b, e, rfl⟩ := h
  have br : b.Route x y :=
    ⟨congrArg Arrow.src e.symm, congrArg Arrow.tgt e.symm⟩
  obtain ⟨g, rfl⟩ := br.write
  exact ⟨g, T.laurent.arrow_injective x y (e.trans (Interpretation.arrow_mul ..).symm), rfl⟩

lemma bound_and_coeff {G : BareTheory} {R : DenseEmbedding G O} {a : WeightedTangle.Boundary M}
    {x y : DecoratedTangle a}
    {f : T.laurentHom x y} {v}
    (h : ClearsPole T n (T.arrow x y f) v)
    (H : LaurentExpansion R T) :
    (H.expand f).Bound n ∧ R.mapArrow (H.expand f n) = v := by
  obtain ⟨g, e, rfl⟩ := h.unzip
  exact H.clears e

lemma reduced (h : ClearsPole T n u v) :
    v.Route (T.forgetfulLabels.closedTerm u.src) (T.forgetfulLabels.closedTerm u.tgt) := by
  obtain ⟨b, rfl, rfl⟩ := h
  exact (T.reducedArrow b).route

lemma localize (T : TwistedTheory O) (b : Arrow T.integral s) :
    ClearsPole T 0 (T.localizedArrow b) (T.reducedArrow b) :=
  ⟨b, by rw [weightPower_zero]; exact (Interpretation.idArrow_mul ..).symm, rfl⟩

lemma mul (h : ClearsPole T n u v) (h' : ClearsPole T n' u' v') (e : u.src = u'.tgt) :
    ClearsPole T (n+n') (u*u') (v*v') := by
  obtain ⟨b, rfl, rfl⟩ := h
  obtain ⟨b', rfl, rfl⟩ := h'
  change b.src = b'.tgt at e
  refine ⟨b*b', ?_, (T.reducedArrow_mul e).symm⟩
  rw [T.localizedArrow_mul e, mul_assoc, ← mul_assoc (T.localizedArrow b)]
  erw [← e, ← weightPower_left T (T.localizedArrow b), mul_assoc _ (T.localizedArrow b),
    ← mul_assoc, weightPower_add T]
  rfl

lemma draw (h : ClearsPole T n u v) (a : Context T.labels True s t) :
    ClearsPole T n ((T.action true).applyContext a u)
      (O.action.applyContext (T.forgetfulLabels.term a) v) := by
  obtain ⟨b, rfl, rfl⟩ := h
  refine ⟨(T.action false).applyContext a b, ?_, (T.reductionMap.action a b).symm⟩
  rw [(T.action true).applyContext_mul _ _ _ rfl, draw_weightPower]
  exact congrArg _ (T.localizationMap.action a b).symm

lemma regular (W : CollisionTransport T) (x : ClosedPath T.labels True (fun _ => s) p q) :
    ClearsPole T 0 (W.transportId x.loosen)
      (O.transport.transportId (T.forgetfulLabels.termMap.closedPath x)) := by
  rw [W.transportId_localizedArrow, ← T.reducedArrow_run]
  exact localize ..

lemma carry (h : ClearsPole T n u v) (W : CollisionTransport T)
    (m : MovingContext T.labels True (fun _ => s) (fun _ => t) p q) :
    ClearsPole T n (W.carry m.loosen u)
      (O.transport.carry (ForgetfulLabels.movingContext T.forgetfulLabels m) v) := by
  obtain ⟨b, rfl, rfl⟩ := h
  refine ⟨(T.transport false).carry m b, ?_, (T.reducedArrow_carry ..).symm⟩
  rw [W.carry_mul' _ _ _ rfl, draw_weightPower, W.carry_localizedArrow]
  rfl

end ClearsPole
end billing

section fairness

variable (W : CollisionTransport T) (F : ReflectionEquivalence T)

lemma over_point (x : ClosedTerm T.labels True s) :
    F.over (T.laurent.idArrow x) = T.laurent.idArrow (F.minus.closedTerm x) :=
  congrArg (T.laurent.arrow _ _) (F.one _)

lemma over_mul {u v : Arrow T.laurent s} (e : u.src = v.tgt)
    (a : u.grade 0) (b : v.grade 0) :
    F.over (u * v) = F.over v * F.over u := by
  obtain ⟨y, z, u⟩ := u
  obtain ⟨x, _, v⟩ := v
  cases e
  change F.over (T.laurent.arrow y z u * T.laurent.arrow x y v) =
    T.laurent.arrow _ _ (F.map v) * T.laurent.arrow _ _ (F.map u)
  rw [← Interpretation.arrow_mul, ← Interpretation.arrow_mul]
  apply congrArg (T.laurent.arrow _ _)
  exact (F.mul (u := u) (v := v) a b).trans (by rw [koszulSign_zero, one_smul])

abbrev reversePath (x : ClosedPath T.labels False (fun _ => s) p q) :
    ClosedPath T.labels False (fun _ => s.minus) q p :=
  ((F.minus.termMap False).closedPath x).symm

/-- Projective reflection symmetry. -/
def MirrorCompatible (x : ClosedPath T.labels False (fun _ => s) p q) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ F.over (W.transportId x) = c • W.transportId (reversePath F x)

lemma reversePath_reg (x : ClosedPath T.labels True (fun _ => s) p q) :
    reversePath F x.loosen = (((F.minus.termMap True).closedPath x).symm).loosen :=
  rfl

lemma reg_over (x : ClosedPath T.labels True (fun _ => s) p q) :
    F.over (W.transportId x.loosen) = W.transportId (reversePath F x.loosen) := by
  rw [reversePath_reg, CollisionTransport.transportId_loosen, CollisionTransport.transportId_loosen]
  exact congrArg (T.laurent.arrow _ _) (F.transportArrow x)

namespace MirrorCompatible

lemma regular (x : ClosedPath T.labels True (fun _ => s) p q) :
    MirrorCompatible W F x.loosen :=
  ⟨1, one_ne_zero, (reg_over W F x).trans (Arrow.one_action _).symm⟩

variable {W F} {x : ClosedPath T.labels False (fun _ => s) p q}

lemma symm (h : MirrorCompatible W F x) : MirrorCompatible W F x.symm := by
  obtain ⟨c, hc, h⟩ := h
  have e :
      F.over (W.transportId x.symm) * W.transportId (reversePath F x) = c⁻¹ • T.laurent.idArrow
        (F.minus.closedTerm x.hi) := by
    conv => lhs; rhs; rw [← Arrow.one_action (W.transportId (reversePath F x)), ← inv_mul_cancel₀ hc, Arrow.action_mul, ← h]
    rw [Arrow.smul_right, ← over_mul _ (u := W.transportId x) (v := W.transportId x.symm) rfl
        (W.grade_transportId _) (W.grade_transportId _), W.transportId_cancel', over_point]
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  have t := congrArg (· * W.transportId (reversePath F x).symm) e
  rw [mul_assoc, W.transportId_cancel', Arrow.smul_left] at t
  calc
    _ = _ := (Interpretation.mul_idArrow _).symm
    _ = _ := t
    _ = _ := congrArg (fun a => c⁻¹ • a) (Interpretation.idArrow_mul _)

lemma comp {P' : Topology.Prism} {p' q' : P'} {P'' : Topology.Prism} {p'' q'' : P''}
    {y : ClosedPath T.labels False (fun _ => s) p' q'} {z : ClosedPath T.labels False
        (fun _ => s) p'' q''}
    (hx : MirrorCompatible W F x) (hy : MirrorCompatible W F y)
    (seam : y.lo = x.hi)
    (d : W.transportId z = W.transportId y * W.transportId x)
    (d' : W.transportId (reversePath F z) = W.transportId (reversePath F x) *
        W.transportId (reversePath F y)) :
    MirrorCompatible W F z := by
  obtain ⟨c, hc, e⟩ := hx
  obtain ⟨b, hb, f⟩ := hy
  exact ⟨c*b, mul_ne_zero hc hb, by
    rw [d, over_mul _ (show (W.transportId y).src = (W.transportId x).tgt from seam)
      (W.grade_transportId _) (W.grade_transportId _), e, f, Arrow.smul_left, Arrow.smul_right,
      d', Arrow.action_mul]⟩

end MirrorCompatible

private lemma minus_smoothFamily {a : P → Context T.labels True s t} (h : TermPlot a) :
    TermPlot (fun p => F.minus.term (a p)) := by
  obtain ⟨y, k, b⟩ := F.minus.at_plot h _ (fun _ _ => rfl)
  have e : y = fun p => F.minus.term (a p) :=
    funext fun p => Term.ext (b p).1 (b p).2.1 (fun i => InputPlacement.same ((b p).2.2 i))
  rwa [← e]

variable (m : MovingContext T.labels True (fun _ => s) (fun _ => t) p q)

private def minusOperationPath :
    MovingContext T.labels True (fun _ => s.minus) (fun _ => t.minus) q p :=
  ⟨_, minus_smoothFamily F m.plot, (F.minus.term _).disjointWeights,
      (F.minus.term _).disjointWeights⟩

private lemma reversePath_fill (x : ClosedPath T.labels False (fun _ => s) p q) :
    reversePath F (MovingContext.fill m.loosen x) =
      MovingContext.fill (minusOperationPath F m).loosen (reversePath F x) :=
  TermPath.ext (funext fun _ => OppositeLabels.fill ..)

lemma MirrorCompatible.fill {W F} {x : ClosedPath T.labels False (fun _ => s) p q}
    (h : MirrorCompatible W F x) (m : MovingContext T.labels True (fun _ => s) (fun _ => t) p q) :
    MirrorCompatible W F (MovingContext.fill m.loosen x) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  have z : F.over (W.transportId (MovingContext.fill m.loosen (TermPath.const p q x.hi))) =
      W.transportId (MovingContext.fill (minusOperationPath F m).loosen (TermPath.const q p (F.minus.closedTerm x.hi))) := by
    have g := reg_over W F (m.fill (TermPath.const p q x.hi))
    exact g.trans (congrArg W.transportId (reversePath_fill F m (TermPath.const p q x.hi)))
  rw [reversePath_fill, ← W.carry_transportId, ← W.carry_transportId]
  rw [W.carry_eq m.loosen, W.carry_eq']
  erw [over_mul _ (u := W.transportId (MovingContext.fill m.loosen (TermPath.const p q x.hi)))
    (v := (T.action true).applyContext m.lo (W.transportId x)) rfl (W.grade_transportId _) ((T.action true).grade_applyContext _ (W.grade_transportId _))]
  rw [F.action, z, h, ContextAction.applyContext_smul, Arrow.smul_left]
  rfl

end fairness

open _root_.CategoryTheory

structure ReducedTransport (W : CollisionTransport T) (F : ReflectionEquivalence T)
    (x : ClosedPath T.labels False (fun _ => s) p q) (n : ℤ)
      (u : Arrow O.interpretation s.forgetWeights) : Prop where
  mirrorCompatible : MirrorCompatible W F x
  clearsPole : ClearsPole T n (W.transportId x) u

namespace ReducedTransport

lemma regular (W : CollisionTransport T) (F : ReflectionEquivalence T)
    (x : ClosedPath T.labels True (fun _ => s) p q) :
    ReducedTransport W F x.loosen 0 (O.transport.transportId
        (T.forgetfulLabels.termMap.closedPath x)) :=
  ⟨.regular .., .regular ..⟩

variable {W : CollisionTransport T} {F : ReflectionEquivalence T} {n : ℤ}
  {u : Arrow O.interpretation s.forgetWeights}

lemma fill {x : ClosedPath T.labels False (fun _ => s) p q}
    (h : ReducedTransport W F x n u) (m : MovingContext T.labels True (fun _ => s)
        (fun _ => t) p q) :
    ReducedTransport W F (MovingContext.fill m.loosen x) n (O.transport.carry
        (ForgetfulLabels.movingContext T.forgetfulLabels m) u) :=
  ⟨h.mirrorCompatible.fill m, W.carry_transportId m.loosen x ▸ h.clearsPole.carry W m⟩

lemma pull {Q : Topology.Prism} (j : P ⟶ Q)
    (x : ClosedPath T.labels False (fun _ => s) (j p) (j q)) :
    ReducedTransport W F (x.pull j) n u ↔ ReducedTransport W F x n u := by
  have fx : MirrorCompatible W F (x.pull j) ↔ MirrorCompatible W F x := by
    unfold MirrorCompatible
    rw [W.transportId_pull]
    erw [W.transportId_pull j (l := q) (r := p) (reversePath F x)]
  constructor
  · rintro ⟨e, b⟩; rw [W.transportId_pull] at b; exact ⟨fx.mp e, b⟩
  · rintro ⟨e, b⟩; exact ⟨fx.mpr e, by rw [W.transportId_pull]; exact b⟩

lemma via (x : ClosedPath T.labels False (fun _ => s) p q) (r : P)
    (h : DisjointWeights (x.atP r).profile)
    {n' u'}
    (ha : ReducedTransport W F (x.front r h) n u) (hb : ReducedTransport W F (x.back r h) n' u') :
    ReducedTransport W F x (n'+n) (u'*u) :=
  ⟨ha.mirrorCompatible.comp hb.mirrorCompatible rfl (W.transportId_split ..)
      (W.transportId_split (reversePath F x) r h), by
    rw [W.transportId_split x r h]; exact hb.clearsPole.mul ha.clearsPole rfl⟩

private abbrev I := Topology.Prism.interval

lemma triangle
    {a b : ClosedPath T.labels False (fun _ => s) (0 : I) 1}
    (x : ClosedPath T.labels False (fun _ => s) (0 : I) 1)
    {n' u'}
    (ha : ReducedTransport W F a n u) (hb : ReducedTransport W F b n' u')
    {f : (I.prod I) → ClosedTerm T.labels False s} (pp : TermPlot f)
    (fst : ∀ t, f (Topology.Prism.pair t 0) = a.atP t)
    (snd : ∀ t, f (Topology.Prism.pair 1 t) = b.atP t)
    (diag : ∀ t, f (Topology.Prism.pair t t) = x.atP t) :
    ReducedTransport W F x (n'+n) (u'*u) := by
  let y :
      ClosedPath T.labels False (fun _ => s) (Topology.Prism.pair (0 : I) (0 : I))
        (Topology.Prism.pair 1 1) :=
    ⟨f, pp, (diag 0).symm ▸ x.start, (diag 1).symm ▸ x.finish⟩
  have mid : DisjointWeights (y.atP (Topology.Prism.pair 1 0)).profile :=
    show DisjointWeights (f _).profile from (fst 1).symm ▸ a.finish
  let j := Topology.Prism.liftProd (𝟙 I) (𝟙 I)
  have e : y.pull j = x := TermPath.ext (funext diag)
  rw [← e]
  apply (pull j y).mpr
  apply via y _ mid
  · apply (pull (Topology.Prism.onLeft I (0 : I)) (p := 0) (q := 1) (y.front _ mid)).mp
    convert! ha using 1
    exact TermPath.ext (funext fst)
  · apply (pull (Topology.Prism.onRight (1 : I) I) (p := 0) (q := 1) (y.back _ mid)).mp
    convert! hb using 1
    exact TermPath.ext (funext snd)

end ReducedTransport

namespace crossing

open Skein.WeightedTangle.Crossing

variable {W : CollisionTransport T} {F : ReflectionEquivalence T}
variable {k : Bool → ℝ} (h : k false ≠ k true) (m : Framing)
  {e : P → Offset} (he : OffsetPlot e)

lemma mirrorCompatible (g : ReflectionScalar W F)
    (np : (e p).val < 0) (nq : 0 < (e q).val) :
    MirrorCompatible W F (sweep T.labels h m he np.ne nq.ne') := by
  obtain ⟨c, hc, v⟩ := g h
  exact ⟨c, hc, congrArg (T.laurent.arrow _ _) (v m he np nq)⟩

lemma clearsPole (W : CollisionTransport T) {x : ClosedPath T.labels False (fun _ => s) p q} {n}
    (g : T.ExactPole x.lo x.hi n) :
    ∃ u, ClearsPole T n (W.transportId x) u ∧ u.grade (Algebra.LaurentSeriesAtInfinity.degreeShift
        n) ∧ u.val ≠ 0 := by
  obtain ⟨v, c, d, z⟩ := g _ (W.grade_transportId x) ⟨_, W.transportArrow_inverts x⟩
  exact ⟨_, ClearsPole.of_clears c, T.reduceHom.map_degree d, z⟩

lemma positive (g : CrossingPoleOrders T) (w : ReflectionScalar W F)
    (np : (e p).val < 0) (nq : 0 < (e q).val) :
    ∃ u, ReducedTransport W F (sweep T.labels h m he np.ne nq.ne') 0 u ∧
      u.grade (Algebra.LaurentSeriesAtInfinity.degreeShift 0) ∧ u.val ≠ 0 := by
  obtain ⟨u, c, d, z⟩ :=
    clearsPole W (x := sweep T.labels h m he np.ne nq.ne') (g _ h m _ _ np nq).1
  exact ⟨_, ⟨mirrorCompatible _ _ _ w np nq, c⟩, d, z⟩

lemma negative (g : CrossingPoleOrders T) (w : ReflectionScalar W F)
    (np : 0 < (e p).val) (nq : (e q).val < 0) :
    ∃ u, ReducedTransport W F (sweep T.labels h m he np.ne' nq.ne) 1 u ∧
      u.grade (Algebra.LaurentSeriesAtInfinity.degreeShift 1) ∧ u.val ≠ 0 := by
  obtain ⟨u, c, d, z⟩ :=
    clearsPole W (x := sweep T.labels h m he np.ne' nq.ne) (g _ h m _ _ nq np).2
  exact ⟨_, ⟨(mirrorCompatible h m he w nq np).symm, c⟩, d, z⟩

end crossing
end SideBends
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
