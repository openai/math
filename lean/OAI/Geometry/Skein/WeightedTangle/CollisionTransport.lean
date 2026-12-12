import OAI.Geometry.Skein.WeightedTangle.CentralPotential

/-!
Transport allowing collisions restricts to regular paths and carries localized arrows compatibly
with the twist.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.lazyProjDelta false

variable {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
  {t : WeightedTangle.Site N} {P : Topology.Prism} {p q : P}

namespace Arrow

variable {X : Labels} {C : Interpretation X}

/-- Homogeneous, horizontal degree zero. -/
def HorizontalDegreeZero (u : Arrow C s) : Prop := ∃ d : Degree, d.1 = 0 ∧ u.grade d

lemma HorizontalDegreeZero.mul {u v : Arrow C s} (hu : u.HorizontalDegreeZero)
    (hv : v.HorizontalDegreeZero) :
    (u * v).HorizontalDegreeZero :=
  let ⟨_, h, g⟩ := hu
  let ⟨_, k, f⟩ := hv
  ⟨_, by rw [Prod.fst_add, h, k, zero_add], grade_mul g f⟩

variable {g : Prop} {W : FunctorialAction C}

lemma horizontalDegreeZero_run (D : Transport W g) (x : ClosedPath X g (fun _ => s) p q) :
    (D.transportId x).HorizontalDegreeZero :=
  ⟨0, rfl, D.grade_transportId _⟩

lemma HorizontalDegreeZero.carry {u : Arrow C t} (hu : u.HorizontalDegreeZero)
    (D : Transport W g) (m : MovingContext X g (fun _ => t) (fun _ => s) p q) :
    (D.carry m u).HorizontalDegreeZero :=
  let ⟨_, h, k⟩ := hu
  ⟨_, h, D.grade_carry m k⟩

end Arrow

namespace ForgetfulLabels

variable {X Y : Labels} {s : P → WeightedTangle.Site M} {t : P → WeightedTangle.Site N}
  (k : ForgetfulLabels X Y)

def movingContext (m : MovingContext X True t s p q) :
    MovingContext Y True (fun i => (t i).forgetWeights) (fun i => (s i).forgetWeights) p q :=
  ⟨_, k.plot_term m.plot, (k.term _).disjointWeights, (k.term _).disjointWeights⟩

lemma movingContext_fill (m : MovingContext X True t s p q) (x : ClosedPath X True t p q) :
    (movingContext k m).fill (k.termMap.closedPath x) = k.termMap.closedPath (m.fill x) :=
  TermPath.ext (funext fun i => (fill k (m.atP i) (x.atP i)).symm)

end ForgetfulLabels

variable {A : OrdinaryTheory}

namespace TwistedTheory

variable (T : TwistedTheory A)

def reducedArrow (u : Arrow T.integral s) : Arrow A.interpretation s.forgetWeights :=
  T.reduction.mapArrow u

lemma reducedArrow_route {u : Arrow T.integral s} {x y} (h : u.Route x y) :
    (T.reducedArrow u).Route (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm y) :=
  h.mapArrow T.reduction

lemma reducedArrow_mul {u v : Arrow T.integral s} (e : u.src = v.tgt) :
    T.reducedArrow (u * v) = T.reducedArrow u * T.reducedArrow v :=
  T.reduction.mapArrow_mul u v e

lemma reducedArrow_run (x : ClosedPath T.labels True (fun _ => s) p q) :
    T.reducedArrow ((T.transport false).transportId x) = A.transport.transportId
      (T.forgetfulLabels.termMap.closedPath x) :=
  T.reductionMap.mapArrow_transportId x

lemma reducedArrow_carry (m : MovingContext T.labels True (fun _ => t) (fun _ => s) p q)
    (u : Arrow T.integral t) :
    T.reducedArrow ((T.transport false).carry m u) = A.transport.carry
      (T.forgetfulLabels.movingContext m) (T.reducedArrow u) :=
  T.reductionMap.mapArrow_carry m (T.forgetfulLabels.movingContext m) u rfl
    (ForgetfulLabels.movingContext_fill ..).symm

def localizedArrow (u : Arrow T.integral s) : Arrow T.laurent s :=
  T.localization.mapArrow u

lemma localizedArrow_route {u : Arrow T.integral s} {x y} (h : u.Route x y) :
    (T.localizedArrow u).Route x y :=
  h.mapArrow T.localization

lemma localizedArrow_mul {u v : Arrow T.integral s} (e : u.src = v.tgt) :
    T.localizedArrow (u * v) = T.localizedArrow u * T.localizedArrow v :=
  T.localization.mapArrow_mul u v e

lemma localizedArrow_run (x : ClosedPath T.labels True (fun _ => s) p q) :
    T.localizedArrow ((T.transport false).transportId x) = (T.transport true).transportId x :=
  T.localizationMap.mapArrow_transportId x

lemma localizedArrow_carry (m : MovingContext T.labels True (fun _ => t) (fun _ => s) p q)
    (u : Arrow T.integral t) :
    T.localizedArrow ((T.transport false).carry m u) = (T.transport true).carry m
      (T.localizedArrow u) :=
  T.localizationMap.mapArrow_carry m m u rfl rfl

def NoNegativeDegrees (x y : ClosedTerm T.labels True s) : Prop :=
  ∀ d : Degree, d.1 < 0 → T.vanishes x y d

namespace NoNegativeDegrees
variable {T} {x y : ClosedTerm T.labels True s}

lemma lift (h : T.NoNegativeDegrees x y) {u : Arrow A.interpretation s.forgetWeights}
    (e : u.Route (T.forgetfulLabels.closedTerm x) (T.forgetfulLabels.closedTerm y))
    (g : u.HorizontalDegreeZero) :
    ∃ v : Arrow T.integral s, v.Route x y ∧ v.HorizontalDegreeZero ∧ T.reducedArrow v = u := by
  obtain ⟨f, rfl⟩ := e.write
  obtain ⟨d, dz, g⟩ := g
  obtain ⟨v, k, eq⟩ := T.liftingAxioms.lift (x := x) (y := y) (d := d) (by
    intro n hn; apply h; change d.1 + 1 + 2*n < 0; omega) f g
  exact ⟨T.integral.arrow x y v, ⟨rfl, rfl⟩, ⟨d, dz, k⟩, congrArg (A.interpretation.arrow _ _) eq⟩

lemma vanish (h : T.NoNegativeDegrees x y) {d : Degree} (z : d.1 = 0)
    {f : T.integral.homology x y} (g : Morita.Homogeneous d f) (e : T.reduceHom f = 0) :
    f = 0 :=
  T.liftingAxioms.detect (by intro n hn; apply h; change d.1 + 2*n < 0; omega) f g e

private lemma splitGr {C : Cochain} {u : Morita.Cohomology C} {d e : Degree}
    (ne : d ≠ e) (f : Morita.Homogeneous d u) (g : Morita.Homogeneous e u) : u = 0 := by
  rw [← C.coh.cx.mem_component.mp f, ← C.coh.cx.mem_component.mp g]
  exact C.coh.cx.proj_orthogonal _ _ _ ne

lemma reflect (h : T.NoNegativeDegrees x y) {u v : Arrow T.integral s}
    (eu : u.Route x y) (ev : v.Route x y)
    (gu : u.HorizontalDegreeZero) (gv : v.HorizontalDegreeZero)
    (eq : T.reducedArrow u = T.reducedArrow v) : u = v := by
  obtain ⟨f, rfl⟩ := eu.write
  obtain ⟨k, rfl⟩ := ev.write
  obtain ⟨d, dz, g⟩ := gu
  obtain ⟨e, ez, g'⟩ := gv
  change Morita.Homogeneous d f at g
  change Morita.Homogeneous e k at g'
  have w : T.reduceHom f = T.reduceHom k := A.interpretation.arrow_injective _ _ eq
  apply congrArg
  rcases eq_or_ne d e with rfl | ne
  · exact sub_eq_zero.mp (h.vanish dz (g.sub g') (by rw [map_sub, w, sub_self]))
  have z := splitGr ne (T.reduceHom.map_degree g) (w.symm ▸ T.reduceHom.map_degree g')
  exact (h.vanish dz g z).trans (h.vanish ez g' (w.symm.trans z)).symm

end NoNegativeDegrees

end TwistedTheory

namespace CollisionTransport

variable {T : TwistedTheory A} (W : CollisionTransport T)

lemma transportId_loosen (x : ClosedPath T.labels True (fun _ => s) p q) :
    W.transportId x.loosen = (T.transport true).transportId x := by
  rw [← W.regular_eq]
  rfl

lemma carry_loosen (m : MovingContext T.labels True (fun _ => t) (fun _ => s) p q)
    (u : Arrow T.laurent t) :
    W.carry m.loosen u = (T.transport true).carry m u := by
  rw [← W.regular_eq]
  rfl

lemma transportId_localizedArrow (x : ClosedPath T.labels True (fun _ => s) p q) :
    W.transportId x.loosen = T.localizedArrow ((T.transport false).transportId x) := by
  rw [transportId_loosen, T.localizedArrow_run]

lemma carry_localizedArrow (m : MovingContext T.labels True (fun _ => t) (fun _ => s) p q)
    (u : Arrow T.integral t) :
    W.carry m.loosen (T.localizedArrow u) = T.localizedArrow ((T.transport false).carry m u) := by
  rw [carry_loosen, T.localizedArrow_carry]

end CollisionTransport

end

end OAI.Geometry.Skein.WeightedTangle
