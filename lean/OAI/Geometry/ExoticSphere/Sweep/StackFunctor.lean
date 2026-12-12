import OAI.Geometry.ExoticSphere.Sweep.StackDuality

/-!
A map of chambers induces a functor on stacked wires. Describe how this functor transports the cup
and cap identities.
-/

/-! ## Functoriality of stack categories -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Sweep.Stack

open Manifold.Gluing Set Function Skein.FramedFamily Skein.PhasedTangle
open Skein.WeightedTangle hiding Interpretation TermPath
open Skein.CylinderReparam (Intervals Interval OrderedPair)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X]
variable {C : Skein.WeightedTangle.Interpretation X} {W : FunctorialAction C} (D : Transport W True)
variable {a b c d : Word X U} {x y z : Stack.Term X U}

variable {Y : Labels} {E : Skein.WeightedTangle.Interpretation Y} {V : FunctorialAction E} (D' : Transport V True)
variable {a' b' c' : Word Y U}

abbrev StackWindows (U : Manifold.Collars.OrientedManifold 2) (I : Type) :=
  DisjointWindows (fun _ : I => U.cylinder) U.cylinder

structure StackMap (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X]
    (D : Transport W True) (D' : Transport V True) where
  mapTerm : Stack.Term X U → Stack.Term Y U
  onHom {x y : Stack.Term X U} : Morita.CohomologyMap (C.complex x y) (E.complex (mapTerm x) (mapTerm y))
  mapStroke : StripStroke C U → StripStroke E U
  line {x y : Stack.Term X U} (f : C.homology x y) :
    mapStroke (C.arrow x y f) = E.arrow _ _ (onHom f)
  comp {x y z : Stack.Term X U} (f : C.homology y z) (g : C.homology x y) :
    onHom (f ⋄ g) = onHom f ⋄ onHom g
  stripPath (a : StripPath X U) (b : StripPath Y U)
    (h : ∀ p, mapTerm (a.atP p) = b.atP p) :
    mapStroke (D.transportId a) = D'.transportId b
  draw (A : VacuumStripPair U) (x : Stack.Term X U) (u : StripStroke C U) :
    mapStroke (W.applyContext (A.right x) u) = V.applyContext (A.right (mapTerm x)) (mapStroke u)
  disjointWindows {I : Type} [Finite I] (R : StackWindows U I) (x : I → Stack.Term X U) :
    mapTerm ((R.term X True).plug x) = (R.term Y True).plug (fun i => mapTerm (x i))

namespace StackMap
variable {D D'} (P : StackMap U D D')

def MapsWord (a : Word X U) (a' : Word Y U) : Prop :=
  a'.items = a.items.map P.mapTerm

lemma singletonMapsWord (x : Stack.Term X U) :
    P.MapsWord (singleton x) (singleton (P.mapTerm x)) := rfl

lemma nilMapsWord : P.MapsWord nil nil := rfl

variable {P}

lemma MapsWord.mul (p : P.MapsWord a a') (q : P.MapsWord b b') :
    P.MapsWord (a ◆ b) (a' ◆ b') := by
  unfold MapsWord at *
  rw [DifferenceList.mul_items, DifferenceList.mul_items, List.map_append, p, q]

def MapsWord.layout (p : P.MapsWord a a') (s : Layout a) : Layout a' where
  intervals := s.intervals
  size := by rw [s.size,p,List.length_map]
  space := s.space

lemma MapsWord.evaluate_mapLayout (p : P.MapsWord a a') (s : Layout a) :
    (p.layout s).evaluate = P.mapTerm s.evaluate := by
  have e : P.mapTerm s.evaluate = s.evaluateWith P.mapTerm :=
    P.disjointWindows (s.disjointWindows U) (fun i => a.items.get i)
  rw [e]
  apply markedWire_ext
  rw [Layout.markedWire_evaluate, Layout.markedWire_evaluateWith, p]
  rfl

def MapsWord.realization (p : P.MapsWord a a') (s : Realization a x) :
    Realization a' (P.mapTerm x) :=
  ⟨_, (p.evaluate_mapLayout s.layout).trans (congrArg P.mapTerm s.equation)⟩

lemma MapsWord.path (p : P.MapsWord a a') (s t : Layout a) :
    P.mapStroke (layoutTransport D s t) = layoutTransport D' (p.layout s) (p.layout t) :=
  P.stripPath _ _ fun r => (p.evaluate_mapLayout (s.slide t r)).symm

lemma MapsWord.compareLayouts_map (p : P.MapsWord a a') (s : Realization a x)
    (t : Realization a y) :
    P.onHom (compareLayouts D s t) = compareLayouts D' (p.realization s) (p.realization t) :=
  E.arrow_injective _ _ (by rw [← P.line, line_compareLayouts, line_compareLayouts, p.path]; rfl)

private lemma slide {x' y'} (s : Realization a x) (t : Realization b y)
    (s' : Realization a x') (t' : Realization b y') (f : Stack.Hom D a b) :
    coordinate D s' t' f = compareLayouts D t t' ⋄ coordinate D s t f ⋄ compareLayouts D s' s := by
  rw [← coordinate_identity, ← coordinate_identity, ← coordinate_comp, ← coordinate_comp,
      identity_comp, comp_identity]

variable (P)

def mapHom (p : P.MapsWord a a') (q : P.MapsWord b b') :
    Morita.CohomologyMap (homComplex D a b) (homComplex D' a' b') :=
  (ofCoordinate D' (p.realization (chosenLayout a)) (q.realization (chosenLayout b))).comp
    (P.onHom.comp (coordinate D (chosenLayout a) (chosenLayout b)))

lemma cast_chosenLayout (p : P.MapsWord a a') (q : P.MapsWord b b') (f : Stack.Hom D a b) :
    coordinate D' (p.realization (chosenLayout a)) (q.realization (chosenLayout b))
      (P.mapHom p q f) =
      P.onHom (coordinate D (chosenLayout a) (chosenLayout b) f) :=
  coordinate_ofCoordinate D' _ _ (P.onHom (coordinate D (chosenLayout a) (chosenLayout b) f))

lemma cast_coordinate (p : P.MapsWord a a') (q : P.MapsWord b b') (s : Realization a x)
    (t : Realization b y)
    (f : Stack.Hom D a b) :
    coordinate D' (p.realization s) (q.realization t) (P.mapHom p q f) =
      P.onHom (coordinate D s t f) := by
  rw [slide (p.realization (chosenLayout a)) (q.realization (chosenLayout b)),
    slide (chosenLayout a) (chosenLayout b) s t, P.comp, P.comp, p.compareLayouts_map, q.compareLayouts_map, cast_chosenLayout]

lemma cast_realizeHom (p : P.MapsWord a a') (q : P.MapsWord b b') (s : Layout a) (t : Layout b)
    (f : Stack.Hom D a b) :
    realizeHom (p.layout s) (q.layout t) (P.mapHom p q f) = P.mapStroke (realizeHom s t f) :=
  (realizeHom_eq (p.realization s.realization) (q.realization t.realization) _).trans
    (by rw [cast_coordinate, ← P.line]; rfl)

lemma cast_identity (p : P.MapsWord a a') :
    P.mapHom p p (identity D a) = identity D' a' :=
  realizeHom_inj (p.layout (Layout.center a)) (p.layout (Layout.center a))
    (by rw [cast_realizeHom, realizeHom_identity, realizeHom_identity, p.path])

lemma cast_comp (p : P.MapsWord a a') (q : P.MapsWord b b') (r : P.MapsWord c c')
    (f : Stack.Hom D b c) (g : Stack.Hom D a b) :
    P.mapHom p r (f ⋇ g) = P.mapHom q r f ⋇ P.mapHom p q g :=
  (coordinate_bij D' (p.realization (chosenLayout a)) (r.realization (chosenLayout c))).1 (by
    rw [cast_chosenLayout, coordinate_comp _ (chosenLayout b), P.comp, coordinate_comp _ (q.realization (chosenLayout b)), cast_chosenLayout, cast_chosenLayout])

lemma stack (p : P.MapsWord a a') (q : P.MapsWord b b') (s : Layout a) (t : Layout b)
    (i : Skein.CylinderReparam.OrderedPair) :
    (p.mul q).layout (s.stack t i) = (p.layout s).stack (q.layout t) i := rfl

lemma draw_left (A : VacuumStripPair U) (x : Stack.Term X U) (u : StripStroke C U) :
    P.mapStroke (W.applyContext (A.left x) u) = V.applyContext (A.left (P.mapTerm x))
      (P.mapStroke u) :=
  P.draw A.commutesUpTo x u

lemma cast_whiskerLeft (p : P.MapsWord a a') (q : P.MapsWord b b') (r : P.MapsWord c c')
    (f : Stack.Hom D b c) :
    P.mapHom (p.mul q) (p.mul r) (whiskerLeft a f) = whiskerLeft a' (P.mapHom q r f) :=
  realizeHom_inj ((p.mul q).layout ((Layout.center a).stack (Layout.center b) .half))
    ((p.mul r).layout ((Layout.center a).stack (Layout.center c) .half)) (by
      rw [cast_realizeHom, realizeHom_whiskerLeft, P.stack p q, P.stack p r, realizeHom_whiskerLeft, cast_realizeHom, P.draw, p.evaluate_mapLayout])

lemma cast_whiskerRight (p : P.MapsWord a a') (q : P.MapsWord b b') (r : P.MapsWord c c')
    (f : Stack.Hom D a b) :
    P.mapHom (p.mul r) (q.mul r) (whiskerRight c f) = whiskerRight c' (P.mapHom p q f) :=
  realizeHom_inj ((p.mul r).layout ((Layout.center a).stack (Layout.center c) .half))
    ((q.mul r).layout ((Layout.center b).stack (Layout.center c) .half)) (by
      rw [cast_realizeHom, realizeHom_whiskerRight, P.stack p r, P.stack q r, realizeHom_whiskerRight, cast_realizeHom, P.draw_left, r.evaluate_mapLayout])

abbrev mapCup (p : P.MapsWord a a') (q : P.MapsWord b b') (u : Cup D a b) : Cup D' a' b' :=
  P.mapHom P.nilMapsWord (p.mul q) u

abbrev mapCap (p : P.MapsWord a a') (q : P.MapsWord b b') (v : Cap D a b) : Cap D' a' b' :=
  P.mapHom (q.mul p) P.nilMapsWord v

lemma cast_leftZigzag (p : P.MapsWord a a') (q : P.MapsWord b b') (r : P.MapsWord c c')
    (u : Cup D a b) (v : Cap D c b) :
    P.mapHom r p (leftZigzag u v) = leftZigzag (P.mapCup p q u) (P.mapCap r q v) := by
  rw [leftZigzag, cast_comp _ _ (p.mul (q.mul r)),
    P.cast_whiskerLeft p (q.mul r) P.nilMapsWord v,
    P.cast_whiskerRight P.nilMapsWord (p.mul q) r u]
  rfl

lemma cast_rightZigzag (p : P.MapsWord a a') (q : P.MapsWord b b') (r : P.MapsWord c c')
    (u : Cup D a b) (v : Cap D a c) :
    P.mapHom r q (rightZigzag u v) = rightZigzag (P.mapCup p q u) (P.mapCap p r v) := by
  rw [rightZigzag, cast_comp _ _ (r.mul (p.mul q)),
    P.cast_whiskerRight (r.mul p) P.nilMapsWord q v,
    P.cast_whiskerLeft r P.nilMapsWord (p.mul q) u]
  rfl

lemma cap_preCap (p : P.MapsWord a a') (q : P.MapsWord b b') (r : P.MapsWord c c')
    (v : Cap D a b) (f : Stack.Hom D c b) :
    P.mapCap p r (preCap v f) = preCap (P.mapCap p q v) (P.mapHom r q f) := by
  rw [mapCap, preCap, cast_comp _ _ (q.mul p), P.cast_whiskerRight r q p]; rfl

lemma duality (p : P.MapsWord a a') (q : P.MapsWord b b') (h : Duality D a b) :
    Nonempty (Duality D' a' b') :=
  ⟨⟨P.mapCup p q h.coev, P.mapCap p q h.ev,
    (P.mapHom P.nilMapsWord (p.mul q)).map_degree h.coev_graded,
    (P.mapHom (q.mul p) P.nilMapsWord).map_degree h.ev_graded,
    by rw [← cast_leftZigzag,h.zig,cast_identity],
    by rw [← cast_rightZigzag,h.zag,cast_identity]⟩⟩

/-- Reflection criterion for duals. -/
lemma lift (p : P.MapsWord a a') (q : P.MapsWord b b')
    (i : Bijective (P.mapHom P.nilMapsWord (p.mul q)))
    (j : Bijective (P.mapHom (q.mul p) P.nilMapsWord))
    (l : Bijective (P.mapHom p p))
    (r : Bijective (P.mapHom q q))
    (h : Duality D' a' b') :
    Nonempty (Duality D a b) := by
  obtain ⟨u, eu⟩ := i.2 h.coev
  obtain ⟨v, ev⟩ := j.2 h.ev
  refine ⟨⟨u, v,
    (P.mapHom P.nilMapsWord (p.mul q)).reflects_degree i.1 (eu.symm ▸ h.coev_graded),
    (P.mapHom (q.mul p) P.nilMapsWord).reflects_degree j.1 (ev.symm ▸ h.ev_graded),
    l.1 ?_, r.1 ?_⟩⟩
  · rw [P.cast_leftZigzag p q p, cast_identity, mapCup, mapCap, eu, ev, h.zig]
  · rw [P.cast_rightZigzag p q q, cast_identity, mapCup, mapCap, eu, ev, h.zag]

lemma bij (p : P.MapsWord a a') (q : P.MapsWord b b')
    (s : Realization a x) (t : Realization b y)
    (h : Bijective (P.onHom (x := x) (y := y))) :
    Bijective (P.mapHom p q) := by
  rw [← Bijective.of_comp_iff' (coordinate_bij D' (p.realization s) (q.realization t)),
      comp_def, funext (P.cast_coordinate p q s t)]
  exact h.comp (coordinate_bij D s t)

def ReflectsIsos : Prop :=
  ∀ {x y : Stack.Term X U} (f : C.homology x y), Morita.Homogeneous 0 f → Morita.IsInvertible
    (P.onHom f) → Morita.IsInvertible f

lemma reflects_invertible (h : P.ReflectsIsos) (p : P.MapsWord a a') (q : P.MapsWord b b')
    {f : Stack.Hom D a b} (g : Morita.Homogeneous 0 f)
    (k : IsInvertible (P.mapHom p q f)) : IsInvertible f := by
  rw [isInvertible_coordinate (p.realization (chosenLayout a)) (q.realization (chosenLayout b)),
      cast_coordinate] at k
  exact (isInvertible_coordinate (chosenLayout a) (chosenLayout b) f).mpr
    (h _ ((coordinate D (chosenLayout a) (chosenLayout b)).map_degree g) k)

lemma normalizeDuality (h : P.ReflectsIsos) (p : P.MapsWord a a') (q : P.MapsWord b b')
    {u : Cup D a b} {v : Cap D a b}
    (gu : Morita.Homogeneous 0 u) (gv : Morita.Homogeneous 0 v)
    (zi : leftZigzag (P.mapCup p q u) (P.mapCap p q v) = identity D' a')
    (za : rightZigzag (P.mapCup p q u) (P.mapCap p q v) = identity D' b') :
    Nonempty (Duality D a b) := by
  apply Duality.normalizeDuality gu gv
  · apply P.reflects_invertible h p p (leftZigzag_graded gu gv)
    rw [P.cast_leftZigzag p q p, zi]
    exact ⟨identity D' a', identity_comp _, identity_comp _⟩
  · apply P.reflects_invertible h q q (rightZigzag_graded gu gv)
    rw [P.cast_rightZigzag p q q, za]
    exact ⟨identity D' b', identity_comp _, identity_comp _⟩

lemma liftsDuality (h : P.ReflectsIsos)
    (p : P.MapsWord a a') (q : P.MapsWord b b') (r : P.MapsWord c c')
    {d' : Word Y U} (w : Duality D' a' d')
    {u : Cup D a b} {v : Cap D a c}
    {e : Stack.Hom D' d' b'} {j : Stack.Hom D' c' d'}
    (gu : Morita.Homogeneous 0 u) (gv : Morita.Homogeneous 0 v)
    (ie : IsInvertible e)
    (gj : Morita.Homogeneous 0 j) (ij : IsInvertible j)
    (eu : P.mapCup p q u = postCup w.coev e)
    (ev : P.mapCap p r v = preCap w.ev j) :
    Nonempty (Duality D a b) := by
  have cyc : P.mapHom r q (rightZigzag u v) = e ⋇ j := by
    rw [P.cast_rightZigzag p q r, eu, ev, rightZigzag_postCup _ (preCap_graded w.ev_graded gj),
        rightZigzag_preCap w.coev_graded, w.zag, identity_comp]
  have grade := rightZigzag_graded gu gv
  have sh : IsInvertible (rightZigzag u v) := by
    apply P.reflects_invertible h r q grade
    rw [cyc]
    obtain ⟨E, l, l'⟩ := ie
    obtain ⟨J, m, m'⟩ := ij
    exact ⟨J ⋇ E, by rw [comp_assoc,← comp_assoc E,l,identity_comp,m],
      by rw [comp_assoc,← comp_assoc j,m',identity_comp,l']⟩
  obtain ⟨k, gk, _, win⟩ := sh.back grade
  have right : e ⋇ j ⋇ P.mapHom q r k = identity D' b' := by
    rw [← comp_assoc, ← cyc, ← cast_comp, win, cast_identity]
  have left : (j ⋇ P.mapHom q r k) ⋇ e = identity D' d' :=
    ie.postInj _ (by beta_reduce; rw [← comp_assoc, right, identity_comp, comp_identity])
  apply P.normalizeDuality h p q gu (preCap_graded gv gk)
  · rw [eu, P.cap_preCap p r q, ev, leftZigzag_postCup, ← preCap_comp, ← preCap_comp,
      ← comp_assoc, left, preCap_id, w.zig]
  · rw [← P.cast_rightZigzag p q q, rightZigzag_preCap gu, win, cast_identity]

end StackMap
end Sweep.Stack

end

end OAI.Geometry.ExoticSphere
