import OAI.Geometry.Skein.CylinderMovie.FrameMonodromy
import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation

/-!
Sequences of boundary marks give a composition law for represented movies. The law is compatible
with rescaling, tensor products and unit operations.
-/

/-! ## String calculus at exact seams in the vertical `CylinderAlgebra` -/

namespace OAI.Geometry.Skein.CupCap.CompositionCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderMovie CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}
  {p q r s : PhasedTangle.Boundary h Y.toOpenManifold}

structure MarkSequence (p q : PhasedTangle.Boundary h Y.toOpenManifold) where
  same : q.phases = p.phases
  prepend : RelativeMarks Y → RelativeMarks Y
  law (i) : prepend i = prepend [] ++ i
  possible : ∃ (x : DecoratedTangle (Boundary.mk p q same).signature) (t : Intervals), Realizes x (prepend []) t

abbrev MarkSequence.edge (a : MarkSequence p q) : Cylinder.Boundary h Y :=
  ⟨p, q, a.same⟩

abbrev MarkSequence.list (a : MarkSequence p q) : RelativeMarks Y := a.prepend []

structure Realization (a : MarkSequence p q) where
  val : DecoratedTangle (Boundary.mk p q a.same).signature
  intervals : Intervals
  realizes : Realizes val a.list intervals

def MarkSequence.realization (a : MarkSequence p q) : Realization a :=
  ⟨a.possible.choose, a.possible.choose_spec.choose, a.possible.choose_spec.choose_spec⟩

theorem Realization.eq {a : MarkSequence p q} {x y : Realization a}
    (h : x.intervals = y.intervals) :
    x = y := by
  obtain ⟨x, t, hx⟩ := x
  obtain ⟨y, u, hy⟩ := y
  cases h
  cases hx.unique hy
  rfl

def empty (p : PhasedTangle.Boundary h Y.toOpenManifold) : MarkSequence p p :=
  ⟨rfl, id, fun _ => rfl, _, _, Realizes.constantDecoration p⟩

def single (x : DecoratedTangle e.signature) : MarkSequence e.src e.tgt :=
  ⟨e.same, List.cons (defect x), fun _ => rfl, _, _, Realizes.singleton x⟩

def Realization.empty (p : PhasedTangle.Boundary h Y.toOpenManifold) : Realization (empty p) :=
  ⟨_, _, Realizes.constantDecoration p⟩

def Realization.single (x : DecoratedTangle e.signature) : Realization (single x) :=
  ⟨_, _, Realizes.singleton x⟩

variable [IntervalOperations]

def MarkSequence.times (a : MarkSequence p q) (b : MarkSequence q r) : MarkSequence p r where
  same := b.same.trans a.same
  prepend i := a.prepend (b.prepend i)
  law i := by rw [a.law,a.law (b.prepend []),List.append_assoc,b.law i]
  possible := by
    rw [a.law]
    exact ⟨_, _, a.realization.realizes.concat b.realization.realizes rfl .half⟩

scoped infixr:65 " ×⋅ " => MarkSequence.times

lemma times_list (a : MarkSequence p q) (b : MarkSequence q r) :
    (a ×⋅ b).list = a.list ++ b.list := a.law _

variable (A : CylinderAlgebra h)

section
variable {a : MarkSequence p q} {b : MarkSequence q r} {c : MarkSequence r s}

def Realization.orderedPair (x : Realization a) (y : Realization b) (g : OrderedPair) :
    Realization (a ×⋅ b) :=
  ⟨concat x.val y.val rfl g, Intervals.orderedPair x.intervals y.intervals g,
    by rw [times_list]; exact x.realizes.concat y.realizes rfl _⟩

def Realization.rescale (x : Realization a) (g : Interval) : Realization a :=
  ⟨_, _, x.realizes.rescale g⟩

lemma Realization.thirds (x : Realization a) (y : Realization b) (z : Realization c) :
    (x.orderedPair y .half).orderedPair z .late = x.orderedPair (y.orderedPair z .half) .early :=
  Realization.eq (Intervals.orderedPair_thirds ..)

lemma Realization.empty_left (x : Realization a) (g : OrderedPair) :
    (Realization.empty p).orderedPair x g = x.rescale g.r :=
  Realization.eq rfl

lemma Realization.empty_right (x : Realization a) (g : OrderedPair) :
    x.orderedPair (Realization.empty q) g = x.rescale g.l :=
  Realization.eq (Intervals.orderedPair_nil_right ..)

def transport (x y : Realization a) : A.Hom x.val y.val :=
  (A.pathIso x.realizes y.realizes).val

lemma transport_degree_zero (x y : Realization a) : Morita.Homogeneous 0 (transport A x y) :=
  (A.pathIso x.realizes y.realizes).degree

lemma represents_transport (x y : Realization a) :
    A.VerticalTransport (transport A x y) a.list x.intervals y.intervals :=
  A.verticalTransport_pathIso x.realizes y.realizes

lemma transport_self (x : Realization a) :
    transport A x x = A.one x.val :=
  (represents_transport A x x).unique (A.verticalTransport_one x.realizes)

lemma transport_comp (x y z : Realization a) :
    transport A y z ⋄ transport A x y = transport A x z :=
  ((represents_transport A y z).after (represents_transport A x y)).unique
    (represents_transport A x z)

lemma transport_rescale (x : Realization a) (f g : Interval) :
    transport A (x.rescale f) (x.rescale g) = A.trace (rescalePath x.val f g) :=
  (represents_transport A ..).unique ((A.verticalComposition a.edge).rescale_representsSlide
      x.realizes f g)

lemma transport_orderedPair (x x' : Realization a) (y y' : Realization b) (g : OrderedPair) :
    transport A (x.orderedPair y g) (x'.orderedPair y' g) =
      A.span (transport A x x') (transport A y y') rfl g := by
  refine (represents_transport A ..).unique ?_
  rw [times_list]
  exact (represents_transport A x x').span (represents_transport A y y') rfl g

lemma transport_phase (x : Realization a) (y : Realization b) (f g : OrderedPair) :
    transport A (x.orderedPair y f) (x.orderedPair y g) =
      (A.phase x.val y.val rfl f g).val := by
  refine (represents_transport A ..).unique ?_
  rw [times_list]
  exact A.verticalTransport_phase x.realizes y.realizes rfl f g

lemma transport_link (x : Realization a) (y : Realization b) (z : Realization c) :
    transport A ((x.orderedPair y .half).orderedPair z .half)
      (x.orderedPair (y.orderedPair z .half) .half) =
      (A.link x.val y.val z.val rfl rfl).val := by
  refine (represents_transport A ..).unique ?_
  rw [times_list, times_list]
  exact A.verticalTransport_link x.realizes y.realizes z.realizes rfl rfl

lemma transport_leftUnit (x : Realization a) :
    transport A ((Realization.empty p).orderedPair x .half) x = (A.leftUnit x.val).val :=
  (represents_transport A ..).unique (A.verticalTransport_leftUnit x.realizes)

lemma transport_rightUnit (x : Realization a) :
    transport A (x.orderedPair (Realization.empty q) .half) x = (A.rightUnit x.val).val :=
  (represents_transport A ..).unique (A.verticalTransport_rightUnit x.realizes)

end

/-- Arrow on formal chains. -/
structure Arrow (a b : MarkSequence p q) where
  eval (x : Realization a) (y : Realization b) : A.Hom x.val y.val
  natural (x : Realization a) (y : Realization b) (x' : Realization a) (y' : Realization b) :
    transport A y y' ⋄ eval x y = eval x' y' ⋄ transport A x x'

variable {A}
  {a b c d : MarkSequence p q}

namespace Arrow

lemma left (f : Arrow A a b) (x : Realization a) (y y' : Realization b) :
    transport A y y' ⋄ f.eval x y = f.eval x y' := by
  rw [f.natural x y x, transport_self, Morita.cohomComp_id]

lemma right (f : Arrow A a b) (x x' : Realization a) (y : Realization b) :
    f.eval x' y ⋄ transport A x x' = f.eval x y := by
  rw [← f.natural x y, transport_self, Morita.id_cohomComp]

lemma fact (f : Arrow A a b) (x : Realization a) (y : Realization b) (x' : Realization a)
    (y' : Realization b) :
    f.eval x' y' = transport A y y' ⋄ (f.eval x y ⋄ transport A x' x) := by
  rw [f.right, f.left]

def bind (x : Realization a) (y : Realization b) (u : A.Hom x.val y.val) : Arrow A a b where
  eval i j := transport A y j ⋄ (u ⋄ transport A i x)
  natural x y x' y' := by rw [← Morita.cohomComp_assoc,transport_comp,Morita.cohomComp_assoc,Morita.cohomComp_assoc u,transport_comp]

lemma eval_bind (x : Realization a) (y : Realization b) (u : A.Hom x.val y.val) :
    (bind x y u).eval x y = u := by
  dsimp only [bind]
  rw [transport_self, transport_self, Morita.id_cohomComp, Morita.cohomComp_id]

lemma ext {f g : Arrow A a b} (h : ∀ x y, f.eval x y = g.eval x y) : f = g := by
  have e := funext (fun x => funext (h x))
  cases f; cases g; cases e; rfl

lemma same {f g : Arrow A a b} (x : Realization a) (y : Realization b)
    (h : f.eval x y = g.eval x y) : f = g := by
  apply ext
  intro i j
  rw [f.fact x y, g.fact x y, h]

lemma bind_eval (f : Arrow A a b) (x : Realization a) (y : Realization b) :
    bind x y (f.eval x y) = f :=
  same x y (eval_bind ..)

lemma bijective (x : Realization a) (y : Realization b) :
    Bijective (fun f : Arrow A a b => f.eval x y) :=
  ⟨fun _ _ => same x y, fun u => ⟨bind x y u, eval_bind ..⟩⟩

lemma bind_bijective (x : Realization a) (y : Realization b) :
    Bijective (bind (A := A) x y) := by
  constructor
  · intro u v e
    rw [← eval_bind x y u, e, eval_bind]
  · exact fun f => ⟨_, bind_eval f x y⟩

lemma square {x : Realization a} {y : Realization b} {u : A.Hom x.val y.val}
    {x' : Realization a} {y' : Realization b} {v : A.Hom x'.val y'.val}
    (h : transport A y y' ⋄ u = v ⋄ transport A x x') :
    bind x y u = bind x' y' v := by
  apply same x' y'
  rw [eval_bind]
  change transport A y y' ⋄ (u ⋄ transport A x' x) = _
  rw [← Morita.cohomComp_assoc, h, Morita.cohomComp_assoc, transport_comp, transport_self,
      Morita.cohomComp_id]

lemma agree {f g : Arrow A a b} (x : Realization a) (y : Realization b) (x' : Realization a)
    (y' : Realization b)
    (h : transport A y y' ⋄ f.eval x y = g.eval x' y' ⋄ transport A x x') : f = g := by
  simpa only [bind_eval] using square h

/-- Homological-zero, quantum homogeneous. -/
def Homogeneous (f : Arrow A a b) :=
  ∃ n : ℤ, ∀ x y, Morita.Homogeneous (0, n) (f.eval x y)

lemma homogeneous {f : Arrow A a b} (x : Realization a) (y : Realization b) {n : ℤ}
    (h : Morita.Homogeneous (0, n) (f.eval x y)) : f.Homogeneous := by
  refine ⟨n, fun i j => ?_⟩
  rw [f.fact x y]
  simpa only [add_zero, zero_add] using (transport_degree_zero A y j).mul
    (h.mul (transport_degree_zero A i x))

lemma Homogeneous.at_eval {f : Arrow A a b} (hf : f.Homogeneous) (x : Realization a)
    (y : Realization b) :
    ∃ k, Morita.Homogeneous (0, k) (f.eval x y) :=
  ⟨hf.choose, hf.choose_spec x y⟩

def id (a : MarkSequence p q) : Arrow A a a where
  eval := transport A
  natural x y x' y' := by rw [transport_comp,transport_comp]

lemma eval_id (x y : Realization a) :
    (id (A := A) a).eval x y = transport A x y := rfl

lemma eval_id_self (x : Realization a) :
    (id (A := A) a).eval x x = A.one x.val :=
  transport_self A x

lemma id_homogeneous (a : MarkSequence p q) : (id (A := A) a).Homogeneous :=
  ⟨0, fun x y => transport_degree_zero A x y⟩

def comp (g : Arrow A b c) (f : Arrow A a b) : Arrow A a c where
  eval x y := g.eval b.realization y ⋄ f.eval x b.realization
  natural x y x' y' := by rw [← Morita.cohomComp_assoc,g.left,Morita.cohomComp_assoc,f.right]

end Arrow

scoped infixr:60 " ◇⋅ " => Arrow.comp

namespace Arrow

lemma eval_comp (g : Arrow A b c) (f : Arrow A a b) (x : Realization a) (y : Realization b)
    (z : Realization c) :
    (g ◇⋅ f).eval x z = g.eval y z ⋄ f.eval x y := by
  dsimp only [comp]
  rw [← g.right b.realization y z, Morita.cohomComp_assoc, f.left]

lemma id_comp (f : Arrow A a b) : id b ◇⋅ f = f :=
  ext (fun x y => f.left x b.realization y)

lemma comp_id (f : Arrow A a b) : f ◇⋅ id a = f :=
  ext (fun x y => f.right x a.realization y)

lemma comp_assoc (k : Arrow A c d) (g : Arrow A b c) (f : Arrow A a b) :
    (k ◇⋅ g) ◇⋅ f = k ◇⋅ g ◇⋅ f :=
  ext (fun x y => Morita.cohomComp_assoc (k.eval c.realization y)
      (g.eval b.realization c.realization) (f.eval x b.realization))

end Arrow

variable {i j k : MarkSequence q r} {m n : MarkSequence r s}

namespace Arrow

private lemma both
    {E D : Cylinder.Boundary h Y} {x x' x'' : DecoratedTangle E.signature} {y y' y'' :
        DecoratedTangle D.signature}
    (F : A.Hom x' x'') (G : A.Hom y' y'') (f : A.Hom x x') (g : A.Hom y y')
    (ed : E.tgt = D.src) (w : OrderedPair)
    (h : (∃ n, Morita.Homogeneous (0, n) f) ∨ (∃ n, Morita.Homogeneous (0, n) G)) :
    A.span F G ed w ⋄ A.span f g ed w =
      A.span (F ⋄ f) (G ⋄ g) ed w :=
  A.mul_send₂ (joinOp ed w) F G f g h

private def place (f : Arrow A a b) (g : Arrow A i j)
    (x : Realization a) (x' : Realization b) (y : Realization i) (y' : Realization j)
      (w : OrderedPair) :
    Arrow A (a ×⋅ i) (b ×⋅ j) :=
  bind (x.orderedPair y w) (x'.orderedPair y' w) (A.span (f.eval x x') (g.eval y y') rfl w)

private lemma place_realizations (f : Arrow A a b) (g : Arrow A i j)
    (x : Realization a) (x' : Realization b) (y : Realization i) (y' : Realization j)
    (s : Realization a) (s' : Realization b) (t : Realization i) (t' : Realization j)
      (w : OrderedPair) :
    place f g x x' y y' w = place f g s s' t t' w := by
  unfold place
  refine square ?_
  rw [transport_orderedPair, transport_orderedPair]
  erw [Arrow.both (transport A x' s') (transport A y' t') (f.eval x x') (g.eval y y') rfl w,
    Arrow.both (f.eval s s') (g.eval t t') (transport A x s) (transport A y t) rfl w, f.natural x x' s s', g.natural y y' t t']
  · exact .inl ⟨0, transport_degree_zero ..⟩
  · exact .inr ⟨0, transport_degree_zero ..⟩

private lemma place_orderedPair (f : Arrow A a b) (g : Arrow A i j)
    (x : Realization a) (x' : Realization b) (y : Realization i) (y' : Realization j)
      (v w : OrderedPair) :
    place f g x x' y y' v = place f g x x' y y' w := by
  unfold place
  refine square ?_
  rw [transport_phase, transport_phase]
  exact without_expected_type A.phase_natural (f.eval x x') (g.eval y y') rfl v w

def tensor (f : Arrow A a b) (g : Arrow A i j) :
    Arrow A (a ×⋅ i) (b ×⋅ j) :=
  place f g a.realization b.realization i.realization j.realization .half

end Arrow

scoped infixr:65 " ⊗⋅ " => Arrow.tensor

namespace Arrow

lemma eval_tensor (f : Arrow A a b) (g : Arrow A i j)
    (x : Realization a) (x' : Realization b) (y : Realization i) (y' : Realization j)
      (w : OrderedPair) :
    (f ⊗⋅ g).eval (x.orderedPair y w) (x'.orderedPair y' w) =
      A.span (f.eval x x') (g.eval y y') rfl w := by
  rw [Arrow.tensor, place_realizations f g _ _ _ _ x x' y y',
      place_orderedPair f g x x' y y' .half w]
  exact eval_bind ..

lemma tensor_assoc (f : Arrow A a b) (g : Arrow A i j) (h : Arrow A m n) :
    (f ⊗⋅ g) ⊗⋅ h = f ⊗⋅ g ⊗⋅ h := by
  apply agree ((a.realization.orderedPair i.realization .half).orderedPair m.realization .half)
    ((b.realization.orderedPair j.realization .half).orderedPair n.realization .half)
    (a.realization.orderedPair (i.realization.orderedPair m.realization .half) .half)
    (b.realization.orderedPair (j.realization.orderedPair n.realization .half) .half)
  rw [transport_link, transport_link, eval_tensor, eval_tensor]
  erw [eval_tensor f (g ⊗⋅ h) a.realization b.realization
      (i.realization.orderedPair m.realization .half)
    (j.realization.orderedPair n.realization .half) .half, eval_tensor]
  exact without_expected_type A.link_natural (f.eval a.realization b.realization)
    (g.eval i.realization j.realization)
    (h.eval m.realization n.realization) rfl rfl

lemma tensor_id (a : MarkSequence p q) (b : MarkSequence q r) :
    id (A := A) a ⊗⋅ id b = id (a ×⋅ b) :=
  same (a.realization.orderedPair b.realization .half)
    (a.realization.orderedPair b.realization .half)
    (by rw [eval_tensor, eval_id, eval_id, eval_id, transport_orderedPair])

lemma empty_tensor (f : Arrow A a b) : id (empty p) ⊗⋅ f = f := by
  apply agree ((Realization.empty p).orderedPair a.realization .half)
    ((Realization.empty p).orderedPair b.realization .half) a.realization b.realization
  rw [transport_leftUnit, transport_leftUnit, eval_tensor, eval_id_self]
  exact without_expected_type A.leftUnit_natural (f.eval a.realization b.realization)

lemma tensor_empty (f : Arrow A a b) : f ⊗⋅ id (empty q) = f := by
  apply agree (a.realization.orderedPair (Realization.empty q) .half)
    (b.realization.orderedPair (Realization.empty q) .half) a.realization b.realization
  rw [transport_rightUnit, transport_rightUnit, eval_tensor, eval_id_self]
  exact without_expected_type A.rightUnit_natural (f.eval a.realization b.realization)

lemma interchange (F : Arrow A b c) (G : Arrow A j k)
    (f : Arrow A a b) (g : Arrow A i j) (even : f.Homogeneous ∨ G.Homogeneous) :
    F ⊗⋅ G ◇⋅ f ⊗⋅ g = (F ◇⋅ f) ⊗⋅ (G ◇⋅ g) := by
  apply same (a.realization.orderedPair i.realization .half)
    (c.realization.orderedPair k.realization .half)
  rw [eval_comp _ _ _ (b.realization.orderedPair j.realization .half), eval_tensor, eval_tensor,
    eval_tensor, eval_comp _ _ _ b.realization, eval_comp _ _ _ j.realization]
  exact without_expected_type Arrow.both (F.eval b.realization c.realization)
    (G.eval j.realization k.realization)
    (f.eval a.realization b.realization) (g.eval i.realization j.realization) rfl .half
    (even.imp (fun h => h.at_eval ..) (fun h => h.at_eval ..))

end Arrow

end

end OAI.Geometry.Skein.CupCap.CompositionCategory

namespace OAI.Geometry.Skein.CupCap.CompositionCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderMovie CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}
  {p q r s : PhasedTangle.Boundary h Y.toOpenManifold}

variable [IntervalOperations] {A : CylinderAlgebra h}

namespace Arrow

variable {a b c : MarkSequence p q} {i j k : MarkSequence q r}

lemma whisker_left (a : MarkSequence p q) (g : Arrow A j k) (f : Arrow A i j) :
    id a ⊗⋅ (g ◇⋅ f) = id a ⊗⋅ g ◇⋅ id a ⊗⋅ f := by
  rw [interchange _ _ _ _ (.inl (id_homogeneous _)), id_comp]

lemma whisker_right (g : Arrow A b c) (f : Arrow A a b) (i : MarkSequence q r) :
    (g ◇⋅ f) ⊗⋅ id i = g ⊗⋅ id i ◇⋅ f ⊗⋅ id i := by
  rw [interchange _ _ _ _ (.inr (id_homogeneous _)), id_comp]

lemma factor (f : Arrow A a b) (g : Arrow A i j) :
    f ⊗⋅ id j ◇⋅ id a ⊗⋅ g = f ⊗⋅ g := by
  rw [interchange _ _ _ _ (.inl (id_homogeneous _)), id_comp, comp_id]

lemma slide (f : Arrow A a b) (g : Arrow A i j) (h : f.Homogeneous ∨ g.Homogeneous) :
    id b ⊗⋅ g ◇⋅ f ⊗⋅ id i = f ⊗⋅ id j ◇⋅ id a ⊗⋅ g := by
  rw [factor, interchange _ _ _ _ h, id_comp, comp_id]

structure Adjoint (A : CylinderAlgebra h) (a : MarkSequence p q) (b : MarkSequence q p) where
  u : Arrow A (empty p) (a ×⋅ b)
  v : Arrow A (b ×⋅ a) (empty q)
  u_homogeneous : u.Homogeneous
  v_homogeneous : v.Homogeneous
  zig : id a ⊗⋅ v ◇⋅ (without_expected_type u ⊗⋅ id a) = id a
  zag : v ⊗⋅ id b ◇⋅ (without_expected_type id b ⊗⋅ u) = id b

variable {b : MarkSequence q p}

namespace Adjoint

variable (d : Adjoint A a b)

theorem left (c : MarkSequence p q) :
    Bijective (fun f : Arrow A a c => f ⊗⋅ id b ◇⋅ d.u) := by
  let back : Arrow A (empty p) (c ×⋅ b) → Arrow A a c :=
    fun g => id c ⊗⋅ d.v ◇⋅ g ⊗⋅ id a
  constructor
  · apply LeftInverse.injective (g := back)
    intro f
    dsimp only [back]
    rw [whisker_right, tensor_assoc, tensor_id, ← comp_assoc,
      slide f d.v (.inr d.v_homogeneous), tensor_empty]
    erw [comp_assoc, d.zig, comp_id]
  · intro g
    refine ⟨back g, ?_⟩
    dsimp only [back]
    have h := slide g d.u (.inr d.u_homogeneous)
    rw [tensor_empty, empty_tensor] at h
    rw [whisker_right, comp_assoc, tensor_assoc, tensor_assoc, tensor_id]
    erw [← h, ← comp_assoc]

    rw [← tensor_id c b, tensor_assoc]
    erw [← whisker_left, d.zag, tensor_id, id_comp]

theorem right (i : MarkSequence q p) :
    Bijective (fun f : Arrow A b i => id a ⊗⋅ f ◇⋅ d.u) := by
  let back : Arrow A (empty p) (a ×⋅ i) → Arrow A b i :=
    fun g => d.v ⊗⋅ id i ◇⋅ id b ⊗⋅ g
  constructor
  · apply LeftInverse.injective (g := back)
    intro f
    dsimp only [back]
    rw [whisker_left, ← tensor_assoc, tensor_id, ← comp_assoc,
      ← slide d.v f (.inl d.v_homogeneous), empty_tensor]
    erw [comp_assoc, d.zag, comp_id]
  · intro g
    refine ⟨back g, ?_⟩
    dsimp only [back]
    have h := slide d.u g (.inl d.u_homogeneous)
    rw [tensor_empty, empty_tensor] at h
    rw [whisker_left, comp_assoc, ← tensor_assoc, ← tensor_assoc, tensor_id]
    erw [h, ← comp_assoc]
    rw [← tensor_id a i, ← tensor_assoc]
    erw [← whisker_right, d.zig, tensor_id, id_comp]

theorem left_eval (x : Realization a) (y : Realization b) (z : Realization c) (w : OrderedPair) :
    Bijective (fun f : A.Hom x.val z.val =>
      A.span f (A.one y.val) rfl w ⋄ d.u.eval (Realization.empty p) (x.orderedPair y w)) := by
  have h := (bijective (A := A) (Realization.empty p) (z.orderedPair y w)).comp
    ((d.left c).comp (bind_bijective x z))
  dsimp only [comp_def] at h
  simp only [eval_comp _ _ _ (x.orderedPair y w), eval_tensor, eval_id_self, eval_bind] at h
  exact h

theorem right_eval {i : MarkSequence q p} (x : Realization a) (y : Realization b)
    (z : Realization i) (w : OrderedPair) :
    Bijective (fun f : A.Hom y.val z.val =>
      A.span (A.one x.val) f rfl w ⋄ d.u.eval (Realization.empty p) (x.orderedPair y w)) := by
  have h := (bijective (A := A) (Realization.empty p) (x.orderedPair z w)).comp
    ((d.right i).comp (bind_bijective y z))
  dsimp only [comp_def] at h
  simp only [eval_comp _ _ _ (x.orderedPair y w), eval_tensor, eval_id_self, eval_bind] at h
  exact h

end Adjoint
end Arrow

end

end OAI.Geometry.Skein.CupCap.CompositionCategory

/-! Checking concrete equations in the string calculus. -/

namespace OAI.Geometry.Skein.CupCap.CompositionCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderMovie CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e : Cylinder.Boundary h Y}
  {p q r s : PhasedTangle.Boundary h Y.toOpenManifold}

variable [IntervalOperations] {A : CylinderAlgebra h}
    {a b c : MarkSequence p q} {i j : MarkSequence q r} {k : MarkSequence r s}
    {x : Realization a} {y : Realization b} {z : Realization c} {f g : Arrow A a b}

structure Represents (f : Arrow A a b) (x : Realization a) (y : Realization b)
    (u : A.Hom x.val y.val) :
    Prop where
  eq : f.eval x y = u

namespace Represents

variable {u v : A.Hom x.val y.val}

lemma same (hu : Represents f x y u) (hu' : Represents g x y u) :
    f = g :=
  Arrow.same x y (hu.eq.trans hu'.eq.symm)

lemma unique (hu : Represents f x y u) (hv : Represents f x y v) :
    u = v :=
  hu.eq.symm.trans hv.eq

lemma of_eq (hu : Represents f x y u) (h : u = v) : Represents f x y v :=
  ⟨hu.eq.trans h⟩

lemma bind (x : Realization a) (y : Realization b) (u : A.Hom x.val y.val) :
    Represents (.bind x y u) x y u :=
  ⟨Arrow.eval_bind ..⟩

lemma comp {g : Arrow A b c} {v : A.Hom y.val z.val}
    (hv : Represents g y z v) (hu : Represents f x y u) :
    Represents (g ◇⋅ f) x z (v ⋄ u) :=
  ⟨by rw [Arrow.eval_comp _ _ _ y, hv.eq, hu.eq]⟩

lemma tensor {x' : Realization i} {y' : Realization j} {g : Arrow A i j} {v : A.Hom x'.val y'.val}
    (hu : Represents f x y u) (hv : Represents g x' y' v) (w : OrderedPair) :
    Represents (f ⊗⋅ g) (x.orderedPair x' w) (y.orderedPair y' w) (A.span u v rfl w) :=
  ⟨by rw [Arrow.eval_tensor, hu.eq, hv.eq]⟩

lemma cast {x' : Realization a} {y' : Realization b}
    (hu : Represents f x y u) (hx : x = x') (hy : y = y') :
    Represents f x' y' (castHom (congrArg Realization.val hx) (congrArg Realization.val hy) u) := by
  cases hx; cases hy; exact hu

section Id

variable (A)

lemma one (x : Realization a) : Represents (.id a) x x (A.one x.val) :=
  ⟨Arrow.eval_id_self ..⟩

lemma rescale (x : Realization a) (g h : Interval) :
    Represents (.id a) (x.rescale g) (x.rescale h) (A.trace (rescalePath x.val g h)) :=
  ⟨transport_rescale ..⟩

lemma phase (x : Realization a) (y : Realization i) (g h : OrderedPair) :
    Represents (.id (a ×⋅ i)) (x.orderedPair y g) (x.orderedPair y h)
      (A.phase x.val y.val rfl g h).val :=
  ⟨transport_phase ..⟩

lemma link (x : Realization a) (y : Realization i) (z : Realization k) :
    Represents (.id ((a ×⋅ i) ×⋅ k))
      ((x.orderedPair y .half).orderedPair z .half) (x.orderedPair (y.orderedPair z .half) .half)
      (A.link x.val y.val z.val rfl rfl).val :=
  ⟨transport_link ..⟩

lemma rightUnit (x : Realization a) :
    Represents (.id a) (x.orderedPair (Realization.empty q) .half) x (A.rightUnit x.val).val :=
  ⟨transport_rightUnit ..⟩

end Id

lemma back {y : Realization a}
    {u : Morita.CohomologyIso (A.cat (Boundary.mk p q a.same).signature) x.val y.val}
    (h : Represents (.id a) x y u.val) :
    Represents (.id a) y x u.inv := by
  have e : transport A x y = u.val := h.eq
  refine ⟨?_⟩
  rw [Arrow.eval_id, ← Morita.cohomComp_id u.inv, ← CylinderAlgebra.one, ← transport_self A y,
      ← transport_comp A y x y,
    e, ← Morita.cohomComp_assoc, u.inverse_laws.2, Morita.id_cohomComp]

lemma ids {x' : Realization a} {y : Realization i} {y' : Realization i}
    {u : A.Hom x.val x'.val} {v : A.Hom y.val y'.val}
    (hu : Represents (.id a) x x' u) (hv : Represents (.id i) y y' v) (w : OrderedPair) :
    Represents (.id (a ×⋅ i)) (x.orderedPair y w) (x'.orderedPair y' w) (A.span u v rfl w) := by
  rw [← Arrow.tensor_id]
  exact hu.tensor hv w

lemma post {y' : Realization b} {v : A.Hom y.val y'.val} (hu : Represents f x y u)
    (hv : Represents (.id b) y y' v) :
    Represents f x y' (v ⋄ u) := by
  rw [← Arrow.id_comp f]
  exact hv.comp hu

end Represents

end

end OAI.Geometry.Skein.CupCap.CompositionCategory
