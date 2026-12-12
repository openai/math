import OAI.Geometry.ExoticSphere.Sweep.StackLayout

/-!
Transport between stack layouts defines composition and whiskering independently of the chosen
intervals.
-/

/-!
## The category on stacks

Motion between layouts has the cocycle property by the contracting slides.
-/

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

abbrev StripStroke (C : Skein.WeightedTangle.Interpretation X) (U : Manifold.Collars.OrientedManifold 2) :=
  Arrow C (vacuumStrip U)

abbrev StripPath (X : Labels) (U : Manifold.Collars.OrientedManifold 2) :=
  ClosedPath X True (fun _ : Topology.Prism.interval => vacuumStrip U) 0 1

namespace Layout

def comparisonPath (s t : Layout a) : StripPath X U :=
  TermPath.reg 0 1 (SmoothLayouts.edge s t).evaluate

lemma comparisonPath_lo (s t : Layout a) : (s.comparisonPath t).lo = s.evaluate :=
  congrArg evaluate (s.slide_zero t)

lemma comparisonPath_hi (s t : Layout a) : (s.comparisonPath t).hi = t.evaluate :=
  congrArg evaluate (s.slide_one t)

lemma comparisonPath_self (s : Layout a) :
    s.comparisonPath s = TermPath.const 0 1 s.evaluate :=
  TermPath.ext (funext fun r => congrArg evaluate (s.slide_self r))

end Layout

def layoutTransport (s t : Layout a) : StripStroke C U :=
  D.transportId (s.comparisonPath t)

lemma layoutTransport_route (s t : Layout a) :
    (layoutTransport D s t).Route s.evaluate t.evaluate :=
  ⟨s.comparisonPath_lo t, s.comparisonPath_hi t⟩

lemma layoutTransport_id (s : Layout a) : layoutTransport D s s = C.idArrow s.evaluate := by
  rw [layoutTransport, s.comparisonPath_self, D.transportId_const]

lemma layoutTransport_mul (s t u : Layout a) :
    layoutTransport D t u * layoutTransport D s t = layoutTransport D s u := by
  let I := Topology.Prism.interval
  have h := ((Layout.SmoothLayouts.const s).slide
    ((Layout.SmoothLayouts.const t).slide (Layout.SmoothLayouts.const u) (Topology.Prism.snd I I))
    (Topology.Prism.fst I I)).evaluate
  have e := (D.parallel_square (s.comparisonPath t) (s.comparisonPath u)
    (TermPath.const (0 : Topology.Prism.interval) 1 s.evaluate) (t.comparisonPath u)
    h
    (fun p => congrArg (fun w => (s.slide w p).evaluate) (t.slide_zero u))
    (fun p => congrArg (fun w => (s.slide w p).evaluate) (t.slide_one u))
    (fun q => congrArg Layout.evaluate (s.slide_zero (t.slide u q)))
    (fun q => congrArg Layout.evaluate (s.slide_one (t.slide u q)))).balance
  rw [D.transportId_const] at e
  exact e.symm.trans (layoutTransport_route D s u).before

structure Realization (a : Word X U) (x : Stack.Term X U) where
  layout : Layout a
  equation : layout.evaluate = x

def Layout.realization (s : Layout a) : Realization a s.evaluate := ⟨s, rfl⟩

def vacuumTerm : Stack.Term X U := empty X True _

def vacuumRealization : Realization nil (vacuumTerm : Stack.Term X U) :=
  ⟨.nil, Layout.evaluate_nil⟩

def singletonRealization (x : Stack.Term X U) : Realization (singleton x) x :=
  ⟨.here 1, Layout.evaluate_full x⟩

def Realization.stack (s : Realization a x) (t : Realization b y) (g : Skein.CylinderReparam.OrderedPair) :
    Realization (a ◆ b) ((windows U g).pair x y) :=
  ⟨_, (s.layout.evaluate_stack t.layout g).trans
    (congrArg₂ (windows U g).pair s.equation t.equation)⟩

private lemma existsComparison (s : Realization a x) (t : Realization a y) :
    ∃ v : C.homology x y, C.arrow x y v = layoutTransport D s.layout t.layout :=
  Arrow.Route.write ⟨(layoutTransport_route D s.layout t.layout).1.trans s.equation,
    (layoutTransport_route D s.layout t.layout).2.trans t.equation⟩

def compareLayouts (s : Realization a x) (t : Realization a y) : C.homology x y :=
  (existsComparison D s t).choose

lemma line_compareLayouts (s : Realization a x) (t : Realization a y) :
    C.arrow x y (compareLayouts D s t) = layoutTransport D s.layout t.layout :=
  (existsComparison D s t).choose_spec

lemma compareLayouts_id (s : Realization a x) : compareLayouts D s s = C.one x :=
  C.arrow_injective _ _ (by rw [line_compareLayouts, layoutTransport_id, s.equation])

lemma compareLayouts_mul (s : Realization a x) (t : Realization a y) (u : Realization a z) :
    compareLayouts D t u ⋄ compareLayouts D s t = compareLayouts D s u :=
  C.arrow_injective x z (by
    rw [Interpretation.arrow_mul, line_compareLayouts, line_compareLayouts, line_compareLayouts, layoutTransport_mul])

lemma compareLayouts_graded (s : Realization a x) (t : Realization a y) :
    Morita.Homogeneous 0 (compareLayouts D s t) := by
  change (C.arrow x y (compareLayouts D s t)).grade 0
  rw [line_compareLayouts]
  exact D.grade_transportId _

-- Choose a central layout/term.
opaque chosenTerm (a : Word X U) : Σ x, Realization a x :=
  ⟨_, (Layout.center a).realization⟩

abbrev chosenLayout (a : Word X U) := (chosenTerm a).2

def homComplex (_ : Transport W True) (a b : Word X U) : Cochain :=
  C.complex (chosenTerm a).1 (chosenTerm b).1

abbrev Hom (a b : Word X U) := Morita.Cohomology (homComplex D a b)

def identity (a : Word X U) : Stack.Hom D a a := C.one _

lemma identity_graded (a : Word X U) : Morita.Homogeneous 0 (identity D a) :=
  Morita.IndexedCategory.one_degree ..

variable {D}

def comp : Stack.Hom D b c →ₗ[ℂ] Stack.Hom D a b →ₗ[ℂ] Stack.Hom D a c :=
  (C.category (vacuumStrip U)).underlying.mul (i := C.eval (chosenTerm a).1)
    (j := C.eval (chosenTerm b).1) (k := C.eval (chosenTerm c).1)

scoped infixr:70 " ⋇ " => comp

lemma comp_graded {i j} {f : Stack.Hom D b c} {g : Stack.Hom D a b} (hf : Morita.Homogeneous i f)
    (hg : Morita.Homogeneous j g) :
    Morita.Homogeneous (i+j) (f ⋇ g) :=
  Morita.Homogeneous.mul (A := (C.category (vacuumStrip U)).underlying)
    (i := C.eval (chosenTerm a).1)
    (j := C.eval (chosenTerm b).1) (k := C.eval (chosenTerm c).1) hf hg

lemma comp_assoc (f : Stack.Hom D c d) (g : Stack.Hom D b c) (h : Stack.Hom D a b) :
    (f ⋇ g) ⋇ h = f ⋇ g ⋇ h :=
  Morita.cohomComp_assoc (A := (C.category (vacuumStrip U)).underlying)
    (i := C.eval (chosenTerm a).1)
    (j := C.eval (chosenTerm b).1) (k := C.eval (chosenTerm c).1)
    (l := C.eval (chosenTerm d).1) f g h

lemma identity_comp (f : Stack.Hom D a b) : identity D b ⋇ f = f :=
  Morita.id_cohomComp (A := (C.category (vacuumStrip U)).underlying) (i := C.eval (chosenTerm a).1)
    (j := C.eval (chosenTerm b).1) f

lemma comp_identity (f : Stack.Hom D a b) : f ⋇ identity D a = f :=
  Morita.cohomComp_id (A := (C.category (vacuumStrip U)).underlying) (i := C.eval (chosenTerm a).1)
    (j := C.eval (chosenTerm b).1) f

variable (D)

private def changeLayouts {x' y'} (s : Realization a x) (t : Realization b y)
    (s' : Realization a x') (t' : Realization b y') :
    Morita.CohomologyMap (C.complex x y) (C.complex x' y') :=
  let pair (u v w) :=
    (C.category (vacuumStrip U)).underlying.compPair (C.eval u) (C.eval v) (C.eval w)
  (Morita.CohomologyMap.atLeft (pair x' y y') (compareLayouts_graded D t t')).comp
    (Morita.CohomologyMap.atRight (pair x' x y) (compareLayouts_graded D s' s))

private lemma changeLayouts_eq {x' y'} (s : Realization a x) (t : Realization b y)
    (s' : Realization a x') (t' : Realization b y')
    (f : C.homology x y) :
    changeLayouts D s t s' t' f = compareLayouts D t t' ⋄ f ⋄ compareLayouts D s' s := rfl

private lemma changeLayouts_changeLayouts {x' y' x'' y''}
    (s : Realization a x) (t : Realization b y) (s' : Realization a x') (t' : Realization b y')
    (s'' : Realization a x'') (t'' : Realization b y'') (f : C.homology x y) :
    changeLayouts D s' t' s'' t'' (changeLayouts D s t s' t' f) =
      changeLayouts D s t s'' t'' f := by
  rw [changeLayouts_eq, changeLayouts_eq, Morita.cohomComp_assoc, Morita.cohomComp_assoc,
      compareLayouts_mul, ← Morita.cohomComp_assoc, compareLayouts_mul, changeLayouts_eq]

private lemma changeLayouts_id (s : Realization a x) (t : Realization b y) (f : C.homology x y) :
    changeLayouts D s t s t f = f := by rw [changeLayouts_eq,compareLayouts_id,compareLayouts_id,Morita.id_cohomComp,Morita.cohomComp_id]

def coordinate (s : Realization a x) (t : Realization b y) :
    Morita.CohomologyMap (homComplex D a b) (C.complex x y) :=
  changeLayouts D (chosenLayout a) (chosenLayout b) s t

def ofCoordinate (s : Realization a x) (t : Realization b y) :
    Morita.CohomologyMap (C.complex x y) (homComplex D a b) :=
  changeLayouts D s t (chosenLayout a) (chosenLayout b)

lemma coordinate_ofCoordinate (s : Realization a x) (t : Realization b y) (f : C.homology x y) :
    coordinate D s t (ofCoordinate D s t f) = f :=
  (changeLayouts_changeLayouts ..).trans (changeLayouts_id ..)

variable {D}

lemma ofCoordinate_coordinate (s : Realization a x) (t : Realization b y) (f : Stack.Hom D a b) :
    ofCoordinate D s t (coordinate D s t f) = f :=
  (changeLayouts_changeLayouts D (chosenLayout a) (chosenLayout b) s t (chosenLayout a)
      (chosenLayout b) f).trans (changeLayouts_id ..)

variable (D)

lemma coordinate_bij (s : Realization a x) (t : Realization b y) :
    Bijective (coordinate D s t) :=
  ⟨LeftInverse.injective (g := ofCoordinate D s t) (ofCoordinate_coordinate s t),
   fun f => ⟨_, coordinate_ofCoordinate D s t f⟩⟩

lemma ofCoordinate_bij (s : Realization a x) (t : Realization b y) :
    Bijective (ofCoordinate D s t) :=
  ⟨LeftInverse.injective (g := coordinate D s t) (coordinate_ofCoordinate D s t),
   fun f => ⟨_, ofCoordinate_coordinate s t f⟩⟩

lemma coordinate_identity (s : Realization a x) (t : Realization a y) :
    coordinate D s t (identity D a) = compareLayouts D s t := by
  change compareLayouts D (chosenLayout a) t ⋄ C.one _ ⋄ compareLayouts D s (chosenLayout a) = _
  rw [Morita.id_cohomComp, compareLayouts_mul]

lemma coordinate_self (s : Realization a x) : coordinate D s s (identity D a) = C.one x :=
  (coordinate_identity ..).trans (compareLayouts_id ..)

variable {D}

lemma coordinate_comp (s : Realization a x) (t : Realization b y) (u : Realization c z)
    (f : Stack.Hom D b c) (g : Stack.Hom D a b) :
    coordinate D s u (f ⋇ g) = coordinate D t u f ⋄ coordinate D s t g := by
  change C.homology (chosenTerm b).1 (chosenTerm c).1 at f
  change C.homology (chosenTerm a).1 (chosenTerm b).1 at g
  change compareLayouts D (chosenLayout c) u ⋄ (f ⋄ g) ⋄ compareLayouts D s (chosenLayout a) =
    (compareLayouts D (chosenLayout c) u ⋄ f ⋄ compareLayouts D t (chosenLayout b)) ⋄
      compareLayouts D (chosenLayout b) t ⋄ g ⋄ compareLayouts D s (chosenLayout a)
  rw [Morita.cohomComp_assoc, Morita.cohomComp_assoc, Morita.cohomComp_assoc,
      ← Morita.cohomComp_assoc (compareLayouts D t (chosenLayout b)), compareLayouts_mul,
      compareLayouts_id, Morita.id_cohomComp]

def realizeHom (s : Layout a) (t : Layout b) (f : Stack.Hom D a b) : StripStroke C U :=
  C.arrow _ _ (coordinate D s.realization t.realization f)

lemma realizeHom_eq (s : Realization a x) (t : Realization b y) (f : Stack.Hom D a b) :
    realizeHom s.layout t.layout f = C.arrow x y (coordinate D s t f) := by
  obtain ⟨s, rfl⟩ := s
  obtain ⟨t, rfl⟩ := t
  rfl

lemma realizeHom_ofCoordinate (D : Transport W True) (s : Realization a x) (t : Realization b y)
    (f : C.homology x y) :
    realizeHom s.layout t.layout (ofCoordinate D s t f) = C.arrow x y f := by rw [realizeHom_eq,coordinate_ofCoordinate]

lemma realizeHom_inj (s : Layout a) (t : Layout b) :
    Injective (realizeHom (D := D) s t) :=
  (C.arrow_injective s.evaluate t.evaluate).comp (coordinate_bij D s.realization t.realization).1

lemma realizeHom_route (s : Layout a) (t : Layout b) (f : Stack.Hom D a b) :
    (realizeHom s t f).Route s.evaluate t.evaluate := ⟨rfl, rfl⟩

lemma realizeHom_identity (D : Transport W True) (s t : Layout a) :
    realizeHom s t (identity D a) = layoutTransport D s t := by rw [realizeHom,coordinate_identity,line_compareLayouts]; rfl

lemma realizeHom_comp (s : Layout a) (t : Layout b) (u : Layout c)
    (f : Stack.Hom D b c) (g : Stack.Hom D a b) :
    realizeHom s u (f ⋇ g) = realizeHom t u f * realizeHom s t g := by
  rw [realizeHom, coordinate_comp s.realization t.realization, Interpretation.arrow_mul]; rfl

lemma realizeHom_slide (s s' : Layout a) (t t' : Layout b) (f : Stack.Hom D a b) :
    realizeHom s' t' f = layoutTransport D t t' * realizeHom s t f * layoutTransport D s' s := by
  rw [← realizeHom_identity, ← realizeHom_identity, ← realizeHom_comp, ← realizeHom_comp,
      identity_comp, comp_identity]

lemma realizeHom_slotMotion (s s' : Layout a) (t t' : Layout b) (f : Stack.Hom D a b) :
    D.Parallel (s.comparisonPath s') (t.comparisonPath t') (realizeHom s t f)
      (realizeHom s' t' f) := by
  obtain ⟨k, h⟩ := Transport.Parallel.exists_of_route D (s.comparisonPath s') (t.comparisonPath t')
    (show (realizeHom s t f).Route _ _ from ⟨(s.comparisonPath_lo s').symm, (t.comparisonPath_lo t').symm⟩)
  have bal : layoutTransport D t t' * realizeHom s t f = k * layoutTransport D s s' := h.balance
  rw [realizeHom_slide s s' t t', bal, mul_assoc, layoutTransport_mul, layoutTransport_id,
    ← s.comparisonPath_hi s', h.finish.before]
  exact h

lemma realizeHom_follows {s s' : Layout a} {t t' : Layout b} {f : Stack.Hom D a b}
    {v k : StripStroke C U} (h : realizeHom s t f = v)
    (p : D.Parallel (s.comparisonPath s') (t.comparisonPath t') v k) :
    realizeHom s' t' f = k := (realizeHom_slotMotion ..).unique (h.symm ▸ p)

end Sweep.Stack

end

end OAI.Geometry.ExoticSphere

/-! ## Whiskering -/

namespace OAI.Geometry.ExoticSphere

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
variable {P : Topology.Prism}

section Cabinet
omit [Nonempty U.X]

variable (A : VacuumStripPair U)

def binaryWindows : DisjointWindows (fun _ : Bool => U.cylinder) U.cylinder where
  box
    | false => A.l
    | true => A.r
  apart := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact A.separated.high
    · exact A.separated.high.symm
    · exact (h rfl).elim

abbrev tensorSlot (X : Labels) := (binaryWindows A).term X True

lemma tensorSlot_plug (v : Bool → Stack.Term X U) :
    (tensorSlot A X).plug v = A.pair (v false) (v true) := by
  apply markedWire_ext
  rw [markedWire_plug, tensorSlot, DisjointWindows.markedWire_term, zero_add,
      finsum_eq_sum_of_fintype, Fintype.sum_bool,
    WindowPair.markedWire_pair, Window.markedWire_up, Window.markedWire_up, add_comm]
  rfl

lemma insert_false (v : Bool → Stack.Term X U) :
    (tensorSlot A X).partialSubstitution v false = A.left (v true) :=
  ((tensorSlot A X).test_partialSubstitution v false _ rfl
      (by rw [tensorSlot_plug, WindowPair.fill_left])).symm

lemma insert_true (v : Bool → Stack.Term X U) :
    (tensorSlot A X).partialSubstitution v true = A.right (v false) :=
  ((tensorSlot A X).test_partialSubstitution v true _ rfl
      (by rw [tensorSlot_plug, WindowPair.fill_right])).symm

lemma tensorSlot_commutesUpTo (W : FunctorialAction C) {f g : StripStroke C U} {i j}
    (hf : f.grade i) (hg : g.grade j) :
    W.applyContext (A.left g.tgt) f * W.applyContext (A.right f.src) g =
      koszulSign i j • (W.applyContext (A.right f.tgt) g * W.applyContext (A.left g.src) f) := by
  have h := W.swap (tensorSlot A X)
    (fun | false => f.src | true => g.src)
    (fun | false => f.tgt | true => g.tgt)
    (by decide : false ≠ true)
    (fun | false => fun n => (n rfl).elim | true => fun _ n => (n rfl).elim)
    f g rfl rfl rfl rfl hf hg
  rw [insert_false, insert_true, insert_true, insert_false] at h
  exact h

end Cabinet

namespace Whiskering

variable (i : Bool)

def tensorContext (g : Skein.CylinderReparam.OrderedPair) (k : Stack.Term X U) :
    Context X True (vacuumStrip U) (vacuumStrip U) :=
  match i with
  | false => (windows U g).left k
  | true => (windows U g).right k

lemma tensorContext_smoothFamily {k : P → Stack.Term X U} (hk : TermPlot k)
    {g : P → Skein.CylinderReparam.OrderedPair} (hl : SmoothSlots (fun p => (g p).l))
      (hr : SmoothSlots (fun p => (g p).r)) :
    TermPlot (fun p => tensorContext i (g p) (k p)) := by
  have w := DisjointWindows.term_smoothFamily (A := fun p => binaryWindows (windows U (g p)))
    (fun | false => hl.slotWindow U | true => hr.slotWindow U) X True
  have eq (p) : tensorContext i (g p) (k p) =
      (tensorSlot (windows U (g p)) X).partialSubstitution (fun _ => k p) i := by
    cases i
    · exact (insert_false _ (fun _ => k p)).symm
    · exact (insert_true _ (fun _ => k p)).symm
  rw [funext eq]
  exact w.partialSubstitution (y := fun p _ => k p) (fun _ => hk) i

abbrev extend (a b : Word X U) :=
  match i with
  | false => a ◆ b
  | true => b ◆ a

def tensorLayout (s : Layout a) (k : Layout b) (g : Skein.CylinderReparam.OrderedPair) : Layout (extend i a b) :=
  match i with
  | false => s.stack k g
  | true => k.stack s g

lemma tensorLayout_play (s : Layout a) (k : Layout b) (g : Skein.CylinderReparam.OrderedPair) :
    (tensorLayout i s k g).evaluate = (tensorContext i g k.evaluate).fill s.evaluate := by
  cases i <;> simp only [tensorLayout, Layout.evaluate_stack, tensorContext]
  · exact (WindowPair.fill_left ..).symm
  · exact (WindowPair.fill_right ..).symm

def tensorRealization (s : Realization a x) (k : Realization b y) (g : OrderedPair) :
    Realization (extend i a b) ((tensorContext i g y).fill x) :=
  ⟨tensorLayout i s.layout k.layout g, by rw [tensorLayout_play, s.equation, k.equation]⟩

lemma independentLayout
    (s s' : Layout a) (t t' : Layout b) (k k' : Layout c) (g h : OrderedPair)
    {f : Stack.Hom D a b} {v : Stack.Hom D (extend i a c) (extend i b c)}
    (eq : realizeHom (tensorLayout i s k g) (tensorLayout i t k g) v = W.applyContext
        (tensorContext i g k.evaluate) (realizeHom s t f))
    (e₁ : ∀ r : unitInterval,
      tensorLayout i (s.slide s' r) (k.slide k' r) (g.slide h r) =
        (tensorLayout i s k g).slide (tensorLayout i s' k' h) r)
    (e₂ : ∀ r : unitInterval,
      tensorLayout i (t.slide t' r) (k.slide k' r) (g.slide h r) =
        (tensorLayout i t k g).slide (tensorLayout i t' k' h) r) :
    realizeHom (tensorLayout i s' k' h) (tensorLayout i t' k' h) v = W.applyContext
      (tensorContext i h k'.evaluate) (realizeHom s' t' f) := by
  let m :
      MovingContext X True (fun _ : Topology.Prism.interval => vacuumStrip U)
        (fun _ => vacuumStrip U) 0 1 :=
    TermPath.reg 0 1 (tensorContext_smoothFamily i (Layout.SmoothLayouts.edge k k').evaluate (g := fun r => g.slide h r.val)
      (SmoothSlots.slide (SmoothIntervals.const (interval g.l)) (SmoothIntervals.const (interval h.l))
        (CategoryTheory.CategoryStruct.id Topology.Prism.interval))
      (SmoothSlots.slide (SmoothIntervals.const (interval g.r)) (SmoothIntervals.const (interval h.r))
        (CategoryTheory.CategoryStruct.id Topology.Prism.interval)))
  have l : m.lo = tensorContext i g k.evaluate := by
    change tensorContext i (g.slide h 0) (k.slide k' 0).evaluate = _
    rw [OrderedPair.slide_zero, Layout.slide_zero]
  have r : m.hi = tensorContext i h k'.evaluate := by
    change tensorContext i (g.slide h 1) (k.slide k' 1).evaluate = _
    rw [OrderedPair.slide_one, Layout.slide_one]
  have x₁ :
      m.fill (s.comparisonPath s') = (tensorLayout i s k g).comparisonPath
        (tensorLayout i s' k' h) :=
    TermPath.ext (funext fun p =>
      ((tensorLayout_play i _ _ _).symm.trans (congrArg Layout.evaluate (e₁ p))))
  have x₂ :
      m.fill (t.comparisonPath t') = (tensorLayout i t k g).comparisonPath
        (tensorLayout i t' k' h) :=
    TermPath.ext (funext fun p =>
      ((tensorLayout_play i _ _ _).symm.trans (congrArg Layout.evaluate (e₂ p))))
  have beam := (realizeHom_slotMotion s s' t t' f).apply m
  rw [l, r, x₁, x₂] at beam
  exact realizeHom_follows eq beam

def whiskerInLayout (s : Realization a x) (t : Realization b y) (k : Realization c z)
    (g : OrderedPair) :
    Morita.CohomologyMap (homComplex D a b) (homComplex D (extend i a c) (extend i b c)) :=
  (ofCoordinate D (tensorRealization i s k g) (tensorRealization i t k g)).comp
    ((W.act (tensorContext i g z)).comp (coordinate D s t))

lemma whiskerInLayout_realizeHom (s : Realization a x) (t : Realization b y) (k : Realization c z)
    (g : OrderedPair)
    (f : Stack.Hom D a b) :
    realizeHom (tensorLayout i s.layout k.layout g) (tensorLayout i t.layout k.layout g)
      (whiskerInLayout D i s t k g f) =
      W.applyContext (tensorContext i g z) (realizeHom s.layout t.layout f) := by
  rw [realizeHom_eq s t]
  exact realizeHom_ofCoordinate D (tensorRealization i s k g) (tensorRealization i t k g)
    (W.act _ (coordinate D s t f))

def whisker (c : Word X U) :
    Morita.CohomologyMap (homComplex D a b) (homComplex D (extend i a c) (extend i b c)) :=
  whiskerInLayout D i (Layout.center a).realization (Layout.center b).realization
    (Layout.center c).realization .half

variable {D}

lemma whisker_realizeHom (f : Stack.Hom D a b)
    (s : Layout a) (t : Layout b) (k : Layout c) (g : OrderedPair) :
    realizeHom (tensorLayout i s k g) (tensorLayout i t k g) (whisker D i c f) =
      W.applyContext (tensorContext i g k.evaluate) (realizeHom s t f) := by
  apply independentLayout D i s s t t k k .half
  · apply independentLayout D i (Layout.center a) s (Layout.center b) t (Layout.center c) k .half
    · exact whiskerInLayout_realizeHom D i (Layout.center a).realization
        (Layout.center b).realization (Layout.center c).realization .half f
    all_goals
      intro r
      rw [OrderedPair.slide_self]
      cases i <;> exact Layout.stack_slide ..
  all_goals
    intro r
    rw [Layout.slide_self, Layout.slide_self]
    cases i <;> exact Layout.slide_stack ..

lemma whisker_identity (D : Transport W True) (a c : Word X U) :
    whisker D i c (identity D a) = identity D (extend i a c) := by
  apply realizeHom_inj (tensorLayout i (Layout.center a) (Layout.center c) .half)
    (tensorLayout i (Layout.center a) (Layout.center c) .half)
  rw [whisker_realizeHom, realizeHom_identity, layoutTransport_id, W.applyContext_idArrow,
      realizeHom_identity, layoutTransport_id, tensorLayout_play]

lemma whisker_comp (d : Word X U) (f : Stack.Hom D b c) (g : Stack.Hom D a b) :
    whisker D i d (f ⋇ g) = whisker D i d f ⋇ whisker D i d g := by
  apply realizeHom_inj (tensorLayout i (Layout.center a) (Layout.center d) .half)
    (tensorLayout i (Layout.center c) (Layout.center d) .half)
  rw [realizeHom_comp _ (tensorLayout i (Layout.center b) (Layout.center d) .half),
      whisker_realizeHom, whisker_realizeHom, whisker_realizeHom,
    realizeHom_comp _ (Layout.center b), W.applyContext_mul]
  rfl

end Whiskering

variable {D}

def whiskerLeft (a : Word X U) :
    Morita.CohomologyMap (homComplex D b c) (homComplex D (a ◆ b) (a ◆ c)) :=
  Whiskering.whisker D true a

def whiskerRight (c : Word X U) :
    Morita.CohomologyMap (homComplex D a b) (homComplex D (a ◆ c) (b ◆ c)) :=
  Whiskering.whisker D false c

lemma whiskerLeft_comp (a : Word X U) (f : Stack.Hom D c d) (g : Stack.Hom D b c) :
    whiskerLeft a (f ⋇ g) = whiskerLeft a f ⋇ whiskerLeft a g :=
  Whiskering.whisker_comp true a f g

lemma whiskerRight_comp (d : Word X U) (f : Stack.Hom D b c) (g : Stack.Hom D a b) :
    whiskerRight d (f ⋇ g) = whiskerRight d f ⋇ whiskerRight d g :=
  Whiskering.whisker_comp false d f g

lemma whiskerLeft_identity (D : Transport W True) (a b : Word X U) :
    whiskerLeft a (identity D b) = identity D (a ◆ b) :=
  Whiskering.whisker_identity true D b a

lemma whiskerRight_identity (D : Transport W True) (a b : Word X U) :
    whiskerRight b (identity D a) = identity D (a ◆ b) :=
  Whiskering.whisker_identity false D a b

lemma realizeHom_whiskerLeft (f : Stack.Hom D a b) (k : Layout c) (s : Layout a) (t : Layout b)
    (g : OrderedPair) :
    realizeHom (k.stack s g) (k.stack t g) (whiskerLeft c f) =
      W.applyContext ((windows U g).right k.evaluate) (realizeHom s t f) :=
  Whiskering.whisker_realizeHom true f s t k g

lemma realizeHom_whiskerRight (f : Stack.Hom D a b) (s : Layout a) (t : Layout b) (k : Layout c)
    (g : OrderedPair) :
    realizeHom (s.stack k g) (t.stack k g) (whiskerRight c f) =
      W.applyContext ((windows U g).left k.evaluate) (realizeHom s t f) :=
  Whiskering.whisker_realizeHom false f s t k g

lemma realizeHom_graded (s : Layout a) (t : Layout b) {f : Stack.Hom D a b} {i}
    (h : Morita.Homogeneous i f) : (realizeHom s t f).grade i :=
  (coordinate D s.realization t.realization).map_degree h

lemma realizeHom_smul (s : Layout a) (t : Layout b) (f : Stack.Hom D a b) (r : ℂ) :
    realizeHom s t (r • f) = r • realizeHom s t f := by rw [realizeHom,map_smul]; rfl

lemma interchange {f : Stack.Hom D a b} {g : Stack.Hom D c d} {i j}
    (hf : Morita.Homogeneous i f) (hg : Morita.Homogeneous j g) :
    whiskerRight d f ⋇ whiskerLeft a g = koszulSign i j • (whiskerLeft b g ⋇ whiskerRight c f) := by
  apply realizeHom_inj ((Layout.center a).stack (Layout.center c) .half)
    ((Layout.center b).stack (Layout.center d) .half)
  rw [realizeHom_smul, realizeHom_comp _ ((Layout.center a).stack (Layout.center d) .half),
    realizeHom_comp _ ((Layout.center b).stack (Layout.center c) .half), realizeHom_whiskerRight, realizeHom_whiskerLeft, realizeHom_whiskerLeft, realizeHom_whiskerRight]
  have e :=
    tensorSlot_commutesUpTo (windows U .half) W (realizeHom_graded (Layout.center a)
        (Layout.center b) hf)
    (realizeHom_graded (Layout.center c) (Layout.center d) hg)
  rw [(realizeHom_route _ _ g).2, (realizeHom_route _ _ g).1, (realizeHom_route _ _ f).1,
      (realizeHom_route _ _ f).2] at e
  exact e

lemma interchangeL {f : Stack.Hom D a b} (hf : Morita.Homogeneous 0 f) (g : Stack.Hom D c d) :
    whiskerRight d f ⋇ whiskerLeft a g = whiskerLeft b g ⋇ whiskerRight c f := by
  induction g using (homComplex D c d).coh.cx.toGrading.induction with
  | A _ _ h k => rw [map_add,map_add,h,k,map_add,map_add,LinearMap.add_apply]
  | H _ _ hg => simpa using interchange hf (show Morita.Homogeneous _ _ from hg)

lemma interchangeR (f : Stack.Hom D a b) {g : Stack.Hom D c d} (hg : Morita.Homogeneous 0 g) :
    whiskerRight d f ⋇ whiskerLeft a g = whiskerLeft b g ⋇ whiskerRight c f := by
  induction f using (homComplex D a b).coh.cx.toGrading.induction with
  | A _ _ h k => rw [map_add,map_add,LinearMap.add_apply,h,k,map_add,map_add]
  | H _ _ hf => simpa using interchange (show Morita.Homogeneous _ _ from hf) hg

variable (D)

lemma realizeHom_zoom (f : Stack.Hom D a b) (s : Layout a) (t : Layout b)
    (g : Skein.CylinderReparam.Interval) :
    realizeHom (s.rescale g) (t.rescale g) f =
      W.applyContext ((slotWindow U g).hole X True) (realizeHom s t f) := by
  let m :
      MovingContext X True (fun _ : Topology.Prism.interval => vacuumStrip U)
        (fun _ => vacuumStrip U) 0 1 :=
    TermPath.reg 0 1 <|
      ((SmoothSlots.slide (g := fun _ => 1) (k := fun _ => g)
        (SmoothIntervals.const _) (SmoothIntervals.const _) (CategoryTheory.CategoryStruct.id Topology.Prism.interval)).slotWindow U).hole X True
  have lanes {c : Word X U} (w : Layout c) :
      m.fill (TermPath.const 0 1 w.evaluate) = w.comparisonPath (w.rescale g) := by
    refine TermPath.ext (funext fun r => ?_)
    change ((slotWindow U (Interval.slide 1 g r.val)).hole X True).fill w.evaluate =
      (w.slide (w.rescale g) r).evaluate
    rw [Window.fill, ← Layout.evaluate_rescale, Layout.slide_rescale, Layout.rescale_one]
  have beam :=
    (Transport.Parallel.const D (0 : Topology.Prism.interval) 1 (realizeHom s t f)).apply m
  rw [(realizeHom_route _ _ f).1, (realizeHom_route _ _ f).2, lanes, lanes] at beam
  have lo : m.lo = Context.id X _ := by
    change (slotWindow U (Interval.slide 1 g 0)).hole X True = _
    rw [Interval.slide_zero, slotWindow_one]
    apply Context.test s.evaluate s.evaluate
    · rw [Window.hole_e, Context.id_e]; rfl
    · rw [Window.fill, Window.up_id, Context.fill_id]
  have hi : m.hi = (slotWindow U g).hole X True := by
    change (slotWindow U (Interval.slide 1 g 1)).hole X True = _
    rw [Interval.slide_one]
  rw [lo, hi, W.applyContext_id] at beam
  exact (realizeHom_slotMotion ..).unique beam

variable {D}

lemma whiskerLeft_nil (f : Stack.Hom D a b) : whiskerLeft nil f = f := by
  let g : OrderedPair := .half
  let n : Layout (nil : Word X U) := .nil
  have e : (windows U g).right n.evaluate = (slotWindow U g.r).hole X True := by
    rw [show n.evaluate = _ from Layout.evaluate_nil]
    apply Context.test (empty X True _) (empty X True _)
    · rw [WindowPair.right_e, Window.hole_e]; rfl
    · rw [WindowPair.fill_right, WindowPair.pair_empty, Window.fill, Window.up_empty]
  apply realizeHom_inj (n.stack (Layout.center a) g) (n.stack (Layout.center b) g)
  rw [realizeHom_whiskerLeft, e]
  exact (realizeHom_zoom D f _ _ g.r).symm

lemma whiskerRight_nil (f : Stack.Hom D a b) : whiskerRight nil f = f := by
  let g : OrderedPair := .half
  have e : (windows U g).left (empty X True _) = (slotWindow U g.l).hole X True := by
    apply Context.test (empty X True _) (empty X True _)
    · rw [WindowPair.left_e, Window.hole_e]; rfl
    · rw [WindowPair.fill_left, WindowPair.pair_empty, Window.fill, Window.up_empty]
  apply realizeHom_inj ((Layout.center a).stack .nil g) ((Layout.center b).stack .nil g)
  rw [realizeHom_whiskerRight, Layout.evaluate_nil, e, Layout.stack_nil, Layout.stack_nil,
      realizeHom_zoom]

private def InWindow (W : FunctorialAction C) (g : Skein.CylinderReparam.Interval)
    (u v : StripStroke C U) :
    Prop :=
  ∃ k : Context X True (vacuumStrip U) (vacuumStrip U),
    k.placements () = (slotWindow U g).e ∧ v = W.applyContext k u

private lemma InWindow.push {g h} {u v w : StripStroke C U}
    (hu : InWindow W g u v) (hv : InWindow W h v w) :
    InWindow W (h*g) u w := by
  obtain ⟨k, lg, rfl⟩ := hu
  obtain ⟨j, lh, rfl⟩ := hv
  exact ⟨j.pre k, by rw [Context.pre_e, lg, lh, slotWindow_mul]; rfl, (W.applyContext_pre ..).symm⟩

private lemma front (f : Stack.Hom D a b) (k : Layout c) (s : Layout a) (t : Layout b)
    (g : OrderedPair) :
    InWindow W g.r (realizeHom s t f) (realizeHom (k.stack s g) (k.stack t g) (whiskerLeft c f)) :=
  ⟨(windows U g).right k.evaluate, (windows U g).right_e _, realizeHom_whiskerLeft ..⟩

private lemma back (f : Stack.Hom D a b) (s : Layout a) (t : Layout b) (k : Layout c)
    (g : OrderedPair) :
    InWindow W g.l (realizeHom s t f) (realizeHom (s.stack k g) (t.stack k g) (whiskerRight c f)) :=
  ⟨(windows U g).left k.evaluate, (windows U g).left_e _, realizeHom_whiskerRight ..⟩

private lemma inWindowEq {s s' : Layout a} {t t' : Layout b} {g h} {u : StripStroke C U}
    {f f' : Stack.Hom D a b}
    (hf : InWindow W g u (realizeHom s t f)) (hf' : InWindow W h u (realizeHom s' t' f'))
    (m : g = h) (l : s = s') (r : t = t') : f = f' := by
  cases l; cases r; cases m
  obtain ⟨k, ek, x⟩ := hf
  obtain ⟨j, ej, y⟩ := hf'
  have q : (W.applyContext k u).src = (W.applyContext j u).src := by rw [← x,← y]; rfl
  exact realizeHom_inj s t (by rw [x, y, Context.test u.src u.src (ek.trans ej.symm) q])

open Layout

lemma whiskerLeft_whiskerLeft (a b : Word X U) (f : Stack.Hom D c d) :
    whiskerLeft a (whiskerLeft b f) = whiskerLeft (a ◆ b) f :=
  (inWindowEq (front f ((center a).stack (center b) .half) (center c) (center d) .late)
    ((front f (center b) (center c) (center d) .half).push
      (front _ (center a) _ _ .early))
    thirds_align.right (thirds_align.stack_stack ..) (thirds_align.stack_stack ..)).symm

lemma whiskerRight_whiskerRight (c d : Word X U) (f : Stack.Hom D a b) :
    whiskerRight d (whiskerRight c f) = whiskerRight (c ◆ d) f :=
  inWindowEq ((back f (center a) (center b) (center c) .half).push
    (back _ _ _ (center d) .late))
    (back f (center a) (center b) ((center c).stack (center d) .half) .early)
    thirds_align.left (thirds_align.stack_stack ..) (thirds_align.stack_stack ..)

lemma whiskerRight_whiskerLeft (a d : Word X U) (f : Stack.Hom D b c) :
    whiskerRight d (whiskerLeft a f) = whiskerLeft a (whiskerRight d f) :=
  inWindowEq ((front f (center a) (center b) (center c) .half).push
      (back _ _ _ (center d) .late))
    ((back f (center b) (center c) (center d) .half).push
      (front _ (center a) _ _ .early))
    thirds_align.middle (thirds_align.stack_stack ..) (thirds_align.stack_stack ..)

end Sweep.Stack

end

end OAI.Geometry.ExoticSphere
