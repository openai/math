import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.Geometry.Skein.CylinderReparam.SlideCancellation

/-!
Spacing isomorphisms compare cylinder endpoints. Padding a moving crossing reduces its monodromy to
the corresponding frame loop.
-/

/-! Spacing isomorphisms and coherence in any `CylinderAlgebra`. Only exact-matching dot
endpoints here. -/

namespace OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {e d c : Cylinder.Boundary h Y}
    {x x' : DecoratedTangle e.signature} {y y' : DecoratedTangle d.signature}
      {z z' : DecoratedTangle c.signature}
    (A : CylinderAlgebra h)

def verticalComposition (e : Cylinder.Boundary h Y) : PathAction e where
  Hom := A.Hom
  id := A.one
  mul := fun g f => g ⋄ f
  left := Morita.id_cohomComp
  right := Morita.cohomComp_id
  assoc := Morita.cohomComp_assoc
  transport := A.trace
  constant := A.constant
  square := A.square

abbrev VerticalTransport (f : A.Hom x x') (i : RelativeMarks Y) (t u : Intervals) :=
  (A.verticalComposition e).RepresentsSlide f i t u

variable [IntervalOperations]

abbrev span (f : A.Hom x x') (g : A.Hom y y')
    (ed : e.tgt = d.src) (p : OrderedPair) :
    A.Hom (concat x y ed p) (concat x' y' ed p) :=
  A.send₂ (joinOp ed p) f g

abbrev leftUnit (x : DecoratedTangle e.signature) :=
  A.iso (unitorL x)

abbrev rightUnit (x : DecoratedTangle e.signature) :=
  A.iso (unitorR x)

abbrev phase (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (p q : OrderedPair) :=
  A.iso (concatPath x y ed p q)

def link (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (z : DecoratedTangle c.signature)
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) :
    Morita.CohomologyIso (A.cat _) (concat (concat x y ed .half) z dc .half)
      (concat x (concat y z dc .half) ed .half) :=
  (A.iso (associateFirst x y z ed dc)).trans (A.iso (associateLast x y z ed dc))

lemma phase_natural (f : A.Hom x x') (g : A.Hom y y')
    (ed : e.tgt = d.src) (p q : OrderedPair) :
    (A.phase x' y' ed p q).val ⋄ A.span f g ed p =
      A.span f g ed q ⋄ (A.phase x y ed p q).val :=
  A.send₂_operationPath _ _ _
    (joinFamily (fun _ => ed) (show IsCompact unitIntervalSet from isCompact_Icc)
      (.of_signature (.const _)) (.of_signature (.const _)) (OrderedPair.slide_family p q))
    (congrArg (joinOp ed) (OrderedPair.slide_zero p q))
    (congrArg (joinOp ed) (OrderedPair.slide_one p q))
    (concatPath x y ed p q) (concatPath x' y' ed p q)
    (fun _ _ => rfl) (fun _ _ => rfl)
    f g

lemma span_trace (j : ObjectPath x x') (k : ObjectPath y y')
    (ed : e.tgt = d.src) (p : OrderedPair) :
    A.span (A.trace j) (A.trace k) ed p = A.trace (joint j k ed p) :=
  A.send₂_trace _ _ _ _ (fun _ _ => rfl)

omit [IntervalOperations] in
private lemma same {F G : Unary e.signature e.signature} (x : DecoratedTangle e.signature)
    (hp : (F.placements ()).f = (G.placements ()).f)
    (ex : applyUnary F x = applyUnary G x) : F = G := by
  have he : F.placements = G.placements := by
    funext i
    have ef {p q : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y.cylinder.inside}
        (h : p.f = q.f) :
        p = q := by
      cases p; cases q; cases h; rfl
    exact ef hp
  exact Insertion.insertionSample_ext he (fun _ => x) ex

private lemma fit_id (x : DecoratedTangle e.signature) : rescaleOp e 1 = selfOp e.signature := by
  refine same x ?_ (rescale_one x)
  rw [(rescaleSpec e 1).place]
  funext z
  exact Prod.ext rfl (Subtype.ext (LittleDisks.LittleDisk.one_f _))

private def operationPathL (x : DecoratedTangle e.signature) :
    OperationPath (slotR (joinOp (e := .unit e.src) (d := e) rfl .half) (constantDecoration e.src))
      (selfOp e.signature) :=
  { rescaleIsotopy e OrderedPair.half.r 1 with
    start := (rescaleIsotopy e OrderedPair.half.r 1).start.trans
      (same x ((rescaleSpec ..).place.trans ((joinSpec ..).placeR).symm)
        (constantDecoration_concat ..).symm)
    finish := (rescaleIsotopy e OrderedPair.half.r 1).finish.trans (fit_id x) }

private def operationPathR (x : DecoratedTangle e.signature) :
    OperationPath (slotL (joinOp (e := e) (d := .unit e.tgt) rfl .half) (constantDecoration e.tgt))
      (selfOp e.signature) :=
  { rescaleIsotopy e OrderedPair.half.l 1 with
    start := (rescaleIsotopy e OrderedPair.half.l 1).start.trans
      (same x ((rescaleSpec ..).place.trans ((joinSpec ..).placeL).symm)
        (concat_constantDecoration ..).symm)
    finish := (rescaleIsotopy e OrderedPair.half.l 1).finish.trans (fit_id x) }

lemma one_span (x : DecoratedTangle e.signature) (g : A.Hom y y')
    (ed : e.tgt = d.src) (p : OrderedPair) :
    A.span (A.one x) g ed p = A.send (slotR (joinOp ed p) x) g :=
  A.one_send₂ (joinOp (e := e) (d := d) ed p) x g

lemma span_one (f : A.Hom x x') (y : DecoratedTangle d.signature)
    (ed : e.tgt = d.src) (p : OrderedPair) :
    A.span f (A.one y) ed p = A.send (slotL (joinOp ed p) y) f :=
  A.send₂_one (joinOp (e := e) (d := d) ed p) f y

lemma leftUnit_natural (f : A.Hom x x') :
    (A.leftUnit x').val ⋄ A.span (A.one (constantDecoration e.src)) f rfl .half =
      f ⋄ (A.leftUnit x).val := by
  rw [one_span]
  exact (A.natural (operationPathL x) f).trans (congrArg (· ⋄ (A.leftUnit x).val) (A.self f))

lemma rightUnit_natural (f : A.Hom x x') :
    (A.rightUnit x').val ⋄ A.span f (A.one (constantDecoration e.tgt)) rfl .half =
      f ⋄ (A.rightUnit x).val := by
  rw [span_one]
  exact (A.natural (operationPathR x) f).trans (congrArg (· ⋄ (A.rightUnit x).val) (A.self f))

omit [IntervalOperations] in
private lemma factorL {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {c : Background h N}
    (F : Unary b c) {p q r : DecoratedTangle b} {u : DecoratedTangle c}
    (f : A.Hom q r) (g : A.Hom p q) (k : A.Hom u (applyUnary F p)) :
    A.send F (f ⋄ g) ⋄ k = A.send F f ⋄ (A.send F g ⋄ k) := by
  rw [A.mul, Morita.cohomComp_assoc]

private lemma splitL (f : A.Hom x x') (g : A.Hom y y') (k : A.Hom z z')
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) (r s : OrderedPair) :
    let J := joinOp ed r
    let K := joinOp (e := e.seq d ed) (d := c) dc s
    A.span (A.span f g ed r) k dc s =
      A.send (nest (slotL K z') (slotL J y')) f ⋄
        (A.send (nest (slotL K z') (slotR J x)) g ⋄
          A.send (slotR K (concat x y ed r)) k) := by
  intro J K
  rw [nested, nested]
  exact A.factorL (slotL K z') (A.send (slotL J y') f) (A.send (slotR J x) g)
    (A.send (slotR K (concat x y ed r)) k)

omit [IntervalOperations] in
private lemma factorR {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M}
    {c : Background h N}
    (F : Unary b c) {p q r : DecoratedTangle b} {u : DecoratedTangle c}
    (f : A.Hom (applyUnary F r) u) (g : A.Hom q r) (k : A.Hom p q) :
    f ⋄ A.send F (g ⋄ k) = f ⋄ (A.send F g ⋄ A.send F k) := by
  rw [A.mul]

private lemma splitR (f : A.Hom x x') (g : A.Hom y y') (k : A.Hom z z')
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) (r s : OrderedPair) :
    let J := joinOp dc s
    let K := joinOp (e := e) (d := d.seq c dc) ed r
    A.span f (A.span g k dc s) ed r =
      A.send (slotL K (concat y' z' dc s)) f ⋄
        (A.send (nest (slotR K x) (slotL J z')) g ⋄
          A.send (nest (slotR K x) (slotR J y)) k) := by
  intro J K
  rw [nested, nested]
  exact A.factorR (slotR K x) (A.send (slotL K (concat y' z' dc s)) f)
    (A.send (slotL J z') g) (A.send (slotR J y) k)

def HasIntervalPlacement (F : Unary e.signature c.signature) (a : Interval) : Prop :=
  (F.placements ()).f = Prod.map id a.bandMap

lemma withL (y : DecoratedTangle d.signature) (ed : e.tgt = d.src) (r : OrderedPair) :
    HasIntervalPlacement (slotL (joinOp ed r) y) r.l :=
  (joinSpec ..).placeL

lemma withR (x : DecoratedTangle e.signature) (ed : e.tgt = d.src) (r : OrderedPair) :
    HasIntervalPlacement (slotR (joinOp ed r) x) r.r :=
  (joinSpec ..).placeR

omit [IntervalOperations] in
lemma HasIntervalPlacement.nest {F : Unary e.signature d.signature} {G : Unary d.signature c.signature}
    {a b : Interval}
    (hb : HasIntervalPlacement G b) (ha : HasIntervalPlacement F a) : HasIntervalPlacement (nest G F) (b*a) := by
  unfold HasIntervalPlacement at *
  rw [nest_e]
  funext t
  change (G.placements ()).f ((F.placements ()).f _) = _
  rw [hb, ha]
  exact Prod.ext rfl (Subtype.ext (b.mul_f ..).symm)

omit [IntervalOperations] in
lemma agrees_of_intervalPlacement {F G : Unary e.signature c.signature} {a b : Interval}
    (f : A.Hom x x') (h : applyUnary F x = applyUnary G x)
    (ha : HasIntervalPlacement F a) (hb : HasIntervalPlacement G b) (eq : a = b) :
    A.Agrees (A.send F f) (A.send G f) := by
  cases eq
  exact A.agrees_send F G f (Eq.trans ha (Eq.symm hb)) x h

lemma agrees_align {a b u v : OrderedPair}
    (l : b.l * a.l = u.l) (m : b.l * a.r = u.r * v.l) (r : b.r = u.r * v.r)
    (f : A.Hom x x') (g : A.Hom y y') (k : A.Hom z z')
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) :
    A.Agrees (A.span (A.span f g ed a) k dc b) (A.span f (A.span g k dc v) ed u) := by
  rw [splitL, splitR]
  refine Agrees.mul ?_ (Agrees.mul ?_ ?_)
  · exact A.agrees_of_intervalPlacement f (align l m r x y' z' ed dc)
      ((withL (e := e.seq d ed) z' dc b).nest (withL y' ed a))
      (withL (concat y' z' dc v) ed u) l
  · exact A.agrees_of_intervalPlacement g (align l m r x y z' ed dc)
      ((withL (e := e.seq d ed) z' dc b).nest (withR x ed a))
      ((withR (d := d.seq c dc) x ed u).nest (withL z' dc v)) m
  · exact A.agrees_of_intervalPlacement k (align l m r x y z ed dc)
      (withR (concat x y ed a) dc b)
      ((withR (d := d.seq c dc) x ed u).nest (withR y dc v)) r

lemma link_val (x : DecoratedTangle e.signature) (y : DecoratedTangle d.signature)
    (z : DecoratedTangle c.signature)
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) :
    (A.link x y z ed dc).val =
      (A.phase x (concat y z dc .half) ed .early .half).val ⋄
        (A.eqArrow (thirds x y z ed dc) ⋄
          (A.phase (concat x y ed .half) z dc .half .late).val) :=
  congrArg (fun a => A.trace (associateLast x y z ed dc) ⋄ a)
    ((A.verticalComposition _).transport_end
      (concatPath (concat x y ed .half) z dc .half .late)
      (associateFirst x y z ed dc) (thirds x y z ed dc) rfl)

omit [IntervalOperations] in
private lemma paste_link {I : Type} {D : Morita.IndexedCategory I} {i j k l i' j' k' l' : I}
    {f : D.cohomHom i j} {g : D.cohomHom j k} {h : D.cohomHom k l}
    {f' : D.cohomHom i' j'} {g' : D.cohomHom j' k'} {h' : D.cohomHom k' l'}
    {a : D.cohomHom i i'} {b : D.cohomHom j j'} {c : D.cohomHom k k'} {d : D.cohomHom l l'}
    (e : f' ⋄ a = b ⋄ f) (m : g' ⋄ b = c ⋄ g) (r : h' ⋄ c = d ⋄ h) :
    (h' ⋄ (g' ⋄ f')) ⋄ a = d ⋄ (h ⋄ (g ⋄ f)) :=
  (paste_across (paste_across e.symm m.symm) r.symm).symm

lemma link_natural (f : A.Hom x x') (g : A.Hom y y') (k : A.Hom z z')
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) :
    (A.link x' y' z' ed dc).val ⋄ A.span (A.span f g ed .half) k dc .half =
      A.span f (A.span g k dc .half) ed .half ⋄ (A.link x y z ed dc).val := by
  rw [link_val, link_val]
  exact paste_link
    (A.phase_natural (A.span f g ed .half) k dc .half .late)
    ((A.agrees_align OrderedPair.alignL OrderedPair.alignM OrderedPair.alignR f g k ed dc).square
      (thirds x y z ed dc) (thirds x' y' z' ed dc))
    (A.phase_natural f (A.span g k dc .half) ed .early .half)

variable {i j k : RelativeMarks Y} {t u v : Intervals}

omit [IntervalOperations] in
lemma verticalTransport_one (hx : Realizes x i t) : A.VerticalTransport (A.one x) i t t :=
  (A.verticalComposition e).id_representsSlide hx

variable {x'' : DecoratedTangle e.signature} {A}

lemma VerticalTransport.after {f : A.Hom x x'} {g : A.Hom x' x''}
    (hg : A.VerticalTransport g i u v) (hf : A.VerticalTransport f i t u) :
    A.VerticalTransport (g ⋄ f) i t v :=
  hg.mul hf

lemma VerticalTransport.back {a : Morita.CohomologyIso (A.cat e.signature) x x'}
    (h : A.VerticalTransport a.val i t u) : A.VerticalTransport a.inv i u t :=
  h.inv a.inverse_laws.2

lemma VerticalTransport.span {t' u' : Intervals}
    {f : A.Hom x x'} {g : A.Hom y y'}
    (hf : A.VerticalTransport f i t t') (hg : A.VerticalTransport g j u u')
    (ed : e.tgt = d.src) (p : OrderedPair) :
    A.VerticalTransport (A.span f g ed p) (i++j)
      (Intervals.orderedPair t u p) (Intervals.orderedPair t' u' p) :=
  PathAction.join_representsSlide (B := A.verticalComposition e) (C := A.verticalComposition d)
    (ed := ed) (A.verticalComposition (e.seq d ed))
    p (fun f g => A.span f g ed p)
    (fun r s => A.span_trace r s ed p) hf hg

variable (A)

lemma verticalTransport_leftUnit (hx : Realizes x i t) :
    A.VerticalTransport (A.leftUnit x).val i (Intervals.orderedPair [] t .half) t :=
  (A.verticalComposition e).left_representsSlide hx

lemma verticalTransport_rightUnit (hx : Realizes x i t) :
    A.VerticalTransport (A.rightUnit x).val i (Intervals.orderedPair t [] .half) t :=
  (A.verticalComposition e).right_representsSlide hx

lemma verticalTransport_phase (hx : Realizes x i t) (hy : Realizes y j u)
    (ed : e.tgt = d.src) (p q : OrderedPair) :
    A.VerticalTransport (A.phase x y ed p q).val (i++j) (Intervals.orderedPair t u p)
      (Intervals.orderedPair t u q) :=
  (A.verticalComposition (e.seq d ed)).concat_representsSlide hx hy p q

lemma verticalTransport_link (hx : Realizes x i t) (hy : Realizes y j u) (hz : Realizes z k v)
    (ed : e.tgt = d.src) (dc : d.tgt = c.src) :
    A.VerticalTransport (A.link x y z ed dc).val (i++j++k)
      (Intervals.orderedPair (Intervals.orderedPair t u .half) v .half)
      (Intervals.orderedPair t (Intervals.orderedPair u v .half) .half) :=
  (A.verticalComposition ((e.seq d ed).seq c dc)).assoc_representsSlide hx hy hz

def pathIso (hx : Realizes x i t) (hx' : Realizes x' i u) :
    Morita.CohomologyIso (A.cat e.signature) x x' :=
  A.iso (PathAction.realization_path hx hx').choose

lemma verticalTransport_pathIso (hx : Realizes x i t) (hx' : Realizes x' i u) :
    A.VerticalTransport (A.pathIso hx hx').val i t u :=
  ⟨hx, hx', (PathAction.realization_path hx hx').choose, rfl,
    fun r _ => (PathAction.realization_path hx hx').choose_spec r⟩

end

end OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra

/-! ## Frame-loop test -/

namespace OAI.Geometry.Skein.WeightedTangle.DiskComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita

abbrev Points := Configuration Manifold.Collars.planeDisk

abbrev Tangle (p q : Points) := DecoratedTangle (Boundary.bare p q).signature

variable {a b c d p q r s : Points}

/-- Reframing (on unrestricted height). -/
def EquivalentFramings (x : DiskComposition.Tangle p q) (y : DiskComposition.Tangle r s) :
    Prop := ∀ z,
  ∃ L : Skein.Euclidean 2 →ₗ[ℝ] Skein.Euclidean 2, 0 < L.det ∧ ∀ v, y.flat.field.frame z v =
    L (x.flat.field.frame z v)

abbrev vertical (p : Points) : DiskComposition.Tangle p p := constantDecoration (unphasedBoundary p)

variable [IntervalOperations]

abbrev stack (x : DiskComposition.Tangle p q) (y : DiskComposition.Tangle q r) :
    DiskComposition.Tangle p r :=
  concat x y rfl .half

lemma EquivalentFramings.stack {x : DiskComposition.Tangle p q} {u : DiskComposition.Tangle q r}
    {y : DiskComposition.Tangle a b} {v : DiskComposition.Tangle b c}
    (i : EquivalentFramings x y) (j : EquivalentFramings u v) :
    EquivalentFramings (stack x u) (stack y v) := by
  intro z
  simp only [DiskComposition.stack, Field.frame]
  rcases le_total z.2 OrderedPair.half.r.lo with l|l
  · rw [concat_left _ _ _ _ _ l, concat_left _ _ _ _ _ l,
      Interval.pushMark_def, Interval.pushMark_def]
    obtain ⟨L, m, e⟩ := i (Prod.map id OrderedPair.half.l.toHomothety⁻¹.f z)
    exact ⟨L, m, fun _ => e _⟩
  have h := OrderedPair.half.le.trans l
  rw [concat_right _ _ _ _ _ h, concat_right _ _ _ _ _ h,
    Interval.pushMark_def, Interval.pushMark_def]
  obtain ⟨L, m, e⟩ := j (Prod.map id OrderedPair.half.r.toHomothety⁻¹.f z)
  exact ⟨L, m, fun _ => e _⟩

variable (C : CylinderAlgebra .bare)

abbrev stackHom {x y : DiskComposition.Tangle p q} {u v : DiskComposition.Tangle q r}
    (f : C.Hom x y) (g : C.Hom u v) :
    C.Hom (stack x u) (stack y v) := C.span f g rfl .half

abbrev wrap (l : DiskComposition.Tangle p q) (r : DiskComposition.Tangle a s)
    (x : DiskComposition.Tangle q a) :
    DiskComposition.Tangle p s :=
  stack (stack l x) r

abbrev whiskerHom (l : DiskComposition.Tangle p q) (r : DiskComposition.Tangle a s)
    {x y : DiskComposition.Tangle q a} (f : C.Hom x y) :
    C.Hom (wrap l r x) (wrap l r y) :=
  stackHom C (stackHom C (C.one l) f) (C.one r)

variable {x y : DiskComposition.Tangle p q} {l l' : DiskComposition.Tangle p p}
  {r r' : DiskComposition.Tangle q q}

omit [IntervalOperations] in
private lemma cancel {z : DiskComposition.Tangle p q} (i : Morita.CohomologyIso (C.cat _) z x)
    {f g : C.Hom x y}
    (h : f ⋄ i.val = g ⋄ i.val) : f = g := by
  replace h := congrArg (fun a => a ⋄ i.inv) h
  simpa only [Morita.cohomComp_assoc, i.inverse_laws.1, Morita.cohomComp_id] using h

lemma left_cancel {f g : C.Hom x y}
    (h : stackHom C (C.one (vertical p)) f = stackHom C (C.one (vertical p)) g) : f = g := by
  apply cancel C (C.leftUnit x)
  rw [← C.leftUnit_natural, ← C.leftUnit_natural]
  exact congrArg _ h

lemma right_cancel {f g : C.Hom x y}
    (h : stackHom C f (C.one (vertical q)) = stackHom C g (C.one (vertical q))) : f = g := by
  apply cancel C (C.rightUnit x)
  rw [← C.rightUnit_natural, ← C.rightUnit_natural]
  exact congrArg _ h

omit [IntervalOperations] in
def RestrictsFraming {x' : DiskComposition.Tangle p q} (j : ObjectPath x x') : Prop :=
  ∀ t ∈ unitIntervalSet, EquivalentFramings x (j.curve t)

def CompatibleWithStack (p q : Points) : Prop :=
  ∀ {x y : DiskComposition.Tangle p q} {l l' : DiskComposition.Tangle p p}
    {r r' : DiskComposition.Tangle q q}
    (f : C.Hom x y), EquivalentFramings l l' → EquivalentFramings r r' →
      ∀ (j : ObjectPath (wrap l r x) (wrap l' r' x))
        (k : ObjectPath (wrap l r y) (wrap l' r' y)),
        RestrictsFraming j → RestrictsFraming k → C.trace k ⋄ whiskerHom C l r f =
          whiskerHom C l' r' f ⋄ C.trace j

variable {C}

lemma CompatibleWithStack.uniq (h : CompatibleWithStack C p q) (a : EquivalentFramings l l')
    (b : EquivalentFramings r r')
    (j : ObjectPath (wrap l r x) (wrap l' r' x))
    (k : ObjectPath (wrap l r y) (wrap l' r' y))
    (hj : RestrictsFraming j) (hk : RestrictsFraming k) (hl : l = vertical p) (hr : r = vertical q)
    {f g : C.Hom x y}
    (e : C.trace k ⋄ whiskerHom C l r f = whiskerHom C l' r' g ⋄ C.trace j) :
    f = g := by
  rw [← h g a b j k hj hk] at e
  have n := congrArg (C.trace k.reverse ⋄ ·) e
  rw [← Morita.cohomComp_assoc, ← Morita.cohomComp_assoc, C.cancels, Morita.id_cohomComp,
      Morita.id_cohomComp] at n
  subst l r
  exact left_cancel C (right_cancel C n)

lemma stackHom_map {D : CylinderAlgebra .bare} (m : AlgebraMap anywhere C D)
    {u v : DiskComposition.Tangle q c} (f : C.Hom x y) (g : C.Hom u v) :
    m.map trivial (stackHom C f g) = stackHom D (m.map trivial f) (m.map trivial g) :=
  m.send₂ trivial trivial trivial
    (joinOp (e := Boundary.bare p q) (d := Boundary.bare q c) rfl .half) f g

lemma CompatibleWithStack.map {D : CylinderAlgebra .bare} (h : CompatibleWithStack C p q)
    (m : AlgebraMap anywhere C D)
    (full : ∀ x y : DiskComposition.Tangle p q, Surjective (m.map (x := x) (y := y) trivial)) :
    CompatibleWithStack D p q := by
  intro x y l l' r r' f a b j k hj hk
  obtain ⟨g, rfl⟩ := full x y f
  have i := congrArg (m.map trivial) (h g a b j k hj hk)
  rw [m.mul, m.mul, m.trace, m.trace] at i
  have e (l : DiskComposition.Tangle p p) (r : DiskComposition.Tangle q q) :
      m.map trivial (whiskerHom C l r g) = whiskerHom D l r (m.map trivial g) := by
    unfold whiskerHom
    rw [stackHom_map, stackHom_map, m.one, m.one]
  rw [e, e] at i
  exact i

end

end OAI.Geometry.Skein.WeightedTangle.DiskComposition
