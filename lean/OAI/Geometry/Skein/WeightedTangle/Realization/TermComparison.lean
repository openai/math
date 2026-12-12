import OAI.Geometry.Skein.WeightedTangle.LabelMaps
import OAI.Geometry.Skein.WeightedTangle.Realization.InputSquares
import OAI.Geometry.Skein.WeightedTangle.Realization.LabelRestriction

/-!
Isomorphisms at the inputs lift to comparison arrows on terms and to transformations of evaluations.
-/

/-! Strict algebra of `StationaryOp`. -/

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

abbrev Values := {M : Manifold.Collars.CollaredPiece 2} → Site M → Type w

structure OperationAction (D : Values.{w}) where
  ok {M : Manifold.Collars.CollaredPiece 2} {s : Site M} : D s → Prop
  run {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
      {t : ∀ i, Site (L i)} {s : Site M}
      (A : StationaryOp t s) (x : ∀ i, D (t i)) : D s
  ok_run {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
      {t : ∀ i, Site (L i)} {s : Site M}
      (A : StationaryOp t s) {x : ∀ i, D (t i)} (h : ∀ i, ok (x i)) : ok (run A x)
  var {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}
      (i) {x : ∀ i, D (t i)} (h : ∀ j, ok (x j)) :
      run (.var t i) x = x i
  sub {M : Manifold.Collars.CollaredPiece 2} {n m : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {R : Fin m → Manifold.Collars.CollaredPiece 2}
      {s : Site M} {t : ∀ i, Site (L i)} {v : ∀ i, Site (R i)}
      (A : StationaryOp t s) (B : ∀ i, StationaryOp v (t i)) (g)
      {x : ∀ i, D (v i)} (h : ∀ i, ok (x i)) :
      run (A.sub B g) x = run A (fun i => run (B i) x)

variable {D : Values.{w}}

structure TermAlgebra (X : Labels) (r : OperationAction D) where
  read {M : Manifold.Collars.CollaredPiece 2} {s : Site M} : ClosedTerm X True s → D s
  ok {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {x : ClosedTerm X True s}
    (h : x.HasFiniteFibers True) : r.ok (read x)
  join {M : Manifold.Collars.CollaredPiece 2} {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2}
      {t : ∀ i, Site (L i)} {s : Site M}
      (A : StationaryOp t s) {x : ∀ i, ClosedTerm X True (t i)}
      (h : ∀ i, (x i).HasFiniteFibers True) :
    read (A.join x) = r.run A (fun i => read (x i))

namespace OperationAction

theorem lift (r : OperationAction D)
    (nonempty : ∀ {M : Manifold.Collars.CollaredPiece 2} (s : Site M), Nonempty (D s))
    (a : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M}, X s → D s)
    (ha : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : X s), r.ok (a x)) :
    ∃ v : TermAlgebra X r, ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : X s),
      v.read (.atom X x) = a x := by
  let row (d : FiniteLabels X) := fun i => a (d.name i)
  have ok (d : FiniteLabels X) : ∀ i, r.ok (row d i) :=
    fun i => ha _
  have exists_val {M} {s : Site M} (x : ClosedTerm X True s) :
      ∃ v : D s, ∀ (d : FiniteLabels X) (A : StationaryOp d.site s),
        A.join d.line = x → v = r.run A (row d) := by
    by_cases h : x.HasFiniteFibers True
    · obtain ⟨e, B, full, eq⟩ := spell h
      refine ⟨r.run B (row e), fun d A eq' => ?_⟩
      obtain ⟨c, f⟩ := (align d e A B full (eq'.trans eq.symm)).exists
      induction e, c using LabelRestriction.byTake
      rename_i n ρ inj
      rw [f, LabelRestriction.push_take, StationaryOp.send, r.sub _ _ _ (ok d),
        funext (fun i => r.var (ρ i) (ok d))]
    · obtain ⟨w⟩ := nonempty s
      exact ⟨w, fun d A k => (h (k ▸ A.join_hasFiniteFibers
              (fun _ => Term.HasFiniteFibers.atom _))).elim⟩
  choose f k using @exists_val
  refine ⟨⟨f, ?_, ?_⟩, ?_⟩
  · intro M s x h
    obtain ⟨d, A, _, eq⟩ := spell h
    rw [k _ d A eq]
    exact r.ok_run A (ok d)
  · intro M n L t s A x h
    obtain ⟨d, B, g, _, eq⟩ := cast_finiteLabels h
    have aux : (A.sub B g).join d.line = A.join x := by
      rw [StationaryOp.sub_join, funext eq]
    rw [k _ d _ aux, r.sub A B g (ok d)]
    exact congrArg _ (funext fun i => (k _ d _ (eq i)).symm)
  · intro M s x
    let d : FiniteLabels X := ⟨1, _, fun _ => s, fun _ => x⟩
    exact (k _ d (.var _ 0) (StationaryOp.var_join 0 d.line)).trans
      (r.var 0 (ok d))

end OperationAction

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}

lemma Spans.one {x : ClosedTerm X True s} (E : TermEvaluation S X) (h : x.HasFiniteFibers d) :
    Spans E d x x (.one (E.eval x)) :=
  ⟨h, h, rfl, rfl⟩

lemma Spans.link {x y z : ClosedTerm X True s} {a b}
    (p : Spans E d x y a) (q : Spans E d y z b) :
    Spans E d x z (a.compTotal b) :=
  ⟨p.left, q.right, p.src, q.dst⟩

structure EvaluatedArrow (E : TermEvaluation S X) (s : Site M) where
  x : ClosedTerm X True s
  y : ClosedTerm X True s
  a : BundledGrassmannHom (categoryAt S s)

lemma EvaluatedArrow.ext {u v : EvaluatedArrow E s} (x : u.x = v.x) (y : u.y = v.y)
    (a : u.a = v.a) :
    u = v := by
  cases u;cases v;cases x;cases y;cases a;rfl

abbrev EvaluatedArrow.point (E : TermEvaluation S X) (x : ClosedTerm X True s) :
    EvaluatedArrow E s :=
  ⟨x, x, .one (E.eval x)⟩

section
variable (k : LabelMap X Y) {a : Site N}

/-- Chord lift. -/
abbrev relabelContext (k : LabelMap X Y) (C : Context X True a s) : Context Y True a s :=
  k.apply C

lemma relabelContext_hasFiniteFibers {C : Context X True a s} (h : C.HasFiniteFibers d) :
    (relabelContext k C).HasFiniteFibers d := h

lemma relabelContext_id : relabelContext k (Context.id X s) = Context.id Y s :=
  Term.ext rfl (image_empty _) (fun _ => rfl)

lemma relabelContext_pre {R : Manifold.Collars.CollaredPiece 2} {b : Site R}
    (C : Context X True a s) (D : Context X True b a) (x : ClosedTerm X True b) :
    relabelContext k (C.pre D) = (relabelContext k C).pre (relabelContext k D) := by
  refine Context.test (k.apply x) (k.apply x) ?_ ?_
  · rw [Context.pre_e]
    exact C.pre_e D
  · unfold relabelContext
    rw [Context.fill_pre, ← k.fill, ← k.fill, ← k.fill, Context.fill_pre]

lemma apply_term (A : StationaryOp t s) :
    k.apply (A.term X) = A.term Y :=
  Term.ext rfl (image_empty _) (fun _ => rfl)

lemma apply_join (A : StationaryOp t s) (x : inputTerms X t) :
    k.apply (A.join x) = A.join (fun i => k.apply (x i)) := by
  rw [StationaryOp.join, k.plug, apply_term]

lemma relabelContext_partialContext (A : StationaryOp t s) (x : inputTerms X t) (i : A.dom) :
    relabelContext k (A.partialContext x i) = A.partialContext (fun j => k.apply (x j)) i := by
  rw [relabelContext, StationaryOp.partialContext, k.partialSubstitution, apply_term]

end

namespace OperationEvaluation

variable (q : OperationEvaluation E True)

def arrowFamily : OperationAction (fun s => EvaluatedArrow E s) where
  ok u := Spans E True u.x u.y u.a
  run A u :=
    ⟨A.join (fun i => (u i).x), A.join (fun i => (u i).y),
     q.outputArrow A (fun i => (u i).x) (fun i => (u i).y) (fun i => (u i).a)⟩
  ok_run A _ h := q.outputArrow_spans A h
  var i u h := EvaluatedArrow.ext (StationaryOp.var_join i (fun j => (u j).x)) (StationaryOp.var_join i (fun j => (u j).y))
    (q.outputArrow_var h i)
  sub A B g u h := EvaluatedArrow.ext (A.sub_join B g (fun j => (u j).x)) (A.sub_join B g (fun j => (u j).y))
    (q.outputArrow_sub A B g h)

def Test (k : LabelMap X Y) (v : TermAlgebra Y q.arrowFamily) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : X s),
    v.read (.atom Y (k.send x)) = .point E (.atom X x)

variable {q} {k : LabelMap X Y} {v : TermAlgebra Y q.arrowFamily}

lemma Test.keeps (p : q.Test k v) {x : ClosedTerm X True s} (h : x.HasFiniteFibers True) :
    v.read (k.apply x) = .point E x := by
  obtain ⟨d, A, _, rfl⟩ := spell h
  have a (i) : v.read (k.apply (d.line i)) = .point E (d.line i) :=
    (congrArg v.read (k.atom (d.name i))).trans (p _)
  rw [apply_join, v.join A (x := fun i => k.apply (d.line i)) d.line_hasFiniteFibers, funext a]
  exact EvaluatedArrow.ext rfl rfl (q.outputArrow_one A d.line_hasFiniteFibers)

lemma Test.partialContext (p : q.Test k v)
    (A : StationaryOp t s) (i : A.dom)
    {x y : inputTerms X t} {a : InputArrows S t}
    (hx : ∀ j, (x j).HasFiniteFibers True)
    (rest : ∀ j, j ≠ i.val → x j = y j)
    (still : ∀ j, j ≠ i.val → a j = .one (E.eval (x j)))
    {z : ClosedTerm Y True (t i)} (hz : z.HasFiniteFibers True)
    (e : v.read z = ⟨x i, y i, a i⟩) :
    v.read ((relabelContext k (A.partialContext x i)).fill z) =
      ⟨A.join x, A.join y, q.outputArrow A x y a⟩ := by
  let u : inputTerms Y t := update (fun j => k.apply (x j)) i.val z
  have here : u i = z := update_self ..
  have there (j) (ne : j ≠ i.val) : k.apply (x j) = u j :=
    by symm; exact update_of_ne ne ..
  have f (j) : (u j).HasFiniteFibers True := by
    by_cases h : j = i.val
    · rw [h, here]
      exact hz
    · rw [← there j h]
      exact hx j
  have g (j) : v.read (u j) = ⟨x j, y j, a j⟩ := by
    by_cases h : j = i.val
    · rw [h, here]
      exact e
    · rw [← there j h, p.keeps (hx j), still j h, ← rest j h]
  rw [relabelContext_partialContext, ← here, A.partialContext_fill _ u i there, v.join A f,
      funext g]
  rfl

variable (q)

lemma has_test {x y : ClosedTerm X True s} {a}
    (h : Spans E True x y a) :
    ∃ (Y : Labels) (k : LabelMap X Y) (v : TermAlgebra Y q.arrowFamily)
      (z : ClosedTerm Y True s), q.Test k v ∧ z.HasFiniteFibers True ∧ v.read z = ⟨x, y, a⟩ := by
  let Y : Labels := fun t => X t ⊕ PLift (s.bundledSite = t.bundledSite)
  let k : LabelMap X Y := ⟨Sum.inl⟩
  let β (d : BundledSite) (e : s.bundledSite = d) : EvaluatedArrow E d.site :=
    e ▸ (show EvaluatedArrow E s.bundledSite.site from ⟨x, y, a⟩)
  have ok (d) (e) : q.arrowFamily.ok (β d e) := by
    cases e
    exact h
  let atom {M} {t : Site M} : Y t → EvaluatedArrow E t :=
    Sum.elim (fun b => .point E (.atom X b)) (fun e => β _ e.down)
  obtain ⟨v, r⟩ := q.arrowFamily.lift (X := Y)
    (fun t => ⟨.point E (ClosedTerm.movingContext X t)⟩)
    atom (by
      rintro M t (b|e)
      · exact Spans.one E (Term.HasFiniteFibers.atom b)
      · exact ok _ e.down)
  exact ⟨Y, k, v, .atom Y (.inr ⟨rfl⟩), fun b => r (.inl b), Term.HasFiniteFibers.atom _, r _⟩

end OperationEvaluation

end

end OAI.Geometry.Skein.WeightedTangle.Realization

namespace OAI.Geometry.Skein.WeightedTangle.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {n m : ℕ}
  {L : Fin n → Manifold.Collars.CollaredPiece 2}
    {R : Fin m → Manifold.Collars.CollaredPiece 2} {s : Site M} {t : ∀ i, Site (L i)}
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

section
variable {A : DGCat} {k a a' b b' : BundledGrassmannHom A}

abbrev divide (a b : BundledGrassmannHom A) := (inverseOrSelf a).compTotal b

lemma divide_out (h : Invertible a) (e : a.src = b.src) :
    a.compTotal (divide a b) = b :=
  h.partner.cancel _ (h.partner.at_src.trans e)

lemma CommutesAtSource.divide_eq (p : CommutesAtSource k a a') (q : CommutesAtSource k b b')
    (h : Invertible a) (h' : Invertible a') :
    divide a b = divide a' b' := by
  refine h.solve_left _ _ h.partner.at_dst
    (p.eq_dst.trans h'.partner.at_dst) ?_
  rw [divide_out h (p.topLeft.trans q.topLeft.symm)]
  conv_rhs =>
    arg 1
    rw [← p.eq_left]
  rw [BundledGrassmannHom.assoc p.topRight.symm (show a'.dst =
        (divide a' b').src from h'.partner.at_dst),
    divide_out h' (p.topRight.trans q.topRight.symm),
    q.eq_left]

lemma facing_divide (r : Bool)
    (p : CommutesAtSource k (chooseDirection r a a') (chooseDirection r a' a))
    (q : CommutesAtSource k (chooseDirection r b b') (chooseDirection r b' b))
    (h : Invertible a) (h' : Invertible a') :
    divide a b = divide a' b' := by
  cases r
  · exact p.divide_eq q h h'
  · exact (p.divide_eq q h' h).symm

end

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
  {E : TermEvaluation S X} {F : TermEvaluation T Y}
  {r : Bool} {g : SiteTransformation}

section
variable {J : SiteContexts ⥤ SiteContexts} (f : SystemMap r J S T) {d : SiteContexts}
  {k l a b : BundledGrassmannHom (S.dgFiber d)}

lemma imageNaturality (p : CommSquare k l a b) (ha : Invertible a) (hb : Invertible b) :
    CommSquare (imageHom f k) (imageHom f l)
      (chooseDirection r (mapOrOpposite f a) (mapOrOpposite f b))
        (chooseDirection r (mapOrOpposite f b) (mapOrOpposite f a)) := by
  have h :=
    ((p.transpose.pushforward (f.app d)).orient r (ha.pushforward _) (hb.pushforward _)).transpose
  cases r <;> exact h

lemma imagePlacementMap (p : CommutesAtSource k a b) (ha : Invertible a) (hb : Invertible b) :
    CommutesAtSource (imageHom f k)
      (chooseDirection r (mapOrOpposite f a) (mapOrOpposite f b))
        (chooseDirection r (mapOrOpposite f b) (mapOrOpposite f a)) := by
  have h := imageNaturality f p ha hb
  rw [imageHom_one] at h
  unfold CommutesAtSource
  have e : _ = imageVal f a.dst := h.bottomLeft
  rw [e]; exact h

end

lemma SiteTransformation.stationaryOp_sub (g : SiteTransformation) (A : StationaryOp t s)
    (B : ∀ i, StationaryOp v (t i)) (h) :
    g.stationaryOp (A.sub B h) = (g.stationaryOp A).sub (fun i => g.stationaryOp (B i)) h :=
  (g.sub.map (Opposite.op Topology.Prism.unit)).substitution
    (x := Families.bundleSites (fun i => .const (t i)))
    (y := Families.bundleSites (fun i => .const (v i)))
    (c := SiteFamily.const s)
    A B h h

lemma CompatibleIsos.placementMap_facing {e e' : S.LiftedObject (inputContext t)} {u u'} {b}
    (p : CompatibleIsos S (chooseDirection r e e') (chooseDirection r u u')
      (chooseDirection r e' e) (chooseDirection r u' u) b)
    (q : OperationEvaluation E d) (A : StationaryOp t s) {x}
    (k : E.Up d x e u) (k' : E.Up d x e' u') :
    CommutesAtSource (leg S b A.arrow)
      (chooseDirection r (q.opIso A x e u) (q.opIso A x e' u'))
      (chooseDirection r (q.opIso A x e' u') (q.opIso A x e u)) := by
  cases r
  · exact q.placementMap A k k' p
  · exact q.placementMap A k' k p

section
variable (f : SystemMap r g.move S T)

lemma cast_leg_arrow (b : S.LiftedArrow (inputContext t)) (A : StationaryOp t s) :
    leg T (f.castLiftedArrow b) (g.stationaryOp A).arrow =
      imageHom f (leg S b A.arrow) := by
  rw [leg, ← g.map_arrow, f.cast_leg]

abbrev composeComparisons
    (m : ∀ i, BundledGrassmannHom (categoryAt T (g.site (t i))))
    (u : InputArrows S t) :
    InputArrows T (fun i => g.site (t i)) :=
  fun i => (mapOrOpposite f (u i)).compTotal (m i)

lemma cast_compatibleIsos {e e' : S.LiftedObject (inputContext t)} {u u' b}
    (p : CompatibleIsos S e u e' u' b)
    {x : InputObjects S t} (k : InputIsos S x e u) (k' : InputIsos S x e' u')
    (m : ∀ i, BundledGrassmannHom (categoryAt T (g.site (t i))))
    (hm : ∀ i, (m i).src = imageVal f (x i)) :
    CompatibleIsos T (t := fun i => g.site (t i)) (chooseDirection r (f.castLiftedObject e)
        (f.castLiftedObject e'))
        (chooseDirection r (composeComparisons f m u) (composeComparisons f m u'))
      (chooseDirection r (f.castLiftedObject e') (f.castLiftedObject e))
        (chooseDirection r (composeComparisons f m u') (composeComparisons f m u))
      (f.castLiftedArrow b) where
  src := by rw [f.cast_src,p.src,p.dst]; cases r <;> rfl
  dst := by rw [f.cast_dst,p.src,p.dst]; cases r <;> rfl
  placementMap i := by
    rw [cast_slotHom]
    have h := imagePlacementMap f (p.placementMap i) (k i).invertible (k' i).invertible
    cases r
    · exact h.extend (((k i).mapOrOpposite f).dst.trans (hm i).symm)
    · exact h.extend (((k' i).mapOrOpposite f).dst.trans (hm i).symm)

end

/-- State for the comparison algebra. -/
structure ComparisonAtTerm (X : Labels) (T : SectionSystem.{w'} SiteContexts)
    (g : SiteTransformation) (s : Site M) where
  x : ClosedTerm X True s
  link : BundledGrassmannHom (categoryAt T (g.site s))

namespace ComparisonAtTerm

variable (q : OperationEvaluation E True) (l : OperationEvaluation F True)
    (f : SystemMap r g.move S T) (w : LabelAction g X Y)

structure Good (E : TermEvaluation S X) (F : TermEvaluation T Y)
    (f : SystemMap r g.move S T) (w : LabelAction g X Y)
    (a : ComparisonAtTerm X T g s) : Prop where
  hasFiniteFibers : a.x.HasFiniteFibers True
  isoFromTo : IsoFromTo a.link (imageVal f (E.eval a.x)) (F.eval (w.closedTerm a.x))

lemma cast_up (a : ∀ i, ComparisonAtTerm X T g (t i))
    (ha : ∀ i, Good E F f w (a i))
    {e u} (k : E.Up True (fun i => (a i).x) e u) :
    F.Up True (t := fun i => g.site (t i))
      (fun i => w.closedTerm (a i).x)
      (f.castLiftedObject e) (composeComparisons f (fun i => (a i).link) u) where
  hasFiniteFibers i := w.hasFiniteFibers (k.hasFiniteFibers i)
  leg i := by
    rw [cast_slotVal]
    exact ((k.leg i).mapOrOpposite f).link (ha i).isoFromTo

variable (A : StationaryOp t s) (a : ∀ i, ComparisonAtTerm X T g (t i))
  (ha : ∀ i, Good E F f w (a i))

abbrev top (e u) :=
  mapOrOpposite f (q.opIso A (fun i => (a i).x) e u)

abbrev bot (e : S.LiftedObject (inputContext t)) (u) :=
  l.opIso (g.stationaryOp A) (fun i => w.closedTerm (a i).x)
    (f.castLiftedObject e) (composeComparisons f (fun i => (a i).link) u)

include ha in
lemma divide_same {e u e' u'}
    (k : E.Up True (fun i => (a i).x) e u)
    (k' : E.Up True (fun i => (a i).x) e' u') :
    divide (top q f A a e u) (bot l f w A a e u) =
      divide (top q f A a e' u') (bot l f w A a e' u') := by
  obtain ⟨b, p⟩ := compare_up k k'
  have m := cast_compatibleIsos f p
    (x := fun i => E.eval (a i).x) k.leg k'.leg
    (fun i => (a i).link) (fun i => (ha i).isoFromTo.src)
  have s := m.placementMap_facing l (g.stationaryOp A)
    (cast_up f w a ha k) (cast_up f w a ha k')
  rw [cast_leg_arrow] at s
  exact facing_divide r
    (imagePlacementMap f (q.placementMap A k k' p) (q.isoFromTo A k).invertible (q.isoFromTo A k').invertible)
    s ((q.isoFromTo A k).mapOrOpposite f).invertible ((q.isoFromTo A k').mapOrOpposite f).invertible

private lemma pick :
    ∃ b, (∀ i, Good E F f w (a i)) →
      ∀ e u, E.Up True (fun i => (a i).x) e u →
      b = divide (top q f A a e u) (bot l f w A a e u) := by
  by_cases h : ∀ i, Good E F f w (a i)
  · obtain ⟨e, u, k⟩ := exists_up E _ (fun i => (h i).hasFiniteFibers)
    exact ⟨_, fun _ _ _ k' => divide_same q l f w A a h k k'⟩
  · exact ⟨.one (imageVal f (E.eval (A.join (fun i => (a i).x)))), fun k => (h k).elim⟩

def run : ComparisonAtTerm X T g s :=
  ⟨A.join (fun i => (a i).x), (pick q l f w A a).choose⟩

include ha in
lemma run_eq {e u} (k : E.Up True (fun i => (a i).x) e u) :
    (run q l f w A a).link = divide (top q f A a e u) (bot l f w A a e u) :=
  (pick q l f w A a).choose_spec ha _ _ k

include ha in
lemma bot_isoFromTo {e u} (k : E.Up True (fun i => (a i).x) e u) :
    IsoFromTo (bot l f w A a e u) (imageVal f (S.objectVal (S.push e A.arrow)))
      (F.eval (w.closedTerm (A.join (fun i => (a i).x)))) := by
  rw [w.closedTerm_join, imageVal, ← f.cast_objectVal, f.cast_push, g.map_arrow]
  exact l.isoFromTo _ (cast_up f w a ha k)

include ha in
lemma run_good : Good E F f w (run q l f w A a) where
  hasFiniteFibers := A.join_hasFiniteFibers (x := fun i => (a i).x) (fun i => (ha i).hasFiniteFibers)
  isoFromTo := by
    obtain ⟨e, u, k⟩ := exists_up E (fun i => (a i).x) (fun i => (ha i).hasFiniteFibers)
    rw [run_eq q l f w A a ha k]
    exact ((q.isoFromTo A k).mapOrOpposite f).symm.link (bot_isoFromTo l f w A a ha k)

include ha in
lemma run_evalLabel {e u} (k : E.Up True (fun i => (a i).x) e u) :
    (top q f A a e u).compTotal (run q l f w A a).link = bot l f w A a e u := by
  rw [run_eq q l f w A a ha k]
  have h := (q.isoFromTo A k).mapOrOpposite f
  exact divide_out h.invertible (h.src.trans (bot_isoFromTo l f w A a ha k).src.symm)

lemma ext {c d : ComparisonAtTerm X T g s} (h : c.x = d.x) (k : c.link = d.link) : c = d := by
  cases c; cases d; cases h; cases k; rfl

include ha in
lemma run_var (i) : run q l f w (.var t i) a = a i := by
  obtain ⟨e, u, k⟩ := exists_up E (fun i => (a i).x) (fun i => (ha i).hasFiniteFibers)
  refine ext (StationaryOp.var_join i (fun i => (a i).x)) ?_
  rw [run_eq q l f w _ a ha k, divide, top, q.var i k, bot, g.stationaryOp_var,
    l.var i (cast_up f w a ha k)]
  have h := (k.leg i).mapOrOpposite f
  exact h.invertible.partner.flip.cancel _ (h.meet (ha i).isoFromTo)

def algebra : OperationAction (ComparisonAtTerm X T g) where
  ok := Good E F f w
  run := run q l f w
  ok_run A a ha := run_good q l f w A a ha
  var i a ha := run_var q l f w a ha i
  sub A B g a ha := by
    let c := fun i => run q l f w (B i) a
    have hc (i) := run_good q l f w (B i) a ha
    obtain ⟨e, u, k⟩ := exists_up E (fun i => (a i).x) (fun i => (ha i).hasFiniteFibers)
    refine ext (StationaryOp.sub_join A B g (fun i => (a i).x)) ?_
    rw [run_eq q l f w _ a ha k, run_eq q l f w A c hc (q.up B g k)]
    refine congrArg₂ divide ?_ ?_
    · rw [top, q.sub A B g k]; rfl
    · rw [bot, SiteTransformation.stationaryOp_sub, l.sub _ _ _ (cast_up f w a ha k)]
      rw [bot, f.cast_push, ← funext (fun i => w.closedTerm_join (B i) (fun i => (a i).x))]
      refine congrArg (l.opIso _ _ _) (funext fun i => ?_)
      exact (run_evalLabel q l f w (B i) a ha k).symm

end ComparisonAtTerm

theorem extend_evaluationTransformation (q : OperationEvaluation E True)
    (l : OperationEvaluation F True)
    (f : SystemMap r g.move S T) (w : LabelAction g X Y)
    (i : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M}, X s → BundledGrassmannHom
        (categoryAt T (g.site s)))
    (p : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : X s),
      IsoFromTo (i b) (imageVal f (E.eval (.atom X b)))
        (F.eval (.atom Y (w.label b)))) :
    ∃ m : EvaluationTransformation q l f w,
      ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (b : X s),
      m.mark (.atom X b) = i b := by
  let atom {M} {s : Site M} (x : X s) : ComparisonAtTerm X T g s := ⟨.atom X x, i x⟩
  have ok {M} {s : Site M} (x : X s) : ComparisonAtTerm.Good E F f w (atom x) :=
    ⟨Term.HasFiniteFibers.atom _, by
      change IsoFromTo _ _ (F.eval (w.closedTerm (.atom X x)))
      rw [w.atom]; exact p x⟩
  have ne {M} (s : Site M) : Nonempty (ComparisonAtTerm X T g s) :=
    let x : ClosedTerm X True s := ClosedTerm.of X (s.exists_regularTangle.some)
    ⟨x, .one (F.eval (w.closedTerm x))⟩
  obtain ⟨a, ha⟩ := (ComparisonAtTerm.algebra q l f w).lift ne atom ok
  have same {M} {s : Site M} {x : ClosedTerm X True s} (hx : x.HasFiniteFibers True) :
      (a.read x).x = x := by
    obtain ⟨d, A, _, rfl⟩ := spell hx
    rw [a.join A d.line_hasFiniteFibers]
    change A.join (fun i => (a.read (d.line i)).x) = _
    exact congrArg A.join (funext fun i => congrArg ComparisonAtTerm.x (ha _))
  let act {M} {s : Site M} (x : ClosedTerm X True s) : ComparisonAtTerm X T g s :=
    ⟨x, (a.read x).link⟩
  have eq {M} {s : Site M} {x : ClosedTerm X True s} (h : x.HasFiniteFibers True) :
      a.read x = act x :=
    ComparisonAtTerm.ext (same h) rfl
  have good {M} {s : Site M} {x : ClosedTerm X True s} (h : x.HasFiniteFibers True) :
      ComparisonAtTerm.Good E F f w (act x) :=
    eq h ▸ (show ComparisonAtTerm.Good _ _ _ _ _ from a.ok h)
  refine ⟨⟨fun x => (a.read x).link, fun h => (good h).isoFromTo, ?_⟩,
    fun b => congrArg ComparisonAtTerm.link (ha b)⟩
  intro M n L s t A x e u k
  rw [a.join A k.hasFiniteFibers, funext (fun i => eq (k.hasFiniteFibers i))]
  exact ComparisonAtTerm.run_evalLabel q l f w A (fun i => act (x i))
    (fun i => good (k.hasFiniteFibers i)) k

end

end OAI.Geometry.Skein.WeightedTangle.Realization
