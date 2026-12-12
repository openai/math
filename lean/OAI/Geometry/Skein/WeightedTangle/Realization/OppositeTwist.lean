import OAI.Geometry.Skein.WeightedTangle.Realization.Transformations

/-!
The twist and its transport admit compatible choices of the opposite diagram and its comparison
maps.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing Set Function PhasedTangle FramedFamily

open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
    {X Y : Labels}

structure EvaluationData (p : LabelAssignment S X) (E : TermEvaluation S X) where
  labelIso : LabelCompatibility p E
  opIso : OperationEvaluation E True

variable {p : LabelAssignment S X} {E : TermEvaluation S X}
    {q : LabelAssignment T Y} {F : TermEvaluation T Y}
    (a : EvaluationData p E) (b : EvaluationData q F)

variable {g : SiteTransformation} {r : Bool}
    (f : SystemMap r g.move S T)
    (v : LabelAction g X Y)

def CompatibleLabels (p : LabelAssignment S X) (q : LabelAssignment T Y) : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : X s),
    imageVal f (p.admitLabel x) = q.admitLabel (v.label x)

structure CompatibleEvaluationMap extends EvaluationTransformation a.opIso b.opIso f v where
  evalLabel_comm {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : X s) :
    (mapOrOpposite f (a.labelIso.evalLabel x)).compTotal (toEvaluationTransformation.mark (.atom X x)) =
      b.labelIso.evalLabel (v.label x)

lemma compatibleEvaluationMap [ExtensionPrinciple.{w, w'}] (e : CompatibleLabels f v p q) :
    Nonempty (CompatibleEvaluationMap a b f v) := by
  have i {M} {s : Site M} (x : X s) :
      ∃ m, IsoFromTo m (imageVal f (E.eval (.atom X x)))
          (F.eval (.atom Y (v.label x))) ∧
        (mapOrOpposite f (a.labelIso.evalLabel x)).compTotal m = b.labelIso.evalLabel (v.label x) := by
    have k := (a.labelIso.isoFromTo x).mapOrOpposite f
    rw [e x] at k
    have s := b.labelIso.isoFromTo (v.label x)
    exact ⟨_, k.symm.link s, k.invertible.partner.cancel _ (k.symm.meet s)⟩
  choose m sh eq using @i
  obtain ⟨u, h⟩ := ExtensionPrinciple.extend a.opIso b.opIso f v m sh
  exact ⟨⟨u, fun x => by rw [h, eq]⟩⟩

variable {a b f v}

lemma CompatibleEvaluationMap.compatibleLabels (d : CompatibleEvaluationMap a b f v) :
    CompatibleLabels f v p q :=
  fun x => ((a.labelIso.isoFromTo x).mapOrOpposite f).src.symm.trans
    ((congrArg BundledGrassmannHom.src (d.evalLabel_comm x)).trans (b.labelIso.isoFromTo _).src)

lemma CompatibleEvaluationMap.agree (d e : CompatibleEvaluationMap a b f v)
    {x : ClosedTerm X True s} (h : x.HasFiniteFibers True) : d.mark x = e.mark x :=
  EvaluationTransformation.agree d.toEvaluationTransformation e.toEvaluationTransformation (fun y =>
    let i := (a.labelIso.isoFromTo y).mapOrOpposite f
    i.invertible.solve_left _ _ (i.meet (d.isoFromTo (.atom _)))
      (i.meet (e.isoFromTo (.atom _))) ((d.evalLabel_comm y).trans (e.evalLabel_comm y).symm)) h

def CompatibleEvaluationMap.refl (a : EvaluationData p E) :
    CompatibleEvaluationMap a a (.refl S) (.id X) where
  toEvaluationTransformation := EvaluationTransformation.refl _
  evalLabel_comm x := by
    change ((a.labelIso.evalLabel x).map (𝟙 _)).compTotal (.one (E.eval (.atom X x))) =
      a.labelIso.evalLabel x
    rw [BundledGrassmannHom.map_id, ← (a.labelIso.isoFromTo x).dst,
        BundledGrassmannHom.compTotal_one]

section
variable {U : SectionSystem.{w''} SiteContexts} {Z : Labels}
  {s : LabelAssignment U Z} {G : TermEvaluation U Z} {c : EvaluationData s G}
  {h : SiteTransformation} {l : Bool}
  {j : SystemMap l h.move T U} {k : LabelAction h Y Z}

def CompatibleEvaluationMap.comp (d : CompatibleEvaluationMap a b f v)
    (e : CompatibleEvaluationMap b c j k) :
    CompatibleEvaluationMap a c (f.comp j) (v.compose k) where
  toEvaluationTransformation := d.toEvaluationTransformation.comp e.toEvaluationTransformation
  evalLabel_comm x := by
    have i := a.labelIso.isoFromTo x
    have m := d.isoFromTo (.atom x)
    have n := e.isoFromTo (v.hasFiniteFibers (.atom x))
    change (mapOrOpposite (f.comp j) (a.labelIso.evalLabel x)).compTotal
      ((mapOrOpposite j (d.mark (.atom X x))).compTotal (e.mark (v.closedTerm (.atom X x)))) = _
    erw [mapOrOpposite_comp _ _ i.invertible, ← BundledGrassmannHom.assoc
      (((i.mapOrOpposite f).mapOrOpposite j).meet (m.mapOrOpposite j))
      ((m.mapOrOpposite j).meet n), ← mapOrOpposite_link j (i.mapOrOpposite f) m, d.evalLabel_comm, v.atom, e.evalLabel_comm]
    rfl

end

def PreservesEvaluation (a : EvaluationData p E) (b : EvaluationData q F)
    (f : SystemMap r g.move S T) (v : LabelAction g X Y) : Prop :=
  ∃ d : CompatibleEvaluationMap a b f v, ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
    (x : ClosedTerm X True s),
    x.HasFiniteFibers True → d.mark x = .one (F.eval (v.closedTerm x))

lemma PreservesEvaluation.one (h : PreservesEvaluation a b f v)
    (d : CompatibleEvaluationMap a b f v)
    (x : ClosedTerm X True s) (hx : x.HasFiniteFibers True) :
    d.mark x = .one (F.eval (v.closedTerm x)) :=
  let ⟨c, k⟩ := h; (d.agree c hx).trans (k x hx)

structure LabeledPresentation (p : LabelAssignment S X) (x : ClosedTerm X True s) where
  finiteLabels : FiniteLabels X
  op : StationaryOp finiteLabels.site s
  shape : op.join finiteLabels.line = x
  entry : S.LiftedObject (inputContext finiteLabels.site)
  inputArrows : ∀ i, BundledGrassmannHom (categoryAt S (finiteLabels.site i))
  seated (i) : IsoFromTo (inputArrows i) (slotVal S entry i) (p.admitLabel (finiteLabels.name i))

variable {x : ClosedTerm X True s}

lemma exists_presentation (p : LabelAssignment S X) (h : x.HasFiniteFibers True) :
    Nonempty (LabeledPresentation p x) :=
  let ⟨_, ⟨e⟩⟩ := has_evaluationCertificate p x h
  ⟨{ e with }⟩

namespace LabeledPresentation
variable (e : LabeledPresentation p x)

abbrev atInput : (categoryAt S s).Obj :=
  S.objectVal (S.push e.entry e.op.arrow)

def read (a : EvaluationData p E) : BundledGrassmannHom (categoryAt S s) :=
  a.opIso.opIso e.op e.finiteLabels.line e.entry
    (fun i => (e.inputArrows i).compTotal (a.labelIso.evalLabel (e.finiteLabels.name i)))

lemma up (a : EvaluationData p E) : E.Up True e.finiteLabels.line e.entry
    (fun i => (e.inputArrows i).compTotal (a.labelIso.evalLabel (e.finiteLabels.name i))) :=
  ⟨e.finiteLabels.line_hasFiniteFibers, fun i => (e.seated i).link
      (a.labelIso.isoFromTo (e.finiteLabels.name i))⟩

lemma isoFromTo (a : EvaluationData p E) : IsoFromTo (e.read a) e.atInput (E.eval x) :=
  by have h := a.opIso.isoFromTo e.op (e.up a); rw [e.shape] at h; exact h

variable (h : CompatibleLabels f v p q)

def castFiniteLabels (r : FiniteLabels X) (v : LabelAction g X Y) : FiniteLabels Y :=
  ⟨r.arity, g.chamber ∘ r.chamber, fun i => g.site (r.site i), fun i => v.label (r.name i)⟩

lemma baseEvaluations (r : FiniteLabels X) (v : LabelAction g X Y) :
    (castFiniteLabels r v).line = (fun i => v.closedTerm (r.line i)) :=
  funext fun i => (v.atom (r.name i)).symm

def cast : LabeledPresentation q (v.closedTerm x) where
  finiteLabels := castFiniteLabels e.finiteLabels v
  op := g.stationaryOp e.op
  shape := by
    rw [baseEvaluations, ← v.closedTerm_join, e.shape]
  entry := f.castLiftedObject e.entry
  inputArrows i := mapOrOpposite f (e.inputArrows i)
  seated i := by
    have t := (e.seated i).mapOrOpposite f
    rw [h, ← cast_slotVal] at t
    exact t

lemma cast_atInput : (e.cast h).atInput = imageVal f e.atInput :=
  by
    change T.objectVal (T.push (f.castLiftedObject e.entry) (g.move.map e.op.arrow)) = _
    rw [← f.cast_push, f.cast_objectVal]

lemma cast_read (d : CompatibleEvaluationMap a b f v) :
    (mapOrOpposite f (e.read a)).compTotal (d.mark x) = (e.cast h).read b := by
  have u := d.opIso e.op (e.up a)
  rw [e.shape, ← baseEvaluations] at u
  refine u.trans (congrArg (b.opIso.opIso _ _ _) (funext fun i => ?_))
  erw [mapOrOpposite_link f (e.seated i) (a.labelIso.isoFromTo (e.finiteLabels.name i)),
      BundledGrassmannHom.assoc
    (((e.seated i).mapOrOpposite f).meet ((a.labelIso.isoFromTo (e.finiteLabels.name i)).mapOrOpposite f))
    (((a.labelIso.isoFromTo (e.finiteLabels.name i)).mapOrOpposite f).meet (d.isoFromTo (e.finiteLabels.line_hasFiniteFibers i)))]
  exact congrArg _ (d.evalLabel_comm (e.finiteLabels.name i))

end LabeledPresentation

lemma preservesEvaluation_of_agrees [ExtensionPrinciple.{w, w'}]
    (h : CompatibleLabels f v p q)
    (hRead : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s),
        x.HasFiniteFibers True →
      ∃ e : LabeledPresentation p x, mapOrOpposite f (e.read a) = (e.cast h).read b) :
    PreservesEvaluation a b f v := by
  obtain ⟨d⟩ := compatibleEvaluationMap a b f v h
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨e, z⟩ := hRead x hx
  have k := (e.isoFromTo a).mapOrOpposite f
  have r := (e.cast h).isoFromTo b
  have w := k.meet (d.isoFromTo hx)
  have m := e.cast_read h d
  rw [z] at m w
  rw [← r.dst]
  exact r.invertible.solve_left _ _ w rfl (by rw [m, BundledGrassmannHom.compTotal_one])

structure EvaluatedPresentation (p : LabelAssignment S X) (x : ClosedTerm X True s)
    (z : (categoryAt S s).Obj) where
  plan : LabeledPresentation p x
  outputIso : BundledGrassmannHom (categoryAt S s)
  output_iso : IsoFromTo outputIso plan.atInput z

lemma exists_evaluation [EvaluationPrinciple.{w}]
    (todos : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s),
        x.HasFiniteFibers True →
      EvaluatedPresentation p x (E.eval x)) :
    ∃ a : EvaluationData p E,
      ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s)
        (h : x.HasFiniteFibers True),
        (todos x h).plan.read a = (todos x h).outputIso := by
  obtain ⟨aud, o, r⟩ := EvaluationPrinciple.realize p E (fun x h =>
    { (todos x h).plan with
      outputIso := (todos x h).outputIso
      output_iso := (todos x h).output_iso })
  exact ⟨⟨o, aud⟩, r⟩

lemma pull_evaluation [EvaluationPrinciple.{w}] [ExtensionPrinciple.{w, w'}]
    (b : EvaluationData q F) (h : CompatibleLabels f v p q)
    (ready : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s),
        x.HasFiniteFibers True →
      ∃ d : EvaluatedPresentation p x (E.eval x), mapOrOpposite f d.outputIso = (d.plan.cast h).read b) :
    ∃ a : EvaluationData p E, PreservesEvaluation a b f v := by
  choose d hd using @ready
  obtain ⟨a, r⟩ := exists_evaluation (p := p) (E := E) d
  exact ⟨a, preservesEvaluation_of_agrees h (fun x k => ⟨(d x k).plan, by rw [r, hd]⟩)⟩

/-- Forward realization along a pure cable (no term change). -/
lemma push_evaluation [EvaluationPrinciple.{w'}] [ExtensionPrinciple.{w, w'}]
    {q : LabelAssignment T X} {F : TermEvaluation T X} {f : SystemMap r (𝟭 _) S T}
    (a : EvaluationData p E) (h : CompatibleLabels f (.id X) p q)
    (e : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s),
      imageVal f (E.eval x) = F.eval x) :
    ∃ b : EvaluationData q F, PreservesEvaluation a b f (.id X) := by
  let d {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s)
      (i : x.HasFiniteFibers True) :=
    (Twisting.exists_presentation p i).some
  obtain ⟨b, t⟩ := exists_evaluation (p := q) (E := F) (fun x i =>
    ⟨(d x i).cast h, mapOrOpposite f ((d x i).read a), by
      rw [(d x i).cast_atInput, ← e]
      exact ((d x i).isoFromTo a).mapOrOpposite f⟩)
  exact ⟨b, preservesEvaluation_of_agrees h (fun x i => ⟨d x i, (t x i).symm⟩)⟩

lemma PreservesEvaluation.opIso (h : PreservesEvaluation a b f v)
    (A : StationaryOp t s) {x e u} (p : E.Up True x e u) :
    mapOrOpposite f (a.opIso.opIso A x e u) =
      b.opIso.opIso (g.stationaryOp A) (fun i => v.closedTerm (x i))
        (f.castLiftedObject e) (fun i => mapOrOpposite f (u i)) := by
  obtain ⟨d, w⟩ := h
  have join {M} {s : Site M} {x : ClosedTerm X True s}
      {z : (categoryAt S s).Obj} {u : BundledGrassmannHom (categoryAt S s)}
      (j : IsoFromTo u z (E.eval x)) (k : x.HasFiniteFibers True) :
      (mapOrOpposite f u).compTotal (d.mark x) = mapOrOpposite f u := by
    have meet := (j.mapOrOpposite f).meet (d.isoFromTo k)
    rw [w x k] at meet ⊢
    change _ = F.eval (v.closedTerm x) at meet
    rw [← meet, BundledGrassmannHom.compTotal_one]
  have l := d.opIso A p
  erw [join (a.opIso.isoFromTo A p) (A.join_hasFiniteFibers p.hasFiniteFibers),
    funext fun i => join (p.leg i) (p.hasFiniteFibers i)] at l
  exact l

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

namespace OAI.Geometry.Skein.WeightedTangle.Realization.Twisting

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

open Manifold.Gluing Set Function FramedFamily
open PhasedTangle hiding CompatibleAt ordinaryUnary

open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w w' w''
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : Site M}
    {n : ℕ} {L : Fin n → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}

namespace CompatibleEvaluationMap
variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
  {U : SectionSystem.{w''} SiteContexts}
    {X Y Z : Labels}
    {p : LabelAssignment S X} {q : LabelAssignment T Y} {n₀ : LabelAssignment U Z}
    {E : TermEvaluation S X} {F : TermEvaluation T Y} {G : TermEvaluation U Z}
    {a : EvaluationData p E} {b : EvaluationData q F} {c : EvaluationData n₀ G}
    {r : Bool} {g : SiteTransformation} {f : SystemMap r g.move S T} {v : LabelAction g X Y}
    {x y : ClosedTerm X True s} {i : BundledGrassmannHom (categoryAt S s)}

def Corresponds (d : CompatibleEvaluationMap a b f v) (x y : ClosedTerm X True s)
    (i : BundledGrassmannHom (categoryAt S s)) (j : BundledGrassmannHom (categoryAt T (g.site s))) :
      Prop :=
  CommSquare (imageHom f i) j (chooseDirection r (d.mark x) (d.mark y))
    (chooseDirection r (d.mark y) (d.mark x))

variable {d : CompatibleEvaluationMap a b f v} {j : BundledGrassmannHom (categoryAt T (g.site s))}

lemma Corresponds.only {j' : BundledGrassmannHom (categoryAt T (g.site s))}
    (p : d.Corresponds x y i j)
    (q : d.Corresponds x y i j') (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True) :
    j = j' :=
  CommSquare.unique_bottom p q ((d.isoFromTo hx).facing r (d.isoFromTo hy)).invertible

section
variable {g' : SiteTransformation} {r' : Bool} {f' : SystemMap r' g'.move S T}
  {v' : LabelAction g' X Y}
    {j' : BundledGrassmannHom (categoryAt T (g'.site s))}

lemma Corresponds.relate (p : d.Corresponds x y i j) (d' : CompatibleEvaluationMap a b f' v')
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    (gyre : g = g') (variance : r = r') (cable : HEq f f') (vane : HEq v v')
    (bolt : HEq j j') :
    d'.Corresponds x y i j' := by
  cases gyre; cases variance; cases cable; cases vane; cases bolt
  unfold Corresponds
  rw [d'.agree d hx, d'.agree d hy]
  exact p

lemma Corresponds.trace {d' : CompatibleEvaluationMap a b f' v'} (p : d.Corresponds x y i j)
    (q : d'.Corresponds x y i j')
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    (gyre : g = g') (variance : r = r') (cable : HEq f f') (vane : HEq v v') :
    HEq j j' := by
  cases gyre; cases variance; cases cable; cases vane
  exact heq_of_eq ((p.relate d' hx hy rfl rfl HEq.rfl HEq.rfl HEq.rfl).only q hx hy)

end

section
variable {h : SiteTransformation} {g₀ : SystemMap false g.move S T}
    {h₁ : SystemMap r h.move T U} {w : LabelAction h Y Z}

lemma before {d : CompatibleEvaluationMap a b g₀ v} {e : CompatibleEvaluationMap b c h₁ w}
    (flat : PreservesEvaluation a b g₀ v)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    {k : BundledGrassmannHom (categoryAt U (h.site (g.site s)))} :
    (d.comp e).Corresponds x y i k ↔
    e.Corresponds (v.closedTerm x) (v.closedTerm y) (imageHom g₀ i) k := by
  have t {x : ClosedTerm X True s} (p : x.HasFiniteFibers True) :
      (d.comp e).mark x = e.mark (v.closedTerm x) := by
    change (mapOrOpposite h₁ (d.mark x)).compTotal _ = _
    rw [flat.one d x p, mapOrOpposite_one, ← (e.isoFromTo (v.hasFiniteFibers p)).src,
        BundledGrassmannHom.one_compTotal]
  unfold Corresponds
  rw [imageHom_comp, t hx, t hy]
  cases r <;> rfl

end

variable {h : SiteTransformation} {h₀ : SystemMap false h.move T U} {w : LabelAction h Y Z}
    {e : CompatibleEvaluationMap b c h₀ w}

lemma after (flat : PreservesEvaluation b c h₀ w)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True) :
    (d.comp e).Corresponds x y i (imageHom h₀ j) ↔
    CommSquare (imageHom h₀ (imageHom f i)) (imageHom h₀ j)
      (mapOrOpposite h₀ (chooseDirection r (d.mark x) (d.mark y)))
        (mapOrOpposite h₀ (chooseDirection r (d.mark y) (d.mark x))) := by
  have t {x : ClosedTerm X True s} (p : x.HasFiniteFibers True) :
      (d.comp e).mark x = mapOrOpposite h₀ (d.mark x) := by
    change (mapOrOpposite h₀ (d.mark x)).compTotal (e.mark (v.closedTerm x)) = _
    have m := ((d.isoFromTo p).mapOrOpposite h₀).meet (e.isoFromTo (v.hasFiniteFibers p))
    rw [flat.one e _ (v.hasFiniteFibers p)] at m ⊢
    change _ = G.eval (w.closedTerm (v.closedTerm x)) at m
    rw [← m, BundledGrassmannHom.compTotal_one]
  unfold Corresponds
  rw [imageHom_comp, t hx, t hy]
  cases r <;> rfl

lemma Corresponds.east (p : d.Corresponds x y i j) (e : CompatibleEvaluationMap b c h₀ w)
    (flat : PreservesEvaluation b c h₀ w)
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True) :
    (d.comp e).Corresponds x y i (imageHom h₀ j) :=
  (after flat hx hy).mpr (CommSquare.pushforward p (h₀.app _))

lemma lower {A B : DGCat} {u v m n : BundledGrassmannHom A} (tl : m.src = u.src)
    (tr : n.src = u.dst)
    (bl : m.dst = v.src) (br : n.dst = v.dst) {f : A ⟶ B} (ff : DGCat.QuasiFullyFaithful f)
    (p : CommSquare (u.map f) (v.map f) (m.map f) (n.map f)) :
    CommSquare u v m n :=
  ⟨tl, bl, tr, br, BundledGrassmannHom.same ff tl br.symm
      (by rw [BundledGrassmannHom.map_compTotal _ bl, BundledGrassmannHom.map_compTotal _ tr.symm, p.w])⟩

lemma lower_after (p : (d.comp e).Corresponds x y i (imageHom h₀ j))
    (flat : PreservesEvaluation b c h₀ w)
    (ff : DGCat.QuasiFullyFaithful (h₀.app (oneSite (g.site s))))
    (hx : x.HasFiniteFibers True) (hy : y.HasFiniteFibers True)
    (ix : i.src = E.eval x) (iy : i.dst = E.eval y)
    (jx : j.src = chooseDirection r (F.eval (v.closedTerm x)) (F.eval (v.closedTerm y)))
    (jy : j.dst = chooseDirection r (F.eval (v.closedTerm y)) (F.eval (v.closedTerm x))) :
    d.Corresponds x y i j := by
  have l := (d.isoFromTo hx).facing r (d.isoFromTo hy)
  have t := (d.isoFromTo hy).facing r (d.isoFromTo hx)
  refine lower ?_ ?_ (l.dst.trans jx.symm) (t.dst.trans jy.symm) ff ((after flat hx hy).mp p)
  · rw [imageHom_src, ix, iy, l.src]
  · rw [imageHom_dst, ix, iy, t.src]

variable {f : SystemMap false g.move S T} {d : CompatibleEvaluationMap a b f v}

/-- Composition in two covariant steps. -/
lemma Corresponds.chain (p : d.Corresponds x y i j) {k}
    (q : e.Corresponds (v.closedTerm x) (v.closedTerm y) j k) :
    (d.comp e).Corresponds x y i k := by
  unfold Corresponds
  rw [imageHom_comp]
  exact (CommSquare.pushforward p (h₀.app _)).stack q

end CompatibleEvaluationMap

section
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {S : SectionSystem.{w} SiteContexts} {X Y : Labels}

lemma reflects {A : Cochain} (r : Bool) (E : TermEvaluation S Y) {a b : TermMap X Y True}
    (eq : a = b) (x y : ClosedTerm X True s)
    (f : Morita.CohomologyMap A ((E.chooseOpposite r).complex (a.mapRegular x) (a.mapRegular y)))
    (g : Morita.CohomologyMap A ((E.chooseOpposite r).complex (b.mapRegular x) (b.mapRegular y)))
    (bolts : ∀ z : GrassmannH A,
      HEq (E.chooseOppositeBundledHom r (a.mapRegular x) (a.mapRegular y) (GrassmannH.map f z))
          (E.chooseOppositeBundledHom r (b.mapRegular x) (b.mapRegular y) (GrassmannH.map g z)))
    (u : Morita.Cohomology A) :
    HEq ((E.chooseOpposite r).arrow (a.mapRegular x) (a.mapRegular y) (f u))
        ((E.chooseOpposite r).arrow (b.mapRegular x) (b.mapRegular y) (g u)) := by
  cases eq
  have e : f = g :=
    GrassmannH.map_faithful (fun z => E.chooseOpposite_inj _ _ _ (eq_of_heq (bolts z)))
  rw [e]

lemma chooseOppositeRoof (r : Bool) (E : TermEvaluation S Y)
    (x y : ClosedTerm Y True s) (z : GrassmannH ((E.chooseOpposite r).complex x y)) :
    (E.chooseOppositeBundledHom r x y z).src = chooseDirection r (E.eval x) (E.eval y) ∧
    (E.chooseOppositeBundledHom r x y z).dst = chooseDirection r (E.eval y) (E.eval x) := by
  cases r <;> exact ⟨rfl, rfl⟩

end

variable {S : SectionSystem.{w} SiteContexts} {T : SectionSystem.{w'} SiteContexts}
    {X Y : Labels} {E : TermEvaluation S X} {F : TermEvaluation T Y}

def chooseOppositeTransport (r : Bool) (E : TermEvaluation S X)
    (J : RestrictedTransport E.interpretation False) :
    RestrictedTransport (E.chooseOpposite r) False :=
  match r with
  | false => J
  | true => J.op

def chooseOppositeMap (r : Bool) (E : TermEvaluation S X) (F : TermEvaluation T Y)
    {J : RestrictedTransport E.interpretation False} {L : RestrictedTransport F.interpretation
        False}
    {f : TermMap X Y True} (p : RestrictedMap J L f) :
    RestrictedMap (chooseOppositeTransport r E J) (chooseOppositeTransport r F L) f :=
  match r with
  | false => p
  | true => p.op

lemma chooseOppositeTransport_true (r : Bool) (J : RestrictedTransport E.interpretation False) :
    (chooseOppositeTransport r E J).transport.restrictedTransport True = E.chooseOppositeOp r
      (J.transport.restrictedTransport True) := by
  cases r <;> rfl

end

end OAI.Geometry.Skein.WeightedTangle.Realization.Twisting
