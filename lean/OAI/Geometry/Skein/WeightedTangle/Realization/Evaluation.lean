import OAI.Geometry.Skein.WeightedTangle.Realization.InputSquares
import OAI.Geometry.Skein.WeightedTangle.Realization.LabelRestriction

/-!
Evaluation on finite label presentations respects substitution and variables, giving the realization
of operations on their inputs.
-/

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
    {v : ∀ i, Site (R i)} {X Y : Labels}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

variable {d e f : FiniteLabels X}
  {S : SectionSystem.{w} SiteContexts} {p : LabelAssignment S X} {E : TermEvaluation S X}

abbrev LabelAssignment.inputValues (p : LabelAssignment S X) (d : FiniteLabels X) :
    InputObjects S d.site :=
  fun i => p.admitLabel (d.name i)

namespace LabelRestriction

def cut (c : LabelRestriction d e) (u : InputArrows S d.site) : InputArrows S e.site := by
  induction e, c using LabelRestriction.byTake
  rename_i n ρ inj
  exact fun i => u (ρ i)

lemma cut_comp (c : LabelRestriction d e) (b : LabelRestriction e f) (u : InputArrows S d.site) :
    (c.comp b).cut u = b.cut (c.cut u) := by
  induction e, c using LabelRestriction.byTake
  induction f, b using LabelRestriction.byTake
  rfl

lemma cut_inputIsos (c : LabelRestriction d e) {x u} (h : InputIsos S (p.inputValues d) x u) :
    InputIsos S (p.inputValues e) (S.push x c.arrow) (c.cut u) := by
  induction e, c using LabelRestriction.byTake
  intro i
  rw [slotVal, ← S.push_comp, arrow_take, projection_slotAt]
  exact h _

lemma cut_compatibleIsos (c : LabelRestriction d e)
    {x : S.LiftedObject (inputContext d.site)} {u x' u' b} (h : CompatibleIsos S x u x' u' b) :
    CompatibleIsos S (S.push x c.arrow) (c.cut u) (S.push x' c.arrow) (c.cut u')
      (S.send b c.arrow) := by
  refine ⟨by rw [S.send_src, h.src], by rw [S.send_dst, h.dst], ?_⟩
  induction e, c using LabelRestriction.byTake
  intro i
  rw [slotHom, ← S.send_comp, arrow_take, projection_slotAt]
  exact h.placementMap _

end LabelRestriction

structure EvaluationOnInputs (p : LabelAssignment S X) (E : TermEvaluation S X) where
  eval {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (d : FiniteLabels X) (A : StationaryOp d.site s) :
    S.LiftedObject (inputContext d.site) → InputArrows S d.site → BundledGrassmannHom (categoryAt S s)
  isoFromTo {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (d : FiniteLabels X) (A : StationaryOp d.site s)
    {x u} (h : InputIsos S (p.inputValues d) x u) :
    IsoFromTo (eval d A x u) (S.objectVal (S.push x A.arrow)) (E.eval (A.join d.line))
  placementMap {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (d : FiniteLabels X) (A : StationaryOp d.site s)
    {x u x' u' b}
    (h : InputIsos S (p.inputValues d) x u) (k : InputIsos S (p.inputValues d) x' u')
    (q : CompatibleIsos S x u x' u' b) :
    CommutesAtSource (leg S b A.arrow) (eval d A x u) (eval d A x' u')
  finiteWeights {M : Manifold.Collars.CollaredPiece 2} {s : Site M} {d e : FiniteLabels X}
    (c : LabelRestriction d e) (B : StationaryOp e.site s) (x u) :
    eval d (c.push B) x u = eval e B (S.push x c.arrow) (c.cut u)

structure FullPresentation (p : LabelAssignment S X) (y : ClosedTerm X True s)
    (z : (categoryAt S s).Obj) where
  labels : FiniteLabels X
  op : StationaryOp labels.site s
  resolvedTangle (i) : i ∈ op.dom
  shape : op.join labels.line = y
  operationValue : OperationValue S (p.inputValues labels) op z

namespace FullPresentation
variable {y : ClosedTerm X True s} {z : (categoryAt S s).Obj}
  (w : FullPresentation p y z)

lemma locate (d : FiniteLabels X) (A : StationaryOp d.site s) (eq : A.join d.line = y) :
    ∃! c : LabelRestriction d w.labels, A = c.push w.op :=
  align d w.labels A w.op w.resolvedTangle (eq.trans w.shape.symm)

def evalArrow (d : FiniteLabels X) (A : StationaryOp d.site s) (eq : A.join d.line = y)
    (x : S.LiftedObject (inputContext d.site)) (u : InputArrows S d.site) : BundledGrassmannHom
      (categoryAt S s) :=
  let c := (w.locate d A eq).choose
  w.operationValue.eval (S.push x c.arrow) (c.cut u)

lemma formula (d : FiniteLabels X) (A : StationaryOp d.site s) (eq)
    (c : LabelRestriction d w.labels) (p : A = c.push w.op) (x u) :
    w.evalArrow d A eq x u = w.operationValue.eval (S.push x c.arrow) (c.cut u) := by
  rw [(w.locate d A eq).choose_spec.2 c p]
  rfl

lemma isoFromTo (d : FiniteLabels X) (A : StationaryOp d.site s) (eq : A.join d.line = y)
    {x u} (h : InputIsos S (p.inputValues d) x u) :
    IsoFromTo (w.evalArrow d A eq x u) (S.objectVal (S.push x A.arrow)) z := by
  obtain ⟨c, f⟩ := (w.locate d A eq).exists
  rw [w.formula d A eq c f, f, ← c.arrow_push, S.push_comp]
  exact w.operationValue.isoFromTo (c.cut_inputIsos h)

lemma placementMap (d : FiniteLabels X) (A : StationaryOp d.site s) (eq : A.join d.line = y)
    {x u x' u' b} (h : InputIsos S (p.inputValues d) x u) (k : InputIsos S (p.inputValues d) x' u')
    (q : CompatibleIsos S x u x' u' b) :
    CommutesAtSource (leg S b A.arrow) (w.evalArrow d A eq x u) (w.evalArrow d A eq x' u') := by
  obtain ⟨c, f⟩ := (w.locate d A eq).exists
  rw [w.formula d A eq c f, w.formula d A eq c f,
    f, ← c.arrow_push, leg, S.send_comp]
  exact w.operationValue.placementMap (c.cut_inputIsos h) (c.cut_inputIsos k)
    (c.cut_compatibleIsos q)

lemma finiteWeights (c : LabelRestriction d e) (B : StationaryOp e.site s) (eq₁ eq₂) (x u) :
    w.evalArrow d (c.push B) eq₁ x u =
      w.evalArrow e B eq₂ (S.push x c.arrow) (c.cut u) := by
  obtain ⟨b, f⟩ := (w.locate e B eq₂).exists
  have g : c.push B = (c.comp b).push w.op := by rw [c.push_comp,f]
  rw [w.formula _ _ _ _ g, w.formula _ _ _ _ f,
    c.arrow_comp, S.push_comp, c.cut_comp]

lemma exists_fullPresentation (h : y.HasFiniteFibers True) (a : EvaluationCertificate p y z) :
    ∃ v : FullPresentation p y z, v.evalArrow a.finiteLabels a.op a.shape a.entry a.inputArrows =
      a.outputIso := by
  obtain ⟨d, B, k, eq⟩ := spell h
  obtain ⟨c, f⟩ := (align a.finiteLabels d a.op B k (a.shape.trans eq.symm)).exists
  have q : IsoFromTo a.outputIso (S.objectVal (S.push (S.push a.entry c.arrow) B.arrow)) z := by
    rw [← S.push_comp, c.arrow_push, ← f]
    exact a.output_iso
  have m : InputIsos S (p.inputValues a.finiteLabels) a.entry a.inputArrows := a.seated
  obtain ⟨tone, g⟩ := diskEquivalence (c.cut_inputIsos m) q
  let v : FullPresentation p y z := ⟨d, B, k, eq, tone⟩
  exact ⟨v, (v.formula _ _ _ c f _ _).trans g⟩

end FullPresentation

lemma FiniteLabels.hasFiniteFibers (d : FiniteLabels X) (A : StationaryOp d.site s) :
    (A.join d.line).HasFiniteFibers True :=
  A.join_hasFiniteFibers (fun _ => Term.HasFiniteFibers.atom _)

lemma exists_evaluationOnInputs (p : LabelAssignment S X) (E : TermEvaluation S X)
    (ε : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (y : ClosedTerm X True s),
        y.HasFiniteFibers True →
      EvaluationCertificate p y (E.eval y)) :
    ∃ r : EvaluationOnInputs p E, ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M}
      (y : ClosedTerm X True s)
      (h : y.HasFiniteFibers True),
      r.eval (ε y h).finiteLabels (ε y h).op (ε y h).entry (ε y h).inputArrows =
        (ε y h).outputIso := by
  choose w recovers using (fun {M} {s : Site M} (y : ClosedTerm X True s) h =>
    FullPresentation.exists_fullPresentation h (ε y h))
  let play {M} {s : Site M} (d : FiniteLabels X) (A : StationaryOp d.site s) :=
    (w _ (d.hasFiniteFibers A)).evalArrow d A rfl
  have change_play {M} {s : Site M} (d : FiniteLabels X) (A : StationaryOp d.site s)
      {y} (h : y.HasFiniteFibers True) (eq : A.join d.line = y) :
      play d A = (w y h).evalArrow d A eq := by
    subst y; rfl
  refine ⟨⟨play, fun d A _ _ => (w _ (d.hasFiniteFibers A)).isoFromTo d A rfl,
    fun d A _ _ _ _ _ => (w _ (d.hasFiniteFibers A)).placementMap d A rfl, ?_⟩, ?_⟩
  · intro M s d e c B x u
    rw [change_play _ _ (e.hasFiniteFibers B) (c.push_join B)]
    exact (w _ _).finiteWeights c B _ rfl _ _
  · intro M s y h
    exact congrFun (congrFun (change_play _ _ h (ε y h).shape)
      (ε y h).entry) (ε y h).inputArrows |>.trans (recovers y h)

end

end OAI.Geometry.Skein.WeightedTangle.Realization

/-! A `EvaluationOnInputs` induces `OperationEvaluation`. -/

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
    {v : ∀ i, Site (R i)} {X Y : Labels}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

section Thinning
namespace LabelRestriction
variable {d e : FiniteLabels X} (c : LabelRestriction d e) (B : ∀ i, StationaryOp e.site (t i))
    (h : DisjointSupports fun i => (B i).dom)

lemma push_sep (h : DisjointSupports fun i => (B i).dom) :
    DisjointSupports fun i => (c.push (B i)).dom := by
  induction e, c using LabelRestriction.byTake
  rename_i n ρ inj
  exact separate_sub B h _ (separate_var d.site inj)

lemma push_sub (A : StationaryOp t s) :
    c.push (A.sub B h) =
      A.sub (fun i => c.push (B i)) (c.push_sep B h) := by
  induction e, c using LabelRestriction.byTake
  rename_i n ρ inj
  exact StationaryOp.sub_assoc B h _ (separate_var d.site inj) A

lemma arrow_cast :
    c.arrow ≫ castList B h =
      castList (fun i => c.push (B i)) (c.push_sep B h) := by
  induction e, c using LabelRestriction.byTake
  rename_i n ρ inj
  exact cast_comp B h _ (separate_var d.site inj)

end LabelRestriction
end Thinning

variable {S : SectionSystem.{w} SiteContexts} {p : LabelAssignment S X} {E : TermEvaluation S X}

namespace EvaluationOnInputs
variable (r : EvaluationOnInputs p E)

lemma up (d : FiniteLabels X) (B : ∀ i, StationaryOp d.site (t i)) (h)
    {x u} (k : InputIsos S (p.inputValues d) x u) :
    E.Up True (fun i => (B i).join d.line)
      (S.push x (castList B h)) (fun i => r.eval d (B i) x u) where
  hasFiniteFibers i := d.hasFiniteFibers (B i)
  leg i := by rw [slotVal_castList]; exact r.isoFromTo d _ k

lemma poised (d : FiniteLabels X) (B : ∀ i, StationaryOp d.site (t i)) (h)
    {x u x' u' b} (k : InputIsos S (p.inputValues d) x u) (l : InputIsos S (p.inputValues d) x' u')
    (p : CompatibleIsos S x u x' u' b) :
    CompatibleIsos S (S.push x (castList B h)) (fun i => r.eval d (B i) x u)
      (S.push x' (castList B h)) (fun i => r.eval d (B i) x' u')
      (S.send b (castList B h)) where
  src := by rw [S.send_src,p.src]
  dst := by rw [S.send_dst,p.dst]
  placementMap i := by rw [slotHom_castList]; exact r.placementMap d _ k l p

private lemma exists_operationValue (A : StationaryOp t s) (y : ∀ i, ClosedTerm X True (t i))
    (hy : ∀ i, (y i).HasFiniteFibers True) :
    ∃ a : OperationValue S (fun i => E.eval (y i)) A (E.eval (A.join y)),
      ∀ (d : FiniteLabels X) (B : ∀ i, StationaryOp d.site (t i)) (g)
        (_eq : ∀ i, (B i).join d.line = y i)
        (x u) (_k : InputIsos S (p.inputValues d) x u),
      a.eval (S.push x (castList B g)) (fun i => r.eval d (B i) x u) =
        r.eval d (A.sub B g) x u := by
  obtain ⟨e, C, h, cover, eq⟩ := cast_finiteLabels hy
  have yy := funext eq
  subst y
  obtain ⟨x₀, u₀, k₀⟩ := has_inputIsos S (p.inputValues e)
  have rise := r.isoFromTo e (A.sub C h) k₀
  rw [StationaryOp.sub_join, ← A.cast_arrow, S.push_comp] at rise
  obtain ⟨a, w⟩ := diskEquivalence (θ := fun i => E.eval ((C i).join e.line))
    (r.up e C h k₀).leg rise
  refine ⟨a, ?_⟩
  have at_e (x u) (k : InputIsos S (p.inputValues e) x u) :
      a.eval (S.push x (castList C h)) (fun i => r.eval e (C i) x u) =
        r.eval e (A.sub C h) x u := by
    obtain ⟨b, q⟩ := compare_inputIsos k k₀
    have l := a.placementMap (r.up e C h k).leg (r.up e C h k₀).leg (r.poised e C h k k₀ q)
    rw [w, leg, ← S.send_comp, A.cast_arrow] at l
    exact l.eq_ini (r.placementMap e (A.sub C h) k k₀ q)
  intro d B g eq x u k
  obtain ⟨c, p⟩ := align_many d e B C g h cover eq
  have bb := funext p
  subst B
  rw [← c.arrow_cast, S.push_comp, ← c.push_sub, r.finiteWeights,
    funext (fun i => r.finiteWeights c (C i) x u)]
  exact at_e _ _ (c.cut_inputIsos k)

open Classical in
def opIso (A : StationaryOp t s) (y : ∀ i, ClosedTerm X True (t i))
    (x : S.LiftedObject (inputContext t)) (u : InputArrows S t) : BundledGrassmannHom
      (categoryAt S s) :=
  if h : ∀ i, (y i).HasFiniteFibers True then (r.exists_operationValue A y h).choose.eval x u
  else BundledGrassmannHom.one (E.eval (A.join y))

lemma opIso_isoFromTo (A : StationaryOp t s) {y x u} (k : E.Up True y x u) :
    IsoFromTo (r.opIso A y x u) (S.objectVal (S.push x A.arrow)) (E.eval (A.join y)) := by
  rw [opIso, dite_eq_left k.hasFiniteFibers]
  exact (r.exists_operationValue A y k.hasFiniteFibers).choose.isoFromTo k.leg

lemma opIso_placementMap (A : StationaryOp t s) {y x u x' u' b}
    (k : E.Up True y x u) (l : E.Up True y x' u')
    (q : CompatibleIsos S x u x' u' b) :
    CommutesAtSource (leg S b A.arrow) (r.opIso A y x u) (r.opIso A y x' u') := by
  rw [opIso, dite_eq_left k.hasFiniteFibers, opIso, dite_eq_left k.hasFiniteFibers]
  exact (r.exists_operationValue A y k.hasFiniteFibers).choose.placementMap k.leg l.leg q

lemma opIso_play (A : StationaryOp t s) (d : FiniteLabels X) (B : ∀ i, StationaryOp d.site (t i))
    (g)
    {x u} (k : InputIsos S (p.inputValues d) x u) :
    r.opIso A (fun i => (B i).join d.line)
        (S.push x (castList B g)) (fun i => r.eval d (B i) x u) =
      r.eval d (A.sub B g) x u := by
  rw [opIso, dite_eq_left (r.up d B g k).hasFiniteFibers]
  exact (r.exists_operationValue A _ (r.up d B g k).hasFiniteFibers).choose_spec _ _ _
    (fun _ => rfl) _ _ k

lemma opIso_var (i) {y x u} (k : E.Up True y x u) :
    r.opIso (.var t i) y x u = u i := by
  obtain ⟨d, B, h, _, eq⟩ := cast_finiteLabels k.hasFiniteFibers
  have yy := funext eq
  subst y
  obtain ⟨x₀, u₀, k₀⟩ := has_inputIsos S (p.inputValues d)
  obtain ⟨b, q⟩ := compare_up k (r.up d B h k₀)
  have l := r.opIso_placementMap (.var t i) k (r.up d B h k₀) q
  have v : (StationaryOp.var t i).sub B h = B i := PartialOp.var_sub ..
  rw [r.opIso_play _ _ _ _ k₀, v] at l
  exact l.eq_ini (q.placementMap i)

lemma opIso_up (B : ∀ i, StationaryOp v (t i)) (h) {y x u} (k : E.Up True y x u) :
    E.Up True (fun i => (B i).join y)
      (S.push x (castList B h)) (fun i => r.opIso (B i) y x u) where
  hasFiniteFibers i := (B i).join_hasFiniteFibers k.hasFiniteFibers
  leg i := by rw [slotVal_castList]; exact r.opIso_isoFromTo _ k

lemma opIso_sub (A : StationaryOp t s) (B : ∀ i, StationaryOp v (t i)) (h)
    {y x u} (k : E.Up True y x u) :
    r.opIso (A.sub B h) y x u =
      r.opIso A (fun i => (B i).join y)
        (S.push x (castList B h)) (fun i => r.opIso (B i) y x u) := by
  obtain ⟨d, C, g, _, eq⟩ := cast_finiteLabels k.hasFiniteFibers
  have yy := funext eq
  subst y
  obtain ⟨x₀, u₀, k₀⟩ := has_inputIsos S (p.inputValues d)
  have k' := r.up d C g k₀
  obtain ⟨b, q⟩ := compare_up k k'
  have l := r.opIso_placementMap (A.sub B h) k k' q
  rw [r.opIso_play _ _ _ _ k₀, StationaryOp.sub_assoc] at l

  have m := r.opIso_placementMap A (r.opIso_up B h k) (r.opIso_up B h k')
    (b := S.send b (castList B h)) {
      src := by rw [S.send_src,q.src]
      dst := by rw [S.send_dst,q.dst]
      placementMap i := by
        rw [slotHom_castList]
        exact r.opIso_placementMap _ k k' q
    }
  rw [leg, ← S.send_comp, StationaryOp.cast_arrow,
    funext (fun i => r.opIso_play (B i) d C g k₀),
    ← S.push_comp x₀, cast_comp] at m
  refine l.eq_ini ?_
  rw [← r.opIso_play A _ _ _ k₀, funext (fun i => (B i).sub_join C g d.line)]
  exact m

def operationEvaluation : OperationEvaluation E True where
  opIso := r.opIso
  isoFromTo := r.opIso_isoFromTo
  var := r.opIso_var
  sub := r.opIso_sub
  stable A _ b _ _ k l q :=
    r.opIso_placementMap A k l (b := b) ⟨rfl, rfl, q⟩

end EvaluationOnInputs

abbrev oneFiniteLabels (a : X s) : FiniteLabels X :=
  ⟨1, _, fun _ => s, fun _ => a⟩

namespace EvaluationOnInputs
variable (r : EvaluationOnInputs p E)

private lemma atom_evalLabel (a : X s) :
    ∃ w, IsoFromTo w (p.admitLabel a) (E.eval (.atom X a)) ∧
      ∀ x u, InputIsos S (p.inputValues (oneFiniteLabels a)) x u →
        r.eval (oneFiniteLabels a) (.var _ 0) x u = (u 0).compTotal w := by
  let d := oneFiniteLabels a
  obtain ⟨x₀, h⟩ := enter S d.site (p.inputValues d)
  let u₀ : InputArrows S d.site := fun _ => .one (p.admitLabel a)
  have k₀ : InputIsos S (p.inputValues d) x₀ u₀ := fun i => by
    rw [h]
    exact IsoFromTo.one _
  refine ⟨r.eval d (.var _ 0) x₀ u₀, ?_, ?_⟩
  · have p := r.isoFromTo d (.var _ 0) k₀
    rw [StationaryOp.var_join] at p
    change IsoFromTo _ (slotVal S x₀ 0) (E.eval (.atom X a)) at p
    rw [h] at p
    exact p
  intro x u k
  obtain ⟨b, q⟩ := compare_inputIsos k k₀
  have eq := (q.placementMap 0).eq_left
  have one : u₀ 0 = .one (slotHom S b 0).dst :=
    congrArg BundledGrassmannHom.one (q.placementMap 0).topRight
  rw [one, BundledGrassmannHom.compTotal_one] at eq
  rw [← eq]
  exact (r.placementMap d (.var _ 0) k k₀ q).eq_left.symm

def labelCompatibility : LabelCompatibility p E where
  evalLabel a := (r.atom_evalLabel a).choose
  isoFromTo a := (r.atom_evalLabel a).choose_spec.1

lemma eval_variable (d : FiniteLabels X) (i) {x u} (k : InputIsos S (p.inputValues d) x u) :
    r.eval d (.var d.site i) x u = (u i).compTotal (r.labelCompatibility.evalLabel (d.name i)) := by
  let c : LabelRestriction d (oneFiniteLabels (d.name i)) :=
    .take d (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim ..)
  let ρ : Fin 1 → Fin d.arity := fun _ => i
  have eq : c.push (.var _ 0) = .var d.site i :=
    PartialOp.var_sub (fun j => StationaryOp.var d.site (ρ j)) (separate_var (r := ρ) d.site c.inj) 0
  rw [← eq, r.finiteWeights]
  exact (r.atom_evalLabel (d.name i)).choose_spec.2 _ _ (c.cut_inputIsos k)

lemma opIso_finiteLabels (d : FiniteLabels X) (A : StationaryOp d.site s)
    {x u} (k : InputIsos S (p.inputValues d) x u) :
    r.operationEvaluation.opIso A d.line x
      (fun i => (u i).compTotal (r.labelCompatibility.evalLabel (d.name i))) =
    r.eval d A x u := by
  have h : DisjointSupports fun i => (StationaryOp.var d.site i).dom :=
    separate_var d.site injective_id
  have g := r.opIso_play A d (StationaryOp.var d.site) h k
  rw [funext (fun i => StationaryOp.var_join i d.line),
    funext (fun i => r.eval_variable d i k),
    show castList _ h = 𝟙 _ from Families.cast_var _,
    S.push_id,
    show A.sub _ h = A from PartialOp.sub_vars ..] at g
  exact g

end EvaluationOnInputs

theorem realize
    (p : LabelAssignment S X) (E : TermEvaluation S X)
    (ε : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s),
        x.HasFiniteFibers True →
      EvaluationCertificate p x (E.eval x)) :
    ∃ (q : OperationEvaluation E True) (o : LabelCompatibility p E),
      ∀ {M : Manifold.Collars.CollaredPiece 2} {s : Site M} (x : ClosedTerm X True s)
        (h : x.HasFiniteFibers True),
      q.Recovers o (ε x h) := by
  obtain ⟨r, k⟩ := exists_evaluationOnInputs p E ε
  exact ⟨r.operationEvaluation, r.labelCompatibility, fun x h =>
    (r.opIso_finiteLabels (ε x h).finiteLabels (ε x h).op (ε x h).seated).trans (k x h)⟩

end

end OAI.Geometry.Skein.WeightedTangle.Realization
