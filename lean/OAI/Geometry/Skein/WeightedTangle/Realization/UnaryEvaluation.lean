import OAI.Geometry.Skein.WeightedTangle.Realization.InputLayouts
import OAI.Geometry.Skein.WeightedTangle.Realization.TermComparison

/-!
The coefficientwise action of an operation on unary contexts determines its output arrows and
verifies the evaluation laws.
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
    {v : ∀ i, Site (R i)} {X Y : Labels} {d : Prop}

open OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}

abbrev identityInputs (E : TermEvaluation S X) (x : inputTerms X t) : InputArrows S t :=
  fun i => .one (E.eval (x i))

abbrev prependArrow (a : BundledGrassmannHom (categoryAt S s)) (b : InputArrows S t) :
    InputArrows S (addSite s t) :=
  Fin.cases a b

abbrev RealizesInputs (E : TermEvaluation S X) (x y : inputTerms X t) (a : InputArrows S t) :=
  ∀ i, Spans E True (x i) (y i) (a i)

lemma RealizesInputs.identityInputs {x : inputTerms X t} (h : ∀ i, (x i).HasFiniteFibers True) :
    RealizesInputs E x x (identityInputs E x) :=
  fun i => Spans.one E (h i)

lemma Spans.prepend {x y : ClosedTerm X True s} {u w : inputTerms X t} {a b}
    (h : Spans E True x y a) (k : RealizesInputs E u w b) :
    RealizesInputs E (addLine x u) (addLine y w) (prependArrow a b) :=
  Fin.cases h k

lemma addLine_rest (x y : ClosedTerm X True s) (u : inputTerms X t) :
    ∀ i, i ≠ 0 → addLine x u i = addLine y u i :=
  Fin.cases (fun h => (h rfl).elim) (fun _ _ => rfl)

lemma prependArrow_eq_id (x : ClosedTerm X True s) (u : inputTerms X t)
    (a : BundledGrassmannHom (categoryAt S s)) :
    ∀ i, i ≠ 0 → prependArrow a (identityInputs E u) i = .one (E.eval (addLine x u i)) :=
  Fin.cases (fun h => (h rfl).elim) (fun _ _ => rfl)

namespace OperationEvaluation

variable (q : OperationEvaluation E True) {t : Site N}

private lemma exists_unaryAction (C : Context X True t s) (x y : ClosedTerm X True t)
    (a : BundledGrassmannHom (categoryAt S t)) :
    ∃ b : BundledGrassmannHom (categoryAt S s), C.HasFiniteFibers True → Spans E True x y a →
      Spans E True (C.fill x) (C.fill y) b ∧
      ∀ {Y : Labels} {k : LabelMap X Y} {v : TermAlgebra Y q.arrowFamily},
        q.Test k v → ∀ {z : ClosedTerm Y True t}, z.HasFiniteFibers True →
        v.read z = ⟨x, y, a⟩ →
        v.read ((relabelContext k C).fill z) = ⟨C.fill x, C.fill y, b⟩ := by
  by_cases h : C.HasFiniteFibers True
  swap
  · exact ⟨.one (E.eval (C.fill x)), fun e => (h e).elim⟩
  obtain ⟨d, A, u, j⟩ := exists_stationaryOp_of_context h
  let i : A.dom := ⟨0, u 0⟩

  refine ⟨q.outputArrow A (addLine x d.line) (addLine y d.line)
      (prependArrow a (identityInputs E d.line)),
    fun _ g => ?_⟩
  rw [← (j x).1, ← (j y).1]
  have e := g.prepend (RealizesInputs.identityInputs d.line_hasFiniteFibers)
  refine ⟨q.outputArrow_spans A e, ?_⟩
  intro Y k v p z hz eq
  rw [← (j x).2]
  exact p.partialContext A i (fun i => (e i).left)
    (addLine_rest x y d.line) (prependArrow_eq_id x d.line a) hz eq

def unaryAction (C : Context X True t s) (x y : ClosedTerm X True t)
    (a : BundledGrassmannHom (categoryAt S t)) :
    BundledGrassmannHom (categoryAt S s) :=
  (q.exists_unaryAction C x y a).choose

variable {C : Context X True t s} {x y z : ClosedTerm X True t}
    {a b : BundledGrassmannHom (categoryAt S t)}

lemma unaryAction_spans (h : C.HasFiniteFibers True) (g : Spans E True x y a) :
    Spans E True (C.fill x) (C.fill y) (q.unaryAction C x y a) :=
  ((q.exists_unaryAction C x y a).choose_spec h g).1

lemma Test.unaryAction {q : OperationEvaluation E True}
    {k : LabelMap X Y} {v : TermAlgebra Y q.arrowFamily} (p : q.Test k v)
    (h : C.HasFiniteFibers True) (g : Spans E True x y a)
    {w : ClosedTerm Y True t} (hw : w.HasFiniteFibers True) (e : v.read w = ⟨x, y, a⟩) :
    v.read ((relabelContext k C).fill w) = ⟨C.fill x, C.fill y, q.unaryAction C x y a⟩ :=
  ((q.exists_unaryAction C x y a).choose_spec h g).2 p hw e

lemma unaryAction_partialContext {t : ∀ i, Site (L i)} (A : StationaryOp t s) (i : A.dom)
    {x y : inputTerms X t} {a : InputArrows S t}
    (g : RealizesInputs E x y a)
    (rest : ∀ j, j ≠ i.val → x j = y j)
    (still : ∀ j, j ≠ i.val → a j = .one (E.eval (x j))) :
    q.unaryAction (A.partialContext x i) (x i) (y i) (a i) = q.outputArrow A x y a := by
  obtain ⟨Y, k, v, w, p, hw, e⟩ := q.has_test (g i)
  have hx : ∀ j, (x j).HasFiniteFibers True := fun j => (g j).left
  exact congrArg EvaluatedArrow.a ((p.unaryAction (A.partialContext_hasFiniteFibers hx i)
        (g i) hw e).symm.trans
    (p.partialContext A i hx rest still hw e))

lemma unaryAction_first (R : FiniteLabels X) (A : StationaryOp (addSite t R.site) s)
    (h : 0 ∈ A.dom)
    (eq : A.partialContext (addLine x R.line) ⟨0, h⟩ = C)
    (g : Spans E True x y a) :
    q.unaryAction C x y a =
      q.outputArrow A (addLine x R.line) (addLine y R.line)
        (prependArrow a (identityInputs E R.line)) := by
  rw [← eq]
  exact q.unaryAction_partialContext A ⟨0, h⟩ (g.prepend
      (RealizesInputs.identityInputs R.line_hasFiniteFibers))
    (addLine_rest x y _) (prependArrow_eq_id x R.line a)

lemma unaryAction_id (g : Spans E True x y a) :
    q.unaryAction (Context.id X t) x y a = a := by
  obtain ⟨Y, k, v, w, p, hw, e⟩ := q.has_test g

  have m := p.unaryAction Term.HasFiniteFibers.id g hw e
  rw [relabelContext_id, Context.fill_id, e] at m
  exact congrArg EvaluatedArrow.a m.symm

lemma unaryAction_pre {R : Manifold.Collars.CollaredPiece 2} {u : Site R} {D : Context X True s u}
    (d : D.HasFiniteFibers True) (h : C.HasFiniteFibers True) (g : Spans E True x y a) :
    q.unaryAction (D.pre C) x y a =
      q.unaryAction D (C.fill x) (C.fill y) (q.unaryAction C x y a) := by
  obtain ⟨Y, k, v, w, p, hw, e⟩ := q.has_test g
  have m := p.unaryAction (d.pre h) g hw e
  rw [relabelContext_pre k D C x, Context.fill_pre, p.unaryAction d (q.unaryAction_spans h g)
    ((relabelContext_hasFiniteFibers k h).fill hw) (p.unaryAction h g hw e)] at m
  exact congrArg EvaluatedArrow.a m.symm

lemma unaryAction_one (h : C.HasFiniteFibers True) (g : x.HasFiniteFibers True) :
    q.unaryAction C x x (.one (E.eval x)) = .one (E.eval (C.fill x)) := by
  obtain ⟨d, A, u, j⟩ := exists_stationaryOp_of_context h
  rw [q.unaryAction_first d A (u 0) (j x).2 (Spans.one E g), ← (j x).1]
  have k : prependArrow (.one (E.eval x)) (identityInputs E d.line) =
      identityInputs E (addLine x d.line) :=
    funext (Fin.cases rfl (fun _ => rfl))
  rw [k]
  exact q.outputArrow_one A (addLine_hasFiniteFibers g d.line_hasFiniteFibers)

lemma unaryAction_link (h : C.HasFiniteFibers True) (g : Spans E True x y a)
    (k : Spans E True y z b) :
    q.unaryAction C x z (a.compTotal b) = (q.unaryAction C x y a).compTotal
      (q.unaryAction C y z b) := by
  obtain ⟨d, A, u, j⟩ := exists_stationaryOp_of_context h
  rw [q.unaryAction_first d A (u 0) (j x).2 g, q.unaryAction_first d A (u 0) (j y).2 k,
    q.unaryAction_first d A (u 0) (j x).2 (g.link k), ← q.outputArrow_link A
      (g.prepend (RealizesInputs.identityInputs d.line_hasFiniteFibers)) (k.prepend (RealizesInputs.identityInputs d.line_hasFiniteFibers))]
  exact congrArg _ (funext (Fin.cases rfl fun i =>
    (BundledGrassmannHom.compTotal_one (.one (E.eval (d.line i)))).symm))

section
variable {t : ∀ i, Site (L i)}

lemma unaryAction_two (A : StationaryOp t s) (i j : A.dom) (ne : i.val ≠ j.val)
    {x y : inputTerms X t} {a : InputArrows S t}
    (g : RealizesInputs E x y a)
    (same : ∀ k, k ≠ i.val → k ≠ j.val →
      x k = y k ∧ a k = .one (E.eval (x k))) :
    (q.unaryAction (A.partialContext x i) (x i) (y i) (a i)).compTotal
      (q.unaryAction (A.partialContext y j) (x j) (y j) (a j)) =
      q.outputArrow A x y a := by
  let z k := if k = i.val then y k else x k
  let b k := if k = i.val then a k else BundledGrassmannHom.one (E.eval (x k))
  let c k := if k = i.val then BundledGrassmannHom.one (E.eval (y k)) else a k
  have m : RealizesInputs E x z b := by
    intro k
    unfold z b
    split
    · exact g k
    exact Spans.one E (g k).left
  have n : RealizesInputs E z y c := by
    intro k
    unfold z c
    split
    · exact Spans.one E (g k).right
    exact g k
  have keep (k) (hk : k ≠ j.val) : z k = y k := by
    unfold z; split
    · rfl
    exact (same k ‹_› hk).1
  have still (k) (hk : k ≠ j.val) : c k = .one (E.eval (z k)) := by
    unfold z c; split
    · rfl
    exact (same k ‹_› hk).2

  have p :=
    q.unaryAction_partialContext A i m (fun k hk => (ite_eq_right hk).symm)
      (fun _ hk => ite_eq_right hk)
  rw [show z i = y i from ite_eq_left rfl, show b i = a i from ite_eq_left rfl] at p
  have r := q.unaryAction_partialContext A j n keep still
  have cq : A.partialContext y j = A.partialContext z j :=
    (A.term X).partialSubstitution_eq (fun i => y i) j (fun i => z i) (fun k hk => keep k (fun e => hk (Subtype.ext e)))
  rw [← cq, show z j = x j from ite_eq_right ne.symm, show c j = a j from ite_eq_right ne.symm] at r
  rw [p, r, ← q.outputArrow_link A m n]
  refine congrArg _ (funext fun k => ?_)
  unfold b c; split
  · exact (g k).dst ▸ BundledGrassmannHom.compTotal_one _
  · exact (g k).src ▸ BundledGrassmannHom.one_compTotal _

end

lemma unaryAction_swap {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Site (L i)}
    {T : Term X True t s} (h : T.HasFiniteFibers True)
    {i j : I} (ne : i ≠ j)
    {x y : ∀ k, ClosedTerm X True (t k)}
    (hx : ∀ k, (x k).HasFiniteFibers True)
    (rest : ∀ k, k ≠ i → k ≠ j → x k = y k)
    {a b} (p : Spans E True (x i) (y i) a) (r : Spans E True (x j) (y j) b) :
    (q.unaryAction (T.partialSubstitution x j) (x j) (y j) b).compTotal
      (q.unaryAction (T.partialSubstitution y i) (x i) (y i) a) =
    (q.unaryAction (T.partialSubstitution x i) (x i) (y i) a).compTotal
      (q.unaryAction (T.partialSubstitution y j) (x j) (y j) b) := by

  obtain ⟨n, R, v, z, A, u, hz, f⟩ := binary_layout h ne x (fun k _ _ => hx k)
  obtain ⟨_, xi, xj⟩ := f x (fun _ _ _ => rfl)
  obtain ⟨_, yi, yj⟩ := f y (fun k m n => (rest k m n).symm)
  rw [← xi, ← xj, ← yi, ← yj]
  let l : A.dom := ⟨0, u _⟩
  let s : A.dom := ⟨Fin.succ 0, u _⟩
  have d : s.val ≠ l.val := Fin.succ_ne_zero (0 : Fin (n+1))
  let X := addLine (x i) (addLine (x j) z)
  let Y := addLine (y i) (addLine (y j) z)
  let c := prependArrow a (prependArrow b (identityInputs E z))
  have g : RealizesInputs E X Y c := p.prepend (r.prepend (RealizesInputs.identityInputs hz))
  have same : ∀ k, k ≠ l.val → k ≠ s.val →
      X k = Y k ∧ c k = .one (E.eval (X k)) := by
    intro k
    cases k using Fin.cases
    · exact fun h => (h rfl).elim
    rename_i k
    cases k using Fin.cases
    · exact fun _ h => (h rfl).elim
    exact fun _ _ => ⟨rfl, rfl⟩
  exact (q.unaryAction_two A s l d g (fun k a b => same k b a)).trans
    (q.unaryAction_two A l s d.symm g same).symm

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

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}

lemma TermEvaluation.spans (E : TermEvaluation S X) {x y : ClosedTerm X True s}
    (hx : x.HasFiniteFibers d) (hy : y.HasFiniteFibers d) (a) :
    Spans E d x y (E.bundledHom x y a) :=
  ⟨hx, hy, rfl, rfl⟩

namespace OperationEvaluation

variable (q : OperationEvaluation E True) {K : Cochain}

lemma coefficientwise_outputArrow (A : StationaryOp t s) (full : ∀ i, i ∈ A.dom)
    {x y : inputTerms X t} {a : GrassmannH K → InputArrows S t}
    (w : ∀ z, RealizesInputs E x y (a z))
    (i) (h : InducedByHomology (fun z => a z i))
    (rest : ∀ j, j ≠ i → ConstantDegreeZero (fun z => a z j)) :
    InducedByHomology (fun z => q.outputArrow A x y (a z)) := by
  obtain ⟨e, l⟩ := enter S t (fun i => E.eval (x i))
  obtain ⟨f, r⟩ := enter S t (fun i => E.eval (y i))
  have g : E.Up True x e (identityInputs E x) :=
    ⟨fun i => (w 0 i).left, fun i => by rw [l]; exact IsoFromTo.one _⟩
  have k : E.Up True y f (identityInputs E y) :=
    ⟨fun i => (w 0 i).right, fun i => by rw [r]; exact IsoFromTo.one _⟩

  choose b d c tkt using
    (fun z => lift_inputs S t e f (a z) (fun i => (w z i).src.trans (l i).symm)
      (fun i => (w z i).dst.trans (r i).symm))
  have p (z) : InputSquares (a z) e (identityInputs E x) f (identityInputs E y) (b z) := by
    refine ⟨d z, c z, fun i => ?_⟩
    rw [tkt, identityInputs, identityInputs, ← (w z i).src, ← (w z i).dst]
    exact CommSquare.verticalId _
  refine InducedByHomology.bottom ?_ (fun z => q.outputArrow_spec A g k (p z))
    (q.isoFromTo A g).invertible (q.isoFromTo A k).invertible
  simp_rw [leg, S.send_arrowVal _ (A.active full)]
  apply InducedByHomology.pushforward
  refine S.inducedByHomology e f b d c (inputIndex t i) ?_ ?_
  · change InducedByHomology (fun z => slotHom S (b z) i)
    simp_rw [tkt]
    exact h
  · intro m ne
    obtain ⟨j, rfl⟩ := (inputIndex_bijective t).surjective m
    change ConstantDegreeZero (fun z => slotHom S (b z) j)
    simp_rw [tkt]
    exact rest j (ne ∘ congrArg _)

variable {t : Site N}

lemma coefficientwise_unaryAction {C : Context X True t s} (h : C.HasFiniteFibers True)
    {x y : ClosedTerm X True t} {a : GrassmannH K → BundledGrassmannHom (categoryAt S t)}
    (w : ∀ z, Spans E True x y (a z))
    (k : InducedByHomology a) :
    InducedByHomology (fun z => q.unaryAction C x y (a z)) := by
  obtain ⟨d, A, u, j⟩ := exists_stationaryOp_of_context h

  rw [funext (fun z => q.unaryAction_first d A (u 0) (j x).2 (w z))]
  refine q.coefficientwise_outputArrow A u (fun z => (w z).prepend
      (RealizesInputs.identityInputs d.line_hasFiniteFibers)) 0 k ?_
  intro i
  cases i using Fin.cases
  · exact fun ne => (ne rfl).elim
  · rename_i i
    exact fun _ => ⟨_, BundledGrassmannHom.homogeneous_one (E.eval (d.line i)), fun _ => rfl⟩

def Captures (W : ContextAction E.interpretation) : Prop :=
  ∀ {M N : Manifold.Collars.CollaredPiece 2} {t : Site N} {s : Site M} {C : Context X True t s},
    C.HasFiniteFibers True → ∀ {x y : ClosedTerm X True t}, x.HasFiniteFibers True →
      y.HasFiniteFibers True →
    ∀ a : GrassmannH (E.interpretation.complex x y),
      E.bundledHom (C.fill x) (C.fill y) (GrassmannH.map (W.act (x := x) (y := y) C) a) =
        q.unaryAction C x y (E.bundledHom x y a)

lemma captured :
    ∃ W, q.Captures W := by
  have make {M N : Manifold.Collars.CollaredPiece 2} {t : Site N} {s : Site M}
      (C : Context X True t s)
      (x y : ClosedTerm X True t) :
      ∃ m : Morita.CohomologyMap (E.interpretation.complex x y) (E.interpretation.complex (C.fill x) (C.fill y)),
      C.HasFiniteFibers True → x.HasFiniteFibers True → y.HasFiniteFibers True → ∀ a,
        E.bundledHom (C.fill x) (C.fill y) (GrassmannH.map m a) =
          q.unaryAction C x y (E.bundledHom x y a) := by

    by_cases h : C.HasFiniteFibers True ∧ x.HasFiniteFibers True ∧ y.HasFiniteFibers True
    · have p := E.spans h.2.1 h.2.2
      have v := q.unaryAction_spans h.1 (p 0)
      obtain ⟨m, k⟩ :=
        (q.coefficientwise_unaryAction h.1 p (E.coefficientwise x y)).at_endpoints v.src v.dst
      exact ⟨m, fun _ _ _ a => (k a).symm⟩
    · exact ⟨emptyMap, fun a b c => (h ⟨a, b, c⟩).elim⟩
  choose m p using @make
  exact ⟨⟨fun {_ _ _ _} C {x y} => m C x y⟩, fun {_ _ _ _ C} h {x y} => p C x y h⟩

variable {q}

lemma Captures.valid {W : ContextAction E.interpretation} (p : q.Captures W) :
    q.Valid W := by
  intro M n L s t A x y i rest b u v g k fixed z m
  rw [show BundledGrassmannHom.put _ = _ from p (A.partialContext_hasFiniteFibers g.hasFiniteFibers
        i) (g.hasFiniteFibers i) (k.hasFiniteFibers i) z]
  let a : InputArrows S t := update (identityInputs E x) i.val (E.bundledHom (x i) (y i) z)
  have here : a i = E.bundledHom (x i) (y i) z := update_self ..
  have there (j) (ne : j ≠ i.val) : a j = .one (E.eval (x j)) :=
    update_of_ne ne _ (identityInputs E x)
  have attack : InputSquares a (S.src b) u (S.dst b) v b := by
    refine ⟨rfl, rfl, fun j => ?_⟩

    by_cases h : j = i.val
    · rw [h, here]
      exact m
    · rw [there j h, ← (g.leg j).dst]
      exact fixed j h
  rw [← here, q.unaryAction_partialContext A i (attack.spans g k) rest there]
  exact q.outputArrow_spec A g k attack

end OperationEvaluation

end

end OAI.Geometry.Skein.WeightedTangle.Realization
