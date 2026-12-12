import OAI.Geometry.Skein.DiskEnhancement.RectangleAction

/-!
Nullary and binary placements generate horizontal lifts by substitution and variation in families.
-/

/-! ## Horizontal binary generation (up to changing full placements) -/

namespace OAI.Geometry.Skein.DiskEnhancement.HorizontalGeneration

noncomputable section

open CouponArray

variable {A : Type} [Monoid A] [Separation A]
variable {k l : ℕ}

private lemma spell (f : HorizontalBar A k 1) (h : f.Full) :
    ∃ a : DisjointTuple A (Fin k), a.horizontalBar = f := by
  have t : ∀ i j, f.hit i j := fun i j => Subsingleton.elim (h i).choose j ▸ (h i).choose_spec
  exact ⟨⟨fun i => f.put (t i 0), fun _ _ => f.separated _ _⟩, HorizontalBar.ext <| Incidence.ext
    (fun _ _ => iff_of_true trivial (t _ _))
    (fun i j => Subsingleton.elim 0 j ▸ (fun _ _ => rfl))⟩

private def two (a : DisjointTuple A (Fin k)) : HorizontalBar A (k+1) 2 where
  hit i j := j = (Fin.cases 0 (fun _ => 1) i)
  right_unique e f := e.trans f.symm
  put {i _} _ := Fin.cases 1 a.get i
  separated {i i' j} e f h := by
    cases i using Fin.cases <;> cases i' using Fin.cases
    · exact absurd rfl h
    · exact absurd (e.symm.trans f) (show (0 : Fin 2) ≠ 1 by decide)
    · exact absurd (e.symm.trans f) (show (1 : Fin 2) ≠ 0 by decide)
    · exact a.separated (fun t => h (congrArg _ t))

private lemma two_zero (a : DisjointTuple A (Fin k)) :
    (two a).seq (.one _ 0) = .one _ 0 := by
  apply HorizontalBar.ext; refine Incidence.ext (fun i j => ⟨?_, ?_⟩) ?_
  · rintro ⟨l, e, rfl'⟩; change l = 0 at rfl'; rw [rfl'] at e
    cases i using Fin.cases
    · rfl
    · exact absurd e (show (0 : Fin 2) ≠ 1 by decide)
  · intro e; change i = 0 at e; subst i; exact ⟨0, rfl, rfl⟩
  · intro i j _ e; change i = 0 at e; subst i; exact mul_one _

private lemma two_next (a : DisjointTuple A (Fin k)) :
    (two a).seq (.one _ 1) =
      (HorizontalBar.pick A ⟨Fin.succ, Fin.succ_injective _⟩).seq a.horizontalBar := by
  apply HorizontalBar.ext; refine Incidence.ext (fun i j => ⟨?_, ?_⟩) ?_
  · rintro ⟨l, e, h⟩; change l = 1 at h; rw [h] at e
    cases i using Fin.cases
    · exact absurd e (show (1 : Fin 2) ≠ 0 by decide)
    · exact ⟨_, rfl, trivial⟩
  · rintro ⟨l, e, _⟩; change i = l.succ at e; subst i
    exact ⟨1, rfl, rfl⟩
  · rintro i j _ ⟨l, e, t⟩
    refine Eq.trans ?_ ((Incidence.put_comp e t).trans (mul_one _)).symm
    change i = l.succ at e
    subst i
    exact one_mul _

lemma spawn
    (M : ∀ k l, HorizontalBar A k l → Prop)
    (pick : ∀ {k l} (e : Fin l ↪ Fin k), M _ _ (.pick _ e))
    (seq : ∀ {k l n} (f : HorizontalBar A k l) (g : HorizontalBar A l n),
      M _ _ f → M _ _ g → M _ _ (f.seq g))
    (scan : ∀ {k l} (f : HorizontalBar A k l),
      (∀ j, M _ _ (f.seq (.one _ j))) → M _ _ f)
    (nullary : ∀ a : DisjointTuple A (Fin 0), M _ _ a.horizontalBar)
    (binary : ∃ a : DisjointTuple A (Fin 2), M _ _ a.horizontalBar)
    (alter : ∀ {k} (a b : DisjointTuple A (Fin k)), M _ _ a.horizontalBar → M _ _ b.horizontalBar)
    (f : HorizontalBar A k l) : M _ _ f := by
  obtain ⟨b, hb⟩ := binary
  have any (n) : ∃ a : DisjointTuple A (Fin n), M _ _ a.horizontalBar := by
    induction n with
    | zero => exact ⟨.alone 1, nullary _⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨x, e⟩ := spell ((two a).seq b.horizontalBar)
        (fun _ => ⟨0, _, rfl, trivial⟩)
      refine ⟨x, e.symm ▸ seq _ _ (scan _ ?_) hb⟩
      intro j
      fin_cases j
      · erw [two_zero]; exact pick _
      · erw [two_next]; exact seq _ _ (pick _) ha
  refine scan _ (fun j => ?_)
  obtain ⟨n, p, g, ⟨e, rfl⟩, hg, eq⟩ := (f.seq (.one _ j)).trim
  obtain ⟨a, rfl⟩ := spell _ hg
  obtain ⟨_, h⟩ := any n
  exact eq ▸ seq _ _ (pick _) (alter _ _ h)

end

end OAI.Geometry.Skein.DiskEnhancement.HorizontalGeneration

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P Q : Topology.Prism} {v : ArrayAction} {S : HorizontalSystem v}
variable {d : ComposableRelation} {k l m : ℕ} {f : HorizontalMap P k l}
variable {u : InputTuple k d P} {w : InputTuple l d P}

variable {x y z : d.R} (p : d.Related x y) (q : d.Related y z)

namespace InputTuple

def composableColumns (u : InputTuple k d P) (p : d.Related x y) (q : d.Related y z) :
    Layout P (k, 2) where
  frame i := (composableColumn ((u i).ok p) ((u i).ok q)).pt
  feasible i := (composableColumn _ _).feasible i.2
  pp _ := LabelPair.pp _

def inputValues (u : InputTuple k d P) (p : d.Related x y) (q : d.Related y z)
    (D : OperationSyntax P) (t : D.test)
    (a : ∀ i, D.val t (u.colors p i)) (b : ∀ i, D.val t (u.colors q i)) :
    InputValues D t (u.composableColumns p q) := fun i =>
  Fin.cases (motive := fun j => D.val t ((u.composableColumns p q).edgeColor (i.1, j)))
    (a i.1) (Fin.cases (b i.1) (fun j => Fin.elim0 j)) i.2

end InputTuple

lemma HorizontalSystem.TransportsDiagram.tray (e : S.TransportsDiagram f u w) :
    v.Acts (horizontal f 2) (u.composableColumns p q) (w.composableColumns p q) := by
  apply S.acts.mpr
  intro j
  fin_cases j
  · exact e.move x
  · exact e.move y
  · exact e.move z

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {X Y : VerticalEvaluation o}

namespace HorizontalGeneration

attribute [local irreducible] RectangleOperations.horizontalOps RectangleOperations.verticalOps

theorem compositionCompatible (B : VerticalAction S X) (e : S.TransportsDiagram f u w) (j : Fin l) :
    CompositionCompatible X (e.operationDiagram j) := by
  intro x y z p q a b
  let t : (ordinarySyntax v P).test := ⟨.name⟩
  let s := u.inputValues p q _ t a b
  let A := rectangularOperations v P
  let s' := (A.horizontalOps S).horizontalMap (e.tray p q) t s
  exact
    (B.binaryContraction_onNames (column (w.composableColumns p q) j) (fun r => s' (j,r))).symm.trans <|
    (congrFun (A.comparisonMap S (e.tray p q) (binaryContraction P) t s) (j,0)).symm.trans <|
    congrArg ((e.operationDiagram j).relatedOperation (d.seq p q)).evaluate
      (funext fun i => B.binaryContraction_onNames (column (u.composableColumns p q) i) (fun r => s (i, r)))

def operationLift
    {B : VerticalAction S X} {H : HorizontalAction S X} (M : BinaryInterchange B H)
    (e : S.TransportsDiagram f u w) (j : Fin l) :
    OperationLift X (e.operationDiagram j) where
  supportedMap p := H.rowOperation (e.shifts p) j
  realizes p := H.realizes_rowOperation (e.shifts p) j
  doubles p q F a b :=
    let t := F.toLaxLabels
    let s := u.inputValues p q (enhancedSyntax X P) t a b
    let s' := (H.ops P).horizontalMap (e.tray p q) t s
    (B.binaryAgreement (column (w.composableColumns p q) j) t (fun r => s' (j,r))).symm.trans <|
    (congrFun (M P (e.tray p q) t s) (j,0)).symm.trans <|
    congrArg ((H.rowOperation (e.shifts (d.seq p q)) j).evalLabels t)
      (funext fun i => B.binaryAgreement (column (u.composableColumns p q) i) t (fun r => s (i, r)))

end HorizontalGeneration

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P Q : Topology.Prism} {v : ArrayAction} {S : HorizontalSystem v}
variable {d : ComposableRelation} {k l m : ℕ} {f : HorizontalMap P k l}
variable {u : InputTuple k d P} {w : InputTuple l d P}

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {X Y : VerticalEvaluation o}

namespace HorizontalGeneration

theorem post_hasOutputLifts
    (B : VerticalAction S X) (N : SurjectiveEvaluation)
    (r : Topology.Prism.unit ⟶ P) :
    HasOutputLifts S X f u ↔ HasOutputLifts S X (f.pull r) (u.pull r) := by
  let e := S.sent f u
  constructor
  · intro h
    refine ⟨_, e.pull r, fun j => ?_⟩
    rw [← e.operationDiagram_pull j r]
    refine (X.pullbackMap r).fore_hasFullRealization v ?_ (h.over e j)
    intro c y
    obtain ⟨x, t⟩ := N r c y
    exact ⟨x, ((X.pullbackMap r).obj c x).trans t⟩
  · intro h
    refine ⟨_, e, fun j => (X.pullbackMap r).back_hasFullRealization v
        (compositionCompatible B e j) ?_⟩
    rw [e.operationDiagram_pull]
    exact h.over (e.pull r) j

def contract (P : Topology.Prism) : P ⟶ Topology.Prism.unit :=
  Topology.Prism.const P Topology.Prism.unit.point

omit [IntervalOperations] in
lemma contract_split (r : Topology.Prism.unit ⟶ P) : r ≫ contract P = 𝟙 _ :=
  Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..

omit [IntervalOperations] in
lemma split_inputTuple (u : InputTuple k d Topology.Prism.unit) (r : Topology.Prism.unit ⟶ P) :
    (u.pull (contract P)).pull r = u :=
  show u.pull (r ≫ contract P) = u from (contract_split r).symm ▸ (by rfl)

omit [IntervalOperations] in
lemma split_chord (f : HorizontalMap Topology.Prism.unit k l) (r : Topology.Prism.unit ⟶ P) :
    (f.pull (contract P)).pull r = f :=
  show f.pull (r ≫ contract P) = f from (contract_split r).symm ▸ (by rfl)

theorem alters
    (B : VerticalAction S X) (N : SurjectiveEvaluation) (D : ConnectedDiskPlacements)
    (a b : DiskTuple Topology.Prism.unit (Fin k)) (u : InputTuple k d Topology.Prism.unit) :
    HasOutputLifts S X a.horizontalBar u ↔ HasOutputLifts S X b.horizontalBar u := by
  obtain ⟨P, i, j, p, rfl, rfl⟩ := D a b
  have h :=
    ((post_hasOutputLifts (u := u.pull (contract P)) (f := p.horizontalBar) B N i).symm.trans
    (post_hasOutputLifts B N j))
  rw [split_inputTuple, split_inputTuple] at h
  exact h

theorem hasFullRealization_all
    (B : VerticalAction S X) (N : SurjectiveEvaluation) (D : ConnectedDiskPlacements)
      (K : BasicHorizontalLifts S X)
    (f : HorizontalMap P k l) (u : InputTuple k d P) :
    HasOutputLifts S X f u := by
  let i : Topology.Prism.unit ⟶ P := Topology.Prism.const _ P.point
  refine (post_hasOutputLifts B N i).mpr ?_
  refine spawn (fun k l g => ∀ u : InputTuple k d Topology.Prism.unit, HasOutputLifts S X g u)
    (fun e w => pick S X e w) (fun _ _ h k w => seq (h w) k)
    (fun _ h w => scan (fun j => h j w))
    (fun a => K.nullary a d)
    ?_ (fun a b h w => (alters B N D a b w).mp (h w))
    (f.pull i) (u.pull i)
  obtain ⟨a, t⟩ := K.binary
  refine ⟨a, fun w => ?_⟩
  obtain ⟨Q, j, r, w', rfl, h⟩ := t d w
  have g :=
    ((post_hasOutputLifts (u := w') (f := a.horizontalBar.pull (contract Q)) B N r).symm.trans
    (post_hasOutputLifts B N j))
  rw [split_chord, split_chord] at g
  exact g.mp h

end HorizontalGeneration

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P Q : Topology.Prism} {v : ArrayAction} {S : HorizontalSystem v}
variable {d : ComposableRelation} {k l m : ℕ} {f : HorizontalMap P k l}
variable {u : InputTuple k d P} {w : InputTuple l d P}

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {X Y : VerticalEvaluation o}

omit [IntervalOperations] in
theorem HorizontalSystem.Shifts.uniq {p : HorizontalRow P k} {q q' : HorizontalRow P l}
    (e : S.Shifts f p q) (e' : S.Shifts f p q') : q = q' := by
  have l := e.left.symm.trans e'.left
  have r := e.right.symm.trans e'.right
  cases q; cases q'; cases l; cases r; rfl

namespace HorizontalGeneration

abbrev all (k : ℕ) (P : Topology.Prism) : InputTuple k (boundaryTuples (Fin k) P) P :=
  universalInputs (Fin k) P

structure HorizontalLifts (S : HorizontalSystem v) (X : VerticalEvaluation o) where
  lock : X.UniquelyDetermined
  modelObject {P k l : _} (f : HorizontalMap P k l) (j : Fin l) :
    OperationLift X ((S.sent f (HorizontalGeneration.all _ _)).operationDiagram j)
  wide {P k l : _} (f : HorizontalMap P k l) (j : Fin l) :
    (modelObject f j).FullyFaithful

namespace HorizontalLifts

variable (s : HorizontalLifts S X) {p : HorizontalRow P k} {q : HorizontalRow P l}

def row (e : S.Shifts f p q) (j : Fin l) : X.supportedMap p.face (q.face j) :=
  ((S.sent f (HorizontalGeneration.all _ _)).shifts p.slits |>.uniq e) ▸
    (s.modelObject f j).supportedMap p.slits

lemma realizes (e : S.Shifts f p q) (j : Fin l) :
    DiskEnhancement.Realizes X (S.horizontalTerm e j) (s.row e j) := by
  obtain rfl := ((S.sent f (HorizontalGeneration.all _ _)).shifts p.slits).uniq e
  exact (s.modelObject f j).realizes p.slits

lemma inputSupport (e : S.Shifts f p q) (j : Fin l) :
    (s.row e j).support = {i | f.hit i j} :=
  (s.realizes e j).inputSupport.trans (((rectangularOperations v P).horizontalOps S).atSet e j)

lemma ff (e : S.Shifts f p q) (j : Fin l) :
    MarkedDG.QuasiFullyFaithful (s.row e j).map := by
  obtain rfl := ((S.sent f (HorizontalGeneration.all _ _)).shifts p.slits).uniq e
  exact s.wide f j p.slits

def liftedOperation (e : S.TransportsDiagram f u w) (j : Fin l) :
    OperationLift X (e.operationDiagram j) where
  supportedMap p := s.row (e.shifts p) j
  realizes p := s.realizes (e.shifts p) j
  doubles := by
    intro x y z p q
    obtain rfl := (S.sent f u).uniq e
    exact (s.modelObject f j).doubles (u.horizontalRow p).slits (u.horizontalRow q).slits

lemma agreed {w}
    (e : S.TransportsDiagram f (HorizontalGeneration.all _ _) w) (j : Fin l)
    {n : OperationDiagram (HorizontalGeneration.all _ _) (w j)} (eq : n = e.operationDiagram j)
    (g : OperationLift X n) (p : HorizontalRow P k) :
    s.row (e.shifts p.slits) j = g.supportedMap p.slits := by
  subst n; obtain rfl := (S.sent f _).uniq e
  cases OperationLift.unique v s.lock (e.inputSupport j) (s.wide f j) g
  rfl

lemma pick (r : Fin l ↪ Fin k) (p : HorizontalRow P k) (j : Fin l) :
    s.row ((S.pushDiagram_pick r (HorizontalGeneration.all _ _)).shifts p.slits) j =
      (enhancedSyntax X P).var p.face (r j) :=
  s.agreed (S.pushDiagram_pick r (HorizontalGeneration.all _ _)) j
    (n := .var (HorizontalGeneration.all _ _) (r j))
    (HorizontalSystem.TransportsDiagram.operationDiagram_pick S r _ j).symm
      (OperationLift.var X (HorizontalGeneration.all _ _) (r j)) p

lemma inert (e : S.Shifts f p q) (hf : f.Inert)
    {i : Fin k} {j : Fin l} (h : f.hit i j) (t : p.face i = q.face j) :
    s.row e j = (enhancedSyntax X P).select p.face i t := by
  obtain ⟨r, rfl⟩ := hf
  change i = r j at h
  subst i
  obtain rfl := ((S.pushDiagram_pick r (HorizontalGeneration.all _ _)).shifts p.slits).uniq e
  exact s.pick r p j

lemma seq {g : HorizontalMap P l m} {r : HorizontalRow P m}
    (e : S.Shifts f p q) (e' : S.Shifts g q r)
    (j : Fin m) (d : (enhancedSyntax X P).DisjointInputs (s.row e)) :
    s.row (e.seq e') j =
      (enhancedSyntax X P).sub (s.row e' j) (s.row e) d := by
  let a := S.sent f (HorizontalGeneration.all k P)
  let b := S.sent g (S.post f (HorizontalGeneration.all k P))
  obtain rfl := (a.shifts p.slits).uniq e
  obtain rfl := (b.shifts p.slits).uniq e'
  exact s.agreed _ j (a.operationDiagram_seq b j).symm
    ((s.liftedOperation b j).sub (s.liftedOperation a) a.disjointInputs) p

lemma match_modelObject (r : Q ⟶ P) (t : BaseChangeMap X Y r)
    (p : HorizontalRow P k) (f : HorizontalMap P k l) (j : Fin l)
    (g : OperationLift Y (((S.sent f (HorizontalGeneration.all _ _)).pull r).operationDiagram j)) :
    t.Fits (s.row ((S.sent f (HorizontalGeneration.all _ _)).shifts p.slits) j)
      (g.supportedMap p.slits) := by
  let e := S.sent f (HorizontalGeneration.all _ _)
  suffices ∀ n, (e.operationDiagram j).pull r = n →
      ∀ g : OperationLift Y n, t.Fits (s.row (e.shifts p.slits) j) (g.supportedMap p.slits) from
    this _ (e.operationDiagram_pull j r) g
  rintro _ rfl g
  exact t.match_operationLift v s.lock (e.inputSupport j) (s.wide f j) g p.slits

def horizontalAction : HorizontalAction S X where
  ops P := {
    row := s.row
    atSet := s.inputSupport
    inert := s.inert
    seq := s.seq
  }
  realizes := by intro P k l f p q e j; exact s.realizes e j
  pull := by
    intro P Q r k l f p q e j
    let a := S.sent f (HorizontalGeneration.all _ _)
    obtain rfl := (a.shifts p.slits).uniq e
    exact s.match_modelObject r (X.pullbackMap r) p f j (s.liftedOperation _ _)

end HorizontalLifts
end HorizontalGeneration

end

end OAI.Geometry.Skein.DiskEnhancement

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P Q : Topology.Prism} {v : ArrayAction} {S : HorizontalSystem v}
variable {d : ComposableRelation} {k l m : ℕ} {f : HorizontalMap P k l}
variable {u : InputTuple k d P} {w : InputTuple l d P}

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {X Y : VerticalEvaluation o}

namespace HorizontalGeneration

omit [IntervalOperations] in
open OAI.CategoryTheory.DG.MarkedDG in
private lemma upgrade {I : Type} [Finite I]
    {U V W : I → MarkedDG} (un : ∀ i, Nonempty (U i).Obj) (vn : ∀ i, Nonempty (V i).Obj)
    {A B D : MarkedDG} (m : ∀ i, U i ⊗ V i ⟶ W i) (M : A ⊗ B ⟶ D)
    (f : SupportedMap.OnMarkedDG U A) (g : SupportedMap.OnMarkedDG V B)
      (k : SupportedMap.OnMarkedDG W D)
    {s : Set I} (fs : f.support = s) (gs : g.support = s) (ks : k.support = s)
    (h : ∀ (F : LabelFamily) a b,
      F.map M (F.pair (f.evalLabels F.toLaxLabels a) (g.evalLabels F.toLaxLabels b)) =
        k.evalLabels F.toLaxLabels (fun i => F.map (m i) (F.pair (a i) (b i))))
    (F : LaxLabels.{1} MarkedDG) (a : ∀ i, F.obj (U i)) (b : ∀ i, F.obj (V i)) :
    F.map M (F.pair (f.evalLabels F a) (g.evalLabels F b)) =
      k.evalLabels F (fun i => F.map (m i) (F.pair (a i) (b i))) := by
  let J := Sum.elim U V
  let B₀ := IndexedTensor.choose J
  let x (i : I) : SupportedMap.OnMarkedDG J (U i) := B₀.var (.inl i)
  let y (i : I) : SupportedMap.OnMarkedDG J (V i) := B₀.var (.inr i)
  let l := (IndexedTensor.choose U).substitute x
    (fun _ _ n => B₀.var_decompose (fun e => n (Sum.inl.inj e))) f
  let r := (IndexedTensor.choose V).substitute y
    (fun _ _ n => B₀.var_decompose (fun e => n (Sum.inr.inj e))) g
  let u := (l.pair r (by simp [l, r, x, y])).post M
  let z (i) : SupportedMap.OnMarkedDG J (W i) :=
    ((x i).pair (y i) (by simp [x, y])).post (m i)
  let v := (IndexedTensor.choose W).substitute z (by
    intro i j n
    simp [z, x, y, n.symm]) k
  have ul (F : LaxLabels.{1} MarkedDG) (t : ∀ i, F.obj (J i)) :
      u.evalLabels F t =
        F.map M (F.pair (f.evalLabels F (fun i => t (.inl i)))
          (g.evalLabels F (fun i => t (.inr i)))) := by
    simp [SupportedMap.evalLabels, u, l, r, x, y, B₀]
  have vr (F : LaxLabels.{1} MarkedDG) (t : ∀ i, F.obj (J i)) :
      v.evalLabels F t =
        k.evalLabels F (fun i => F.map (m i) (F.pair (t (.inl i)) (t (.inr i)))) := by
    simp [SupportedMap.evalLabels, v, z, x, y, B₀]
  have eq : u = v := by
    refine LabelFamily.evalLabels_ext (fun i => ?_) ?_ ?_
    · cases i
      · exact un _
      · exact vn _
    · ext (i|i) <;> simp [u,l,r,v,z,x,y,fs,gs,ks]
    intro G t
    rw [ul, vr]
    exact h G _ _
  let t : ∀ i, F.obj (J i) := Sum.rec a b
  exact (ul F t).symm.trans ((congrArg (fun q => q.evalLabels F t) eq).trans (vr F t))

lemma trays (s : Layout P (k, 2)) :
    ∃ x y z, ∃ p : (boundaryTuples (Fin k) P).Related x y, ∃ q :
      (boundaryTuples (Fin k) P).Related y z,
    s = (HorizontalGeneration.all k P).composableColumns p q :=
  ⟨_, _, _, (horizontalRow s 0).slits, (horizontalRow s 1).slits,
    Layout.ext (funext fun _ => funext fun j => by fin_cases j <;> rfl)⟩

namespace HorizontalLifts

variable (s : HorizontalLifts S X) (B : VerticalAction S X)

lemma step : BinaryInterchange B s.horizontalAction := by
  intro P k l f a b h
  obtain ⟨x, y, z, p, q, rfl⟩ := trays a
  let u := HorizontalGeneration.all k P
  let w := S.post f u
  let e := S.sent f u
  obtain rfl := h.symm.trans (e.tray p q)
  intro T r
  let r' := (s.horizontalAction.ops P).horizontalMap h T r
  funext ⟨j, i⟩
  obtain rfl : i = 0 := Subsingleton.elim ..
  refine Eq.trans ?_ (B.binaryAgreement (column (w.composableColumns p q) j) T
      (fun t => r' (j, t))).symm
  let t : (boundaryTuples (Fin k) P).Related x z := (boundaryTuples (Fin k) P).seq p q
  refine (congrArg ((s.row (e.shifts t) j).evalLabels T)
    (funext fun i => B.binaryAgreement (column (u.composableColumns p q) i) T (fun t => r (i, t)))).trans ?_
  exact (HorizontalGeneration.upgrade (fun _ => v.available _) (fun _ => v.available _)
    (fun i => X.composeVertical ((u i).ok p) ((u i).ok q))
    (X.composeVertical ((w j).ok p) ((w j).ok q))
    _ _ _
    (s.inputSupport (e.shifts p) j) (s.inputSupport (e.shifts q) j) (s.inputSupport (e.shifts t) j)
    ((s.modelObject f j).doubles p q)
    T (fun i => r (i, 0)) (fun i => r (i, 1))).symm

lemma localInterchange : LocalInterchange B s.horizontalAction where
  binaryInterchange := s.step B
  liftableAcross := by intro _ _ _ _ _ _ e j; exact s.ff e j
  compatibleMap := by
    intro Y f _ _ h P k l g p q e j
    let a := S.sent g (HorizontalGeneration.all k P)
    obtain rfl := (a.shifts p.slits).uniq e
    exact s.match_modelObject _ (f.baseChangeMap P) p g j (operationLift h _ _)

end HorizontalLifts

end HorizontalGeneration

open HorizontalGeneration in
theorem horizontal_program
    (D : ConnectedDiskPlacements) (N : SurjectiveEvaluation)
    (K : BasicHorizontalLifts S X) (L : X.UniquelyDetermined)
    (B : VerticalAction S X) :
    ∃ H, LocalInterchange B H := by
  have h {P k l} (f : HorizontalMap P k l) (j : Fin l) :=
    (hasFullRealization_all B N D K f (HorizontalGeneration.all k P)).over (S.sent f _) j
  let s : HorizontalLifts S X := ⟨L, fun f j => (h f j).choose, fun f j => (h f j).choose_spec⟩
  exact ⟨_, s.localInterchange B⟩

end

end OAI.Geometry.Skein.DiskEnhancement
