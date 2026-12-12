import OAI.Geometry.Skein.Cylinder.PhaseAdjustment
import OAI.Geometry.Skein.PhaseLifting
import OAI.Geometry.Skein.SpatialAlgebra.OperadicEnvelope

/-!
Families of labeled operations admit endpoint extensions over the cylinder. Restriction and
forgetting the phase recover the original boundary data.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.CategoryTheory.DG SpatialAlgebra _root_.CategoryTheory

variable {ι κ : Type} {P Q : Topology.Prism} {h : PhaseMode} {m : Mode}
variable {Y : Manifold.Collars.OrientedManifold 2} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Z : κ → Manifold.Collars.OrientedManifold 2}

def BoundaryPrism.color (a : BoundaryPrism h Y P) : Color (allSignatures h) P :=
  ⟨Y.cylinder, a.signature, fun _ => trivial, a.piecewiseSmooth.signature⟩

variable {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Y P}
  {d : ∀ j, BoundaryPrism h (Z j) P}

abbrev OperationFamily (a : ∀ i, BoundaryPrism h (X i) P) (b : BoundaryPrism h Y P) :=
  SpatialAlgebra.OperationFamily (fun i => (a i).color) b.color

abbrev Operation (a : ∀ i, BoundaryPrism h (X i) P) (b : BoundaryPrism h Y P) :=
  SpatialAlgebra.Operation (fun i => (a i).color) b.color

abbrev RealizedOn (p : P) (r : ∀ i, Rect (X i) Y) (K : Field (infiniteCylinder Y))
    (M : Cylinder.OperationFamily a b) :=
  Realizes (a := fun i => (a i).get p) (b := b.get p) r K (M.op p)

lemma Realizes.target {a : ∀ i, Cylinder.Boundary h (X i)} {b : Cylinder.Boundary h Y}
    {r s : ∀ i, Rect (X i) Y} {K : Field (infiniteCylinder Y)}
    {F : Insertion (fun i => (a i).signature) b.signature}
    (hF : Realizes r K F) (e : ∀ i, s i = r i) :
    Realizes s K F := (funext e).symm ▸ hF

section
variable [Finite κ] {M : Cylinder.OperationFamily d b} {w : ∀ j, Cylinder.Operation a (d j)}
  {hw : DisjointUses w}
variable {r : ∀ i : (M.useOperations w hw).used, Rect (X i) Y} {K : Field (infiniteCylinder Y)}
variable {s : ∀ j, Rect (Z j) Y} {L : Field (infiniteCylinder Y)}
variable {t : ∀ j (x : (w j).used), Rect (X x) (Z j)} {H : ∀ j, Field (infiniteCylinder (Z j))}

lemma RealizedOn.useOperations {p : P}
    [∀ j, Finite (w j).used] [Finite (M.useOperations w hw).used]
    (hf : RealizedOn p s L M) (hg : ∀ j, RealizedOn p (t j) (H j) (w j).operationFamily)
    (hr : ∀ j x, r ⟨_, j, x.prop⟩ = (t j x).seq (s j))
    (hK : K = L + ∑ᶠ j, (s j).push (H j)) :
    RealizedOn p r K (M.useOperations w hw).operationFamily := by
  let k (j) (x : (w j).used) : (M.useOperations w hw).used := ⟨x, j, x.prop⟩
  have hk : InputPartition k := by
    constructor
    · rintro ⟨i, x, h⟩ ⟨j, y, g⟩ e
      obtain rfl : x = y := congrArg Subtype.val e
      cases hw h g
      rfl
    · rintro ⟨x, j, h⟩
      exact ⟨⟨j, x, h⟩, rfl⟩
  exact hf.subst hg hk hr hK

end

namespace Composition

def operation (t : Composition .spaced a b) : Cylinder.Operation a b :=
  ⟨t.used, plainOperationFamily t.pointwise t.pointwise_piecewiseSmooth⟩

lemma operation_eq (t : Composition .spaced a b) (z : Cylinder.Operation a b)
    (e : t.used = z.used)
    (hz : ∀ p, RealizedOn p (fun i : z.used => (t.box ⟨i.val, e.symm ▸ i.prop⟩).rect p)
      (phaseMark (t.phaseLog p)) z.operationFamily) :
    t.operation = z := by
  rcases z with ⟨s, M⟩
  cases e
  exact congrArg (Operation.mk t.used) (OperationFamily.ext (fun p => (t.realizes p).unique (hz p))
      rfl)

lemma box_pull (t : Composition m a b) (r : Q ⟶ P) (i : t.used) (hi) :
    (t.pull r).box ⟨i.val, hi⟩ = (t.box i).pull r :=
  box_eq _ _ _ (List.mem_map_of_mem (f := InputRect.pull r) (t.box_mem i))

lemma box_var (a : ∀ i, BoundaryPrism h (X i) P) (i : ι) (hi) :
    (var (m := m) a i).box ⟨i, hi⟩ = .refl .. :=
  box_eq _ _ _ List.mem_cons_self

lemma box_sub (t : Composition m d b) (f : ∀ j, Composition m a (d j)) (hf) (j : t.used)
    (i : (f j).used) (hi) :
    (t.sub f hf).box ⟨i.val, hi⟩ = ((f j).box i).seq (t.box j) :=
  box_eq _ _ _ (List.mem_flatMap.mpr ⟨_, t.box_mem j, List.mem_map.mpr
    ⟨_, (f j).box_mem i, rfl⟩⟩)

lemma operation_pull (t : Composition .spaced a b) (r : Q ⟶ P) :
    (t.pull r).operation = t.operation.pull r := by
  apply operation_eq _ _ (t.used_pull r)
  intro q
  refine (t.realizes (r q)).target (fun i => ?_)
  rw [t.box_pull r i]
  rfl

lemma operation_var (a : ∀ i, BoundaryPrism h (X i) P) (i : ι) :
    (var (m := .spaced) a i).operation = Operation.var _ i := by
  apply operation_eq _ _ (used_var a i)
  intro p
  rw [show (var (m := .spaced) a i).phaseLog p = 0 from rfl, map_zero]
  exact Realizes.unit (fun j : ({i} : Set ι) => (a j).get p) ⟨i, rfl⟩
    (by rw [box_var a i]; rfl)

lemma InputList.sumLogs {t : Composition m a b} {f : κ → ι} {r : ∀ j, RectPrism P (X (f j)) Y}
    {l : List κ} (hs : t.InputList f r l) (M : ∀ i, P → LogField (X i)) :
    InputRect.sumLogs t.tiles M = ∑ᶠ j, pushLog (r j) (M (f j)) := by
  classical
  have := hs.finite
  let := Fintype.ofFinite κ
  have e : l.toFinset = Finset.univ := by ext; simp [hs.full]
  rw [hs.tiles, InputRect.sumLogs, List.map_map, finsum_eq_sum_of_fintype, ← e,
      List.sum_toFinset _ hs.nodup]
  rfl

lemma operation_sub [Finite κ] [Finite ι] (t : Composition .spaced d b)
    (f : ∀ j, Composition .spaced a (d j)) (hf) :
    (t.sub f hf).operation = t.operation.sub (fun j => (f j).operation) hf := by
  apply operation_eq _ _ ((t.used_sub ..).trans (Operation.used_sub t.operation
        (fun j => (f j).operation) hf).symm)
  intro p
  unfold Operation.sub Operation.part
  refine RealizedOn.useOperations (t.realizes p) (fun j => (f j).realizes p) (fun j i => ?_) ?_
  · rw [t.box_sub f hf j i]; rfl
  · change phaseMark ((t.phaseLog + InputRect.sumLogs t.tiles _) p) = _
    rw [t.inputList.sumLogs]
    exact phaseMark_finsum ..

section
variable {t : Composition .spaced a b} {f : κ → ι} {r : ∀ j, RectPrism P (X (f j)) Y}
    {l : List κ}

lemma InputList.operation_of [Finite ι] [Finite κ] (hs : t.InputList f r l)
    (M : Cylinder.OperationFamily (fun j => a (f j)) b)
    (hM : ∀ p, RealizedOn p (fun j => (r j).rect p) (phaseMark (t.phaseLog p)) M) :
    t.operation = M.operation _ f hs.injective := by
  apply operation_eq _ _ (hs.used.trans (M.used_operation _ f hs.injective).symm)
  intro p
  let s (j) (x : ({f j} : Set ι)) : Rect (X x) (X (f j)) :=
    (show f j = x.val from x.prop.symm) ▸ Rect.refl _
  unfold OperationFamily.operation
  refine RealizedOn.useOperations (t := s) (H := fun _ => 0) (hM p)
    (fun j => Realizes.unit (fun k : ({f j} : Set ι) => (a k).get p) ⟨f j, rfl⟩ rfl)
    (fun j x => ?_) (by simp)
  obtain ⟨k, hk⟩ := x
  obtain rfl : k = f j := hk
  rw [hs.box j]
  exact congrArg (fun u => RectPrism.rect u p) (r j).refl_seq.symm

def InputList.operationFamily (hs : t.InputList f r l) :
    Cylinder.OperationFamily (fun j => a (f j)) b :=
  plainOperationFamily _ hs.realizable.piecewiseSmooth

lemma InputList.operationFamily_realizes (hs : t.InputList f r l) (p : P) :
    RealizedOn p (fun j => (r j).rect p) (phaseMark (t.phaseLog p)) hs.operationFamily :=
  hs.realizable.realizes p

lemma InputList.operation [Finite ι] [Finite κ] (hs : t.InputList f r l) :
    t.operation = hs.operationFamily.operation _ f hs.injective :=
  hs.operation_of _ hs.operationFamily_realizes

end

lemma box_forget (t : Composition m a b) (i : t.used) : t.forget.box i = t.box i :=
  box_eq _ _ _ (t.box_mem i)

lemma pointwise_forget (t : Composition .spaced a b) (p : P) :
    t.forget.pointwise p = (t.pointwise p).forget := by
  have h := (t.realizes p).bare
  refine (t.forget.realizes p).unique ?_
  rw [show t.forget.phaseLog p = 0 from rfl, map_zero]
  have e : t.forget.box = t.box := funext t.box_forget
  rw [e]
  exact ⟨h, h⟩

lemma operation_forget (t : Composition .spaced a b) :
    t.forget.operation = (ForgetfulDomain.all _).operation t.operation :=
  congrArg (Operation.mk t.used) (OperationFamily.ext t.pointwise_forget rfl)

end Composition

namespace IndexedBoundary
universe u
variable {I : Type u}
variable (h) (S : I → Manifold.Collars.OrientedManifold 2)

def operationMap :
    IndexedSubstitution.Map (IndexedBoundary h .spaced S) (ColorsOverPrism (allSignatures h))
      (𝟭 _) where
  send _ a := a.x.color
  map _ := {
    term t := (read t).operation
    support _ := rfl
    variable_eq _ _ := Composition.operation_var ..
    substitution t f hf _ := (read t).operation_sub (fun i => read (f i)) hf }
  nat r := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => ((read (f.term i)).operation_pull r.unop).symm

def operationFunctor : TotalContext (IndexedBoundary h .spaced S) ⥤ Index (allSignatures h) :=
  (operationMap h S).totalMap

lemma operationFunctor_restrictBand : StrictOnSlots (operationFunctor h S) :=
  (operationMap h S).strictOnSlots

lemma operationFunctor_tight : PreservesSlots (operationFunctor h S) :=
  (operationFunctor_restrictBand h S).preservesSlots

def directOperationFunctor :
    OrderedTotalContext (IndexedBoundary h .spaced S) ⥤ Index (allSignatures h) :=
  OrderedTotalContext.symmetric _ ⋙ operationFunctor h S

lemma directOperationFunctor_tight : PreservesSlots (directOperationFunctor h S) :=
  (OrderedTotalContext.strictOnSlots _).preservesSlots.comp (operationFunctor_tight _ _)

end IndexedBoundary

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.Topology.AffinePlot OAI.Topology.HermitianLine TopologicalSpace

section
variable {X : Type} [TopologicalSpace X]
  {L : Line (X × ℝ)} {M N : Line X} {a b : ℝ}

private theorem sliceEq {s : Set ℝ}
    (h : (M.pull Prod.fst).EqOn L (Prod.snd ⁻¹' s)) (ha : a ∈ s) :
    L.pull (fun x => (x, a)) = M := by
  have c : Continuous (fun x : X => (x, a)) :=
    continuous_id.prodMk continuous_const
  rw [Line.eqOn_univ.mp (h.symm.pull c.continuousOn (fun _ _ => ha)),
    ← Line.pull_comp _ _ c]
  exact M.pull_id

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

private theorem middle (h : L.LocallyTrivial)
    (t : ∀ᶠ x in cocompact X, ∀ r, L.SectionAt 1 (x, r))
    (hab : a ≤ b) {f : X → Circle}
    (hf : Matches (L.pull (fun x => (x, a))) 1 f) :
    ∃ v, L.SectionOn v (Prod.snd ⁻¹' Icc a b) ∧
      (∀ᶠ x in cocompact X, ∀ r ∈ Icc a b, v (x, r) = 1) ∧ ∀ x, v (x, a) = f x := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have cell : Cell (Icc a b) := ⟨⟨a, ha⟩, isCompact_Icc, convex_Icc _ _⟩
  have tb : BundleAtInfinity (L.pull Prod.swap) 1 (Icc a b) := by
    refine .of_tail ((h.pull continuous_swap).on _) ?_
    exact t.mono fun x hx r _ =>
      ((hx r).pullAt (p := Prod.swap) (y := (r, x)) continuous_swap.continuousAt).within _
  obtain ⟨v, hv, tv, wt⟩ := tb.fill cell ⟨a, ha⟩ (· = f) (by
    left
    rw [← Line.pull_comp _ _ (q := Prod.mk a) (continuous_const.prodMk continuous_id)]
    exact ⟨f, hf, rfl⟩)
  refine ⟨v ∘ Prod.swap, ?_, tv, congrFun wt⟩
  have k := hv.pull continuous_swap.continuousOn (show MapsTo Prod.swap
    (Prod.snd ⁻¹' Icc a b) _ from fun _ => id)
  rw [← Line.pull_comp _ _ continuous_swap, show Prod.swap ∘ Prod.swap = id from rfl,
      Line.pull_id] at k
  exact k

/-- Extend from the start slice to a global section, yielding a terminal section. The extension
is literally pulled from sections at both ends. -/
private theorem extendSection (h : L.LocallyTrivial)
    (t : ∀ᶠ x in cocompact X, ∀ r, L.SectionAt 1 (x, r))
    (hab : a ≤ b)
    (hw : (M.pull Prod.fst).EqOn L (Prod.snd ⁻¹' Iic a))
    (he : (N.pull Prod.fst).EqOn L (Prod.snd ⁻¹' Ici b))
    {f : X → Circle} (hf : Matches M 1 f) :
    ∃ v g, L.IsSection v ∧ N.IsSection g ∧
      (∀ᶠ x in cocompact X, ∀ r, v (x, r) = 1) ∧
      (∀ z, z.2 ≤ a → v z = f z.1) ∧ (∀ z, b ≤ z.2 → v z = g z.1) := by
  obtain ⟨u, hu, t_u, p⟩ := middle h t hab (f := f) (by rwa [sliceEq hw (le_refl a)])
  let g x := u (x, b)
  have hg : N.IsSection g := by
    rw [← sliceEq he (a := b) (le_refl b)]
    exact Line.on_univ.mp
      (hu.pull ((continuous_id.prodMk continuous_const).continuousOn) (fun _ _ => ⟨hab, le_rfl⟩))
  let clamp (r : ℝ) := min b (max a r)
  let v (z : X × ℝ) := u (z.1, clamp z.2)
  have vw : ∀ z, z.2 ≤ a → v z = f z.1 := fun z hz => by
    unfold v clamp
    rw [max_eq_left hz, min_eq_right hab, p]
  have ve : ∀ z, b ≤ z.2 → v z = g z.1 := fun z hz => by
    unfold v clamp
    rw [min_eq_left (hz.trans (le_max_right ..))]
  refine ⟨v, g, Line.on_univ.mp ?_, hg, t_u.mono (fun x hx r => hx (clamp r)
    ⟨le_min hab (le_max_left ..), min_le_left ..⟩), vw, ve⟩
  have vw' : L.SectionOn v (Prod.snd ⁻¹' Iic a) :=
    (((hf.1.pull continuous_fst).on _).matched hw).congr (fun _ => vw _)
  have ve' : L.SectionOn v (Prod.snd ⁻¹' Ici b) :=
    (((hg.pull continuous_fst).on _).matched he).congr (fun _ => ve _)
  have vm : L.SectionOn v (Prod.snd ⁻¹' Icc a b) := hu.congr fun z hz => by
    show u (_, _) = _
    unfold clamp
    rw [max_eq_right hz.1, min_eq_right hz.2]
  refine ((vw'.union vm (isClosed_Iic.preimage continuous_snd)
    (isClosed_Icc.preimage continuous_snd)).union ve'
    ((isClosed_Iic.preimage continuous_snd).union (isClosed_Icc.preimage continuous_snd))
    (isClosed_Ici.preimage continuous_snd)).mono (fun z _ => ?_)
  rcases le_total z.2 a with h'|h'
  · exact Or.inl (Or.inl h')
  exact (le_total z.2 b).imp (fun hz => Or.inr ⟨h', hz⟩) id

end

variable {Y : Manifold.Collars.OrientedManifold 2}

private abbrev pointLine (D : PhasedTangle.Boundary .lifted Y.toOpenManifold)
    (p : Configuration Y) :=
  line D.phases * phaseLine Y.toOpenManifold p.w

private theorem matchesMarkedPoint (D : PhasedTangle.Boundary .lifted Y.toOpenManifold) :
    Matches (pointLine D D.points) 1 D.phase :=
  ⟨fun x => (D.compatible x).phased rfl,
    D.trivialAtInfinity.mono fun _ hx => congrArg Fiber.phase hx.2⟩

private def markedPointMake (D : PhasedTangle.Boundary .lifted Y.toOpenManifold)
    (E : PhasedTangle.Boundary .bare Y.toOpenManifold)
    (g : Y.X → Circle) (hg : (pointLine D E.points).IsSection g) (t : g =ᶠ[cocompact Y.X] 1) :
    PhasedTangle.Boundary .lifted Y.toOpenManifold where
  points := E.points
  phases := D.phases
  phase := g
  regularBackground := D.regularBackground
  compatible x := ⟨(E.compatible x).regularFrame, by simp, fun _ => hg x⟩
  trivialAtInfinity := by
    filter_upwards [D.trivialAtInfinity, E.trivialAtInfinity, t] with x hx h' t'
    exact ⟨hx.1, Fiber.ext (by have k := congrArg Fiber.frame h'.2; exact k) t'⟩

private theorem lineMarkedPointTail (D : PhasedTangle.Boundary .lifted Y.toOpenManifold) :
    ∀ᶠ x in cocompact Y.X, (line D.phases).SectionAt 1 x := by
  obtain ⟨k, hk, e⟩ := mem_cocompact.mp D.trivialAtInfinity
  filter_upwards [hk.compl_mem_cocompact] with x hx
  have t : D.phases =ᶠ[𝓝[univ] x] 1 := by
    rw [nhdsWithin_univ]
    exact mem_of_superset (hk.isClosed.isOpen_compl.mem_nhds hx)
      (fun _ hy => (e hy).1)
  rw [Line.SectionAt, Line.SectionWithinAt, view_line_congr (mem_univ x) t, line_one, map_one,
      map_one]

section
variable {e : Cylinder.Boundary .bare Y}

private abbrev bandLine (D : PhasedTangle.Boundary .lifted Y.toOpenManifold)
    (F : ExtendedDecoration e) :=
  @HMul.hMul (Line (Y.X × ℝ)) (Line (Y.X × ℝ)) _ _ (line (D.phases ∘ Prod.fst))
    (phaseLine (infiniteCylinder Y) F.field.frame)

private theorem bandLine_bndl (D : PhasedTangle.Boundary .lifted Y.toOpenManifold)
    (F : ExtendedDecoration e) :
    (bandLine D F).LocallyTrivial :=
  (D.regularBackground.reg.comp continuous_fst.continuousOn (mapsTo_univ ..)).locallyTrivial.mul
    (phaseLine_bundle (fun z => (F.phaseCondition z).regularFrame))

private theorem totalTail {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} {B : Z → LocalPhases} {L : Line X} {x : X}
    {y : Z} (hf : Continuous f) (h : (line B).SectionAt 1 y) (e : f x = y) (k : L.SectionAt 1 x) :
    (line (B ∘ f) * L).SectionAt 1 x := by
  subst y
  rw [Line.eqOn_univ.mp (line_comp B hf.continuousOn), ← mul_one (1 : X → Circle)]
  have w : ((line B).pull f).SectionAt 1 x := h.pullAt hf.continuousAt
  exact w.mul k

private theorem bandLine_tail (D : PhasedTangle.Boundary .lifted Y.toOpenManifold)
    (F : ExtendedDecoration e) :
    ∀ᶠ x in cocompact Y.X, ∀ r, (bandLine D F).SectionAt 1 (x, r) := by
  filter_upwards [F.small, lineMarkedPointTail D] with x hx h r
  refine totalTail continuous_fst h (x := (x, r)) rfl ?_
  have e := congrArg Fiber.frame (hx r)
  exact phaseLine_off (fun k => k e)

private theorem bandLine_end (D : PhasedTangle.Boundary .lifted Y.toOpenManifold)
    (F : ExtendedDecoration e)
    (E : PhasedTangle.Boundary .bare Y.toOpenManifold)
    {s : Set (infiniteCylinder Y).X}
    (h : ∀ z ∈ s, F.field =ᶠ[𝓝 z] gaugePull (infiniteCylinder Y) Prod.fst 1 E.field) :
    ((pointLine D E.points).pull Prod.fst).EqOn (bandLine D F) s := by
  unfold pointLine bandLine
  rw [Line.pull_mul continuous_fst]
  refine (line_comp _ continuous_fst.continuousOn).symm.mul (fun z hz =>
    (E.compatible z.1).regularFrame.phaseLine_pull smoothAt_fst
      (fun hm => ((E.compatible z.1).regularFrame.surjective hm).comp surj_fst)
      ((h z hz).symm.fun_comp Fiber.frame))

theorem ExtendedDecoration.extend (F : ExtendedDecoration e) :
    ∃ (E : Cylinder.Boundary .lifted Y) (G : ExtendedDecoration E), E.forget = e ∧ G.field.frame =
      F.field.frame := by
  let := locallyCompact_interior Y
  let D := addBackground_boundary Y e.src.points
  obtain ⟨c, hc, hc', s⟩ := F.constantEnds
  obtain ⟨d, hd, hd'⟩ := exists_between hc'
  have dd := hc.trans hd
  obtain ⟨v, g, hv, hg, t, vw, ve⟩ := extendSection (bandLine_bndl D F) (bandLine_tail D F)
    (show -d ≤ d by linarith)
    (bandLine_end D F e.src (fun z hz =>
      have u : z.2 < -c := lt_of_le_of_lt hz (neg_lt_neg hd)
      (continuous_snd.continuousAt.eventually (eventually_lt_nhds u)).mono
        (fun z hz => s.west z hz.le)))
    (bandLine_end D F e.tgt (fun z hz =>
      have u : c < z.2 := hd.trans_le hz
      (continuous_snd.continuousAt.eventually (eventually_gt_nhds u)).mono
        (fun z hz => s.east z hz.le)))
    (matchesMarkedPoint D)
  let E : Cylinder.Boundary .lifted Y :=
    ⟨D, markedPointMake D e.tgt g hg
      (t.mono (fun x hx => (ve (x, d) le_rfl).symm.trans (hx d))), rfl⟩
  refine ⟨E, { field := makeField F.field.frame v
               phaseCondition := fun z => ⟨(F.phaseCondition z).regularFrame, by simp, fun _ => hv z⟩
               small := ?_
               constantEnds := ⟨d, dd, hd', ?_⟩ }, Boundary.bare_ext rfl rfl, rfl⟩
  · filter_upwards [F.small, t] with x hx t r
    have k := congrArg Fiber.frame (hx r)
    exact Fiber.ext k (t r)
  · have hs := s.mono hd.le
    constructor
    · intro z hz
      have k := congrArg Fiber.frame (hs.west z hz)
      exact Fiber.ext k ((vw z hz).trans (div_one _).symm)
    · intro z hz
      have k := congrArg Fiber.frame (hs.east z hz)
      exact Fiber.ext k ((ve z hz).trans (div_one _).symm)

end

section

variable {k : ℕ}

private abbrev endpointLine (D : PhasedTangle.Boundary .lifted Y.toOpenManifold)
    (P : OpenManifold k) (s : Set P.X)
    (d : P.X → PhasedTangle.Boundary .bare Y.toOpenManifold) : Line (P.X × Y.X) :=
  line (D.phases ∘ Prod.snd) * familyPhaseLine P Y.toOpenManifold s (fun p => (d p).points.w)

variable (D : PhasedTangle.Boundary .lifted Y.toOpenManifold) {P : OpenManifold k} {s : Set P.X}
  {d : P.X → PhasedTangle.Boundary .bare Y.toOpenManifold}

private theorem endpointLine_bndl (hd : BoundaryFamilyOn P s d) :
    (endpointLine D P s d).LocallyTrivialOn (Prod.fst ⁻¹' s) :=
  (D.regularBackground.reg.comp continuous_snd.continuousOn (mapsTo_univ ..)).locallyTrivial.mul
    (RegularFamily.bundleOn (fun z hz => (hd.compatible z hz).regularFrame))

private theorem endpointLine_tail (hd : BoundaryFamilyOn P s d) :
    ∀ᶠ x in cocompact Y.X, ∀ p ∈ s, (endpointLine D P s d).SectionWithinAt 1 (Prod.fst ⁻¹' s)
      (p, x) := by
  filter_upwards [hd.trivialAtInfinity, lineMarkedPointTail D] with x hx h p hp
  apply Line.SectionAt.within
  refine totalTail continuous_snd h (x := (p, x)) rfl ?_
  have e := congrArg Fiber.frame (hx p hp).2
  exact familyPhaseLine_off (fun k => k e)

private theorem endpointLine_mono (hd : BoundaryFamilyOn P s d) {t : Set P.X} (i : t ⊆ s) :
    (endpointLine D P s d).EqOn (endpointLine D P t d) (Prod.fst ⁻¹' t) :=
  (Line.EqOn.refl _ _).mul (fun z hz =>
    (hd.compatible z (i hz)).regularFrame.view_congr hz
      (mem_of_superset self_mem_nhdsWithin i)
      (.of_forall fun _ => rfl) self_mem_nhdsWithin)

private theorem endpointLine_slice (hd : BoundaryFamilyOn P s d) {p : P.X} (hp : p ∈ s) :
    (endpointLine D P s d).pull (Prod.mk p) = pointLine D (d p).points := by
  have c : Continuous (Prod.mk p : Y.X → _) :=
    continuous_const.prodMk continuous_id
  rw [endpointLine, Line.pull_mul c]
  exact Line.eqOn_univ.mp ((line_comp _ c.continuousOn).symm.mul
    (fun x _ => (hd.compatible (p, x) hp).regularFrame.phaseLine_slice hp))

end
variable {P : Topology.Prism}

theorem EndpointFamily.extend (a : EndpointFamily .bare Y P) (p : P)
    (D : PhasedTangle.Boundary .lifted Y.toOpenManifold)
    (e : D.points = a.p p) :
    ∃ l : EndpointFamily .lifted Y P, l.p = a.p ∧ l.get p = D ∧ (∀ q, l.L q = D.phases) := by
  let := locallyCompact_interior Y
  obtain ⟨ρ, hρ⟩ := exists_retract P.cell.nonempty
  let d := a.get ∘ ρ
  have hd : ∀ᶠ q in cover P.s, BoundaryFamilyOn (vec P.E) q.v d :=
    hρ.boundaryPlot.mp a.piecewiseSmooth
  obtain ⟨v, hv, t, u⟩ := patch_lines P.cell hd
    (L := fun q => endpointLine D (vec P.E) q.v d) (f := 1)
    (fun q h => .of_tail (endpointLine_bndl D h) (endpointLine_tail D h))
    (fun _ h _ k => (endpointLine_mono D h inter_subset_left).trans
      (endpointLine_mono D k inter_subset_right).symm)
    p (· = D.phase)
    (fun _ h hp => Or.inl ⟨D.phase, by
      rw [endpointLine_slice D h hp, show (d p).points = D.points from
        (congrArg a.p (hρ p)).trans e.symm]
      exact matchesMarkedPoint D, rfl⟩)
  have has : ∀ z ∈ P.s, (pointLine D (d z).points).IsSection (v ∘ Prod.mk z) :=
    cover_all P.cell (hd.mono (fun q h z hz => by
      rw [← endpointLine_slice D h hz]
      exact Line.on_univ.mp ((hv q h).pull
        ((continuous_const.prodMk continuous_id).continuousOn) (fun _ _ => hz))))
  let g (y : P) := markedPointMake D (a.get y) (v ∘ Prod.mk y.val)
    (by
      have h := has y y.prop
      unfold d at h
      rw [comp_apply, hρ y] at h
      exact h)
    (t.mono fun _ h => h y y.prop)
  refine ⟨⟨g, hρ.boundaryPlot.mpr (hd.mono ?_)⟩, rfl,
    PhasedTangle.Boundary.ext (Field.ext (by have k := congrArg FramedPoints.w e.symm; exact k) u) rfl, fun _ => rfl⟩
  intro q h
  refine ⟨(BoundaryFamilyOn.const D).regularBackground, fun z hz =>
    ⟨(h.compatible z hz).regularFrame,by simp,fun _ =>
      (hv q h).congr (g := fun y : P.E × Y.X => (g (ρ y.1)).phase y.2)
        (fun y hy => congrArg (fun z' => v (z', y.2)) (hρ.fix (q.sub hy))) z hz⟩, ?_⟩
  filter_upwards [D.trivialAtInfinity, h.trivialAtInfinity, t] with x hx h' t' y hy
  have k := congrArg Fiber.frame (h' y hy).2
  exact ⟨hx.1, Fiber.ext k (t' _ (ρ y).prop)⟩

open SpatialAlgebra

theorem BoundaryPrism.extend (a : BoundaryPrism .bare Y P) (p : P) (E : Cylinder.Boundary .lifted Y)
    (e : E.forget = a.get p) :
    ∃ l : BoundaryPrism .lifted Y P, l.forget = a ∧ l.get p = E := by
  obtain ⟨r, rp, rg, rL⟩ := a.src.extend p E.src (congrArg Boundary.s e)
  obtain ⟨s, sp, sg, sL⟩ := a.tgt.extend p E.tgt (congrArg Boundary.t e)
  exact ⟨band r s (funext fun y => by rw [sL y, rL y, E.same]),
    bare_ext (EndpointFamily.bare_ext rp) (EndpointFamily.bare_ext sp), Cylinder.Boundary.ext rg sg⟩

abbrev BoundaryPrism.forgetPhaseName {h : PhaseMode} {a : BoundaryPrism h Y P}
    (n : ObjectFamily a.color) :
    ObjectFamily a.forget.color := (ForgetfulDomain.all _).objectFamily n

theorem BoundaryPrism.extendName (a : BoundaryPrism .bare Y P) (n : ObjectFamily a.color) :
    ∃ (l : BoundaryPrism .lifted Y P) (w : ObjectFamily l.color),
      l.forget = a ∧ forgetPhaseName w ≍ n := by
  let p := P.point
  obtain ⟨E, G, e, g⟩ := ((n.get p : DecoratedTangle (a.get p).signature).flat).extend
  obtain ⟨l, h, hp⟩ := a.extend p E e
  subst a
  subst E
  have hx : G.act.forget = n.get p :=
    Eq.trans (DecoratedTangle.unphased_ext (tangle_ext (by
      have k := congrArg (pullFrame (cylinder Y) bandIncl) g
      exact k)))
      (DecoratedTangle.flat_decoratedTangle (e := l.forget.get p) (n.get p))
  obtain ⟨w, h, hw, -⟩ :=
    DecoratedTanglePlot.lift P.cell l.piecewiseSmooth.signature n.pp p G.act hx
  exact ⟨l, ⟨w, h⟩, rfl, heq_of_eq (ObjectFamily.ext hw)⟩

end

end OAI.Geometry.Skein.Cylinder
