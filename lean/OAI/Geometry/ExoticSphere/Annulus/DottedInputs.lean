import OAI.Geometry.ExoticSphere.Annulus.Regrouping
import OAI.Geometry.ExoticSphere.Disk.CouponCharts

/-!
Compute the evaluation of a diagram with dotted inputs from a local decomposition and compare
different groupings of the inputs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.label
namespace DotEvaluation
variable {F : Skein.TangleOperad} (R : DotEvaluation F)
variable {J : Type} [Finite J] {p : J → Ends} {q : Ends} {c : J → Inset} {w : BarrelFrame}
variable {I : J → Type}

lemma circleRemoval_case [IsEmpty J] (k : Disk.Barrel.Configuration p q c w)
    (x : ∀ j, (F.disk (p j)).Dotted (I j)) (f : Empty → Sigma I) :
    ((k.dotted R.diagramSystem x).reindexDots f).DotIsomorphic (unmarked (k.toTangle.value F)) := by
  apply DotIsomorphic.of_isomorphic
  have h :=
    R.diagramSystem.compatible_objects (indices p) q.index k.op (fun j => (k.tangle j).actual)
  rw [k.action_eq] at h
  change (F.disk q).Isomorphic (F.insertion _ _ _ (fun j => (x j).obj)) _
  convert h using 2

private def segment (J : Type) : Bool → Type := both J Empty

lemma fuse_case {m : Disk.Barrel.Boundary} {g : Skein.CylinderReparam.OrderedPair}
    (k : Disk.Barrel.Configuration p q c w) {d}
    (l : Disk.Barrel.Configuration p ⟨q.l, m⟩ d ((rescale g.l).read w))
    (r : Disk.Barrel.Tangle ⟨m, q.r⟩ ((rescale g.r).read w))
    (rim : Stacking q.l m q.r g w)
    (pos : ∀ j, EqOn ((rescale g.l).f ∘ (d j).f) (c j).f bore)
    (x : ∀ j, (F.disk (p j)).Dotted (I j)) :
    (k.dotted R.diagramSystem x).DotIsomorphic
      (((R.diagramSystem.composeDisks q.l m q.r g).left (r.value F)).dotted
          (l.dotted R.diagramSystem x)) := by
  let K : Bool → Type := segment J
  let fin : ∀ b, Finite (K b) := both ‹_› (inferInstanceAs (Finite Empty))
  let s : ∀ b, K b → J := both id Empty.elim
  have hs : InputPartition s := by
    let e : Sigma K ≃ J := ⟨fun u => s _ u.2, fun j => ⟨false, j⟩,
      fun | ⟨false,_⟩ => rfl | ⟨true,i⟩ => Empty.elim i,fun _ => rfl⟩
    exact e.bijective

  let P := bands q.l m q.r
  let f := stacking q.l m q.r g
  let e : ∀ b, K b → Inset := both d Empty.elim
  let t : ∀ b, Disk.Barrel.Configuration (p ∘ s b) (P b) (e b) ((rescale (stackingIntervals g b)).read w) :=
    both l ⟨⟨fun i => Empty.elim i, fun i => Empty.elim i⟩, r, fun i => Empty.elim i⟩
  have eq : f.subst (ports p) hs (fun b => (t b).op) = k.op :=
    k.stacking_subst q.l m q.r g hs t rim (fun _ _ _ => rfl) (both pos (fun i => Empty.elim i))
  have a := R.diagramSystem.subst_dotted (indices P) q.index f (indices p) hs (fun b => (t b).op) x
  rw [eq] at a
  let y := fun b => (t b).dotted R.diagramSystem (fun j => x (s b j))
  have b := R.diagramSystem.two_dotted (indices P) q.index f y
  have ab :=
    (a.reindexDots CategoryTheory.BigradedDG.Morita.BundledCategory.sumEquivSigma).trans
      (DotIsomorphic.of_eq b.symm)
  have z : ((y true).reindexDots Empty.elim).DotIsomorphic (unmarked (r.value F)) :=
    R.circleRemoval_case (J := Empty) (t true) _ _
  exact (ab.reindexDots Sum.inl).trans
    (((R.diagramSystem.composeDisks q.l m q.r g).dotIsomorphic₂ (.refl (y false)) z).reindexDots Sum.inl)

abbrev dotIndices (a : J → MarkedMatching) := fun j => (a j).marks

variable {a : J → MarkedMatching}

lemma insert_bar {m : Disk.Barrel.Boundary} {g : Skein.CylinderReparam.OrderedPair}
    {b : MarkedMatching}
    (k : Disk.Barrel.Configuration p q c w) (h : Bar k a g m b)
    {x : ∀ j, (F.disk (p j)).Dotted (dotIndices a j)}
    (hInputs : ∀ j, R.diskRules.Realizes (p j) (a j).b (x j) 0) :
    ∃ (e : b.marks ≃ Sigma (dotIndices a)) (y : (F.disk ⟨q.l, m⟩).Dotted b.marks),
      R.diskRules.Realizes ⟨q.l, m⟩ b.b y 0 ∧
      ∃ r : Disk.Barrel.Tangle ⟨m, q.r⟩ ((rescale g.r).read w),
        (((R.diagramSystem.composeDisks q.l m q.r g).left (r.value F)).dotted y).DotIsomorphic
          ((k.dotted R.diagramSystem x).reindexDots e) := by
  obtain ⟨rim, r, d, l, pos, plan, sky, same⟩ := h
  obtain ⟨e, t⟩ := same.symm
  exact ⟨e, (l.dotted R.diagramSystem x).reindexDots e,
    ((R.diskRules.plug_zero l plan sky hInputs).reindex e).similar t.symm,
    r, (R.fuse_case k l r rim pos x).symm.reindexDots e⟩

lemma groupDiagram (k : Disk.Barrel.Configuration p q c w)
    {x : ∀ j, (F.disk (p j)).Dotted (dotIndices a j)}
    (hInputs : ∀ j, R.diskRules.Realizes (p j) (a j).b (x j) 0)
    {b : MarkedMatching} {n : Degree} (h : Replacement k a b n) :
    ∃ e : b.marks ≃ Sigma (dotIndices a),
      R.diskRules.Realizes q b.b ((k.dotted R.diagramSystem x).reindexDots e) n := by
  cases h with
  | planar plan sky =>
    exact ⟨.refl _, R.diskRules.plug_zero k plan sky hInputs⟩
  | flat f sky =>
    let e := (Equiv.equivEmpty (Sigma (dotIndices a))).symm
    exact ⟨e, (R.diskRules.flat_sky k.toTangle f sky).copy (R.circleRemoval_case k x e).symm⟩
  | twist n s rate turn =>
    let e := (Equiv.equivEmpty (Sigma (dotIndices a))).symm
    exact ⟨e, (R.diskRules.blue_turn k.toTangle s rate turn).copy (R.circleRemoval_case k x e).symm⟩
  | cross bar sign rate sky =>
    obtain ⟨e, y, hy, r, g⟩ := R.insert_bar k bar hInputs
    exact ⟨e, ((R.diskRules.red_blue r sign rate sky hy _).cast (zero_add _)).copy g⟩
  | twistStrands bar sign rate turn =>
    obtain ⟨e, y, hy, r, g⟩ := R.insert_bar k bar hInputs
    exact ⟨e, ((R.diskRules.red_turn r sign rate turn hy _).cast (zero_add _)).copy g⟩

variable {h : PhaseMode}

abbrev dottedInputs (h : PhaseMode) (C : J → InhabitedPort) (a : J → MarkedMatching)
    (u : ∀ j, (a j).Fits (C j).port) :
    DottedInputs F h C (dotIndices a) :=
  fun j => R.label h (C j) (a j) (u j)

abbrev groupedLabel (C : J → InhabitedPort) (B : InhabitedPort) (f : SlotOp C (B.sig h))
    (a : J → MarkedMatching) (u : ∀ j, (a j).Fits (C j).port) :=
  R.readout (B.site h) f (R.dottedInputs h C a u)

lemma groupDiagram_cut (C : J → InhabitedPort) (B : InhabitedPort) (f : SlotOp C (B.sig h))
    (k : Disk.Barrel.Configuration (port C) B.port c w) (eq : f.forget = k.op)
    (u : ∀ j, (a j).Fits (C j).port)
    {b : MarkedMatching} {n : Degree} (m : Replacement k a b n) :
    ∃ t : b.Fits B.port, (R.label h B b t).ReducedIsomorphic (R.groupedLabel C B f a u) n := by
  have e := R.eval C B f (R.dottedInputs h C a u)
  rw [eq] at e
  obtain ⟨r, p⟩ := R.groupDiagram k (fun j => R.realizes_dotted_label h (C j) (a j) (u j)) m
  let : ∀ j, Finite (dotIndices a j) := fun j => (u j).1
  have t : b.Fits B.port := ⟨Finite.of_equiv _ r.symm, p.fits⟩
  refine ⟨t, ReducedIsomorphic.of_map (R.ff B h) ?_⟩
  exact ((((R.realizes_dotted_label h B b t).compare p).cast (sub_zero _)).reducedIsomorphic.diagonalRetract
    (ReducedIsomorphic.reindexDots _ r.bijective).inv).diagonalRetract e.symm.reducedIsomorphic

lemma realizes_groupedLabel (C : J → InhabitedPort) (B : InhabitedPort) (f : SlotOp C (B.sig h))
    (k : Disk.Barrel.Configuration (port C) B.port c w) (eq : f.forget = k.op)
    (a : J → MarkedMatching) (u : ∀ j, (a j).Fits (C j).port)
    (plan : k.Planar) (sky : k.Vertical) :
    R.diskRules.Realizes B.port (plug k a).b ((B.forgetLift F h).dotted (R.groupedLabel C B f a u))
      0 := by
  have e := R.eval C B f (R.dottedInputs h C a u)
  rw [eq] at e
  exact (R.diskRules.plug_zero k plan sky
    (fun j => R.realizes_dotted_label h (C j) (a j) (u j))).copy e.symm

end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.label

variable {M : Manifold.Collars.CollaredPiece 2} {h : PhaseMode} {F : Skein.TangleOperad}
variable {I J : Type}

def extendOptional {A : Option I → Sort*} (a : A none) (t : ∀ i, A (some i)) (j : Option I) : A j :=
  Option.rec a t j

def optionalFamily {X : Type*} (a : X) (t : I → X) : Option I → X := extendOptional a t

lemma optionalFamily_finite (A : Type) (T : I → Type) [Finite A] [∀ i, Finite (T i)] :
    ∀ j, Finite (optionalFamily A T j) :=
  extendOptional ‹Finite A› (fun i => inferInstanceAs (Finite (T i)))

namespace DotEvaluation
variable (R : DotEvaluation F) (i : Skein.TangleOperad.Color h M)

abbrev prepend (B : InhabitedPort) {c : I → InhabitedPort} {A : Type} {T : I → Type}
    (z : (B.category F h).Dotted A) (y : DottedInputs F h c T) :
    DottedInputs F h (optionalFamily B c) (optionalFamily A T) :=
  extendOptional z y

def groupedLabelIndex (I J : Type) := optionalFamily J (fun _ : I => Unit)

def groupedLabelSplit : ∀ j, groupedLabelIndex I J j → J ⊕ I :=
  extendOptional Sum.inl (fun i _ => .inr i)

lemma groupedLabel_split : InputPartition (@groupedLabelSplit I J) :=
  let e : Sigma (groupedLabelIndex I J) ≃ J ⊕ I :=
    ⟨fun u => groupedLabelSplit _ u.2,
     Sum.elim (fun j => ⟨none, j⟩) (fun i => ⟨some i, ()⟩),
     fun | ⟨none,_⟩ => rfl | ⟨some _,()⟩ => rfl,
     fun | .inl _ => rfl | .inr _ => rfl⟩
  e.bijective

abbrev foldMarks (L : J ⊕ I → Type) := optionalFamily (Sigma (L ∘ Sum.inl)) (L ∘ Sum.inr)

def unfoldMark (L : J ⊕ I → Type) : Sigma (foldMarks L) → Sigma L
  | ⟨none, u⟩ =>
    let v : Sigma (L ∘ Sum.inl) := u
    ⟨.inl v.1, v.2⟩
  | ⟨some j, u⟩ => ⟨.inr j,u⟩

lemma regroup_groupedLabel [Finite I] [Finite J] {c : J ⊕ I → InhabitedPort} {L : J ⊕ I → Type}
    {d : J ⊕ I → Chart M.inside.orientation} {w : Frame (Inner M)}
    {B : InhabitedPort} {D : Chart M.inside.orientation} {q : SlotOp (c ∘ Sum.inl) (B.sig h)}
    (inner : LocalPresentation c d w)
    (outer : LocalPresentation (optionalFamily B (c ∘ Sum.inr)) (optionalFamily D (d ∘ Sum.inr)) w)
    (b : GroupedSlots (d ∘ Sum.inl) w D (B := B) q)
    (x : DottedInputs F h c L) :
    R.Regroup i (optionalFamily D (d ∘ Sum.inr)) w
      (prepend (c := c ∘ Sum.inr) (T := L ∘ Sum.inr) B
        (R.readout (B.site h) q (L := L ∘ Sum.inl) (fun j => x (.inl j)))
        (fun j => x (.inr j)))
      d w x (unfoldMark L) := by
  let K := groupedLabelIndex I J
  let : ∀ j, Finite (K j) := optionalFamily_finite J (fun _ => Unit)
  let s := @groupedLabelSplit I J
  let C := optionalFamily B (c ∘ Sum.inr)
  let E := optionalFamily D (d ∘ Sum.inr)

  let f : ∀ j, SlotOp (c ∘ s j) ((C j).sig h) :=
    extendOptional q (fun j => Insertion.unit (fun _ : Unit => (c (.inr j)).sig h) ())
  have a := R.regroup_groupedSlots i inner outer groupedLabel_split (q := f)
    (extendOptional b (fun j => GroupedSlots.unit (h := h) (w := w) (D := d (.inr j)) (c (.inr j)))) x

  let y : DottedInputs F h C (foldMarks L) :=
    extendOptional (R.readout (B.site h) q (L := L ∘ Sum.inl) (fun j => x (.inl j)))
      (fun j => x (.inr j))
  let r : ∀ j, foldMarks L j → Sigma (L ∘ s j) :=
    extendOptional id (fun _ u => ⟨(), u⟩)
  have z := R.regroup_pick i (d := E) (w := w)
    (x := y) (y := R.regroupedLabels s C f x) r
    (extendOptional bijective_id (fun _ => in_unit _))
    (extendOptional (.refl _) (fun j =>
      (R.diagramSystem.unit_dotted (fun _ : Unit => (c (.inr j)).site h) ()
        (A := fun _ => L (.inr j)) (fun _ => x (.inr j))).symm))
  exact ⟨z.1.trans a.1, fun
    | ⟨none,u⟩ => (z.2 ⟨none,u⟩).trans (a.2 _)
    | ⟨some j,u⟩ => (z.2 ⟨some j,u⟩).trans (a.2 _)⟩

lemma map_optionalFamily {c : I → InhabitedPort} {d : I → Chart M.inside.orientation}
    {w : Frame (Inner M)}
    (base : LocalPresentation c d w) (B : InhabitedPort) (D : Chart M.inside.orientation)
    (hem : D.boundaryGerm B.port w) (apart : ∀ j, Disjoint D.area (d j).area) :
    LocalPresentation (optionalFamily B c) (optionalFamily D d) w where
  regular := base.regular
  load := by
    refine ⟨?_, extendOptional hem base.load.hems⟩
    rintro (_|j) (_|u) n
    · contradiction
    · exact apart u
    · exact (apart j).symm
    · exact base.load.apart (fun e => n (congrArg some e))

lemma map_index {c : I → InhabitedPort} {d : I → Chart M.inside.orientation} {w : Frame (Inner M)}
    (base : LocalPresentation c d w) {s : J → I} (inj : Injective s) :
    LocalPresentation (c ∘ s) (d ∘ s) w :=
  ⟨base.regular, (fun _ _ n => base.load.apart (inj.ne n)), fun _ => base.load.hems _⟩

variable {s t : DecoratedFrame M.inside.orientation}

abbrev fillingPorts (g : s.Legal) (j : s.ix) : InhabitedPort :=
  ⟨s.p j, ⟨((s.c j).tangle (g.fits_slot.hems j) (fun _ _ => g.tidy.frameRegularity _)).diskTangle⟩⟩

lemma case_map (g : s.Legal) : LocalPresentation (fillingPorts g) s.c s.w :=
  ⟨g.tidy, g.fits_slot⟩

def decompositionValue (g : s.Legal) : Set (F.category i) :=
  letI := g.finite
  R.substitutionValues i s.c s.w (R.dottedInputs h (fillingPorts g) s.a g.fits)

lemma decompositionValue_refl (g : s.Legal) :
    ShiftCorrespondence i (R.decompositionValue i g) (R.decompositionValue i g) 0 :=
  letI := g.finite; R.substitutionValues_refl i _ _ _

lemma decompositionValue_patch (g : s.Legal) [Finite s.ix]
    (c : s.ix → InhabitedPort) (d : s.ix → Chart M.inside.orientation)
    (w : Frame (Inner M)) (a : s.ix → MarkedMatching)
    (u : ∀ j, (a j).Fits (c j).port)
    (charts : ∀ j, (s.c j).f =ᶠ[𝓝ˢ barrel] (d j).f)
    (refs : EqOn s.w w (exterior s.c))
    (ports : ∀ j, s.p j = (c j).port)
    (marks : ∀ j, EquivalentMatching (s.a j) (a j)) :
    R.decompositionValue i g = R.substitutionValues i d w (R.dottedInputs h c a u) := by
  have eq : fillingPorts g = c := funext (fun j => InhabitedPort.ext (ports j))
  subst c
  let : ∀ j, Finite (dotIndices s.a j) := fun j => (g.fits j).1
  let : ∀ j, Finite (dotIndices a j) := fun j => (u j).1
  exact (R.regroup_patch i (x := R.dottedInputs h _ _ g.fits) charts refs).1.trans
    (R.substitutionValues_cuts i (fun j => R.label_cuts h _ _ _ (marks j)))

lemma mirror (m : s.Mirror t) (g : s.Legal) (k : t.Legal) :
    R.decompositionValue i g = R.decompositionValue i k := by
  obtain ⟨⟨e, h⟩, refs⟩ := m
  let := g.finite
  let := k.finite
  exact (R.decompositionValue_patch i g (fillingPorts k ∘ e) (t.c ∘ e) t.w
    (t.a ∘ e) _ (fun j => (h j).1) refs
    (fun j => (h j).2.1) (fun j => (h j).2.2)).trans
      (R.regroup_index i (case_map k) e.bijective (R.dottedInputs _ _ _ k.fits)).1

lemma legal_match (m : s.Match t) (w : s.w = t.w) (g : s.Legal) : t.Legal := by
  obtain ⟨e, h⟩ := m
  have area (j) : (s.c j).area = (t.c (e j)).area :=
    image_congr (fun _ b => subset_of_mem_nhdsSet (h j).1 b)
  let := g.finite
  refine ⟨Finite.of_equiv _ e, w ▸ g.tidy, ⟨?_, ?_⟩, ?_⟩
  · intro j l n
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨l, rfl⟩ := e.surjective l
    rw [← area, ← area]
    exact g.fits_slot.apart (fun a => n (congrArg e a))
  · intro j
    obtain ⟨j, rfl⟩ := e.surjective j
    have r : (s.c j).read s.w =ᶠ[𝓝ˢ barrel] (t.c (e j)).read s.w :=
      mem_nhdsSet_iff_forall.mpr fun _ b =>
        pullFrame_congr (A := ambientSpace) s.w ((h j).1.filter_mono (nhds_le_nhdsSet b))
    rw [← w, ← (h j).2.1]
    exact (boundaryGerm_congr r).mp (g.fits_slot.hems j)
  · intro j
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [← (h j).2.1]
    exact (fits_foam (h j).2.2 _).mp (g.fits j)

lemma decompositionValue_view [Finite s.ix] (c : s.ix → InhabitedPort)
    (d : s.ix → Chart M.inside.orientation)
    (base : LocalPresentation c d s.w) (charts : ∀ j, s.c j = d j)
    (ports : ∀ j, s.p j = (c j).port)
    (u : ∀ j, (s.a j).Fits (c j).port) :
    ∃ g : s.Legal, R.decompositionValue i g = R.substitutionValues i d s.w
      (R.dottedInputs h c s.a u) := by
  have chart : s.c = d := funext charts
  subst d
  have g : s.Legal :=
    ⟨‹_›, base.regular, (funext ports).symm ▸ base.load, fun j => (ports j).symm ▸ u j⟩
  exact ⟨g, R.decompositionValue_patch i g c s.c s.w s.a u (fun _ => .rfl)
    (fun _ _ => rfl) ports (fun _ => .refl _)⟩

lemma fold_finite [Finite J] (L : J ⊕ I → Type) [∀ j, Finite (L j)] :
    ∀ j, Finite (foldMarks L j) :=
  extendOptional (inferInstanceAs (Finite (Σ j, L (.inl j)))) (fun j => inferInstanceAs
      (Finite (L (.inr j))))

lemma group {v : Frame (Inner M)}
    {s : J → MarkedChart M.inside.orientation} {t : I → MarkedChart M.inside.orientation}
    {D q b n}
    (m : CanReplace v s D q b n)
    (apart : ∀ j, Disjoint D.area (t j).c.area)
    (g : (decoratedFrame v (Sum.elim s t)).Legal) :
    ∃ k : (decoratedFrame v (plusOne D q b t)).Legal,
      ShiftCorrespondence i (R.decompositionValue i g) (R.decompositionValue i k) n := by
  obtain ⟨e, l, pos, m⟩ := m
  have : Finite (J ⊕ I) := g.finite
  let : Finite J := Finite.of_injective _ (Sum.inl_injective (β := I))
  let : Finite I := Finite.of_injective _ (Sum.inr_injective (α := J))

  let src := decoratedFrame v (Sum.elim s t)
  let tgt := decoratedFrame v (plusOne D q b t)
  let c : J ⊕ I → InhabitedPort := fillingPorts g
  let B : InhabitedPort := ⟨q, ⟨l.toTangle.diskTangle⟩⟩
  let C := optionalFamily B (c ∘ Sum.inr)
  let d : J ⊕ I → _ := src.c
  have base : LocalPresentation C (optionalFamily D (d ∘ Sum.inr)) v :=
    map_optionalFamily (map_index (case_map g) Sum.inr_injective)
      B D l.toTangle.boundaryGerm apart
  obtain ⟨f, hf, eq⟩ := GroupedSlots.case_op h (c := c ∘ Sum.inl)
    (d := d ∘ Sum.inl) (B := B) (D := D) (w := v) l pos
  obtain ⟨u, cut⟩ := R.groupDiagram_cut _ B f l eq (fun j => g.fits (.inl j)) m
  have fits : ∀ j, (tgt.a j).Fits (C j).port := extendOptional u (fun j => g.fits (.inr j))
  let : Finite tgt.ix := inferInstanceAs (Finite (Option I))
  obtain ⟨k, p⟩ := R.decompositionValue_view i (s := tgt) C _ base
    (extendOptional rfl (fun _ => rfl)) (extendOptional rfl (fun _ => rfl)) fits
  have z := R.regroup_groupedLabel i (case_map g) base hf (R.dottedInputs h c src.a g.fits)
  refine ⟨k, ?_⟩
  change ShiftCorrespondence i (R.substitutionValues i d v (R.dottedInputs h c src.a g.fits))
    (R.decompositionValue i k) n
  rw [p, ← z.1]

  have : ∀ j, Finite (dotIndices tgt.a j) := fun j => (fits j).1
  have : ∀ j, Finite (dotIndices src.a j) := fun j => (g.fits j).1
  have := fold_finite (dotIndices src.a)
  refine R.substitutionValues_here i (L := foldMarks (dotIndices src.a)) none cut ?_
  rintro (_|j) ne
  · contradiction
  · exact .refl _

lemma shift_of_changePresentation {n : Degree} (m : ChangePresentation s t n) (g : s.Legal) :
    ∃ k : t.Legal, ShiftCorrespondence i (R.decompositionValue i g) (R.decompositionValue i k)
      n := by
  induction m with
  | match_slots m refs =>
    have k := legal_match m refs g
    refine ⟨k, ?_⟩
    rw [R.mirror i ⟨m, fun _ _ => congrFun refs _⟩ g k]
    exact R.decompositionValue_refl i k
  | group m apart => exact R.group i m apart g
  | peak k _ _ mirror l r =>
    obtain ⟨g', p⟩ := l g
    obtain ⟨k', q⟩ := r k
    rw [R.mirror i mirror g' k'] at p
    exact ⟨k, (p.trans q.symm).cast (sub_eq_add_neg _ _).symm⟩
  | trans _ _ l r =>
    obtain ⟨k, p⟩ := l g
    obtain ⟨z, q⟩ := r k
    exact ⟨z, p.trans q⟩

end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Annulus.MixedDiagrams.LocalEvaluation
open Set Function Filter _root_.Topology
open Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Disk.Barrel Disk.CouponChart
  Disk.Matching Disk.WritheRelations Skein.EnhancedSewing
open Skein.PhasedTangle hiding Fiber LocalPhases SmoothChangeOn
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)
attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Dotted

attribute [local irreducible] DotEvaluation.label

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {I : Type}
variable {d : I → Chart M.inside.orientation} {w : Frame (Inner M)}

abbrev capCupPort : InhabitedPort := ⟨doubleEnds, ⟨doubleBoundary.line_direct.diskTangle⟩⟩

abbrev capCupPorts (I : Type) := fun _ : I => capCupPort

lemma supports_labels_of_transverseCut (t : MarkedFrame d w) :
    LocalPresentation (capCupPorts I) d w :=
  ⟨t.tidy, t.germ_eq⟩

lemma cutMatches_of_transverseCut {x : DecoratedTangle (capCupPort.sig h)}
    (e : x.tangle = doubleBoundary.line_direct.diskTangle)
    (t : MarkedFrame d w) :
    CutMatches (c := capCupPorts I) d w (fun _ => x) := by
  intro j
  rw [e]
  exact cut_eq_iff.mpr (fun _ m =>
    subset_of_mem_nhdsSet (t.line j) (bore_subset m))

open OAI.Topology.AffinePlot

lemma lit_path {w : ℝ → Frame (Inner M)}
    (ride : CompactFamily R (Inner M) seg w)
    {i : Background h M} (cl : i.Closed) (t : unitInterval) (x : DecoratedTangle i)
    (e : x.tangle.w = w t) :
    ∃ y : unitInterval → DecoratedTangle i, DecoratedTangleFamily R y ∧
      (∀ s, (y s).tangle.w = w s) ∧ y t = x := by
  have g : CompactFamily (vec ℝ) (Inner M) unitInterval w :=
    ride.reparam (B := vec ℝ) (fun z _ => (smoothAt_id (A := R) (x := z)).smoothGermWithin) (mapsTo_id seg)
  obtain ⟨y, hy, w⟩ := cl.family intervalCell g t x e
  have k : Skein.PhasedTangle.SmoothChangeOn R (vec ℝ) seg seg id :=
    ⟨mapsTo_id _, fun z _ => (smoothAt_id (A := R) (x := z)).smoothGermWithin⟩
  exact ⟨y, hy.reparam k.reparam, w⟩

variable [Finite I]

lemma exists_exterior_family {d : ℝ → I → Chart M.inside.orientation} {w : ℝ → Frame (Inner M)}
    {i : Background h M} (cl : i.Closed) (r : ChartFamily d w)
    (t : unitInterval) {g : SlotOp (capCupPorts I) i} (hg : RealizesExterior (d t) (w t) g) :
    ∃ p : unitInterval → SlotOp (capCupPorts I) i,
      InsertionFamily R p ∧ (∀ s : unitInterval, RealizesExterior (d s) (w s) (p s)) ∧ p t = g := by
  have ti (s : unitInterval) := r.markedFrame s s.prop
  obtain ⟨x, ex⟩ := capCupPort.act h doubleBoundary.line_direct.diskTangle
  let a : PortLabels h (capCupPorts I) := fun _ => x
  have home (s : unitInterval) : CutMatches (d s) (w s) a := cutMatches_of_transverseCut ex (ti s)
  obtain ⟨y, f, ey, t0⟩ := lit_path r.compactFamily cl t _ (hg.hit (home t))
  choose p hp e using fun s => (supports_labels_of_transverseCut (ti s)).find (home s) (y s) (ey s)
  refine ⟨p, fun ρ hρ => ?_, hp,
    Insertion.insertionSample_ext ((hp t).target.trans hg.target.symm) a ((e t).trans t0)⟩
  refine InsertionSmooth.familyOn ?_ (fun _ => a) (fun _ => .const _) ?_
  · intro j z m
    have cw : EmbeddingFamily R seg (fun s => d s j) :=
      fun s b => r.charts s b j
    refine (cw.chamberCoords (z := z) m).congr ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [(hp _).target, hρ.fix hu]
    rfl
  · simp_rw [e]
    exact f ρ hρ

abbrev markedCapCupDiagram := markedMatching .capCup

lemma markedCapCupDiagram_fits : markedCapCupDiagram.Fits capCupPort.port :=
  ⟨inferInstanceAs (Finite Unit), Coloring.capCup_fits rfl rfl rfl⟩

namespace DotEvaluation

variable {F : Skein.TangleOperad} (R : DotEvaluation F) (i : Skein.TangleOperad.Color h M)

def capCupLabel (h : PhaseMode) : (capCupPort.category F h).Dotted Unit :=
  R.label h capCupPort markedCapCupDiagram markedCapCupDiagram_fits

abbrev capCupLabels (h : PhaseMode) (I : Type) :
    DottedInputs F h (capCupPorts I) (fun _ => Unit) :=
  fun _ => R.capCupLabel h

abbrev capCupValues (d : I → Chart M.inside.orientation) (w : Frame (Inner M)) :=
  R.substitutionValues i d w (R.capCupLabels h I)

abbrev pinnedCapCup (d : I → Chart M.inside.orientation) (w : Frame (Inner M)) (j : I) :=
  R.pinned i d w (R.capCupLabels h I) ⟨j, ()⟩

lemma wiggle_regroup (cl : i.background.Closed)
    {c : I → Chart M.inside.orientation} {v : Frame (Inner M)} (g : ChartEquivalence d w c v) :
    R.Regroup i d w (R.capCupLabels h I) c v (R.capCupLabels h I) id := by
  induction g with
  | germ _ _ e => exact R.regroup_patch i e (fun _ _ => rfl)
  | symm _ ih => exact ⟨ih.1.symm,fun u => (ih.2 u).symm⟩
  | trans _ _ ih ik => exact ⟨ih.1.trans ik.1,fun u => (ih.2 u).trans (ik.2 u)⟩

  | chartFamily r =>
    refine R.regroup i _ bijective_id ?_ ?_
    · intro g hg
      obtain ⟨p, f, t, rfl⟩ := exists_exterior_family cl r 0 hg
      exact ⟨p 1, t 1, R.diagramSystem.path_dotted _ _ _ f _⟩
    · intro g hg
      obtain ⟨p, f, t, rfl⟩ := exists_exterior_family cl r 1 hg
      exact ⟨p 0, t 0, R.diagramSystem.path_dotted _ _ _ f _⟩

lemma capCupValues_empty (cl : ¬ i.background.Closed) (d : I → Chart M.inside.orientation)
    (w : Frame (Inner M)) :
    R.capCupValues i d w = ∅ :=
  eq_empty_iff_forall_notMem.mpr (fun _ e => cl e.1)

lemma capCupValues_eq_of_chartEquivalence
    {c : I → Chart M.inside.orientation} {v : Frame (Inner M)} (g : ChartEquivalence d w c v) :
    R.capCupValues i d w = R.capCupValues i c v := by
  by_cases cl : i.background.Closed
  · exact (R.wiggle_regroup i cl g).1
  · rw [R.capCupValues_empty i cl, R.capCupValues_empty i cl]

end DotEvaluation
end Annulus.MixedDiagrams.LocalEvaluation

end

end OAI.Geometry.ExoticSphere
