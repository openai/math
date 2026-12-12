import OAI.Geometry.Skein.Projection.CrossingDiagram

/-!
Describe the possible boundary colors of each elementary strip in terms of its resolution.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E : D.Realization} {A B : OrientedBoundary}
variable {b : Projection.Resolution} {f : StrandColoring} {l r c : ℝ} {s : Step A B}

/-- Values immediately before and after a step center are endpoint values. -/
lemma locally_constant_colors (u : SingularFiber E.curve l c r A B)
    (p : E.CompatibleColoring l r b f) :
 (∀ᶠ t in 𝓝[<] c, (∃v, OrderedFiber E.curve t A v) ∧ E.colorsAt f t A = E.colorsAt f l A) ∧
 (∀ᶠ t in 𝓝[>] c, (∃v, OrderedFiber E.curve t B v) ∧ E.colorsAt f t B = E.colorsAt f r B) := by
  have g {A d} (v : StrandGraphs E.curve d c A) (w : uIcc d c ⊆ Icc l r)
      {x}(m : x ∈ uIcc d c)(z : x ≠ c) :
      (∃k, OrderedFiber E.curve x A k) ∧ E.colorsAt f x A = E.colorsAt f d A := by
    let t := Icc (min x d) (max x d)
    have a : uIcc x d ⊆ uIcc d c := uIcc_subset_uIcc m left_mem_uIcc
    have n {y}(q : y ∈ uIcc x d) : OrderedFiber E.curve y A (v.graph y) :=
       v.sorted _ (a q) (by rintro rfl;rw [mem_uIcc] at q m;have := v.ne; grind)
    refine ⟨⟨_, n left_mem_uIcc⟩, ?_⟩
    unfold colorsAt fiberColors
    rw [(n left_mem_uIcc).orderedPoint_eq, (n right_mem_uIcc).orderedPoint_eq]
    funext i
    have c : ContinuousOn ((f∘E.fromCurve)∘v.param i) (uIcc x d) := by
      rw [Function.comp_assoc]
      refine p.cont.comp (E.continuousOn_fromCurve.comp
          ((continuousOn_id.prodMk (v.continuousOn _)).mono a)
          (fun _ h => (n h).mem i)) ?_
      intro t h
      refine ⟨E.mem_offCrossings ⟨_, _, n h⟩ ((n h).mem i), ?_⟩
      simp only [mem_preimage, Function.comp_apply, mem_ofPred_eq, StrandGraphs.param]
      rw [show E.toCurve _ = _ from E.invOn.2 ((n h).mem i)]
      exact w (a h)
    exact (isPreconnected_Icc.constant c left_mem_uIcc right_mem_uIcc)
  constructor
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds u.lower)] with t a
      d
    exact g u.left (by rw [uIcc_of_lt u.lower]; exact Icc_subset_Icc_right u.upper.le)
        (mem_uIcc.mpr (.inl ⟨d.le, a.le⟩)) a.ne
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds u.upper)] with t a d
  exact g u.right (by rw [uIcc_comm, uIcc_of_lt u.upper];exact Icc_subset_Icc_left u.lower.le)
        (mem_uIcc.mpr (.inr ⟨a.le, d.le⟩)) a.ne'

def StepCorrespondence (l c r : ℝ) (s : Step A B) : StateLabeling s.basedComplex PointPair Space :=
 fun i b f => E.CompatibleColoring l r b f ∧ E.ResolutionAt b c =
   Projection.crossingResolution s i ∧
    E.colorsAt f l A = sourceColors i.2 ∧ E.colorsAt f r B = targetColors i.2

lemma encodes_step {i : (singletonWord s).State} (o : SingularFiber E.curve l c r A B)
   (p : E.StepCorrespondence l c r s (firstState i) b f) : E.Encodes l r
     (singletonWord s) i b f := by
   obtain ⟨m, n⟩ := locally_constant_colors o p.1
   have w : rightColors i = rightColors (firstState i) := ((colors_comp _).2.trans
       (Lee.Tangle.identity_state_colors (secondState i)).symm).trans (middle_eq _).symm
   refine ⟨p.1, p.2.2.1.trans (congrArg (colorVector _) (colors_comp i).1.symm),
   p.2.2.2.trans (congrArg (colorVector _) w.symm),
   [(c,⟨_,_,_,_⟩)],rfl,by simp,?_,?_⟩
   · intro x; simp; exact ⟨by rintro rfl; exact ⟨⟨o.lower, o.upper⟩, o.singular⟩, fun j => o.unique_singular (Ioo_subset_Icc_self j.1) j.2⟩
   intro d h; obtain rfl := List.mem_singleton.mp h
   exact ⟨p.2.1, m.mono (fun _ y => ⟨y.1, y.2.trans p.2.2.1⟩),
               n.mono (fun _ y => ⟨y.1, y.2.trans p.2.2.2⟩)⟩

open Lee

lemma correspondence_of_step (o : SingularFiber E.curve l c r A B) (n : RealizesStep s o)
   (q : ∀b f, E.CompatibleColoring l r b f→ ∃i, E.StepCorrespondence l c r s i b f)
   (w : ∀i, ∃b f, E.StepCorrespondence l c r s i b f)
   (p : CubePresentation (E.strip l r) (X := s.basedComplex) (E.StepCorrespondence l c r s))
   (t : (E.strip l r).strict) :
   E.StateCorrespondence l r (singletonWord s) := by
   let g : StateEquiv (singletonWord s).basedComplex s.basedComplex := StateEquiv.rightUnitor _
   have sh : g.PreservesVertices :=
     ⟨fun i j => Tangle.gradedRightUnitor.vertexEquiv.apply_eq_iff_eq.symm, fun i => by
     simpa using! And.intro (Tangle.gradedRightUnitor (M := s.basedComplex.complex)|>.degree i.1) (Tangle.gradedRightUnitor (M := s.basedComplex.complex)|>.quantumDegree i.1)⟩
   refine ⟨(ElementaryStrip.box o n).reads, ?_, fun i => ?_, StateEquiv.push (t := g.symm)
            (by
               constructor
               · intro i j
                 change _ ↔ (g.equiv.symm i).1 = (g.equiv.symm j).1
                 rw [sh.1, g.equiv.apply_symm_apply, g.equiv.apply_symm_apply]
               intro i
               have x := sh.2 (g.equiv.symm i)
               rw [g.equiv.apply_symm_apply] at x
               exact ⟨x.1.symm, x.2.symm⟩)
            p ?_, t⟩
   · intro b f h; obtain ⟨i, y⟩ := q _ _ h
     exact ⟨g.equiv.symm i, encodes_step o (show E.StepCorrespondence l c r s
           (g.equiv (g.equiv.symm i)) b f from (g.equiv.apply_symm_apply i).symm ▸ y)⟩
   · obtain ⟨b, f, j⟩ := w (firstState i)
     exact ⟨b, f, encodes_step o j⟩
   intro i b f h
   obtain ⟨j, d⟩ := q _ _ h.compatibleColoring
   have k := encodes_step o (i := g.equiv.symm j) (by rw [show firstState (g.equiv.symm j) = j from g.equiv.apply_symm_apply _];exact d)
   cases show i = j from g.equiv.symm.injective (Encodes.eq E h k)
   exact d

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

open Lee
namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {A B : OrientedBoundary}
variable {b : Projection.Resolution} {f : StrandColoring} {l r c : ℝ} {s : Step A B}

def EndsMatch (E : D.Realization) (l r : ℝ) (m : BasedComplex A.basedBoundary B.basedBoundary) :
  StateLabeling m PointPair Space := fun i b f =>
   E.CompatibleColoring l r b f ∧ E.colorsAt f l A = sourceColors i.2 ∧ E.colorsAt f r B =
     targetColors i.2

variable {E : D.Realization}

private lemma fold {m : BasedComplex A.basedBoundary B.basedBoundary}
    (x : (E.strip l r).crossings=∅)
    {p : Orientations A.n→Orientations B.n→Prop}
    (d : ColorCorrespondence E.curve l r A B p)
    (u : ∀a b, p a b ↔ ∃i : State m.complex, sourceColors i.2 = a ∧ targetColors i.2 = b)
    (e : ∀i j : State m.complex, leftColors i = leftColors j → rightColors i = rightColors j → i =
        j)
    (y : ∀i j : State m.complex, i.1 = j.1 ∧ m.complex.gradedSum.h i.1 = 0 ∧
        m.complex.gradedSum.q i.1 = 0 ∧ m.complex.d i j = 0)
    (r1 : ∃v, OrderedFiber E.curve l A v)
    (r2 : ∃v, OrderedFiber E.curve r B v)
    (z : l < r) :
    (∀b f, E.CompatibleColoring l r b f→ ∃i, E.EndsMatch l r m i b f)
     ∧ (∀i, ∃b f, E.EndsMatch l r m i b f)
     ∧ CubePresentation (E.strip l r) (E.EndsMatch l r m) ∧ (E.strip l r).strict := by
  have lift : MapsTo E.fromCurve (E.curve.band l r) (E.strip l r).visibleArcs := by
     intro v h
     refine ⟨⟨E.mapsTo_support h.1, fun w => ?_⟩, ?_⟩
     · rcases w with (⟨a,w,k⟩|⟨a,w,k⟩)
       · have := (E.mem_strip_crossings (l := l) (r := r)).mpr ⟨w, by rw [k, E.invOn.2 h.1]; exact uIcc_of_lt z ▸ h.2⟩
         simp [x] at this
       have := (E.mem_strip_crossings (l := l) (r := r)).mpr ⟨w, by rw [(E.crossing_iff.mp w).2.2.1, k, E.invOn.2 h.1]; exact uIcc_of_lt z ▸ h.2⟩
       simp [x] at this
     simp only [mem_preimage, mem_ofPred_eq, E.invOn.2 h.1]; exact uIcc_of_lt z ▸ h.2
  have h : MapsTo E.toCurve (E.strip l r).visibleArcs (E.curve.band l r) :=
    fun _ i => ⟨E.mapsTo_curve i.1.1, uIcc_of_lt z ▸ i.2⟩
  have q {b f} (g : E.CompatibleColoring l r b f) :
      ContinuousOn (f∘E.fromCurve) (E.curve.band l r) :=
     g.cont.comp (E.continuousOn_fromCurve.mono inter_subset_left) lift
  refine ⟨fun b f g => ?_, fun i => ?_, ?_, by simp [CrossingOrder.strict, x]⟩
  · obtain ⟨i, j, k⟩ := (u ..).mp (d.color_relation (q g))
    exact ⟨_, g, j.symm, k.symm⟩
  · obtain ⟨f, o, j, n⟩ := d.exists_coloring ((u ..).mpr ⟨i, rfl, rfl⟩)
    refine ⟨fun _ => false, f∘E.toCurve, ⟨o.comp (E.continuousOn_toCurve.mono (fun _ k => k.1.1))
          h, by simp [x]⟩, ?_, ?_⟩
    · unfold colorsAt; rw [←j]; unfold fiberColors; obtain ⟨_, j⟩ := r1; rw[j.orderedPoint_eq]
      exact funext fun a => congrArg f (E.invOn.2 (j.mem a))
    unfold colorsAt; rw [←n]; unfold fiberColors; obtain ⟨_, j⟩ := r2; rw[j.orderedPoint_eq]
    exact funext fun a => congrArg f (E.invOn.2 (j.mem a))
  constructor
  · intros i b f j c g _ _; rw [(y i j).1, x];simp
  · intro i b f j c g v w _
    constructor
    · rintro rfl
      have p := d.unique_coloring (q v.1) (q w.1) (v.2.1.trans w.2.1.symm)
        (v.2.2.trans w.2.2.symm)
      intro k t; rw[←E.invOn.1 t.1.1]; exact p (h t)
    exact fun t => e _ _
     ((colorVector _).injective (v.2.1.symm.trans ((E.colorsAt_agree r1 (left_mem_Icc.mpr z.le) t).trans w.2.1)))
     ((colorVector _).injective (v.2.2.symm.trans ((E.colorsAt_agree r2 (right_mem_Icc.mpr z.le) t).trans w.2.2)))
  · intros i b f t; simp [(y i i).2.1, (y i i).2.2.1, CrossingOrder.homologicalDegree, CrossingOrder.quantumDegree, x]
  · intros i b f j c g _ _ t; exact False.elim (t (y _ _).2.2.2)
  · intros i b f j c g t _ _ _ r; exact False.elim (by have := r.1; simp [x] at this)
  simp [CrossingOrder.base, x]

lemma correspondence_nil (w : RegularStrip E.curve l r A) : E.StateCorrespondence l r (.nil A) := by
 let e : Word A A := .nil A
 have x : (E.strip l r).crossings=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun j k =>
   E.regular_ne_crossing ⟨_, _, w.sorted_on_Icc (E.mem_strip_crossings.mp k).2⟩ (E.mem_strip_crossings.mp k).1 rfl
 have h := fold (m := e.basedComplex) x w.colorCorrespondence
   (by intro a b
       refine ⟨fun h => ?_, ?_⟩
       · obtain ⟨⟨t, m, n⟩⟩ := counts_pos_iff.mp (by rw[counts_identity, Matrix.one_apply];simp [h] : 0 < counts (identityResolution _) a b)
         exact ⟨⟨(), t⟩, m, n⟩
       rintro ⟨i, m, n⟩
       exact m.symm.trans ((congrArg (colorVector _) (Tangle.identity_state_colors i)).trans n))
   (fun i j t _ => Tangle.identity_state_eq_iff.mpr t)
   (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)
   ⟨_, w.sorted_on_Icc (left_mem_Icc.mpr w.lt.le)⟩ ⟨_, w.sorted_right⟩ w.lt
 have g (i : e.State)b f (a : E.EndsMatch l r e.basedComplex i b f) : E.Encodes l r e i b f :=
   ⟨a.1, a.2.1, a.2.2,[], rfl, List.Pairwise.nil,
       by simp; exact fun _ m n=>⟨_,_,w.sorted_on_Icc ⟨le_of_lt m,le_of_lt n⟩⟩,by simp⟩
 refine ⟨(ElementaryStrip.regularStrip w).reads, fun p => (h.1 _ _ p).imp fun i => g i _ _, fun i =>
       (h.2.1 i).imp fun b => Exists.imp (fun f => g i b f), ?_, h.2.2.2⟩
 exact StateEquiv.push (t := .refl _) ⟨fun _ _ => Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩ h.2.2.1
     (fun _ _ _ p => ⟨p.compatibleColoring, p.left_eq, p.right_eq⟩)

def crossingFree {A B : OrientedBoundary} : Step A B→Prop
 | .cross ..=>False
 | _=>True

open Lee.Complexes.ChainComplex
open Lee.Diagram

lemma correspondence_of_crossingFree (o : SingularFiber E.curve l c r A B) (w : RealizesStep s o)
    (h : crossingFree s)
   (x : (E.strip l r).crossings=∅) :
   E.StateCorrespondence l r (singletonWord s) := by
  have judge b : E.ResolutionAt b c = none := by
    rw[ResolutionAt, dite_eq_right]; rintro ⟨i, a, j⟩
    have := (E.mem_strip_crossings (l := l) (r := r)).mpr ⟨a, by rw [j]; exact ⟨o.lower.le, o.upper.le⟩⟩
    simp [x] at this
  have free : E.StepCorrespondence l c r s = E.EndsMatch l r s.basedComplex := by
     funext i b f; unfold StepCorrespondence EndsMatch; rw [judge,
        and_iff_right (show none=Projection.crossingResolution s i by cases s<;>first|rfl|contradiction)]
  suffices y : ∀a b, stepColors s a b ↔
       ∃i : State s.basedComplex.complex, sourceColors i.2 = a ∧ targetColors i.2 = b by
    have e := (ElementaryStrip.box o w).ends
    have p := fold (m := s.basedComplex) x (RealizesStep.colorCorrespondence w) y
      (fun i j u v=>state_eq _ i j u v (by cases s<;>first|rfl|contradiction))
      (by cases s <;> first | exact fun i j=>⟨rfl,rfl,rfl,rfl⟩ | contradiction)
      e.2.1 e.2.2 e.1
    apply correspondence_of_step o w _ _ _ p.2.2.2 <;> rw [free]
    exacts [p.1, p.2.1, p.2.2.1]
  intro a b
  rw [← show (∃j : s.basedComplex.complex.gradedSum.Vertex, 0 < counts (m := A.n) (n := B.n)
        (s.basedComplex.complex.gradedSum.resolution j) a b) ↔
       (∃i : State s.basedComplex.complex, sourceColors i.2 = a ∧ targetColors i.2 = b) from
     ⟨fun ⟨j, x⟩ => let ⟨v⟩ := counts_pos_iff.mp x; ⟨⟨_, v.val⟩, v.prop⟩, fun ⟨i, y⟩ => ⟨_, counts_pos_iff.mpr ⟨_, y⟩⟩⟩]
  cases s
  · change FoldColors _ _ _ ↔ (∃_ : Unit, 0 < counts (cupResolution _) _ _)
    simp only [counts_cup, cupMatrix_apply, exists_extension_iff];split <;>simp[FoldColors, and_comm] <;>tauto
  · change FoldColors _ _ _ ↔ (∃_ : Unit, 0 < counts (capResolution _) _ _)
    simp only [counts_cap, capMatrix, Matrix.transpose_apply, cupMatrix_apply, exists_extension_iff];split <;>simp[FoldColors, and_comm] <;>tauto
  contradiction

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

open Lee Lee.Diagram.Position Lee.Diagram.CrossingStates
namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {n : ℕ}
variable {l r c : ℝ} {i : Position n} {e : Bool}
  {x y : Orientations (n+2)} {j : PointPair} {h : y = x∘Permutation.swap i}
variable {E : D.Realization}

def allows (i : Position n) (e q : Bool) (a b : Orientations (n+2)) :=
   a∘skipPair i = b∘skipPair i ∧
    (if e = q then a (top i) = b (top i) ∧ a (bot i) = b (bot i)
     else a (top i) = a (bot i) ∧ b (top i) = b (bot i))

lemma allowed {a b} {q} :
    allows i e q a b ↔ 0 < counts (Diagram.crossingResolution i e q) a b := by
 rw [allows, Diagram.crossingResolution]
 split
 · rw [counts_identity, Matrix.one_apply]
   split
   · subst b;simp
   simp;intro h k n; rename_i y
   exact y (funext fun j => (cover i j).elim (fun w => w ▸ k) fun r => r.elim
     (fun w => w ▸ n) (fun ⟨j, x⟩ => x ▸ congrFun h j))
 rw [counts_turnback, turnbackMatrix_pos_iff]
 tauto

structure SingleCrossing
  (E : D.Realization) (l c r : ℝ) {n} (i : Position n) (e : Bool) (x y : Orientations (n+2))
  (j : PointPair) : Prop where
 crossings_eq : (E.strip l r).crossings = {j}
 x_eq : (E.toCurve j.1).1 = c
 sign_eq : D.crossingSign j = isolatedResolution i e x
 compatible {b f} : E.CompatibleColoring l r b f→
    allows i e (b j) (E.colorsAt f l ⟨_, x⟩) (E.colorsAt f r ⟨_, y⟩)
 exists_coloring (b) {a d} : allows i e (b j) a d →
    ∃f, E.CompatibleColoring l r b f ∧ E.colorsAt f l ⟨_, x⟩ = a ∧ E.colorsAt f r ⟨_, y⟩ = d
 unique_coloring {b f g q} : E.CompatibleColoring l r b f→ E.CompatibleColoring l r q g→
   E.colorsAt f l ⟨_, x⟩ = E.colorsAt g l ⟨_, x⟩ →
   E.colorsAt f r ⟨_, y⟩ = E.colorsAt g r ⟨_, y⟩ →
    EqOn f g (E.strip l r).visibleArcs ∧
    (b j ≠ q j → D.branchColor f j.1 true = E.colorsAt f l ⟨_, x⟩ (top i))

namespace SingleCrossing
variable (d : E.SingleCrossing l c r i e x y j)
include d
variable (o : SingularFiber E.curve l c r ⟨_, x⟩ ⟨_, y⟩)
include o
lemma resolutionAt b : E.ResolutionAt b c = some (b j) := by
 unfold ResolutionAt
 split
 · rename_i p
   have h : p.choose ∈ (E.strip l r).crossings := E.mem_strip_crossings.mpr
    ⟨p.choose_spec.1, (p.choose_spec.2).symm ▸ ⟨o.lower.le, o.upper.le⟩⟩
   rw [d.crossings_eq] at h
   rw [Finset.mem_singleton.mp h]
 rename_i t;exact False.elim (t ⟨j,(E.mem_strip_crossings.mp (by simp [d.crossings_eq]
      : j ∈ (E.strip l r).crossings)).1, d.x_eq⟩)

lemma closes (a : RealizesStep (Step.cross i e x y h) o) :
    E.StateCorrespondence l r (singletonWord (Step.cross i e x y h)) := by
 let X := Step.cross i e x y h
 let P := shiftedCrossing i e (crossingShift i e x)
 have pay {b f} {k : State P} (p : E.StepCorrespondence l c r X k b f) :
    b j = k.1 := Option.some.inj ((d.resolutionAt o b).symm.trans p.2.1)
 apply correspondence_of_step o a
 · intro b f k; obtain ⟨⟨p, q, t⟩⟩ := counts_pos_iff.mp (allowed.mp (d.compatible k))
   exact ⟨⟨_, p⟩, k, d.resolutionAt o _, q.symm, t.symm⟩
 · intro k; obtain ⟨f, p, q, t⟩ := d.exists_coloring (fun _ => k.1)
      (allowed.mpr (counts_pos_of_state k.2))
   exact ⟨_, _, p, d.resolutionAt o _, q, t⟩
 · have k : RegularFiber E.curve l := ⟨_, (ElementaryStrip.box o a).ends.2.1⟩
   have same {b f m q g n}
     (p : E.StepCorrespondence l c r X m b f)
     (r' : E.StepCorrespondence l c r X n q g)
      (t : EqOn f g (E.strip l r).visibleArcs) :
       sourceColors m.2 = sourceColors n.2 ∧ targetColors m.2 = targetColors n.2 :=
       ⟨p.2.2.1.symm.trans ((E.colorsAt_agree (ElementaryStrip.box o a).ends.2.1
        (left_mem_Icc.mpr (ElementaryStrip.box o a).ends.1.le) t).trans r'.2.2.1),
       p.2.2.2.symm.trans ((E.colorsAt_agree (ElementaryStrip.box o a).ends.2.2
        (right_mem_Icc.mpr (ElementaryStrip.box o a).ends.1.le) t).trans r'.2.2.2)⟩
   let d₀ := E.strip l r
   have h : (E.strip l r).shift j = crossingShift i e x :=
     congrArg (fun g => if g then (1 : ℤ) else 0) d.sign_eq
   constructor
   · intro m b f n q g p r'
     simp [d.crossings_eq]
     rw [←pay p, ←pay r']
     rfl
   · intro m b f n q g p r' y
     constructor
     · rintro rfl
       exact (d.unique_coloring p.1 r'.1 (p.2.2.1.trans r'.2.2.1.symm)
         (p.2.2.2.trans r'.2.2.2.symm)).1
     intro t
     obtain ⟨u, v⟩ := same p r' t
     exact state_eq X _ _ ((colorVector _).injective u) ((colorVector _).injective v)
       (congrArg some y)
   · intro m b f p
     change homologicalShift (crossingShift i e x) m.1 = _ ∧ quantumShift
       (crossingShift i e x) m.1 = _
     rw [CrossingOrder.homologicalDegree, CrossingOrder.quantumDegree, d.crossings_eq, Finset.sum_singleton, Finset.sum_singleton, CrossingOrder.localDegree, h, pay p];simp
   · intro m b f n q g p r' y
     obtain ⟨u, v, s⟩ := (Diagram.differential_ne_zero_iff i e _ _ _).mp y
     have t : sourceColors m.2 = sourceColors n.2 ∧ targetColors m.2 = targetColors n.2 :=
       (aligned_iff ..).mp s
     exact ⟨(d.unique_coloring p.1 r'.1 (p.2.2.1.trans (t.1.trans r'.2.2.1.symm))
         (p.2.2.2.trans (t.2.trans r'.2.2.2.symm))).1, j,
       by simp[d.crossings_eq],(pay p).trans u,(pay r').trans v,by simp[d.crossings_eq]⟩
   · intro m b f n q g t p r' w z
     cases show t = j from Finset.mem_singleton.mp (d.crossings_eq ▸ z.1)
     have u := same p r' w
     have v : Complexes.Matching.SameEnds m.2 n.2 := (aligned_iff ..).mpr u
     change (crossingDifferential i e _ n m) = Complexes.χ _*leeRoot (D.branchColor f j.1 true)
     erw [CrossingOrder.prefixDegree, d.crossings_eq, Finset.sum_singleton,
         ite_eq_right (lt_irrefl _), Complexes.χ_zero, one_mul]
     erw[crossingDifferential, Matrix.of_apply,
         ite_eq_left (show _ ∧ _ from ⟨(pay p).symm.trans z.2.1, (pay r').symm.trans z.2.2.1⟩), saddleMatrix_apply,
         ite_eq_left v,
         (d.unique_coloring p.1 r'.1 (p.2.2.1.trans (u.1.trans r'.2.2.1.symm))
          (p.2.2.2.trans (u.2.trans r'.2.2.2.symm))).2 (by simp [z.2.1,z.2.2.1]),
         p.2.2.1]
   intro b f t j s
   cases Finset.mem_singleton.mp (d.crossings_eq ▸ s)
   rw[CrossingOrder.localDegree, h, pay t]
   exact X.orientationData.degree_baseState
 simp [CrossingOrder.strict, d.crossings_eq]

end SingleCrossing
end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E : D.Realization}
variable {l r c d : ℝ} {n : ℕ}

def StrandColorExtension (E : D.Realization) {d c : ℝ} {A : OrientedBoundary}
    (f : StrandGraphs E.curve d c A) (g : StrandColoring) (b : Orientations A.n) :
    Prop :=
   ∃z, ContinuousOn z f.support ∧ fiberColors E.curve d A z = b ∧
     EqOn g (z∘E.toCurve) (D.offCrossings∩ E.toCurve ⁻¹' f.support)

variable {A : OrientedBoundary} {f : StrandGraphs E.curve d c A}

lemma StrandColorExtension.color {g b} (h : E.StrandColorExtension f g b) (i x) (m : x ∈ uIcc d c)
   (p : E.fromCurve (f.param i x) ∈ D.offCrossings) :
   g (E.fromCurve (f.param i x)) = b i := by
 obtain ⟨z, z1, z2, z3⟩ := h
 have w := mem_image_of_mem (f.param i) m
 have k : (f.param i x) ∈ E.curve.support :=
   if e : x = c then e.symm ▸ f.limit_mem i else (f.sorted _ m e).mem _
 rw [z3
     ⟨p, by simpa only [mem_preimage, E.invOn.2 k, StrandGraphs.support] using (mem_iUnion.mpr ⟨i, w⟩ : f.param i x ∈ f.support)⟩,
     Function.comp_apply, E.invOn.2 k]
 exact (f.constantOn_strand z1 i w).trans (congrFun z2 i)

lemma StrandColorExtension.colorsAt_eq {g b} (h : E.StrandColorExtension f g b) :
    E.colorsAt g d A = b := by
 have s := f.sorted _ left_mem_uIcc f.ne
 funext i
 unfold colorsAt fiberColors
 rw [s.orderedPoint_eq]
 exact h.color _ _ left_mem_uIcc (E.mem_offCrossings ⟨_, _, s⟩ (s.mem i))

lemma extends_colors (g) (v : ContinuousOn g (D.offCrossings∩ E.toCurve ⁻¹' f.support))
    (u : Function.Injective (f.graph c)) : E.StrandColorExtension f g (E.colorsAt g d A) := by
 obtain ⟨_, i⟩ := extend_finite_colors (f.graph c) (E.colorsAt g d A) fun _ _ h => congrArg _ (u h)
 obtain ⟨z, q, t, _⟩ := f.from_singularFiber _ i
 refine ⟨z, q, t, ?_⟩
 rintro y ⟨p, x⟩
 obtain ⟨j, r, n, m⟩ := mem_iUnion.mp x
 have z1 : uIcc d r ⊆ uIcc d c := uIcc_subset_uIcc left_mem_uIcc n
 have v1 : ContinuousOn (f.param j) (uIcc d r) :=
    continuousOn_id.prodMk ((f.continuousOn _).mono z1)
 have hit : MapsTo (f.param j) (uIcc d r) E.curve.support :=
   fun x h => if e : x = c then e.symm ▸ f.limit_mem j else
    (f.sorted _ (z1 h) e).mem _
 have hit2 :
     MapsTo (E.fromCurve∘f.param j) (uIcc d r) (D.offCrossings∩E.toCurve ⁻¹' f.support) := by
    intro h k
    refine ⟨?_, ?_⟩
    · by_cases e : h = c
      · subst h; cases show r = c by
         rcases mem_uIcc.mp n with x|x <;> rcases mem_uIcc.mp k with y|y<;>apply le_antisymm<;> grind
        simp only [Function.comp_apply, m, E.invOn.1 p.1];exact p
      exact E.mem_offCrossings ⟨_, _, (f.sorted _ (z1 k) e)⟩ ((f.sorted _ (z1 k) e).mem j)
    simpa only [mem_preimage, Function.comp_apply, E.invOn.2 (hit k), StrandGraphs.support]
        using (mem_iUnion.mpr ⟨j, mem_image_of_mem _ (z1 k)⟩ : f.param j h ∈ f.support)
 have z3 :=
   (isPreconnected_Icc.image _ (v.comp (E.continuousOn_fromCurve.comp v1 hit) hit2)).subsingleton
 have z4 := z3 (mem_image_of_mem _ right_mem_uIcc) (mem_image_of_mem _ left_mem_uIcc)
 simp only [Function.comp_apply, m, E.invOn.1 p.1] at z4
 rw [Function.comp_apply, f.constantOn_strand q j ⟨r, n, m⟩]
 change _ = fiberColors ..
 rw [t, colorsAt, fiberColors, (f.sorted _ left_mem_uIcc f.ne).orderedPoint_eq]
 exact z4

lemma exists_shared_coloring {B : OrientedBoundary} (f : SingularFiber E.curve l c r A B)
    {s : Step A B}
 (o : RealizesStep s f) (p : Orientations A.n) (q : Orientations B.n)
 (u : Function.Injective (f.left.graph c))(v : Function.Injective (f.right.graph c))
 (tie : ∀i j, f.left.graph c i = f.right.graph c j →
    E.fromCurve (c, f.left.graph c i) ∈ D.offCrossings → p i = q j) :
 ∃g, ContinuousOn g (E.strip l r).visibleArcs ∧ E.StrandColorExtension f.left g p ∧
   E.StrandColorExtension f.right g q := by
 obtain ⟨x, h⟩ := extend_finite_colors _ p (fun _ _ n => congrArg _ (u n))
 obtain ⟨y, k⟩ := extend_finite_colors _ q (fun _ _ n => congrArg _ (v n))
 obtain ⟨z, a, b, _⟩ := f.left.from_singularFiber _ h
 obtain ⟨w, d, e, _⟩ := f.right.from_singularFiber _ k
 have i : EqOn z w ((f.left.support∩f.right.support)∩ E.fromCurve ⁻¹' D.offCrossings) := by
   rintro ⟨r, x⟩ ⟨⟨m, n⟩, s⟩
   obtain ⟨i, r, t, g⟩ := mem_iUnion.mp m;cases g
   obtain ⟨j, y, h, g⟩ := mem_iUnion.mp n;cases congrArg Prod.fst g
   cases show r = c from le_antisymm
      ((uIcc_of_lt f.lower ▸ t : r ∈ Icc l c).2) ((uIcc_of_gt f.upper ▸ h).1)

   exact (f.left.end_value a _).trans ((congrFun b _).trans
       ((tie i j (congrArg Prod.snd g).symm s).trans
       ((congrFun e _).symm.trans (f.right.constantOn_strand d j ⟨_, h, g⟩).symm)))
 let L := f.left.support; let R := f.right.support; let H := E.fromCurve ⁻¹' D.offCrossings
 let t : Space→Bool := L.piecewise z w
 have h₁ : EqOn t z (L∩H) := fun _ m => ite_eq_left m.1
 have h₂ : EqOn t w (R∩H) := fun y m => by
    by_cases h : y ∈ L
    · exact (h₁ ⟨h, m.2⟩).trans (i ⟨⟨h, m.1⟩, m.2⟩)
    exact ite_eq_right h
 refine ⟨t∘E.toCurve, ?_,
    ⟨z, a, b, fun _ m => h₁ ⟨m.2, show E.fromCurve _ ∈ D.offCrossings by rw [E.invOn.1 m.1.1];exact m.1⟩⟩,
    ⟨w,d,e,fun _ m=>h₂ ⟨m.2,show E.fromCurve _∈D.offCrossings by rw [E.invOn.1 m.1.1];exact m.1⟩⟩⟩
 have l' : ContinuousOn t (L∩H) := (a.mono inter_subset_left).congr h₁
 have r' : ContinuousOn t (R∩H) := (d.mono inter_subset_left).congr h₂
 apply ContinuousOn.comp _ (E.continuousOn_toCurve.mono (fun _ v => v.1.1))
  (t := (L∩H)∪(R∩H))
 · intro x p
   rw [←union_inter_distrib_right]
   exact ⟨realizesStep_surface o ▸ (show E.toCurve x ∈ E.curve.band _ _ from ⟨E.mapsTo_curve p.1.1,
           uIcc_of_lt (f.lower.trans f.upper) ▸ p.2⟩),
    show E.fromCurve _ ∈D.offCrossings by rw [E.invOn.1 p.1.1]; exact p.1⟩
 have cut {S T : Set Space}(d : IsClosed T) {x : Space}(n : x ∉ T) : S∩H∈𝓝[S∩H∪T∩H] x := by
   filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (d.isOpen_compl.mem_nhds n)]
     with y u v
   exact u.resolve_right (fun p => v p.1)
 rintro x (m|m)
 · by_cases v : x ∈ R
   · exact (l' x m).union (r' x ⟨v, m.2⟩)
   exact (l' x m).mono_of_mem_nhdsWithin (cut f.right.compact_all.isClosed v)
 rw [union_comm]
 by_cases v : x ∈ L
 · exact (r' x m).union (l' x ⟨v, m.2⟩)
 exact (r' x m).mono_of_mem_nhdsWithin (cut f.left.compact_all.isClosed v)

lemma StrandColorExtension.same {p q b} (v : E.StrandColorExtension f p b)
    (u : E.StrandColorExtension f q b) :
    EqOn p q (D.offCrossings ∩ E.toCurve ⁻¹' f.support) := by
  obtain ⟨_, x, y, z⟩ := v; obtain ⟨_, i, j, k⟩ := u
  exact fun _ d => (z d).trans ((f.eqOn_of_colors_eq x i (y.trans j.symm) d.2).trans (k d).symm)

lemma StrandColorExtension.branchColor_eq {g b v w} (hab : (D.branchFilter v w).NeBot)
  (h : E.StrandColorExtension f g b) (i) (t : v ∈ D.support) (m : f.param i c = E.toCurve v)
  (y : E.curve.fiber c = range (f.graph c))
  (j : ∀ᶠu in D.branchFilter v w, (E.toCurve u).1 ∈ uIcc d c) :
  D.HasBranchColor g v w ∧ D.branchColor g v w = b i := by
 obtain ⟨z, p, q, k⟩ := h
 have n : E.toCurve v ∈ f.support := mem_iUnion.mpr ⟨i, _, right_mem_uIcc, m⟩
 have e : Tendsto (z∘E.toCurve) (D.branchFilter v w) (𝓝 (b i)) := by
   rw[←q, ←show z _ = fiberColors _ _ _ _ _ from f.constantOn_strand p i (show E.toCurve v ∈
         _ from ⟨_, right_mem_uIcc, m⟩)]
   apply (p _ n).tendsto.comp
   refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
   · exact ((E.continuousOn_toCurve _ t).mono (fun _ x => x.1.1)).tendsto
   rw [←f.support_eq_band y]
   filter_upwards [j, (self_mem_nhdsWithin : ∀ᶠu in D.branchFilter v w, _)] with x i h
   exact ⟨E.mapsTo_curve h.1.1, i⟩

 have u : ∀ᶠu in D.branchFilter v w, g u = b i := by
    filter_upwards [e.eventually (show ∀ᶠx in 𝓝 (b i), x = b i by simp [nhds_discrete]),
      (self_mem_nhdsWithin : ∀ᶠu in D.branchFilter v w, _), j] with x i t w
    exact (k ⟨t.1, f.support_eq_band y ▸ (show E.toCurve x ∈
            E.curve.band _ _ from ⟨E.mapsTo_curve t.1.1, w⟩)⟩).trans i
 suffices D.branchColor g v w = b i from ⟨u.mono fun _ i => i.trans this.symm, this⟩
 unfold CrossingDiagram.branchColor
 rw [eventually_congr (u.mono fun x h => (show (g x = true ↔ (fun _ : Space => b i =
         true) x) by simp [h]))]
 simp

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection
