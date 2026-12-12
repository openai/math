import OAI.Geometry.Skein.ReflectedComposition.GradedMorphisms

/-!
A reflected composable pair factors through a symmetric triple. Inserting a unit and contracting the
inner pair give compatible projections onto the two factors.
-/

namespace OAI.Geometry.Skein.ReflectedComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  CupDescent

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {m : Mode}
open MirrorComparison CylinderReparam CupCap

variable {P : Topology.Prism}

lemma wire_slice (x : SpacedBoundaries h Y) (i : Pos x) :
    slotMap (slice x i) i = some (0 : Fin 1) := by
  have : i ∈ live (slice x i) := by rw [live_slice]; exact rfl
  obtain ⟨k, w⟩ := this
  exact (Subsingleton.elim (α := Fin 1) k 0) ▸ w

def ends : Fin 2 → Fin 3 := couple 0 2

lemma ends_strict : StrictMono ends := by decide

namespace ComposablePair

variable (s : ComposablePair h Y P)

abbrev double : SpacedBoundaries h Y := (doubleFunctor _ _ _).obj s.both

abbrev outerPair := (singletonTest s.rightColor).src

abbrev tripleBoundary : Fin 3 → BoundaryPrism h (Y s.i) P
  | 0 => s.right.rev
  | 1 => .unit s.left.tgt
  | 2 => s.right

abbrev triple :=
  includeFiber.obj (Generation.line (fun i => boundaryColor Y s.i (s.tripleBoundary i)))

abbrev projectInner : s.triple ⟶ (singletonTest s.leftColor).tgt := slice s.triple (1 : Fin 3)

lemma projectOuter_color (i : Fin 2) :
    color s.triple (ReflectedComposition.ends i) = color s.outerPair i :=
  by fin_cases i <;> rfl

def projectOuter : s.triple ⟶ s.outerPair :=
  select (u := s.triple.fiber) (v := s.outerPair.fiber) ReflectedComposition.ends ends_strict
    s.projectOuter_color

lemma projectOuter_wire (i : Fin 3) (j : Fin 2) :
    slotMap s.projectOuter i = some j ↔ i = ReflectedComposition.ends j :=
  wire_select (u := s.triple.fiber) (v := s.outerPair.fiber) _ ends_strict s.projectOuter_color i j

lemma triple_cuts : Cuts s.projectInner s.projectOuter := by
  refine ⟨projects_slice _ _, projects_select
    (u := s.triple.fiber) (v := s.outerPair.fiber) _ ends_strict s.projectOuter_color, ?_⟩
  rw [projectInner, live_slice]
  change {i : Fin 3 | ∃ j : Fin 2, slotMap s.projectOuter i = some j} = _
  simp only [projectOuter_wire]
  ext i; change (∃ j, i = ReflectedComposition.ends j) ↔ i ≠ 1
  fin_cases i <;> decide

lemma projectOuter_emptyContext :
    s.projectOuter ≫ slice s.outerPair (0 : Fin 2) = slice s.triple (0 : Fin 3) := by
  apply projects_ext (proj_comp s.triple_cuts.snd (projects_slice _ _)) (projects_slice _ _)
  ext i; rw [slice_live, projectOuter_wire, live_slice]; rfl

lemma projectOuter_one :
    s.projectOuter ≫ slice s.outerPair (1 : Fin 2) = slice s.triple (2 : Fin 3) := by
  apply projects_ext (proj_comp s.triple_cuts.snd (projects_slice _ _)) (projects_slice _ _)
  ext i; rw [slice_live, projectOuter_wire, live_slice]; rfl

structure TripleLift {x : SpacedBoundaries h Y} (f : x ⟶ (singletonTest s.leftColor).tgt)
    (g : x ⟶ s.outerPair) where
  tripleMap : x ⟶ s.triple
  projectInner : tripleMap ≫ s.projectInner = f
  projectOuter : tripleMap ≫ s.projectOuter = g

namespace TripleLift
variable {s} {x : SpacedBoundaries h Y} {f : x ⟶ (singletonTest s.leftColor).tgt}
  {g : x ⟶ s.outerPair}
    (u : s.TripleLift f g)

lemma base : u.tripleMap.base = f.base :=
  congrArg (fun a : x ⟶ (singletonTest s.leftColor).tgt => a.base) u.projectInner

lemma zeroLog (hf : ZeroLog f) (hg : ZeroLog g) : ZeroLog u.tripleMap :=
  ZeroLog.detect_cuts s.triple_cuts (u.projectInner.symm ▸ hf) (u.projectOuter.symm ▸ hg)

lemma in_liftsInnerHom {i τ}
    (p : Passes f i (0 : Fin 1) τ) :
    Passes u.tripleMap i (1 : Fin 3) τ := by
  rw [← passes_post s.triple_cuts.fst _ (wire_slice _ _), u.projectInner]
  exact p

lemma on_projectOuter {i j τ}
    (p : Passes g i j τ) :
    Passes u.tripleMap i (ReflectedComposition.ends j) τ := by
  rw [← passes_post s.triple_cuts.snd _ ((s.projectOuter_wire ..).mpr rfl), u.projectOuter]
  exact p

end TripleLift

private def inputMaps {x : SpacedBoundaries h Y}
    (f : x ⟶ (singletonTest s.leftColor).tgt) (g : x ⟶ s.outerPair) :
    (j : Fin 3) → x ⟶ ReflectedComposition.singleton s.triple j
  | 0 => g ≫ slice s.outerPair (0 : Fin 2)
  | 1 => f
  | 2 => g ≫ slice s.outerPair (1 : Fin 2)

def tripleLift {x : SpacedBoundaries h Y}
    (f : x ⟶ (singletonTest s.leftColor).tgt) (g : x ⟶ s.outerPair) (b : g.base = f.base)
    (l : Before (live (g ≫ slice s.outerPair (0 : Fin 2))) (live f))
    (r : Before (live f) (live (g ≫ slice s.outerPair (1 : Fin 2)))) :
    s.TripleLift f g :=
  Classical.choice (by
    obtain ⟨k, hk, h⟩ := assemble (y := s.triple) f.base (s.inputMaps f g)
      (by intro i; change Fin 3 at i; fin_cases i; exact b; rfl; exact b)
      (by
        intro i j h
        change Fin 3 at i j
        fin_cases i <;> fin_cases j <;> try contradiction
        · exact l
        · exact before_slice g _ _ (show (0 : Fin 2) < 1 from by decide)
        · exact r)
    refine ⟨k, h (1 : Fin 3), slice_ext (hk.trans b.symm) ?_⟩
    intro j; rw [Category.assoc]; change Fin 2 at j
    fin_cases j
    · erw [projectOuter_emptyContext]; exact h (0 : Fin 3)
    · erw [projectOuter_one]; exact h (2 : Fin 3))

/-! ## Opening -/

private def no : Fin 0 → Fin 2 := Fin.elim0

private lemma no_strict : StrictMono no := fun i => Fin.elim0 i

def drop : s.outerPair ⟶ (singletonTest s.leftColor).base :=
  select (u := s.outerPair.fiber) (v := (singletonTest s.leftColor).base.fiber) no no_strict
    (fun i => Fin.elim0 i)

lemma drop_empty : live s.drop = ∅ :=
  Set.eq_empty_of_forall_notMem (fun _ ⟨i, _⟩ => Fin.elim0 i)

lemma drop_cuts : Cuts s.drop (𝟙 s.outerPair) :=
  ⟨projects_select (u := s.outerPair.fiber) (v := (singletonTest s.leftColor).base.fiber) no
      no_strict
    (fun i => Fin.elim0 i),proj_id _,by rw [drop_empty,live_id,Set.compl_empty]⟩

def openTripleLift : s.TripleLift (s.drop ≫ (singletonTest s.leftColor).pointMap) (𝟙 _) :=
  s.tripleLift _ _ rfl
    (by rw [(singletonTest s.leftColor).pointMap_active.live_comp, drop_empty]; exact fun _ _ _ => False.elim)
    (by rw [(singletonTest s.leftColor).pointMap_active.live_comp, drop_empty]; exact fun _ => False.elim)

abbrev insertUnit := s.openTripleLift.tripleMap

lemma zeroLog_insertUnit : ZeroLog s.insertUnit :=
  s.openTripleLift.zeroLog ((verticalPlain_proj s.drop_cuts.fst).zeroLog.comp (zeroLog_unitOp _))
    (verticalPlain_id _).zeroLog

lemma usesRect_insertUnit (i : Fin 2) :
    UsesRect s.insertUnit i (ReflectedComposition.ends i) (.refl ..) :=
  s.openTripleLift.on_projectOuter ((UsesRect.mem (𝟙 s.outerPair) i i (.refl ..)).mpr
      List.mem_cons_self)

lemma active_insertUnit : Active s.insertUnit :=
  fun i => ⟨_, (s.usesRect_insertUnit i).wire⟩

abbrev projectLeft : s.double ⟶ (singletonTest s.leftColor).src := (doubleFunctor _ _ _).map s.fst

abbrev projectRight : s.double ⟶ s.outerPair := (doubleFunctor _ _ _).map s.snd

lemma doubled_cuts : Cuts s.projectLeft s.projectRight :=
  (doubleFunctor_preservesSlots _ _ _).cuts s.cuts

def innerIndices : Fin 2 → Fin 4 := couple 1 2

def outerIndices : Fin 2 → Fin 4 := couple 0 3

private lemma doubleFunctor_wire {x y : SpacedBoundaries h Y} (p : x ⟶ y) {i j}
    (w : slotMap p i = some j) :
    slotMap ((doubleFunctor _ _ _).map p) (firstHalf i.rev) = some (firstHalf j.rev) ∧
    slotMap ((doubleFunctor _ _ _).map p) (secondHalf i) = some (secondHalf j) := by
  rw [wire_doubleFunctor_firstHalf, wire_reversal, wire_doubleFunctor_secondHalf, w]
  exact ⟨rfl, rfl⟩

lemma projectLeft_wire (i : Fin 2) : slotMap s.projectLeft (innerIndices i) = some i := by
  have w := doubleFunctor_wire s.fst (wire_slice s.both (0 : Fin 2))
  fin_cases i; exact w.1; exact w.2

lemma projectRight_wire (i : Fin 2) : slotMap s.projectRight (outerIndices i) = some i := by
  have w := doubleFunctor_wire s.snd (wire_slice s.both (1 : Fin 2))
  fin_cases i; exact w.1; exact w.2

def closeTripleLift :
    s.TripleLift (s.projectLeft ≫ (singletonTest s.leftColor).arrow) s.projectRight :=
  s.tripleLift _ _ rfl
    (by
      rw [(singletonTest s.leftColor).active.live_comp]
      rintro i h j ⟨k, w⟩
      rw [slice_live] at h
      rw [(HasProjections.proj_inert s.doubled_cuts.snd _).unique h (s.projectRight_wire _),
        (HasProjections.proj_inert s.doubled_cuts.fst _).unique w (s.projectLeft_wire _)]
      change outerIndices _ < innerIndices k; change Fin 2 at k
      fin_cases k <;> decide)
    (by
      rw [(singletonTest s.leftColor).active.live_comp]
      rintro j ⟨k, w⟩ i h
      rw [slice_live] at h
      rw [(HasProjections.proj_inert s.doubled_cuts.snd _).unique h (s.projectRight_wire _),
        (HasProjections.proj_inert s.doubled_cuts.fst _).unique w (s.projectLeft_wire _)]
      change innerIndices k < outerIndices _; change Fin 2 at k
      fin_cases k <;> decide)

abbrev contractInner := s.closeTripleLift.tripleMap

lemma zeroLog_contractInner : ZeroLog s.contractInner :=
  s.closeTripleLift.zeroLog ((verticalPlain_proj s.doubled_cuts.fst).zeroLog.comp
      ((OrderedHeights.half P).zeroLog _))
    (verticalPlain_proj s.doubled_cuts.snd).zeroLog

abbrev upright (d : CouponArray.Height P) : RectPrism P (Y s.i) (Y s.i) :=
  ⟨.refl .., d⟩

lemma passes_contractInnerN (i : Fin 2) :
    Passes s.contractInner (innerIndices i) (1 : Fin 3)
      ⟨P, s.i, s.i, s.upright ((OrderedHeights.half P).heights i)⟩ :=
  s.closeTripleLift.in_liftsInnerHom
    (((verticalPlain_proj s.doubled_cuts.fst).toTrivialGeometry.transfer
    _ (s.projectLeft_wire i) _ _).mpr ((OrderedHeights.half P).usesRect s.leftColor i))

lemma passes_contractInnerS (i : Fin 2) :
    Passes s.contractInner (outerIndices i) (ReflectedComposition.ends i)
      (RectLabel.unit P s.i) := by
  apply s.closeTripleLift.on_projectOuter
  rw [(verticalPlain_proj s.doubled_cuts.snd).toTrivialGeometry.passes, s.projectRight_wire,
    ← (verticalPlain_proj s.doubled_cuts.snd).toTrivialGeometry.parallel (s.projectRight_wire i)]
  exact ⟨rfl, rfl⟩

lemma innerIndices_or_outerIndices (i : Fin 4) :
    (∃ j, i = innerIndices j) ∨ (∃ j, i = outerIndices j) :=
  (by decide : ∀ i, (∃ j, i = innerIndices j) ∨ (∃ j, i = outerIndices j)) i

lemma active_contractInner : Active s.contractInner := by
  intro i
  rcases innerIndices_or_outerIndices i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact ⟨_, (s.passes_contractInnerN j).wire⟩
  · exact ⟨_, (s.passes_contractInnerS j).wire⟩

abbrev intervalTriple : Fin 3 → Interval
  | 0 => outer.l
  | 1 => middle
  | 2 => outer.r

abbrev interval (P : Topology.Prism) (g : Interval) := CouponArray.PlacementFamily.stationary P g

abbrev heights (P : Topology.Prism) (i : Fin 3) := interval P (intervalTriple i)

open LittleDisks in
lemma triple_stack :
    StackFamily s.tripleBoundary (.unit s.right.tgt) [0, 1, 2] (heights P) := by
  refine ⟨by decide, by decide, ?_, rfl, s.joint.symm, s.joint, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  constructor
  · rintro i (rfl|rfl) _
    · change outer.l.hi ≤ middle.lo
      rw [Homothety.hi, Homothety.lo, outer_l, middle_f, LittleDisk.mul_f, OrderedPair.half_l,
          OrderedPair.half_l]
      norm_num
    · exact outer.le
  · refine ⟨?_, fun _ => False.elim, .nil⟩
    intro _
    change middle.hi ≤ outer.r.lo
    rw [Homothety.hi, Homothety.lo, outer_r, middle_f, LittleDisk.mul_f, OrderedPair.half_r,
        OrderedPair.half_r]
    norm_num

abbrev contractTriple : s.triple ⟶ (singletonTest s.compositeColor).tgt :=
  includeFiber.map (Generation.arrow (t := s.triple_stack.term) rfl)

lemma active_contractTriple : Active s.contractTriple := by
  apply singletonS.active; apply Generation.UsesAll.active

lemma zeroLog_contractTriple : ZeroLog s.contractTriple := fun _ => rfl

lemma usesRect_contractTriple (i : Fin 3) :
    UsesRect s.contractTriple i (0 : Fin 1) (s.upright (heights P i)) := by
  rw [UsesRect.mem]
  exact List.mem_map_of_mem (s.triple_stack.full i)

abbrev outerOrderedHeights (P : Topology.Prism) := OrderedHeights.const P outer

lemma contractTriple_insertUnit :
    s.insertUnit ≫ s.contractTriple = ((outerOrderedHeights P).cospan s.rightColor).arrow := by
  have b : s.insertUnit.base = 𝟙 _ := s.openTripleLift.base
  refine usesRect_ext (by rw [base_comp, b];rfl)
    (s.zeroLog_insertUnit.comp s.zeroLog_contractTriple) ((outerOrderedHeights P).zeroLog _) ?_
  intro i
  refine ⟨_, _, ?_, (outerOrderedHeights P).usesRect s.rightColor i⟩
  refine Eq.mp (congrArg (UsesRect _ _ _) ?_)
    ((s.usesRect_insertUnit i).comp (s.usesRect_contractTriple (ReflectedComposition.ends i)))
  refine RectPrism.ext rfl ?_
  change heights P (ReflectedComposition.ends i) * 1 = _
  rw [mul_one]; change Fin 2 at i; fin_cases i <;> rfl

lemma zeroLog_join : ZeroLog s.join := fun _ => rfl

lemma usesRect_join (i : Fin 2) :
    UsesRect s.join i (0 : Fin 1) (s.upright ((OrderedHeights.half P).heights i)) := by
  rw [UsesRect.mem]
  fin_cases i
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

lemma passes_join_neg (i : Fin 2) :
    Passes ((doubleFunctor _ _ _).map s.join) (firstHalf i.rev) (0 : Fin 2)
      ⟨P, s.i, s.i, s.upright ((OrderedHeights.half P).heights i.rev)⟩ := by
  refine Eq.mp (congrArg (Passes _ _ _) ?_) (Passes.neg (s.usesRect_join i))
  refine congrArg (RectLabel.mk _ _ _) (RectPrism.ext rfl (CouponArray.PlacementFamily.ext ?_))
  fin_cases i
  · exact fun _ => congrArg OrderedPair.r OrderedPair.flip_half
  · exact fun _ => congrArg OrderedPair.l OrderedPair.flip_half

private lemma compose_intervals (i : Pos s.double)
    (j : Fin 3) (k : Fin 2)
    (r : PlacementPrism P (Y (input s.double i)) (Y s.i))
    (d d' : Interval)
    (l : UsesRect s.contractInner i j ⟨r, interval P d⟩)
    (u : UsesRect ((doubleFunctor _ _ _).map s.join) i k ⟨r, interval P d'⟩)
    (e : intervalTriple j * d = couple OrderedPair.half.l OrderedPair.half.r k * d') :
    ∃ z w, UsesRect (s.contractInner ≫ s.contractTriple) i z w ∧
      UsesRect ((doubleFunctor _ _ _).map s.join ≫ (singletonTest s.compositeColor).arrow) i z
        w := by
  refine ⟨_, _, ?_, u.comp ((OrderedHeights.half P).usesRect s.compositeColor k)⟩
  refine Eq.mp (congrArg (UsesRect _ _ _) ?_) (l.comp (s.usesRect_contractTriple j))
  refine RectPrism.ext rfl (CouponArray.PlacementFamily.ext (fun _ => ?_))
  fin_cases k <;> exact e

lemma contractTriple_contractInner :
    s.contractInner ≫ s.contractTriple = (doubleFunctor _ _ _).map s.join ≫
      (singletonTest s.compositeColor).arrow := by
  have b : s.contractInner.base = 𝟙 _ := s.closeTripleLift.base
  refine usesRect_ext (by rw [base_comp, b];rfl)
    (s.zeroLog_contractInner.comp s.zeroLog_contractTriple) (s.zeroLog_join.double.comp ((OrderedHeights.half P).zeroLog _)) ?_
  intro i; change Fin 4 at i
  fin_cases i
  · exact s.compose_intervals _ 0 0 (.refl ..) 1 OrderedPair.half.l
      (s.passes_contractInnerS 0) (s.passes_join_neg 1) ((mul_one _).trans outer_l)
  · exact s.compose_intervals _ 1 0 (.refl ..) OrderedPair.half.l OrderedPair.half.r
      (s.passes_contractInnerN 0) (s.passes_join_neg 0) quarter_second
  · exact s.compose_intervals _ 1 1 (.refl ..) OrderedPair.half.r OrderedPair.half.l
      (s.passes_contractInnerN 1) (Passes.pos (s.usesRect_join 0)) quarter_third
  · exact s.compose_intervals _ 2 1 (.refl ..) 1 OrderedPair.half.r
      (s.passes_contractInnerS 1) (Passes.pos (s.usesRect_join 1)) ((mul_one _).trans outer_r)

end ComposablePair

section
variable {x y v w : FixedDiagrams h Y}

private def projection (p : x.val ⟶ y.val) (hp : Projects p)
    (h : ∀ i : Pos x.val, i.rev ∈ live p ↔ i ∈ live p) :
    x ⟶ y :=
  ⟨p, (FixedSubcategory.fixed_proj p hp (fun i => by rw [perm, h])).choose_spec⟩

private lemma legs {p : y ⟶ v} {q : y ⟶ w} (c : Cuts p q)
    (f : x.val ⟶ y.val) (l : x ⟶ v) (r : x ⟶ w)
    (hl : f ≫ p.val = l.val)
    (hr : f ≫ q.val = r.val) :
    eqToHom x.fixed ≫ f = (reflectBoundaries _ _ _).map f ≫ eqToHom y.fixed := by
  apply cut_ext (FixedSubcategory.cuts_iff_underlying.mp c)
  · rw [Category.assoc, Category.assoc, p.fixed, ← Category.assoc ((reflectBoundaries _ _ _).map f),
        ← Functor.map_comp, hl, l.fixed]
  · rw [Category.assoc, Category.assoc, q.fixed, ← Category.assoc ((reflectBoundaries _ _ _).map f),
        ← Functor.map_comp, hr, r.fixed]

end

namespace ComposablePair
variable (s : ComposablePair h Y P)

abbrev fixedTriple : FixedDiagrams h Y :=
  ⟨(eraseSpacing h Y).obj s.triple, (fixed_obj _).mpr (by
    intro i; change Fin 3 at i; fin_cases i <;> rfl)⟩

lemma projectInner_rev : ∀ i : Fin 3, i.rev ∈ live s.projectInner ↔ i ∈ live s.projectInner := by
  rw [projectInner, live_slice]
  exact show (∀ i : Fin 3, i.rev = 1 ↔ i = 1) from by decide

def fixedInner : s.fixedTriple ⟶ (fixedCospan s.leftColor).tgt :=
  projection _ ((eraseSpacingS _ _).projects s.triple_cuts.fst) (by rw [forgetHeights_live]; exact s.projectInner_rev)

def fixedOuter : s.fixedTriple ⟶ (fixedCospan s.rightColor).src :=
  projection _ ((eraseSpacingS _ _).projects s.triple_cuts.snd) (by
    rw [forgetHeights_live, s.triple_cuts.compl]; exact fun i => not_congr (s.projectInner_rev i))

def eraseToUnit : (fixedCospan s.rightColor).src ⟶ (fixedCospan s.leftColor).base :=
  projection _ ((eraseSpacingS _ _).projects s.drop_cuts.fst) (by rw [forgetHeights_live, drop_empty]; intro; rfl)

lemma fixedTriple_cut : Cuts s.fixedInner s.fixedOuter :=
  FixedSubcategory.cuts_iff_underlying.mpr ((eraseSpacingS _ _).cuts s.triple_cuts)

lemma eraseToUnit_cuts : Cuts s.eraseToUnit (𝟙 _) := by
  apply FixedSubcategory.cuts_iff_underlying.mpr
  have c := (eraseSpacingS _ _).cuts s.drop_cuts
  rw [CategoryTheory.Functor.map_id] at c
  exact c

lemma trivialGeometry_contractTriple :
    TrivialGeometry ((eraseSpacing h Y).map s.contractTriple) where
  zeroLog := s.zeroLog_contractTriple.forgetHeights
  identityPlacement j i τ t := by
    cases Subsingleton.elim (α := Fin 1) j 0
    exact Passes.unique t (s.usesRect_contractTriple i).forgetHeights

lemma insertUnit_projectInner :
    (eraseSpacing h Y).map s.insertUnit ≫ s.fixedInner.val = (s.eraseToUnit ≫
        (fixedCospan s.leftColor).pointMap).val := by
  change _ ≫ (eraseSpacing h Y).map s.projectInner = _
  erw [← Functor.map_comp, s.openTripleLift.projectInner, Functor.map_comp]
  rfl

lemma insertUnit_projectOuter :
    (eraseSpacing h Y).map s.insertUnit ≫ s.fixedOuter.val = FixedSubcategory.Hom.val
      (𝟙 (fixedCospan s.rightColor).src) := by
  change _ ≫ (eraseSpacing h Y).map s.projectOuter = _
  erw [← Functor.map_comp, s.openTripleLift.projectOuter, CategoryTheory.Functor.map_id]
  rfl

lemma contractInner_projectInner :
    (eraseSpacing h Y).map s.contractInner ≫ s.fixedInner.val =
      (fixedDouble.map s.fst ≫ (fixedCospan s.leftColor).arrow).val := by
  change _ ≫ (eraseSpacing h Y).map s.projectInner = (fixedDouble.map s.fst).val ≫ _
  erw [← Functor.map_comp, s.closeTripleLift.projectInner, Functor.map_comp, fixedDouble_map]
  rfl

lemma contractInner_projectOuter :
    (eraseSpacing h Y).map s.contractInner ≫ s.fixedOuter.val = (fixedDouble.map s.snd).val := by
  change _ ≫ (eraseSpacing h Y).map s.projectOuter = _
  erw [← Functor.map_comp, s.closeTripleLift.projectOuter, fixedDouble_map]

def fixedFactorization : Factorization s where
  v := s.fixedTriple
  inner := s.fixedInner
  outer := s.fixedOuter
  cuts := s.fixedTriple_cut

  close := ⟨_, legs s.fixedTriple_cut _ _ _ s.contractInner_projectInner s.contractInner_projectOuter⟩
  open_ := ⟨_, legs s.fixedTriple_cut _ _ _ s.insertUnit_projectInner s.insertUnit_projectOuter⟩
  pack := ⟨_, s.trivialGeometry_contractTriple.reflect_of_subsingleton_target ((eraseSpacingS _ _).active s.active_contractTriple)
    (inferInstanceAs (Subsingleton (Fin 1)))⟩

  active_close := (FixedSubcategory.active _).mpr ((eraseSpacingS _ _).active s.active_contractInner)
  active_open := (FixedSubcategory.active _).mpr ((eraseSpacingS _ _).active s.active_insertUnit)
  active_pack := (FixedSubcategory.active _).mpr ((eraseSpacingS _ _).active s.active_contractTriple)

  discard := s.eraseToUnit
  discard_cuts := s.eraseToUnit_cuts

  pack_close := FixedSubcategory.Hom.ext (by
    change (eraseSpacing h Y).map s.contractInner ≫ (eraseSpacing h Y).map s.contractTriple =
      (fixedDouble.map s.join).val ≫ _
    rw [← Functor.map_comp, contractTriple_contractInner, Functor.map_comp, fixedDouble_map]
    rfl)
  pack_open := FixedSubcategory.Hom.ext (by
    change (eraseSpacing h Y).map s.insertUnit ≫ (eraseSpacing h Y).map s.contractTriple = _
    rw [← Functor.map_comp, contractTriple_insertUnit]
    rfl)
  inner_close := FixedSubcategory.Hom.ext s.contractInner_projectInner
  outer_close := FixedSubcategory.Hom.ext s.contractInner_projectOuter
  inner_open := FixedSubcategory.Hom.ext s.insertUnit_projectInner
  outer_open := FixedSubcategory.Hom.ext s.insertUnit_projectOuter

end ComposablePair

end

end OAI.Geometry.Skein.ReflectedComposition
