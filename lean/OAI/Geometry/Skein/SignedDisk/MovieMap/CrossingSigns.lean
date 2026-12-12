import OAI.Geometry.Skein.SignedDisk.MovieMap.Perturbation
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.CrossingTriangle
import OAI.Geometry.Skein.SignedDisk.Writhe.RegularDiagrams

/-!
For a regular tangle the writhe of its projection is the signed crossing count of the associated
word.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

open Framing
open Projection
open Lee.Diagram hiding homogeneous_step
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C : OrientedBoundary} {X : Tangle A B}
variable {L : FramedCurve} {a l r : ℝ} {p q : Space × Space}

def Tangle.BlackboardFramed (X : Tangle A B) := ∀ p ∈ support X.field, 0 < (X.field p e₃).1

lemma Tangle.Sharp.diagram (h : X.Sharp) : X.Diagram :=
  Writhe.regularProjection_neat h

def writheStep (s : Step A B) : ℤ :=
  match ResolutionCube.kind s with
  | .inl _ => 0
  | .inr _ => ResolutionCube.SmoothingPair.writhe (ResolutionCube.matchBit s)

def wordWrithe : {A B : OrientedBoundary} → Word A B → ℤ
  | _,_,.nil _ => 0
  | _,_,.cons s t => writheStep s + wordWrithe t

lemma wordWrithe_cat (x : Word A B) (y : Word B C) :
    wordWrithe (x.cat y) = wordWrithe x + wordWrithe y := by
  induction x with
  | nil => simp [Word.cat,wordWrithe]
  | cons s x ih => rw [Word.cat,wordWrithe,wordWrithe,ih,add_assoc]

lemma wordWrithe_step (s : Step A B) : wordWrithe (singletonWord s) = writheStep s := by
  rw [singletonWord, wordWrithe, wordWrithe, add_zero]

private def crossingPairs (L : FramedCurve) (l r : ℝ) : Set (Space × Space) :=
  {p | p ∈ under L ∧ p.1.1 ∈ Icc l r}

private def ComputesWrithe (L : FramedCurve) (l r : ℝ) (n : ℤ) :=
  (crossingPairs L l r).Finite ∧ ∑ᶠ p ∈ crossingPairs L l r, Framing.crossing L p = n

private lemma computesWrithe_empty (h : crossingPairs L l r = ∅) : ComputesWrithe L l r 0 := by
  simp [ComputesWrithe, h]

private lemma computesWrithe_single (h : crossingPairs L l r = {p}) (b : Bool)
    (e : crossingOrientation (L.conormal p.2) (L.conormal p.1) = b) : ComputesWrithe L l r
      (ResolutionCube.SmoothingPair.writhe b) := by
  simp only [ComputesWrithe, h, finite_singleton, true_and, finsum_mem_singleton]
  subst b
  change (if 0 < vx (L.conormal p.1) * vy (L.conormal p.2) -
      vx (L.conormal p.2) * vy (L.conormal p.1) then (1 : ℤ) else -1) = _
  simp only [sub_pos, crossingOrientation]
  split
  · rename_i k; rw [decide_eq_true k]; rfl
  · rename_i k; rw [decide_eq_false k]; rfl

private lemma not_clean (h : p ∈ under L) : ¬ L.separated p.1.1 := by
  obtain ⟨⟨x, u⟩, ⟨y, v⟩⟩ := p
  obtain ⟨hl, hr, (e : x = y), ey, ez⟩ := h
  subst y
  exact fun d => ez.ne' (congrArg Prod.snd (d hl hr ey))

private lemma not_clear (h : p ∈ under L) : ¬ RegularFiber L.curve p.1.1 :=
  fun d => not_clean h (regularFiber_params d).2

private lemma computesWrithe_add {n m} (hl : l < a) (hr : a < r) (c : RegularFiber L.curve a)
    (u : ComputesWrithe L l a n) (v : ComputesWrithe L a r m) : ComputesWrithe L l r (n+m) := by
  have e : crossingPairs L l r = crossingPairs L l a ∪ crossingPairs L a r := by
    ext
    simp only [crossingPairs, mem_ofPred, mem_union, ← and_or_left]
    rw [← mem_union, Icc_union_Icc_eq_Icc hl.le hr.le]
  have d : Disjoint (crossingPairs L l a) (crossingPairs L a r) := by
    refine Set.disjoint_left.mpr fun p i j => not_clear i.1 ?_
    rwa [i.2.2.antisymm j.2.1]
  rw [ComputesWrithe, e]
  refine ⟨u.1.union v.1, ?_⟩
  rw [finsum_mem_union d u.1 v.1, u.2, v.2]

private lemma crossingPairs_center (f : SingularFiber L.curve l a r A B)
    (h : p ∈ crossingPairs L l r) : p.1.1 = a :=
  f.unique_singular h.2 (not_clear h.1)

private lemma computesWrithe_clean (f : SingularFiber L.curve l a r A B)
    (clean : L.separated a) : ComputesWrithe L l r 0 :=
  computesWrithe_empty (eq_empty_of_forall_notMem fun _ h =>
    not_clean h.1 ((crossingPairs_center f h).symm ▸ clean))

private lemma under_flaw (h : p ∈ under L) : L.ProjectionSingularity p.2 p.1 := by
  obtain ⟨x, y, a, b, c⟩ := h
  exact ⟨y, x, a.symm, b.symm, c.le, fun e =>
    (c.ne (congrArg (fun z : Space => z.2.2) e)).elim⟩

private lemma under_unique (s : L.GenericAt a)
    (h : p ∈ under L) (k : q ∈ under L)
    (x : p.1.1 = a) (y : q.1.1 = a) : p = q := by
  obtain ⟨⟨i, u⟩, j, v⟩ := p
  obtain ⟨⟨m, w⟩, n, z⟩ := q
  have x' : j = a := h.2.2.1.symm.trans x
  have y' : n = a := k.2.2.1.symm.trans y
  change i = a at x; change m = a at y
  subst i j m n
  cases s.uni (under_flaw h) (under_flaw k)
  rfl

private lemma computesWrithe_center (f : SingularFiber L.curve l a r A B)
    (s : L.GenericAt a)
    {x y : TransversePlane} (u : x ∈ L.fiber a) (v : y ∈ L.fiber a)
    (tie : x.1 = y.1) (z : y.2 < x.2) {b}
    (e : crossingOrientation (L.conormal (a, y)) (L.conormal (a, x)) = b) :
    ComputesWrithe L l r (ResolutionCube.SmoothingPair.writhe b) := by
  have h : ((a, x), (a, y)) ∈ crossingPairs L l r :=
    ⟨⟨u, v, rfl, tie, z⟩, f.lower.le, f.upper.le⟩
  refine computesWrithe_single (p := ((a, x), (a, y))) ?_ b e
  exact eq_singleton_iff_unique_mem.mpr
    ⟨h, fun _ k => under_unique s k.1 h.1 (crossingPairs_center f k) rfl⟩

private abbrev MarkedSlice (L : FramedCurve) (a : ℝ) :=
  GenericFiberAt (fun _ : ℝ × ℝ => L) (0, full.a) a

private lemma computesWrithe_box (s : Step A B)
    (f : SingularFiber L.curve l a r A B)
    (h : RealizesStep s f) (pin : MarkedSlice L a) :
    ComputesWrithe L l r (writheStep s) := by
  cases s with
  | cup => exact computesWrithe_clean f (FoldLimits.separated (σ:=fun _ : ℝ × ℝ => L) h pin)
  | cap => exact computesWrithe_clean f (FoldLimits.separated (σ:=fun _ : ℝ × ℝ => L) h pin)
  | cross i e x y t =>
    change CrossingLimits i e f.left f.right at h
    have ne : f.left.graph a i.top ≠ f.left.graph a i.bot :=
      fun g => i.top_ne_bot (h.inj g)
    obtain ⟨nz, top, bot, gt⟩ :=
      CrossingDiagram.Realization.slope_order f.left f.lower i.top i.bot
        (Fin.lt_def.mpr (Nat.lt_succ_self _)) h.eq_y pin rfl ne
    obtain ⟨A, B⟩ :=
      crossingOrientation_eq i x (nz _ (f.left.limit_mem _)) (nz _ (f.left.limit_mem _))
      gt top bot
    simp only [writheStep, ResolutionCube.kind, ResolutionCube.match_cross]
    cases e
    · have z : (f.left.graph a i.bot).2 < (f.left.graph a i.top).2 :=
        lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h.depth_order))
          (fun eq => ne (Prod.ext h.eq_y eq.symm))
      exact computesWrithe_center f pin.generic (f.left.limit_mem _) (f.left.limit_mem _) h.eq_y z B
    · exact computesWrithe_center f pin.generic (f.left.limit_mem _)
        (f.left.limit_mem _) h.eq_y.symm
        (of_decide_eq_true h.depth_order) A

private lemma computesWrithe_scan {x : Word A B} {f s}
    (h : ReadsStates L.curve f l r x s) (pin : ∀ a ∈ Icc l r, MarkedSlice L a) :
    ComputesWrithe L l r (wordWrithe x) := by
  induction h with
  | box c =>
    cases c with
    | regularStrip g =>
      rw [wordWrithe]
      exact computesWrithe_empty (eq_empty_of_forall_notMem fun _ k =>
        not_clear k.1 ⟨_, _, g.sorted_on_Icc k.2⟩)
    | box f' o =>
      rw [wordWrithe_step]
      exact computesWrithe_box _ f' o (pin _ ⟨f'.lower.le, f'.upper.le⟩)
  | chain p q ih ig =>
    rw [wordWrithe_cat]
    exact computesWrithe_add p.ends.1 q.ends.1 ⟨_, p.ends.2.2⟩
      (ih fun _ ha => pin _ (Icc_subset_Icc le_rfl q.ends.1.le ha))
      (ig fun _ ha => pin _ (Icc_subset_Icc p.ends.1.le le_rfl ha))

theorem ReadsWord.writhe_eq {x : Word A B} (n : ReadsWord X x) :
    writhe X.diagramLink = wordWrithe x := by
  have e : under X.diagramLink = crossingPairs X.leaf (-1) 1 := by
    ext p
    constructor
    · rintro ⟨⟨h, h'⟩, ⟨k, _⟩, g⟩
      exact ⟨⟨h, k, g⟩, h'⟩
    · rintro ⟨⟨h, k, g⟩, h'⟩
      exact ⟨⟨h, h'⟩, ⟨k, g.1 ▸ h'⟩, g⟩
  rw [writhe, finsum_set_coe_eq_finsum_mem, e]
  exact (computesWrithe_scan n.reads n.sharp.pins).2

variable [FramingLaws]

theorem ReadsWord.framingIndex_eq {x : Word A B} (n : ReadsWord X x) (b : X.HasBlackboardEnds)
    (u : X.BlackboardFramed) : X.framingIndex = wordWrithe x :=
  (b.framingIndex_blackboardFramed n.sharp.diagram u).trans n.writhe_eq

theorem ReadsWord.framingIndex_cross {s : Step A B} {e}
    (n : ReadsWord X (.cons s (.nil _))) (b : X.HasBlackboardEnds) (u : X.BlackboardFramed)
    (h : ResolutionCube.kind s = .inr e) :
    X.framingIndex = ResolutionCube.SmoothingPair.writhe (ResolutionCube.matchBit s) := by
  rw [n.framingIndex_eq b u, wordWrithe, wordWrithe, add_zero, writheStep, h]

theorem ReadsWord.framingIndex_flat {x : Word A B}
    (n : ReadsWord X x) (b : X.HasBlackboardEnds) (u : X.BlackboardFramed)
    (h : ResolutionCube.width x = 0) : X.framingIndex = 0 := by
  rw [n.framingIndex_eq b u]
  cases x with
  | nil => rw [wordWrithe]
  | cons => simp at h

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
