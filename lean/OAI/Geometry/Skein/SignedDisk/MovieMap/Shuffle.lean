import OAI.Geometry.Skein.SignedDisk.MovieMap.Gluing
import OAI.Geometry.Skein.SignedDisk.MovieMap.RelativeIsotopy

/-!
The critical levels of two separated diagrams determine the shuffle of their crossing and turn
labels.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

lemma row_both (A B : OrientedBoundary) :
    boundaryList A ++ boundaryList B = boundaryList (both A B) := by
  unfold boundaryList both
  dsimp only
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn; funext i; exact congrArg _ (Fin.append_left ..).symm
  simp

structure OrderedSlices (X Y Z : FramedCurve) (u : ℝ) : Prop where
  lo : Meets X Z u
  hi : Meets Y Z u
  all : Z.fiber u = X.fiber u ∪ Y.fiber u
  less : ∀ {p q}, p ∈ X.fiber u → q ∈ Y.fiber u → p.1 < q.1

abbrev ClearSlice (X : FramedCurve) (u : ℝ) := RegularFiber X.curve u

abbrev SortedSlice (X : FramedCurve) := OrderedFiber X.curve

namespace OrderedSlices

def AtHeight {n m : ℕ} (shift : ℕ) (p : Fin n → TransversePlane) (q : Fin m → TransversePlane) :
    Prop :=
  ∀ i, ∃ k, k.val = shift+i.val ∧ q k = p i

variable {X Y Z : FramedCurve}

lemma sorted (h : OrderedSlices X Y Z u) {p q} (f : SortedSlice X u A p) (g : SortedSlice Y u B q) :
    SortedSlice Z u (both A B) (Fin.append p q) := by
  refine ⟨?_, ?_, ?_⟩

  · rw [show Z.curve.fiber u = X.curve.fiber u ∪ Y.curve.fiber u from h.all, f.range_eq_fiber,
        g.range_eq_fiber]
    apply le_antisymm
    · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨Fin.castAdd B.n i, Fin.append_left ..⟩
      · exact ⟨Fin.natAdd A.n i, Fin.append_right ..⟩
    apply range_subset_iff.mpr
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left]; exact Or.inl (mem_range_self _)
    · rw [Fin.append_right]; exact Or.inr (mem_range_self _)
  · change StrictMono (fun i : Fin (A.n+B.n) => (Fin.append p q i).1)
    refine Fin.addCases ?_ ?_
    · intro i; refine Fin.addCases (fun j lt => ?_) (fun j _ => ?_)
      · dsimp only; rw [Fin.append_left, Fin.append_left]; exact f.strictMono_y lt
      · dsimp only; rw [Fin.append_left, Fin.append_right]; exact h.less (f.mem i) (g.mem j)
    · intro i; refine Fin.addCases (fun j lt => ?_) (fun j lt => ?_)
      · change A.n+i.val < j.val at lt; omega
      · dsimp only; rw [Fin.append_right, Fin.append_right]; exact g.strictMono_y (Nat.lt_of_add_lt_add_left lt)
  · unfold both; dsimp only
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [Fin.append_left, Fin.append_left, ← h.lo.dir _ (f.mem i)]; exact f.directions i
    · rw [Fin.append_right, Fin.append_right, ← h.hi.dir _ (g.mem i)]; exact g.directions i

lemma height (h : OrderedSlices X Y Z u) {p q v} (f : SortedSlice X u A p)
    (g : SortedSlice Y u B q) (w : SortedSlice Z u C v) :
    AtHeight 0 p v ∧ AtHeight A.n q v := by
  have b := h.sorted f g
  cases b.boundary_eq w; cases b.eq w
  exact ⟨fun i => ⟨Fin.castAdd B.n i, (zero_add _).symm, Fin.append_left ..⟩,
    fun i => ⟨Fin.natAdd A.n i, rfl, Fin.append_right ..⟩⟩

lemma clear (h : OrderedSlices X Y Z u) (f : ClearSlice X u) (g : ClearSlice Y u) :
    ClearSlice Z u :=
  let ⟨_, _, p⟩ := f; let ⟨_, _, q⟩ := g
  ⟨_, _, h.sorted p q⟩

end OrderedSlices

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {X Y : J → FramedCurve} {p : J} {Z : FramedCurve}

lemma Meets.clear (h : Meets (X p) Z u) (i : GenericFiberAt X p u)
    (c : ClearSlice Z u) : ClearSlice (X p) u :=
  let ⟨f, g⟩ := h.regular c
  let ⟨_, _, e⟩ := i.regular_branches f g
  e.regularFiber

lemma OrderedSlices.exclusive (h : OrderedSlices (X p) (Y p) Z u)
    (i : GenericFiberAt X p u) (j : GenericFiberAt Y p u) (k : Z.GenericAt u) :
    ClearSlice (X p) u ∨ ClearSlice (Y p) u := by
  by_cases r : (X p).transverse u
  · by_cases g : (X p).separated u
    · obtain ⟨_, _, e⟩ := i.regular_branches r g
      exact Or.inl e.regularFiber
    · unfold FramedCurve.separated InjOn at g
      push Not at g
      obtain ⟨q, hq, v, hv, w, d⟩ := g
      have uq := h.lo.sub hq; have uv := h.lo.sub hv
      obtain ⟨_, m⟩ := k.crossing _ _ uq uv d w
      have r' : (Y p).transverse u := by
        intro x hx e
        obtain ⟨_, _, _, c⟩ := k.fold x (h.hi.sub hx) ((h.hi.turn_iff hx).mpr e)
        exact d (c uq uv w)
      have g' : (Y p).separated u :=
        fun x hx y hy eq => by
          by_contra n
          exact m x (h.hi.sub hx)
            (ne_of_apply_ne _ (h.less hq hx).ne') (ne_of_apply_ne _ (h.less hv hx).ne')
            y (h.hi.sub hy) (Ne.symm n) eq.symm
      obtain ⟨_, _, e⟩ := j.regular_branches r' g'
      exact Or.inr e.regularFiber

  · unfold FramedCurve.transverse at r; push Not at r
    obtain ⟨q, hq, e⟩ := r
    obtain ⟨_, _, r, g⟩ := k.fold _ (h.lo.sub hq) ((h.lo.turn_iff hq).mpr e)
    have r' : (Y p).transverse u :=
      fun _ hx => mt (h.hi.turn_iff hx).mpr
        (r _ (h.hi.sub hx) (ne_of_apply_ne _ (h.less hq hx).ne'))
    obtain ⟨_, _, e⟩ := j.regular_branches r' (InjOn.mono h.hi.sub g)
    exact Or.inr e.regularFiber

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

open OrderedSlices
variable {X Y Z : FramedCurve} {S T : OrientedCurve} {c : ℝ} {k n m : ℕ}

lemma fan_height (f : StrandGraphs S l c A) (g : StrandGraphs T l c B)
    (h : ∀ u ∈ uIcc l c, u ≠ c → AtHeight k (f.graph u) (g.graph u)) :
    AtHeight k (f.graph c) (g.graph c) := by
  intro i
  obtain ⟨j, w, -⟩ := h l left_mem_uIcc f.ne i
  obtain ⟨d, _, lt, v⟩ := StrandGraphs.exists_approach_filter f.ne
  refine ⟨j, w, tendsto_nhds_unique_of_eventuallyEq
    (((g.continuousOn j) _ right_mem_uIcc).mono_left lt)
    (((f.continuousOn i) _ right_mem_uIcc).mono_left lt) ?_⟩
  filter_upwards [v] with u hu
  obtain ⟨j', w', e⟩ := h _ hu.1 hu.2 i
  exact (show j' = j from Fin.ext (w'.trans w.symm)) ▸ e

private lemma top_lt (i : Position n) : i.top.val < i.bot.val := Nat.lt_succ_self _

private lemma bend_subinterval {i : Position n} {j : Position m} {x y x' y'}
    {f : StrandGraphs S l c ⟨n, x⟩} {g : StrandGraphs S r c ⟨n+2, y⟩}
    {f' : StrandGraphs T l c ⟨m, x'⟩} {g' : StrandGraphs T r c ⟨m+2, y'⟩}

    (b : FoldLimits i f g) (b' : FoldLimits j f' g')
    (h : AtHeight k (g.graph c) (g'.graph c)) :
    j.top.val = k+i.top.val := by
  obtain ⟨s, w, hs⟩ := h i.top
  obtain ⟨t, v, ht⟩ := h i.bot
  have e : s < t := Fin.val_fin_lt.mp (by rw [w, v]; exact Nat.add_lt_add_left (top_lt _) _)
  rwa [← (b'.unique_pair e (hs.trans (b.fold.trans ht.symm))).1]

private lemma cross_subinterval {i : Position n} {j : Position m} {x y x' y'}
    {f : StrandGraphs S l c ⟨n+2, x⟩} {g : StrandGraphs S r c ⟨n+2, y⟩}
    {f' : StrandGraphs Z.curve l c ⟨m+2, x'⟩} {g' : StrandGraphs Z.curve r c ⟨m+2, y'⟩} {e e'}
    (p : CrossingLimits i e f g) (p' : CrossingLimits j e' f' g') (z : Z.GenericAt c)
    (h : AtHeight k (f.graph c) (f'.graph c)) :
    e' = e ∧ j.top.val = k+i.top.val := by
  obtain ⟨s, w, hs⟩ := h i.top
  obtain ⟨t, v, ht⟩ := h i.bot
  have d : s < t := Fin.val_fin_lt.mp (by rw [w, v]; exact Nat.add_lt_add_left (top_lt _) _)
  have tie : (f'.graph c s).1 = (f'.graph c t).1 := by rw [hs,ht,p.eq_y]
  have unique :=
    (z.crossing _ _ (f'.limit_mem _) (f'.limit_mem _) (p'.inj.ne (Position.top_ne_bot j)) p'.eq_y).2

  have r : s = j.top ∨ s = j.bot :=
    or_iff_not_imp_left.mpr fun a => by_contra fun b =>
      unique _ (f'.limit_mem _) (p'.inj.ne a) (p'.inj.ne b) _ (f'.limit_mem _) (p'.inj.ne d.ne') tie.symm
  have r' : t = j.top ∨ t = j.bot :=
    or_iff_not_imp_left.mpr fun a => by_contra fun b =>
      unique _ (f'.limit_mem _) (p'.inj.ne a) (p'.inj.ne b) _ (f'.limit_mem _) (p'.inj.ne d.ne) tie
  obtain ⟨rfl,rfl⟩ : s = j.top ∧ t = j.bot := by have := top_lt j; omega
  exact ⟨by rw [← p'.depth_order, hs, ht, p.depth_order], w⟩

lemma step_height {L R} {s : Step A B} {v : Step L R}
    {f : SingularFiber S l c r A B} {g : SingularFiber Z.curve l c r L R}
    (i : RealizesStep s f) (j : RealizesStep v g) (z : Z.GenericAt c)
    (size : L.n + B.n = A.n + R.n)
    (a : AtHeight k (f.left.graph c) (g.left.graph c))
    (b : AtHeight k (f.right.graph c) (g.right.graph c)) :
    kind v = kind s ∧ offset v = k+offset s := by
  cases s <;> cases v <;> dsimp only at size <;> try omega
  · exact ⟨rfl, bend_subinterval i j b⟩
  · exact ⟨rfl, bend_subinterval i j a⟩
  · obtain ⟨rfl, w⟩ := cross_subinterval i j z a
    exact ⟨rfl, w⟩

lemma shuffle_low {s : Step A B} {L R} {v : Step L R}
    {f : SingularFiber X.curve l c r A B} {g : SingularFiber Z.curve l c r L R}
    (i : RealizesStep s f) (j : RealizesStep v g) (w : RegularStrip Y.curve l r C)
    (z : Z.GenericAt c) (h : ∀ u ∈ Icc l r, OrderedSlices X Y Z u)
    (d : both A C = L) (e : both B C = R) :
    Shuffle (singletonWord s) (.nil C) (singletonWord v)
      [true] := by
  subst L R
  suffices kind v = kind s ∧ offset v = 0+offset s by
    exact .consLowerEmbedding (row_both ..) this.1 (this.2.trans (zero_add _)) (.nil (row_both ..))
  apply step_height i j z
  · unfold both; dsimp only; omega
  · apply fan_height
    intro u hu n
    have m : u ∈ Icc l r := Icc_subset_Icc le_rfl f.upper.le (uIcc_of_le f.lower.le ▸ hu)
    exact ((h _ m).height (f.left.sorted _ hu n) (w.sorted_on_Icc m) (g.left.sorted _ hu n)).1
  · apply fan_height
    intro u hu n
    have m : u ∈ Icc l r := Icc_subset_Icc f.lower.le le_rfl (uIcc_of_ge f.upper.le ▸ hu)
    exact ((h _ m).height (f.right.sorted _ hu n) (w.sorted_on_Icc m) (g.right.sorted _ hu n)).1

lemma shuffle_high {s : Step A B} {L R} {v : Step L R}
    {f : SingularFiber X.curve l c r A B} {g : SingularFiber Z.curve l c r L R}
    (i : RealizesStep s f) (j : RealizesStep v g) (w : RegularStrip Y.curve l r C)
    (z : Z.GenericAt c) (h : ∀ u ∈ Icc l r, OrderedSlices Y X Z u)
    (d : both C A = L) (e : both C B = R) :
    Shuffle (.nil C) (singletonWord s) (singletonWord v)
      [false] := by
  subst L R
  suffices kind v = kind s ∧ offset v = C.n+offset s by
    exact .consUpperEmbedding (row_both ..) this.1 this.2 (.nil (row_both ..))
  apply step_height i j z
  · unfold both; dsimp only; omega
  · apply fan_height
    intro u hu n
    have m : u ∈ Icc l r := Icc_subset_Icc le_rfl f.upper.le (uIcc_of_le f.lower.le ▸ hu)
    exact ((h _ m).height (w.sorted_on_Icc m) (f.left.sorted _ hu n) (g.left.sorted _ hu n)).2
  · apply fan_height
    intro u hu n
    have m : u ∈ Icc l r := Icc_subset_Icc f.lower.le le_rfl (uIcc_of_ge f.upper.le ▸ hu)
    exact ((h _ m).height (w.sorted_on_Icc m) (f.right.sorted _ hu n) (g.right.sorted _ hu n)).2

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! Interleaving of y-separated sharp tangles. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

def eventSet (X : FramedCurve) (l r : ℝ) : Set ℝ :=
  {u | u ∈ Icc l r ∧ ¬ ClearSlice X u}

structure SortedSet (U : Set ℝ) (L : List ℝ) : Prop where
  order : L.Pairwise (· < ·)
  mem : ∀ u, u ∈ L ↔ u ∈ U

def scanOrder (U : Set ℝ) : List ℝ :=
  if h : ∃ L, SortedSet U L then h.choose else []

lemma SortedSet.eq {U : Set ℝ} {L} (p : SortedSet U L) : scanOrder U = L := by
  have h := Exists.intro L p
  rw [scanOrder, dite_eq_left h]
  exact h.choose_spec.order.eq_of_mem_iff p.order
    (fun i => (h.choose_spec.mem i).trans (p.mem i).symm)

def colorOf (U : Set ℝ) (u : ℝ) : Bool := decide (u ∈ U)

def interlace (U V : Set ℝ) : List Bool :=
  (scanOrder (U ∪ V)).map (colorOf U)

lemma eventSet_join (p : l < t) (q : t < r) (X : FramedCurve) :
    eventSet X l r = eventSet X l t ∪ eventSet X t r := by
  ext; simp only [eventSet, mem_ofPred, mem_union, mem_Icc]; grind

variable {X Y Z : FramedCurve}

lemma eventSet_wire (f : RegularStrip X.curve l r A) : eventSet X l r = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ h => h.2 ⟨_, _, f.sorted_on_Icc h.1⟩

lemma eventSet_center (f : SingularFiber X.curve l t r A B) : eventSet X l r = {t} :=
  Set.ext fun u => ⟨fun h => f.unique_singular h.1 h.2,
    fun (h : u = t) => h.symm ▸ ⟨⟨f.lower.le, f.upper.le⟩, f.singular⟩⟩

lemma eventSet_finite {g w} (p : ReadsStates X.curve g l r x w) :
    (eventSet X l r).Finite := by
  induction p with
  | box p =>
    cases p with
    | regularStrip f => rw [eventSet_wire f]; exact finite_empty
    | box f => rw [eventSet_center f]; exact finite_singleton _
  | chain p q i j =>
    rw [eventSet_join p.ends.1 q.ends.1]
    exact i.union j

lemma scan_order {U : Set ℝ} (h : U.Finite) : SortedSet U (scanOrder U) := by
  have g : SortedSet U (h.toFinset.sort (· ≤ ·)) :=
    ⟨h.toFinset.sortedLT_sort.pairwise, by simp⟩
  rw [g.eq]; exact g

lemma interlace_append {U V W Z : Set ℝ} (p : (U ∪ V).Finite) (q : (W ∪ Z).Finite)
    (d : ∀ i ∈ U ∪ V, ∀ j ∈ W ∪ Z, i < j) :
    interlace (U ∪ W) (V ∪ Z) = interlace U V ++ interlace W Z := by
  have i := scan_order p
  have j := scan_order q

  have k : SortedSet ((U ∪ W) ∪ (V ∪ Z)) (scanOrder (U ∪ V) ++ scanOrder (W ∪ Z)) :=
    ⟨List.pairwise_append.mpr ⟨i.order, j.order, fun _ a _ b =>
      d _ ((i.mem _).mp a) _ ((j.mem _).mp b)⟩,fun _ => by
        rw [List.mem_append, i.mem, j.mem]; simp only [mem_union]; tauto⟩
  unfold interlace
  rw [k.eq, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro u hu
    have n : u ∉ W := fun h => lt_irrefl _ (d _ ((i.mem _).mp hu) u (Or.inl h))
    simp [colorOf, n]
  · apply List.map_congr_left
    intro u hu
    have n : u ∉ U := fun h => lt_irrefl _ (d u (Or.inl h) u ((j.mem _).mp hu))
    simp [colorOf, n]

@[simp] lemma scan_empty : scanOrder ∅ = [] := SortedSet.eq ⟨by simp, by simp⟩

@[simp] lemma scan_singleton (u) : scanOrder {u} = [u] := SortedSet.eq ⟨by simp, by simp⟩

abbrev eventShuffle (X Y : FramedCurve) (l r : ℝ) :=
  interlace (eventSet X l r) (eventSet Y l r)

lemma event_before {g w} (p : ReadsStates X.curve g l r x w) {u} (h : u ∈ eventSet X l r) :
    u < r := lt_of_le_of_ne h.1.2 (fun e => h.2
      (by rw [e]; exact ⟨_,_,p.ends.2.2.choose_spec⟩))

lemma eventShuffle_append {A' B' L M L' M'} {y : Word A' B'} {x' : Word L M} {y' : Word L' M'}
    (i : ReadsMovie X.curve l t x) (j : ReadsMovie Y.curve l t y)
    (i' : ReadsMovie X.curve t r x') (j' : ReadsMovie Y.curve t r y') :
    eventShuffle X Y l r = eventShuffle X Y l t ++ eventShuffle X Y t r := by
  unfold eventShuffle
  rw [eventSet_join i.ends.1 i'.ends.1 X, eventSet_join i.ends.1 i'.ends.1 Y]
  refine interlace_append ((eventSet_finite i).union (eventSet_finite j))
    ((eventSet_finite i').union (eventSet_finite j')) ?_
  intro u hu v hv
  have h : u < t := hu.elim (event_before i) (event_before j)
  exact h.trans_le (hv.elim (·.1.1) (·.1.1))

private def HasShuffle (X Y Z : FramedCurve) (l r : ℝ) : Prop :=
  ∃ A B C D L R, ∃ x : Word A B, ∃ y : Word C D, ∃ z : Word L R,
    ReadsMovie X.curve l r x ∧ ReadsMovie Y.curve l r y ∧ ReadsMovie Z.curve l r z ∧
    Shuffle x y z (eventShuffle X Y l r)

private lemma successive (p : HasShuffle X Y Z l u) (q : HasShuffle X Y Z u r) :
    HasShuffle X Y Z l r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, i, j, k, s⟩ := p
  obtain ⟨_, _, _, _, _, _, _, _, _, a, b, c, v⟩ := q
  cases i.ends.2.2.choose_spec.boundary_eq a.ends.2.1.choose_spec
  cases j.ends.2.2.choose_spec.boundary_eq b.ends.2.1.choose_spec
  cases k.ends.2.2.choose_spec.boundary_eq c.ends.2.1.choose_spec

  refine ⟨_, _, _, _, _, _, _, _, _, ReadsMovie.append i a, ReadsMovie.append j b,
      ReadsMovie.append k c, ?_⟩
  rw [eventShuffle_append i j a b]
  exact s.cat v

private lemma atom {A' B' L R} {y : Word A' B'} {z : Word L R}
    (i : ElementaryStrip X.curve l r x) (j : ElementaryStrip Y.curve l r y)
      (k : ElementaryStrip Z.curve l r z)
    (h : ∀ u ∈ Icc l r, OrderedSlices X Y Z u) (g : ∀ u ∈ Icc l r, Z.GenericAt u)
    (e : eventSet Z l r = eventSet X l r ∪ eventSet Y l r)
    (d : Disjoint (eventSet X l r) (eventSet Y l r)) :
    HasShuffle X Y Z l r := by
  refine ⟨_, _, _, _, _, _, _, _, _, i.reads, j.reads, k.reads, ?_⟩
  have a := ((h l (left_mem_Icc.mpr i.ends.1.le)).sorted
    i.ends.2.1.choose_spec j.ends.2.1.choose_spec).boundary_eq k.ends.2.1.choose_spec
  have b := ((h r (right_mem_Icc.mpr i.ends.1.le)).sorted
    i.ends.2.2.choose_spec j.ends.2.2.choose_spec).boundary_eq k.ends.2.2.choose_spec
  unfold eventShuffle
  cases i with
  | regularStrip f =>
    rw [eventSet_wire f] at e ⊢
    cases j with
    | regularStrip v =>
      rw [eventSet_wire v] at e ⊢
      cases k with
      | regularStrip =>
        simpa [interlace] using Shuffle.nil (by rw [← a]; exact row_both ..)
      | box w => simp [eventSet_center w] at e

    | box v s =>
      rw [eventSet_center v] at e ⊢
      cases k with
      | regularStrip w => simp [eventSet_wire w] at e
      | box w o =>
        simp [eventSet_center w] at e
        cases e
        simpa [interlace, colorOf] using shuffle_high s o f
          (g _ ⟨v.lower.le, v.upper.le⟩) h a b
  | box f s =>
    rw [eventSet_center f] at e d ⊢
    cases j with
    | regularStrip v =>
      rw [eventSet_wire v] at e ⊢
      cases k with
      | regularStrip w => simp [eventSet_wire w] at e
      | box w o =>
        simp [eventSet_center w] at e
        cases e
        simpa [interlace, colorOf] using shuffle_low s o v
          (g _ ⟨f.lower.le, f.upper.le⟩) h a b
    | box v =>
      rw [eventSet_center v] at e d
      have c := e.symm.subset (Or.inl (mem_singleton _))
      have c' := e.symm.subset (Or.inr (mem_singleton _))
      cases k with
      | regularStrip w => simp [eventSet_wire w] at c
      | box w =>
        simp [eventSet_center w] at c c'
        cases c; cases c'
        simp at d

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {U V W : J → FramedCurve} {p : J}

lemma eventSet_union
    (f : ∀ u ∈ Icc l r, GenericFiberAt U p u)
    (g : ∀ u ∈ Icc l r, GenericFiberAt V p u)
    (m : ∀ u ∈ Icc l r, OrderedSlices (U p) (V p) Z u) :
    eventSet Z l r = eventSet (U p) l r ∪ eventSet (V p) l r := by
  ext u
  constructor
  · rintro ⟨c, d⟩
    by_cases i : ClearSlice (U p) u
    · exact Or.inr ⟨c, fun j => d ((m u c).clear i j)⟩
    · exact Or.inl ⟨c, i⟩
  · rintro (⟨c,d⟩|⟨c,d⟩)
    · exact ⟨c, fun w => d ((m u c).lo.clear (f _ c) w)⟩
    · exact ⟨c, fun w => d ((m u c).hi.clear (g _ c) w)⟩

lemma eventSet_disjoint
    (f : ∀ u ∈ Icc l r, GenericFiberAt U p u)
    (g : ∀ u ∈ Icc l r, GenericFiberAt V p u)
    (m : ∀ u ∈ Icc l r, OrderedSlices (U p) (V p) Z u)
    (k : ∀ u ∈ Icc l r, Z.GenericAt u) :
    Disjoint (eventSet (U p) l r) (eventSet (V p) l r) :=
  Set.disjoint_left.mpr fun _ i j =>
    ((m _ i.1).exclusive (f _ i.1) (g _ i.1) (k _ i.1)).elim i.2 j.2

private lemma exists_shuffle
    (f : ∀ u ∈ Icc l r, GenericFiberAt U p u)
    (g : ∀ u ∈ Icc l r, GenericFiberAt V p u)
    (k : ∀ u ∈ Icc l r, GenericFiberAt W p u)
    (m : ∀ u ∈ Icc l r, OrderedSlices (U p) (V p) (W p) u)
    (w : l < r) (i : ClearSlice (W p) l) (j : ClearSlice (W p) r) :
    HasShuffle (U p) (V p) (W p) l r := by
  refine interval_induction l r w i j (fun _ _ _ _ a b => successive a b)
    (fun _ c => (k _ ⟨c.1, c.2.le⟩).generic_event.frequently_regular) ?_
  intro t c
  obtain ⟨_, s, v⟩ := (f _ c).generic_event.stableStep
  obtain ⟨_, s', v'⟩ := (g _ c).generic_event.stableStep
  obtain ⟨_, d, a⟩ := (k _ c).generic_event.stableStep
  refine ⟨_, inter_mem d (inter_mem s s'), ?_⟩
  intro l' cl r' cr hl e hr il ir

  have sub := Icc_subset_Icc hl hr
  have o := sub (left_mem_Icc.mpr e.le)
  have q := sub (right_mem_Icc.mpr e.le)
  obtain ⟨_, _, _, ax⟩ := v _ cl.2.1 _ cr.2.1 e
    ((m _ o).lo.clear (f _ o) il) ((m _ q).lo.clear (f _ q) ir)
  obtain ⟨_, _, _, ay⟩ := v' _ cl.2.2 _ cr.2.2 e
    ((m _ o).hi.clear (g _ o) il) ((m _ q).hi.clear (g _ q) ir)
  obtain ⟨_, _, _, az⟩ := a _ cl.1 _ cr.1 e il ir
  have mf := fun u h => f u (sub h)
  have mg := fun u h => g u (sub h)
  have mm := fun u h => m u (sub h)
  have mk := fun u h => (k u (sub h)).generic
  exact atom ax.self_of_nhds ay.self_of_nhds az.self_of_nhds mm mk
    (eventSet_union mf mg mm) (eventSet_disjoint mf mg mm mk)

/-- Actual shuffle for a sharp juxtaposition (endpoint density/`RegularStrip` continuity
supplied here by `GenericFiberAt`). -/
theorem shuffle {A' B' L R} {y : Word A' B'} {z : Word L R}
    (f : ∀ u ∈ Icc l r, GenericFiberAt U p u)
    (g : ∀ u ∈ Icc l r, GenericFiberAt V p u)
    (k : ∀ u ∈ Icc l r, GenericFiberAt W p u)
    (m : ∀ u ∈ Icc l r, OrderedSlices (U p) (V p) (W p) u)
    (rx : ReadsMovie (U p).curve l r x)
    (ry : ReadsMovie (V p).curve l r y)
    (rz : ReadsMovie (W p).curve l r z) : Shuffle x y z (eventShuffle (U p) (V p) l r) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, i, j, e, v⟩ := exists_shuffle f g k m rz.ends.1
    ⟨_, _, rz.ends.2.1.choose_spec⟩ ⟨_, _, rz.ends.2.2.choose_spec⟩
  obtain ⟨rfl, rfl⟩ := boundaries_eq rx i
  obtain ⟨rfl, rfl⟩ := boundaries_eq ry j
  obtain ⟨rfl, rfl⟩ := boundaries_eq rz e
  rw [rx.word_eq i, ry.word_eq j, rz.word_eq e]
  exact v

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! The shuffle only depends on the two supports. Detect turns and crossings simultaneously as
points with vanishing local lower bound on y-gaps. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

def singularLevels (S : Set Space) : Set ℝ :=
  {u | ¬ (∀ᶠ w : ℝ × ℝ in 𝓝 (u,0), ∀ p q : TransversePlane,
    (w.1, p) ∈ S → (w.1, q) ∈ S → w.2 = p.1-q.1 → p = q)}

private lemma singularLevels_fan {S : Set Space} {T : OrientedCurve} (f : StrandGraphs T l u A)
    (e : ∀ v ∈ uIcc l u, ∀ p, (v, p) ∈ T.support → (v, p) ∈ S)
    {i j : Fin A.n} (d : i ≠ j) (tie : (f.graph u i).1 = (f.graph u j).1) : u ∈
      singularLevels S := by
  obtain ⟨g, _, b, h⟩ := StrandGraphs.exists_approach_filter f.ne
  have m : Tendsto (fun v => (v, (f.graph v i).1 - (f.graph v j).1)) g (𝓝 (u, 0)) := by
    rw [← sub_eq_zero.mpr tie]
    exact ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (((f.continuousOn i) _ right_mem_uIcc).fst.sub ((f.continuousOn j) _ right_mem_uIcc).fst)).mono_left b
  intro k
  obtain ⟨v, ⟨a, c⟩, w⟩ := (h.and (m.eventually k)).exists
  have n := f.sorted _ a c
  exact d (n.strictMono_y.injective (congrArg Prod.fst
    (w _ _ (e _ a _ (n.mem _)) (e _ a _ (n.mem _)) rfl)))

private lemma singularLevels_contains {S : Set Space} {X : FramedCurve} {g w}
    (p : ReadsStates X.curve g l r x w)
    (e : ∀ v ∈ Icc l r, ∀ p, (v, p) ∈ X.support → (v, p) ∈ S) :
    eventSet X l r ⊆ singularLevels S := by
  induction p with
  | box p =>
    cases p with
    | regularStrip f => rw [eventSet_wire f]; exact empty_subset _
    | @box _ u f s o =>
      rw [eventSet_center f, singleton_subset_iff]
      have vl := uIcc_subset_Icc (left_mem_Icc.mpr (f.lower.trans f.upper).le)
        (show u ∈ Icc _ _ from ⟨f.lower.le, f.upper.le⟩)
      have vr := uIcc_subset_Icc (right_mem_Icc.mpr (f.lower.trans f.upper).le)
        (show u ∈ Icc _ _ from ⟨f.lower.le, f.upper.le⟩)
      cases s with
      | cup =>
        exact singularLevels_fan f.right (fun _ h => e _ (vr h)) (Position.top_ne_bot _)
          (congrArg Prod.fst (FoldLimits.fold o))
      | cap =>
        exact singularLevels_fan f.left (fun _ h => e _ (vl h)) (Position.top_ne_bot _)
          (congrArg Prod.fst (FoldLimits.fold o))
      | cross =>
        exact singularLevels_fan f.left (fun _ h => e _ (vl h)) (Position.top_ne_bot _)
          (CrossingLimits.eq_y o)
  | chain p q ih ik =>
    rw [eventSet_join p.ends.1 q.ends.1]
    exact union_subset (ih fun _ h => e _ (Icc_subset_Icc le_rfl q.ends.1.le h))
      (ik fun _ h => e _ (Icc_subset_Icc p.ends.1.le le_rfl h))

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {X : J → FramedCurve} {p : J}

lemma singularLevels_eq {S : Set Space} (k : ReadsMovie (X p).curve l r x)
    (pins : ∀ u ∈ Icc l r, GenericFiberAt X p u)
    (e : ∀ u v, (u, v) ∈ S ↔ u ∈ Icc l r ∧ (u, v) ∈ (X p).support) :
    singularLevels S = eventSet (X p) l r := by
  refine Subset.antisymm ?_ (singularLevels_contains k fun _ i _ m => (e ..).mpr ⟨i, m⟩)
  intro u h
  by_cases m : u ∈ Icc l r
  swap
  · refine (h ?_).elim
    filter_upwards [continuousAt_fst.eventually (isClosed_Icc.isOpen_compl.eventually_mem m)]
      with w d _ _ b
    exact (d ((e ..).mp b).1).elim
  refine ⟨m, fun c => ?_⟩
  obtain ⟨a, b⟩ := regularFiber_params c
  obtain ⟨A, w, f⟩ := (pins u m).regular_branches a b
  obtain ⟨q, t⟩ := f.eventually_sorted.self_of_nhds
  have cp : ContinuousAt (fun v : ℝ × ℝ => (p, v.1)) (u, 0) :=
    continuousAt_const.prodMk continuousAt_fst
  have near : ∀ᶠ v : ℝ × ℝ in 𝓝 (u, 0), ∀ i j,
      i ≠ j → v.2 ≠ (w (p, v.1) i).1 - (w (p, v.1) j).1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_

    by_cases n : i ≠ j
    swap
    · exact Eventually.of_forall fun _ d => (n d).elim
    have d (i) : ContinuousAt (fun v : ℝ × ℝ => (w (p, v.1) i).1) (u, 0) :=
      ((t i).comp (g := fun y => w y i) (f := fun v : ℝ × ℝ => (p, v.1)) cp).fst
    have ev := (continuousAt_snd.sub ((d i).sub (d j))).eventually_ne
      (sub_ne_zero.mpr (sub_ne_zero.mpr (q.strictMono_y.injective.ne n)).symm)
    exact ev.mono fun _ ne _ => sub_ne_zero.mp ne
  apply h
  filter_upwards [near, cp.eventually f.eventually_sorted] with v d sv a b ha hb eq
  obtain ⟨i, rfl⟩ := sv.1.range_eq_fiber.subset ((e ..).mp ha).2
  obtain ⟨j, rfl⟩ := sv.1.range_eq_fiber.subset ((e ..).mp hb).2
  exact congrArg _ (by_contra fun n => d i j n eq)

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
