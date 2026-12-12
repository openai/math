import OAI.Geometry.Skein.Projection.CrossingDiagram
import OAI.Geometry.Skein.Projection.ReadingIndependence

/-!
Restrict a resolution to the crossings at prescribed abscissas. Track the resulting filtration and
the colors of a state through a subdivision.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings
variable {A B C : OrientedBoundary} {S : OrientedCurve} {l a r : ℝ} {x : Word A B} {y : Word B C}

structure SingularValues (S : OrientedCurve) (l r : ℝ) (x : Word A B) (s : List ℝ) : Prop where
  len : s.length = x.len
  inc : s.Pairwise (·<·)
  mem : ∀c, c ∈ s ↔ c ∈ Ioo l r ∧ ¬RegularFiber S c

namespace SingularValues

lemma join {u v} (m : ReadsMovie S l a x) (n : ReadsMovie S a r y)
    (s : SingularValues S l a x u) (t : SingularValues S a r y v) :
    SingularValues S l r (x.cat y) (u++v) := by
 have h := x.pair_components y (x.cat y).basedComplex.baseState.val
 have e := congrArg List.length h.2.2
 rw [Word.length_localStates, List.length_append, Word.length_localStates,
     Word.length_localStates] at e
 refine ⟨by rw[List.length_append,e,s.len,t.len], List.pairwise_append.mpr
    ⟨s.inc, t.inc, fun i a j b => ((s.mem _).mp a).1.2.trans ((t.mem _).mp b).1.1⟩, ?_⟩
 intro c; rw [List.mem_append, s.mem, t.mem]
 constructor
 · rintro (⟨d,h⟩|⟨d,h⟩)
   exacts [⟨⟨d.1, d.2.trans n.ends.1⟩, h⟩, ⟨⟨m.ends.1.trans d.1, d.2⟩, h⟩]
 rintro ⟨d, h⟩
 rcases lt_trichotomy c a with l|rfl|r
 exacts [.inl ⟨⟨d.1, l⟩, h⟩, (h ⟨_, m.ends.2.2⟩).elim, .inr ⟨⟨r, d.2⟩, h⟩]

theorem regularStrip {A} (p : RegularStrip S l r A) : SingularValues S l r (.nil A) [] :=
  ⟨rfl, List.Pairwise.nil, fun i => by
   constructor
   · simp
   exact fun h => False.elim (h.2 ⟨_, _, p.sorted _ (mem_uIcc.mpr (.inl (Ioo_subset_Icc_self h.1))) h.1.2.ne⟩)⟩

theorem singleton {c} (p : SingularFiber S l c r A B) (f : Step A B) :
     SingularValues S l r (.cons f (.nil _)) [c] :=
   ⟨rfl, by simp, fun i=>by
   simp only [List.mem_singleton]
   constructor
   · rintro rfl; exact ⟨⟨p.lower, p.upper⟩, p.singular⟩
   rintro ⟨d, h⟩
   rcases lt_trichotomy i c with a|b|a
   exacts [(h ⟨_, _, p.left.sorted _ (mem_uIcc.mpr (.inl ⟨d.1.le, a.le⟩)) a.ne⟩).elim, b,
    (h ⟨_, _, p.right.sorted _ (mem_uIcc.mpr (.inr ⟨a.le, d.2.le⟩)) a.ne'⟩).elim]⟩

lemma exists_list (h : ReadsMovie S l r x) : ∃s, SingularValues S l r x s := by
 unfold ReadsMovie at h
 generalize e : x.localStates x.basedComplex.baseState.val = z at h
 clear e
 induction h with
 | box p=>
   cases p
   exacts [⟨_, regularStrip ‹_›⟩, ⟨_, singleton ‹_› _⟩]
 | chain h n u v =>
   obtain ⟨_, a⟩ := u; obtain ⟨_, b⟩ := v
   exact ⟨_, join h.read n.read a b⟩

def singularValues (S : OrientedCurve) (l r : ℝ) (x : Word A B) : List ℝ :=
   if h : ∃s, SingularValues S l r x s then h.choose else []

lemma spec (h : ReadsMovie S l r x) :
    SingularValues S l r x (singularValues S l r x) :=
 by rw[singularValues,dite_eq_left (exists_list h)]
    exact (exists_list h).choose_spec

lemma unique {s} (h : SingularValues S l r x s) : singularValues S l r x = s := by
 let h' : ∃s, SingularValues S l r x s := ⟨_, h⟩
 rw [singularValues, dite_eq_left h']
 exact h'.choose_spec.inc.eq_of_mem_iff h.inc (fun _ => by rw[h.mem, h'.choose_spec.mem])

end SingularValues

abbrev CrossingMask := ℝ→Bool

open SingularValues

variable (F : Set ℝ)

def mask (S : OrientedCurve) (l r : ℝ) (x : Word A B) (i : x.State) (c : ℝ) : Bool :=
 decide (c ∈ F ∧ ∃p : LocalState, (c, p) ∈ (singularValues S l r x).zip (x.localStates i) ∧
     Projection.crossingResolution p.step p.state = some true)

lemma mask_false (p : ReadsMovie S l a x) (i : x.State) {c : ℝ}
    (d:¬(c ∈ Ioo l a ∧ c ∈ F ∧ ¬RegularFiber S c)) :
    mask F S l a x i c = false := by
 unfold mask
 refine decide_eq_false fun ⟨w, _, u, _⟩ => ?_
 have h := ((spec p).mem _).mp (List.of_mem_zip u).1
 exact d ⟨h.1, w, h.2⟩

lemma mask_append (p : ReadsMovie S l a x) (q : ReadsMovie S a r y) (i : (x.cat y).State)
    (c : ℝ) :
   mask F S l r (x.cat y) i c =
    if c < a then mask F S l a x (x.firstState y i) c else mask F S a r y
      (x.secondState y i) c := by
 have w : mask F S l r (x.cat y) i c =
    (mask F S l a x (x.firstState y i) c || mask F S a r y (x.secondState y i) c):=by
    rw [Bool.eq_iff_iff, Bool.or_eq_true]
    simp only [mask, decide_eq_true_eq]
    rw [unique (join p q (spec p) (spec q)), (x.pair_components y i).2.2,
        List.zip_append ((spec p).len.trans (x.length_localStates _).symm)]
    simp only [List.mem_append, or_and_right, exists_or, and_or_left]
 rw[w]
 split
 · rw [mask_false F q _ (by exact fun v => lt_asymm v.1.1 ‹_›)];simp
 rw [mask_false F p _ (by exact fun v=>‹¬ c < a› v.1.2)];simp

lemma restrict_le {x' : Word A B} {y' : Word B C} {S'} (p : ReadsMovie S l a x)
    (q : ReadsMovie S a r y)
  (p' : ReadsMovie S' l a x') (q' : ReadsMovie S' a r y')
  (i : (x.cat y).State) (j : (x'.cat y').State) :
  mask F S l r _ i ≤ mask F S' l r _ j ↔
   mask F S l a _ (x.firstState y i) ≤ mask F S' l a _ (x'.firstState y' j)
   ∧ mask F S a r _ (x.secondState y i) ≤ mask F S' a r _ (x'.secondState y' j) := by
 constructor
 · intro h
   constructor
   · intro u
     by_cases d : u < a
     · simpa only [mask_append F p q, mask_append F p' q', ite_eq_left d] using h u
     rw [mask_false F p _ (by exact fun v => d v.1.2)]
     simp
   intro u
   by_cases d : u < a
   · rw [mask_false F q _ (by exact fun v => lt_asymm d v.1.1)]
     simp
   simpa only [mask_append F p q, mask_append F p' q', ite_eq_right d] using h u
 rintro ⟨h, u⟩ c; rw [mask_append F p q, mask_append F p' q']
 split
 exacts[h c, u c]

lemma restrict_eq {x' : Word A B} {y' : Word B C} {S'} (p : ReadsMovie S l a x)
    (q : ReadsMovie S a r y)
  (p' : ReadsMovie S' l a x') (q' : ReadsMovie S' a r y')
  (i : (x.cat y).State) (j : (x'.cat y').State) :
  mask F S l r _ i = mask F S' l r _ j ↔
   mask F S l a _ (x.firstState y i) = mask F S' l a _ (x'.firstState y' j)
   ∧ mask F S a r _ (x.secondState y i) = mask F S' a r _ (x'.secondState y' j) := by
 rw [le_antisymm_iff, le_antisymm_iff (a := mask F S l a _ _),
      le_antisymm_iff (a := mask F S a r _ _), restrict_le F p q p' q', restrict_le F p' q' p q];tauto

variable {n : ℕ}

lemma mask_at_crossing {x y} {c} (p : SingularFiber S l c r ⟨n+2, x⟩ ⟨n+2, y⟩)
    {i : Position n} {e} {h} {g} (d : g = c) (u : c ∈ F)
    (a : (Word.cons (.cross i e x y h) (.nil _)).State) :
   mask F S l r _ a g = (firstState a).1 := by
  unfold mask
  subst g
  simp only [SingularValues.unique (SingularValues.singleton p _), Word.localStates]
  erw [Bool.eq_iff_iff]
  simp [u, Projection.crossingResolution]
  exact ⟨Option.some.inj, congrArg some⟩

end MarkedCrossings

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings
open Lee Lee.Contraction Lee.Complexes Lee.Complexes.ChainComplex

variable {A B C : OrientedBoundary} {S : OrientedCurve} {l a r c : ℝ} {x : Word A B} {y : Word B C}

variable (F : Set ℝ)

def fixedMaskDifferential (S : OrientedCurve) (l r : ℝ) (x : Word A B) :=
   gradedPart (mask F S l r x) (mask F S l r x) x.basedComplex.complex.d

abbrev isolated (S : OrientedCurve) (l r : ℝ) {x : Word A B} (i : x.State) :=
  Isolated (fixedMaskDifferential F S l r x) i

lemma isolated_append (p : ReadsMovie S l a x) (q : ReadsMovie S a r y)
   (s : (x.cat y).State) :
   isolated F S l r s ↔ isolated F S l a (x.firstState y s) ∧ isolated F S a r
     (x.secondState y s) :=
   GradedMatching.isolated_comp_iff (restrict_eq F p q p q)

abbrev validMask (S : OrientedCurve) (l r : ℝ) (x : Word A B) :=
    RespectsOrder (mask F S l r x) (mask F S l r x) x.basedComplex.complex.d ∧
      Matched (fixedMaskDifferential F S l r x)

lemma valid_of_zero (Y : Word A B)
   (h : Y.basedComplex.complex.d = 0) :
   validMask F S l a Y := by
  refine ⟨fun _ _ e => False.elim (e (by rw[h];rfl)), ?_⟩
  rw [fixedMaskDifferential, h, show gradedPart _ _ _ =
      (0 : Y.basedComplex.complex.Matrices _) from ?_]
  · exact h ▸ Y.basedComplex.hasMatching
  ext
  simp [gradedPart]

lemma differential_eq_zero {s : Step A B}
    (h : s.basedComplex.complex.d = 0) :
    (Word.cons s (.nil _)).basedComplex.complex.d = 0 := by
   ext; by_contra e; rcases (BasedTangle.differential_ne_zero_iff (X:=s.basedComplex.complex) (Y:=(unit _).complex) ..).mp e with a|a
   · rw [h] at a;exact a.1 rfl
   exact a.1 rfl

variable {n : ℕ} {i : Position n} {e u v} {h : v = u∘Permutation.swap i}

private abbrev crossingWord (i : Position n) (e : Bool) (h : v = u∘Permutation.swap i) :=
  Word.cons (.cross i e u v h) (.nil _)

private lemma resolution_changes {s t : (crossingWord i e h).State}
     (j : (crossingWord i e h).basedComplex.complex.d t s ≠ 0) :
     (firstState t).1 = true ∧ (firstState s).1 = false := by
    rcases (BasedTangle.differential_ne_zero_iff ..).mp j with a|a
    · have := (Diagram.differential_ne_zero_iff i e (CrossingStates.crossingShift i e u) _ _).mp a.1
      exact ⟨this.2.1, this.1⟩
    exact (a.1 rfl).elim

lemma zeroMask (p : ReadsMovie S l r x)
    (h : ∀z ∈ Ioo l r, z ∈ F→ RegularFiber S z) :
     mask F S l r x = fun _ _ => false :=
   funext fun _ => funext fun _ => mask_false F p _ (fun e => e.2.2 (h _ e.1 e.2.1))

lemma valid_crossing (f : SingularFiber S l c r ⟨_, u⟩ ⟨_, v⟩)
    (p : RealizesStep (.cross i e u v h) f) :
      validMask F S l r (crossingWord i e h) := by
   have t := (ElementaryStrip.box f p).reads
   have d := SingularValues.singleton f (.cross i e u v h)
   by_cases w : c ∈ F
   swap
   · have m := zeroMask F t (by
       intro x a b; by_contra j; exact w (List.mem_singleton.mp ((d.mem _).mpr ⟨a, j⟩) ▸ b))
     unfold validMask fixedMaskDifferential
     change mask F S l r (crossingWord i e h) = _ at m
     erw [m, gradedPart_const (p := fun (_ : ℝ) => false)]
     exact ⟨fun _ _ _ => le_rfl, (crossingWord ..).basedComplex.hasMatching⟩
   have a {z} (h' : z ≠ c) (s : (crossingWord i e h).State) : mask F S l r _ s z = false :=
     mask_false F t _
      (fun h => h' (List.mem_singleton.mp ((d.mem _).mpr ⟨h.1, h.2.2⟩)))
   have b (s : (crossingWord i e h).State) : mask F S l r _ s c = (firstState s).1 :=
     mask_at_crossing F f rfl w s
   constructor
   · intro s t h z
     by_cases y : z = c
     · simp only [y, b, (resolution_changes h).2, (resolution_changes h).1]
       exact Bool.false_le _
     rw [a y, a y]
   have v : fixedMaskDifferential F S l r (crossingWord i e h) = 0 := by
     ext t s
     simp only [fixedMaskDifferential, gradedPart, Matrix.of_apply]
     split
     · rename_i m
       by_contra j
       have := resolution_changes j
       have g := congrFun m c
       rw [b, b, this.1, this.2] at g;contradiction
     rfl
   rw[v]
   exact ⟨fun _ => True, fun _ _ d => (d (Contraction.zero _)).elim,
       fun _ _ d => (d (Contraction.zero _)).elim⟩

lemma valid_of_reading (t : ReadsMovie S l r x) : validMask F S l r x := by
 unfold ReadsMovie at t; generalize e : x.localStates x.basedComplex.baseState.val = z at t
 clear e
 induction t with
 | box p=>
    cases p with
    | regularStrip =>exact valid_of_zero F _ rfl
    | @box _ _ f q g =>
      cases q

      · exact valid_of_zero F _ (differential_eq_zero rfl)
      · exact valid_of_zero F _ (differential_eq_zero rfl)
      exact valid_crossing F _ g
 | chain t r u v=>
    refine ⟨?_, GradedMatching.matched_comp (restrict_eq F t.read r.read t.read r.read) u.2 v.2⟩
    intro i j w
    apply (restrict_le F t.read r.read t.read r.read i j).mpr
    obtain a|a:=(GradedMatching.splits ..).mp w
    exacts [⟨u.1 a.1, by rw [a.2]⟩, ⟨by rw [a.2], v.1 a.1⟩]

def marks (t : ReadsMovie S l r x) : Contraction.Filtration CrossingMask x.basedComplex.complex.d :=
  ⟨mask F S l r x, (valid_of_reading F t).1⟩

lemma marks_full (t : ReadsMovie S l r x) : (marks F t).hasGradedContraction :=
 Matched.gradedContraction (m := marks F t) (valid_of_reading F t).2
   x.basedComplex.complex.d_sq_zero

def ContainsCrossings (F : Set ℝ) (S : OrientedCurve) : Prop :=
 ∀ (c) (u v : TransversePlane), u ∈ S.fiber c → v ∈ S.fiber c → u.1 = v.1 → u ≠ v → c ∈ F

lemma center_mem (w : ContainsCrossings F S)
   (f : SingularFiber S l c r ⟨_, u⟩ ⟨_, v⟩) (p : RealizesStep (.cross i e u v h) f) :
   c ∈ F := w _ _ _ (f.left.limit_mem (Position.top i)) (f.left.limit_mem (Position.bot i))
     (CrossingLimits.eq_y p) (CrossingLimits.inj p|>.ne (Position.top_ne_bot i))

def MaskOrdersDegrees (S : OrientedCurve) (l r : ℝ) (x : Word A B) :=
   ∀ (i j : x.State), mask F S l r _ i ≤ mask F S l r _ j →
    homologicalDegree _ i ≤ homologicalDegree _ j ∧ (homologicalDegree _ i = homologicalDegree _ j ↔
        mask F S l r _ i = mask F S l r _ j)

lemma embeds_append (p : ReadsMovie S l a x) (q : ReadsMovie S a r y)
     (t : MaskOrdersDegrees F S l a x)
     (v : MaskOrdersDegrees F S a r y) :
    MaskOrdersDegrees F S l r (x.cat y) := by
 intro i j h
 obtain ⟨h, w⟩ := (restrict_le F p q p q ..).mp h
 obtain ⟨hl, ht⟩ := t _ _ h; obtain ⟨wl, wt⟩ := v _ _ w
 rw [GradedMatching.degree_concat, GradedMatching.degree_concat, restrict_eq F p q p q, ←ht, ←wt]; omega

lemma embeds_trivial (h : ∀i : x.State, homologicalDegree _ i = 0) (q : ∀i j : x.State,
      mask F S l r x i = mask F S l r x j) :
      MaskOrdersDegrees F S l r x:=by intro i j _;rw [h,h,q i j];simp

lemma embeds_turn {s : Step A B} (p : SingularFiber S l c r A B)
     (t : ∀i : (singletonWord s).State, homologicalDegree _ i = 0) (u : ∀i,
         Projection.crossingResolution s i = none) :
     MaskOrdersDegrees F S l r (singletonWord s) := by
   apply embeds_trivial F t
   intro i j
   unfold mask singletonWord
   rw [SingularValues.unique (SingularValues.singleton p _)]
   funext c
   simp [Word.localStates, u]

lemma embeds_crossing (w : ContainsCrossings F S)
   (f : SingularFiber S l c r ⟨_, u⟩ ⟨_, v⟩) (p : RealizesStep (.cross i e u v h) f) :
   MaskOrdersDegrees F S l r (crossingWord i e h) := by
 let bit (m : (crossingWord i e h).State) : Bool := (firstState m).1
 let μ (m : (crossingWord i e h).State) : CrossingMask := mask F S l r _ m
 have q m : μ m c = bit m := mask_at_crossing F f rfl (center_mem F w f p) m
 intro m n u
 have ht (x : (crossingWord i e h).State) :
     homologicalDegree _ x = homologicalShift (CrossingStates.crossingShift ..) (bit x) :=
       add_zero _
 have l:bit m ≤ bit n := by rw[←q,←q]; exact u _
 have v : μ m = μ n ↔ bit m = bit n := by
    refine ⟨fun s => by rw[←q, ←q, s], fun s => funext fun b => ?_⟩
    by_cases h' : b = c
    · rw[h', q, q, s]
    have r (x) : μ x b = false := by
       apply mask_false F (ElementaryStrip.reads (ElementaryStrip.box f p))
       intro a
       exact h' (List.mem_singleton.mp (((SingularValues.singleton f (Step.cross i e _ _ h)).mem
               _).mpr ⟨a.1, a.2.2⟩))
    rw [r, r]
 change _ ∧ (_ ↔ μ m = μ n)
 rw [v, ht, ht]; revert l
 cases bit m <;> cases bit n <;> simp [homologicalShift]
 omega

lemma marks_based (w : ContainsCrossings F S) (t : ReadsMovie S l r x) :
    DetectsDegree (marks F t) := by
 suffices z : MaskOrdersDegrees F S l r x from
   ⟨fun e => (z _ _ (le_of_eq e)).2.mpr e, fun m t => ne_of_lt m ((z _ _ m.le).2.mp t)⟩
 unfold ReadsMovie at t;generalize e : x.localStates x.basedComplex.baseState.val = o at t; clear e
 induction t with
 | box p=>
   cases p with
   | regularStrip =>
     apply embeds_trivial F (by intro;rfl)
     intro i j
     unfold mask
     simp [Word.localStates]
   | @box _ _ f q g =>
     cases q
     · exact embeds_turn F f (fun _ => rfl) (fun _ => rfl)
     · exact embeds_turn F f (fun _ => rfl) (fun _ => rfl)
     exact embeds_crossing F w f g
 | chain p q u v=>exact embeds_append F p.read q.read u v

end MarkedCrossings

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings
variable {A B C D : OrientedBoundary} {S : OrientedCurve} {l a r c : ℝ} {x : Word A B}
  {y : Word B C}

abbrev leftColors (x : Word A B) (i : x.State) := toBoundaryColors A (Lee.BasedTangle.leftColors i)

abbrev rightColors (x : Word A B) (i : x.State) :=
  toBoundaryColors B (Lee.BasedTangle.rightColors i)

inductive HasColor (S : OrientedCurve) (l a r : ℝ) :
   {A C : OrientedBoundary}→(z : Word A C)→z.State→TransversePlane→Bool→Prop
 | put {A B C:OrientedBoundary} {x:Word A B} {y:Word B C}
       (p : ReadsMovie S l a x) (q : ReadsMovie S a r y)
       (i : (x.cat y).State) (j : Fin B.n) :
     HasColor S l a r (x.cat y) i (orderedPoint S a B j) (MarkedCrossings.rightColors x (x.firstState y i) j)

def stateColor (S : OrientedCurve) (l r : ℝ) {x : Word A B} (i : x.State) (c : ℝ)
    (z : TransversePlane) :=
 decide (HasColor S l c r x i z true)

private lemma color_at_cut {x : Word A B} {i : x.State} {z b}
   (t : HasColor S l a r x i z b)
   {u : Word A C} {v : Word C B} (m : ReadsMovie S l a u) (n : ReadsMovie S a r v)
   {j : (u.cat v).State} (e : Word.Similar i j)
   {d}(g : orderedPoint S a C d = z) :
   b = MarkedCrossings.rightColors u (u.firstState v j) d := by
 cases t with
 | @put U _ x y p q i j'=>
   let h := p.ends.2.2.choose_spec
   cases h.boundary_eq m.ends.2.2.choose_spec
   cases p.word_eq m;cases q.word_eq n
   cases (u.cat v).state_ext e.1 e.2
   rw[h.orderedPoint_eq] at g
   exact h.strictMono_y.injective (congrArg Prod.fst g.symm) ▸ rfl

lemma stateColor_eq {x : Word A B} {i : x.State} {z b}
    (t : HasColor S l a r x i z b) : stateColor S l r i a z = b := by
 cases t with
 | @put U _ x y p q i j=>
   unfold stateColor; rw [Bool.eq_iff_iff, decide_eq_true_eq]
   refine ⟨fun e => ?_, fun v => v ▸ HasColor.put p q i j⟩

   symm; exact color_at_cut e p q ⟨rfl, rfl⟩ rfl

lemma stateColor_at_cut (p : ReadsMovie S l a x) (q : ReadsMovie S a r y)
    (i : (x.cat y).State) (j) :
    stateColor S l r i a (orderedPoint S a B j) = MarkedCrossings.rightColors x
      (x.firstState y i) j := stateColor_eq (.put p q i j)

lemma stateColor_congr {x x' : Word A B} {i : x.State} {j : x'.State}
   (h : x = x') (u : Word.Similar i j) :
   stateColor S l r i = stateColor S l r j := by
 cases h; cases x.state_ext u.1 u.2;rfl

lemma stateColor_left (p : ReadsMovie S l a x) (q : ReadsMovie S a r y)
   (i : (x.cat y).State) (v : l < c)(u : c < a)
   {g} (d : g ∈ S.fiber c) (w : RegularFiber S c) :
   stateColor S l r i c g = stateColor S l a (x.firstState y i) c g := by
 obtain ⟨D, m, n, _ , _, f, g', rfl, _⟩ := p.split continuousOn_const v u w
 obtain ⟨t, rfl⟩ : g ∈ range (orderedPoint S c D) :=
    f.ends.2.2.choose_spec.orderedPoint_eq.symm ▸ f.ends.2.2.choose_spec.range_eq_fiber ▸ d
 obtain ⟨j, e⟩ := Word.sim i (m.cat_assoc n y)
 rw [stateColor_congr (m.cat_assoc n y) e, stateColor_at_cut f.read (g'.read.append q),
     stateColor_at_cut f.read g'.read,
     (Word.assoc m n y e).1]

lemma stateColor_right (p : ReadsMovie S l a x) (q : ReadsMovie S a r y)
   (i : (x.cat y).State) (v : a < c)(u : c < r)
   {g} (d : g ∈ S.fiber c) (w : RegularFiber S c) :
   stateColor S l r i c g = stateColor S a r (x.secondState y i) c g := by
 obtain ⟨D, m, n, _, _, f, g', rfl, _⟩ := q.split continuousOn_const v u w
 obtain ⟨t, rfl⟩ : g ∈ range (orderedPoint S c D) :=
    f.ends.2.2.choose_spec.orderedPoint_eq.symm ▸ f.ends.2.2.choose_spec.range_eq_fiber ▸ d
 obtain ⟨j, e⟩ := Word.sim i (x.cat_assoc m n).symm
 rw [stateColor_congr (x.cat_assoc m n).symm e, stateColor_at_cut (p.append f.read) g'.read,
     stateColor_at_cut f.read g'.read]
 rw[←(Word.assoc x m n ⟨e.1.symm, e.2.symm⟩).2.1,
   show MarkedCrossings.rightColors (x.cat m) _ = MarkedCrossings.rightColors m (x.secondState m _) from congrArg (toBoundaryColors _) (Word.second ..)]

lemma stateColor_eq_coloring {i : x.basedComplex.IsolatedState} {g f}
   (p : ColoredReading S f l r x i) (v : ContinuousOn f (S.band l r))
   (h : l < a) (d : a < r) (n : g ∈ S.fiber a) (z : RegularFiber S a) :
   stateColor S l r i.val a g = f (a, g) := by
 obtain ⟨D, y, Y, t, u, m, q, rfl, e⟩ := p.1.split v h d z
 obtain ⟨b, rfl⟩ : g ∈ range (orderedPoint S a D) :=
    m.ends.2.2.choose_spec.orderedPoint_eq.symm ▸ m.ends.2.2.choose_spec.range_eq_fiber ▸ n
 obtain ⟨j, w, s, rfl⟩ := m.exists_state
 obtain ⟨k, t, _, rfl⟩ := q.exists_state
 have c := y.split_unique Y (i := i.val)
    ⟨(toBoundaryColors _).injective (s.trans t.symm), (toBoundaryColors _).injective (p.2.trans w.symm), e⟩
 rw[stateColor_at_cut m.read q.read, c.1]
 exact congrFun s b

lemma regular_cofinite (p : ReadsMovie S l r x) :
   ∀ᶠ c in cofinite, c ∈ Ioo l r→ RegularFiber S c := by
 have h := SingularValues.spec p
 let s := SingularValues.singularValues S l r x
 filter_upwards [(show ∀ᶠc in cofinite, c ∉ s from
  by simp)] with c e d
 exact Classical.byContradiction fun r => e ((h.mem _).mpr ⟨d, r⟩)

end MarkedCrossings

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings
variable {A B C D : OrientedBoundary} {S : OrientedCurve} {l a r c : ℝ} {x : Word A B}

def AgreeAlmostEverywhere (S : OrientedCurve) (l r : ℝ) {x : Word A B} (i j : x.State) :=
   ∀ᶠ d in cofinite, d ∈ Ioo l r→ ∀p ∈ S.fiber d, stateColor S l r i d p = stateColor S l r j d p

lemma exists_between {P : ℝ→Prop} {x y : ℝ} (q : ∀ᶠd in cofinite, P d)
  (t : x < y) :
 ∃d ∈ Ioo x y, P d :=

  let ⟨d, u, v⟩ := (Ioo_infinite t|>.sdiff q).nonempty
  ⟨d, u, not_not.mp v⟩

lemma left_eq (p : ReadsMovie S l a (.nil A)) (q : ReadsMovie S a r x) {i j : x.State}
  (h : ∀e ∈ S.fiber a, stateColor S l r i a e = stateColor S l r j a e) :
     Lee.BasedTangle.leftColors i = Lee.BasedTangle.leftColors j := by
 apply (toBoundaryColors _).injective
 funext b
 have f :
     ∀i : x.State, stateColor S l r i a (orderedPoint S a A b) = toBoundaryColors A
       (Lee.BasedTangle.leftColors i) b := by
   intro i
   refine (stateColor_at_cut p q (show (Word.cat ..).State from i) b).trans ?_
   unfold MarkedCrossings.rightColors
   rw [Word.shared, Word.head_same]
 rw [← f, ← f]; apply h; rw [p.ends.2.2.choose_spec.orderedPoint_eq];exact p.ends.2.2.choose_spec.mem _

lemma right_eq (p : ReadsMovie S l a x) (q : ReadsMovie S a r (.nil B)) {i j : x.State}
  (h : ∀e ∈ S.fiber a, stateColor S l r i a e = stateColor S l r j a e) :
     Lee.BasedTangle.rightColors i = Lee.BasedTangle.rightColors j := by
 apply (toBoundaryColors _).injective
 funext b
 have f :
     ∀i : x.State, stateColor S l r i a (orderedPoint S a B b) = toBoundaryColors B
       (Lee.BasedTangle.rightColors i) b := by
    intro i
    obtain ⟨j, w⟩ := Word.sim i (Word.cat_nil x).symm
    rw [stateColor_congr (Word.cat_nil x).symm w, stateColor_at_cut p q,
        x.tail_same ⟨w.1.symm, w.2.symm⟩]
 rw [← f, ← f]; apply h; rw [p.ends.2.2.choose_spec.orderedPoint_eq];exact p.ends.2.2.choose_spec.mem _

lemma endpoints_eq (f : SingularFiber S l c r A B) {s : Step A B} (p : RealizesStep s f)
   {i j : (singletonWord s).State} (t : AgreeAlmostEverywhere S l r i j) :
     Lee.BasedTangle.leftColors i = Lee.BasedTangle.leftColors j ∧ Lee.BasedTangle.rightColors i =
       Lee.BasedTangle.rightColors j := by
  obtain ⟨a, ⟨u, v⟩, h⟩ := exists_between t f.lower
  obtain ⟨b, ⟨w, d⟩, y⟩ := exists_between t f.upper
  constructor
  · apply left_eq (a := a) (S := S) (ElementaryStrip.reads (.regularStrip (f.left.regularStrip u
      (by rw[uIcc_of_lt f.lower]; exact Icc_subset_Icc le_rfl v.le)
      (fun h => v.not_ge h.2)).some))
     (ElementaryStrip.reads (p.trim u.le v f.upper le_rfl))
    exact h ⟨u, v.trans f.upper⟩
  exact right_eq (p.trim le_rfl f.lower w d.le).reads
       (ElementaryStrip.reads (ElementaryStrip.regularStrip (f.right.regularStrip d
         (by rw [uIcc_comm, uIcc_of_lt f.upper];exact Icc_subset_Icc w.le le_rfl)
         (fun h => w.not_ge h.1)).some))
       (y ⟨f.lower.trans w, d⟩)

open Lee Lee.Tangle Lee.Tangle.Boundary

theorem state_eq (F : Set ℝ) (w : ContainsCrossings F S) (p : ReadsMovie S l r x)
   (i j : x.State)
   (v : AgreeAlmostEverywhere S l r i j)
   (m : mask F S l r x i = mask F S l r x j) :
     i = j := by
 unfold ReadsMovie at p; generalize e : x.localStates x.basedComplex.baseState.val = z at p;clear e
 induction p with
 | box t=>
   cases t with
   | regularStrip g=>
      obtain ⟨a, d, h⟩ := exists_between v g.lt
      exact identity_state_eq_iff.mpr (left_eq (g.restrict le_rfl d.1 d.2.le).reads
          (g.restrict d.1.le d.2 le_rfl).reads (h d))
   | @box _ _ f y h=>
      obtain ⟨u, d⟩ := endpoints_eq f h v
      have r : none = (none : Option Bool) := rfl
      erw [(colors_comp i).1, (colors_comp j).1] at u
      erw [(colors_comp i).2, (colors_comp j).2] at d
      have k : BasedTangle.leftColors (secondState i) = BasedTangle.leftColors (secondState j) :=
        (identity_state_colors ..).trans (d.trans (identity_state_colors ..).symm)
      refine BasedTangle.state_ext (Projection.state_eq y _ _ u ((middle_eq i).trans
            (k.trans (middle_eq j).symm)) ?_) (identity_state_eq_iff.mpr k)
      cases y
      exacts [r, r, congrArg Option.some ((mask_at_crossing F f rfl (center_mem F w f h) i).symm.trans
         ((congrFun m _).trans (mask_at_crossing F f rfl (center_mem F w f h) j)))]
 | chain h g a b=>
    obtain ⟨y, u⟩ := (restrict_eq F h.read g.read h.read g.read i j).mp m
    apply GradedMatching.equal
    · apply a _ _ _ y
      filter_upwards [v, regular_cofinite h.read] with c r l n q w
      rw [←stateColor_left h.read g.read _ n.1 n.2 w (l n),
          ←stateColor_left h.read g.read _ n.1 n.2 w (l n)]
      exact r ⟨n.1, n.2.trans g.ends.1⟩ _ w
    apply b _ _ _ u
    filter_upwards [v, regular_cofinite g.read] with c r l n q w
    rw [←stateColor_right h.read g.read _ n.1 n.2 w (l n), ←stateColor_right h.read g.read _ n.1 n.2
        w (l n)]
    exact r ⟨h.ends.1.trans n.1, n.2⟩ _ w

end MarkedCrossings

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings
open Lee Lee.Complexes Lee.Complexes.ChainComplex

structure MarkedLocus where
 support : Set Space
 markedValues : Set ℝ

namespace MarkedLocus
variable {D : MarkedLocus}

/-- No bundled `OrientedCurve` equality. -/
def mapsToFiber (D : MarkedLocus) (m : Space→TransversePlane) (S : OrientedCurve) :=
 ∀ c z, (c, z) ∈ D.support → m (c, z) ∈ S.fiber c

variable {A B C : OrientedBoundary} {S T U : OrientedCurve} {l a r : ℝ} {x : Word A B}

def compatibleStates (D : MarkedLocus) (S : OrientedCurve) (f : Space→TransversePlane)
    (T : OrientedCurve) (g : Space→TransversePlane)
   {x y : Word A B} (l r : ℝ) (i : x.State) (j : y.State) :=
   ∀ᶠ c in cofinite, c ∈ Ioo l r →∀z, (c, z) ∈ D.support→
     stateColor S l r i c (f (c, z)) = stateColor T l r j c (g (c, z))

def stateRelation (D : MarkedLocus) (S : OrientedCurve) (f : Space→TransversePlane)
    (T : OrientedCurve) (g : Space→TransversePlane)
   {x y : Word A B} (l r : ℝ) : Contraction.SupportPattern x.State y.State :=
    ⟨D.compatibleStates S f T g l r, fun _ _ => False⟩

structure RespectsMarking (D : MarkedLocus) (S : OrientedCurve) (f : Space→TransversePlane)
    (T : OrientedCurve) (g : Space→TransversePlane)
   (l r : ℝ) (p : MovieMap A B) : Prop where
  inc : Contraction.RespectsOrder (mask D.markedValues S l r p.source) (mask D.markedValues T l r p.target) p.f
  validMask {i j} : isolated D.markedValues S l r i→isolated D.markedValues T l r j→mask D.markedValues S l r p.source i =
      mask D.markedValues T l r p.target j→p.f j i ≠ 0→
      compatibleStates D S f T g l r i j

variable {f g h : Space→TransversePlane} {p : MovieMap A B} {q : MovieMap B C}

lemma RespectsMarking.valid (u : D.RespectsMarking S f T g l r p)
   (b : ReadsMovie S l r p.source) (t : ReadsMovie T l r p.target) :
   Contraction.SupportPattern.Valid (marks D.markedValues b) (marks D.markedValues t)
    (D.stateRelation S f T g l r) p.f :=
  ⟨u.inc, u.validMask, fun _ _ _ => False.elim⟩

lemma RespectsMarking.across {r' : MovieMap A B}
   (b : ReadsMovie S l r p.source) (t : ReadsMovie T l r p.target)
   (n : ReadsMovie U l r r'.target)
   (e : p.target = r'.source)
   (w : RespectsMarking D S f T g l r p) (v : RespectsMarking D T g U h l r r') :
   D.RespectsMarking S f U h l r (p.vcomp r') := by
 obtain ⟨x, y, _, _, u⟩ := p; obtain ⟨_, z, _, _, i⟩ := r'
 cases e
 have r := (w.valid b t).mul (v.valid t n) (marks_full D.markedValues t) (hom0_comm u) (hom0_comm i)
 rw [MovieMap.vcomp_mk]
 refine ⟨r.respectsOrder, ?_⟩
 intro d j m n e h
 obtain ⟨c, _, _, k, l⟩ := r.support m n e h
 unfold stateRelation at k l
 filter_upwards [k, l] with a o u b z t
 exact (o b z t).trans (u b z t)

lemma RespectsMarking.pair
   (a₀ : ReadsMovie S l a p.source)(a₁ : ReadsMovie S a r q.source)
   (r₀ : ReadsMovie T l a p.target)(r₁ : ReadsMovie T a r q.target)
   (m : D.mapsToFiber f S)(n : D.mapsToFiber g T)
   (u : D.RespectsMarking S f T g l a p) (v : D.RespectsMarking S f T g a r q) :
   D.RespectsMarking S f T g l r (p.horizontalComp q) := by
 constructor
 · intro i j d
   rw [MovieMap.horizontal_apply] at d
   exact (restrict_le _ a₀ a₁ r₀ r₁ ..).mpr ⟨u.inc (left_ne_zero_of_mul d),
       v.inc (right_ne_zero_of_mul d)⟩
 intro i j b t e d
 rw [MovieMap.horizontal_apply] at d
 obtain ⟨b, y⟩ := (isolated_append _ a₀ a₁ i).mp b
 obtain ⟨t, k⟩ := (isolated_append _ r₀ r₁ j).mp t
 obtain ⟨g, h⟩ := (restrict_eq _ a₀ a₁ r₀ r₁ ..).mp e
 filter_upwards [u.validMask b t g (left_ne_zero_of_mul d), v.validMask y k h
     (right_ne_zero_of_mul d),
   regular_cofinite (a₀.append a₁), regular_cofinite (r₀.append r₁), eventually_cofinite_ne a] with c w s p q r b z t
 obtain e|e:=lt_or_gt_of_ne r
 · erw[stateColor_left a₀ a₁ _ b.1 e (m _ _ t) (p b), stateColor_left r₀ r₁ _ b.1 e (n _ _ t) (q b)]
   exact w ⟨b.1, e⟩ z t
 erw [stateColor_right a₀ a₁ _ e b.2 (m _ _ t) (p b), stateColor_right r₀ r₁ _ e b.2 (n _ _ t)
     (q b)]
 exact s ⟨e, b.2⟩ z t

lemma RespectsMarking.cancel {p : MovieMap A B}
   (d : D.support = S.support) (hh : ∀v ∈ S.support, f v = v.2)(gg : ∀v ∈ S.support, g v = v.2)
   (m : ContainsCrossings D.markedValues S)
   (b : ReadsMovie S l r p.source) (e : p.source = p.target)
   (c : p.source.basedComplex.complex.ConnectedCube)
   (ar : p.q = 0)
   (t : p.f p.target.basedComplex.baseState.val p.source.basedComplex.baseState.val = 1)
   (v : D.RespectsMarking S f S g l r p) :
    p = MovieMap.identity p.source := by
   cases p with | mk x y j h w=>
    cases e;cases ar
    suffices h=1 by cases this;rfl
    refine sweep_identity w c (marks_based D.markedValues m b) (fun i k m' s => ?_) (v.valid b b) t
    apply MarkedCrossings.state_eq D.markedValues m b i k _ m'
    filter_upwards [s] with x n q z t
    have a := n q z (by rw[d];exact t)
    rwa [hh _ t, gg _ t] at a

end MarkedLocus
end MarkedCrossings

end

end OAI.Geometry.Skein.Projection
