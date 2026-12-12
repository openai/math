import OAI.Geometry.Skein.Projection.StrandColors

/-!
Splitting at regular fibers and comparing subdivisions show that the tangle word and its coloring
data are independent of the reading.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

open Lee.BasedTangle
variable {A B D : OrientedBoundary} {l r a : ℝ} {S : OrientedCurve}
variable {x : Word A B} {y : Word B D} {f g : Space→Bool}

lemma OrientedCurve.band_union (S : OrientedCurve) (b : l < a) (c : a < r) :
     S.band l r = S.band l a ∪ S.band a r := by
 unfold OrientedCurve.band OrientedCurve.restrict; rw [←inter_union_distrib_left, ←preimage_union, uIcc_of_lt b, uIcc_of_lt c, uIcc_of_lt (b.trans c), Icc_union_Icc_eq_Icc b.le c.le]

lemma colors_eq {p} (m : OrderedFiber S l A p) (e : fiberColors S l A f = fiberColors S l A g) :
     ∀ t ∈ S.fiber l, f (l, t) = g (l, t) := by
   rw [m.range_eq_fiber]
   rintro t ⟨i, rfl⟩
   unfold fiberColors at e; rw [m.orderedPoint_eq] at e
   exact congrFun e i

namespace ReadsStates

lemma compact {s} (p : ReadsStates S f l r x s) : IsCompact (S.band l r) := by
 induction p with
 | box a => obtain ⟨_,_,h⟩:=a.unique_color_extension ..; exact h.compact
 | chain u v a b=> rw [S.band_union u.ends.1 v.ends.1];exact a.union b

lemma fiberColors_congr {s} (p : ReadsStates S f l r x s) {q w} (h : EqOn q w (S.band l r)) :
     fiberColors S l A q = fiberColors S l A w ∧ fiberColors S r B q = fiberColors S r B w := by
 obtain ⟨g, m⟩ := p.ends.2.1; obtain ⟨g', n⟩ := p.ends.2.2
 unfold fiberColors; rw [m.orderedPoint_eq, n.orderedPoint_eq]
 exact ⟨funext fun i => h ⟨m.mem _, left_mem_uIcc⟩, funext fun i => h ⟨n.mem _, right_mem_uIcc⟩⟩

lemma congr {s} (p : ReadsStates S f l r x s) (h : EqOn f g (S.band l r)) :
    ReadsStates S g l r x s := by
 induction p with
 | box a i v w=>
    have b := a.reads.fiberColors_congr h
    exact .box a i (v.trans b.1) (w.trans b.2)
 | chain m n a b=>
    rw [S.band_union m.ends.1 n.ends.1] at h
    exact chain (a (h.mono subset_union_left)) (b (h.mono subset_union_right))

end ReadsStates

lemma ColoredReading.congr {i} (p : ColoredReading S f l r x i) (h : EqOn f g (S.band l r)) :
    ColoredReading S g l r x i :=
   ⟨p.1.congr h, p.2.trans (p.1.fiberColors_congr h).1⟩

lemma exists_append_coloring {i j} (p : ColoredReading S f l a x i)
    (q : ColoredReading S f a r y j) :
    ∃k : (x.basedComplex⋆y.basedComplex).IsolatedState, ColoredReading S f l r (x.cat y)
      (concatState x y k) ∧ x.basedComplex.fst y.basedComplex k = i ∧
      x.basedComplex.snd y.basedComplex k = j := by
  let k :=
    x.basedComplex.glueState y.basedComplex i j ((toBoundaryColors _).injective
        ((ColoredReading.right p).trans q.2.symm))
  refine ⟨k, ColoredReading.append k (a := a) ?_ ?_, BasedComplex.fst_glue ..,
      BasedComplex.snd_glue ..⟩
  simp [k];exact p
  simp [k];exact q

lemma ElementaryStrip.coloredReading_iff {i : x.basedComplex.IsolatedState}
    (p : ElementaryStrip S l r x) (_h : ContinuousOn g (S.band l r)) :
    ColoredReading S g l r x i ↔ LeftColors x i = fiberColors S l A g ∧ RightColors x i =
      fiberColors S r B g :=
  ⟨fun m => ⟨m.2, m.right⟩, fun j => ⟨.box p i j.1 j.2, j.1⟩⟩

lemma ElementaryStrip.exists_mark (p : ElementaryStrip S l r x) (h : ContinuousOn g (S.band l r)) :
   ∃ i, ColoredReading S g l r x i := by
   obtain ⟨_, d, e⟩ := p.unique_color_extension ..; obtain ⟨i, q⟩ := (d.2 _ _).mp (e.color_relation h)
   exact ⟨_, (p.coloredReading_iff h).mpr q⟩

namespace ReadsStates

lemma exists_coloredReading {s} (p : ReadsStates S f l r x s) (h : ContinuousOn g (S.band l r)) :
   ∃i, ColoredReading S g l r x i := by
 induction p with
 | box a=> exact a.exists_mark h
 | chain u v i j=>
   rw [S.band_union u.ends.1 v.ends.1] at h
   obtain ⟨a, b⟩ := i (h.mono subset_union_left)
   obtain ⟨c, d⟩ := j (h.mono subset_union_right)
   obtain ⟨k, n, _⟩ := exists_append_coloring b d
   exact ⟨_, n⟩

lemma realizes_state {s} (p : ReadsStates S f l r x s) (i : x.basedComplex.IsolatedState) :
     ∃g, ColoredReading S g l r x i ∧ ContinuousOn g (S.band l r) := by
 induction p with
 | box a=>
   obtain ⟨_, d, e⟩ := a.unique_color_extension ..
   obtain ⟨g, k, h, w⟩ := e.exists_coloring ((d.2 _ _).mpr ⟨i, rfl, rfl⟩)
   exact ⟨_, (a.coloredReading_iff k).mpr ⟨h.symm, w.symm⟩, k⟩
 | @chain A B D l z r x y s t m n ih ig =>
   obtain ⟨k, rfl⟩ := (concatState x y).surjective i
   obtain ⟨g, k1, v⟩ := ih (x.basedComplex.fst y.basedComplex k)
   obtain ⟨q, k2, u⟩ := ig (x.basedComplex.snd y.basedComplex k)
   have j : EqOn g q (S.band l z∩S.band z r) := by
     have e :=
       ((ColoredReading.right k1).symm.trans ((congrArg (toBoundaryColors _)
               (BasedComplex.middle_colors_eq _ _ k)).trans k2.2))
     rintro ⟨c, d⟩ ⟨⟨h, j⟩, _, b⟩
     have l : c = z := le_antisymm ((uIcc_of_lt m.ends.1 ▸ j : c ∈ Icc l z).2)
       ((uIcc_of_lt n.ends.1 ▸ b : c ∈ Icc z r).1)
     subst c; exact colors_eq m.ends.2.2.choose_spec e _ h
   obtain ⟨g', a, b, c⟩ := glue_colorings m.compact.isClosed n.compact.isClosed v u j
   exact ⟨_, ColoredReading.append k (ColoredReading.congr k1 b.symm)
       (ColoredReading.congr k2 c.symm), S.band_union m.ends.1 n.ends.1 ▸ a⟩

lemma order {s} (p : ReadsStates S f l r x s) {h : ℝ} (e : ∀t ∈ Icc l r, DistinctDepth S h t)
    {u v} (b : DepthOrder S h l (A := A) u) (d : DepthOrder S h r (A := B) v) :
    x.CompatiblePermutations u v := by
    have hcat {A B D} {x : Word A B} :
        ∀{y : Word B D} {a b c}, x.CompatiblePermutations a b → y.CompatiblePermutations b c →(x.cat y).CompatiblePermutations a c := by
      induction x
      · rintro _ _ _ _ rfl;exact id
      rename_i ih
      rintro _ _ _ _ ⟨t, k, l⟩ q; exact ⟨t, k, ih l q⟩
    induction p with
    | box a=>exact a.depth_order e b d
    | chain q s i j=>
      obtain ⟨_, c⟩ := exists_depth_order q.ends.2.2.choose_spec (e _ ⟨q.ends.1.le, s.ends.1.le⟩)
      exact hcat (i (fun x v => e x (Icc_subset_Icc le_rfl s.ends.1.le v)) b c)
        (j (fun x v => e x (Icc_subset_Icc q.ends.1.le le_rfl v)) c d)

end ReadsStates

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

open Lee.BasedTangle
variable {A B D : OrientedBoundary} {l r a : ℝ} {S : OrientedCurve}
variable {x : Word A B} {y : Word B D} {f g : Space→Bool}

variable {l' r' c : ℝ}

lemma RealizesStep.trim {z : SingularFiber S l c r A B} {s : Step A B} (p : RealizesStep s z)
    (u : l ≤ l')(v : l' < c)(w : c < r')(t : r' ≤ r) : ElementaryStrip S l' r'
      (singletonWord s) := by
  let f : SingularFiber S l' c r' A B :=
    ⟨v, w, z.left.restrict (by rw [uIcc_of_lt v, uIcc_of_lt z.lower];exact Icc_subset_Icc u le_rfl) v.ne,
      z.right.restrict (by rw [uIcc_comm, uIcc_of_lt w, uIcc_comm, uIcc_of_lt z.upper];exact Icc_subset_Icc le_rfl t) w.ne',
      z.singular⟩
  refine .box f ?_
  cases s
  · obtain ⟨a, b, c, d⟩ := p; exact ⟨a, b, c, d⟩
  · obtain ⟨a, b, c, d⟩ := p; exact ⟨a, b, c, d⟩
  obtain ⟨a, b, c, d, e⟩ := p; exact ⟨a, b, c, d, e⟩

lemma RegularStrip.restrict (z : RegularStrip S l r A) (p : l ≤ l') (q : l' < r') (d : r' ≤ r) :
    ElementaryStrip S l' r' (.nil A) := by
   have j := Icc_subset_Icc p d
   have k:uIcc l' r'⊆uIcc l r:=by rwa [uIcc_of_lt q,uIcc_of_lt z.lt]
   exact .regularStrip ⟨⟨z.graph, q.ne, fun i => (z.continuousOn _).mono k,
     fun i => (z.sorted_on_Icc (j ⟨q.le, le_rfl⟩)).mem _,
     fun _ h _ => z.sorted_on_Icc (j (uIcc_of_lt q ▸ h))⟩, q, z.sorted_on_Icc (j ⟨q.le, le_rfl⟩)⟩

lemma ElementaryStrip.split_cases (p : ElementaryStrip S l r x) (b : l < a) (d : a < r)
    (e : RegularFiber S a) :
 (ElementaryStrip S l a x ∧ ElementaryStrip S a r (.nil B)) ∨
 (ElementaryStrip S l a (.nil A) ∧ ElementaryStrip S a r x) := by
 cases p with
 | regularStrip z=> exact .inl ⟨z.restrict le_rfl b d.le,z.restrict b.le d le_rfl⟩
 | @box _ c f s u=>
   have w : c ≠ a := fun j => f.singular (j ▸ e)
   obtain v|v:=lt_or_gt_of_ne w
   · refine .inl ⟨u.trim le_rfl f.lower v d.le, .regularStrip (f.right.regularStrip d
       (by rw [uIcc_comm, uIcc_of_lt f.upper];exact Icc_subset_Icc v.le le_rfl)
       (fun h => v.not_ge h.1)).some⟩
   exact .inr ⟨.regularStrip (f.left.regularStrip b
      (by rw [uIcc_of_lt f.lower];exact Icc_subset_Icc le_rfl v.le)
      (fun h => v.not_ge h.2)).some, u.trim b.le v f.upper le_rfl⟩

lemma ElementaryStrip.split (p : ElementaryStrip S l r x) (b : l < a) (d : a < r)
    (e : RegularFiber S a) :
  ∃ (D : OrientedBoundary) (y : Word A D) (z : Word D B), ElementaryStrip S l a y ∧
    ElementaryStrip S a r z ∧ x = y.cat z := by
 rcases p.split_cases b d e with ⟨i,j⟩|⟨i,j⟩
 exacts [⟨_, _, _, i, j, (Word.cat_nil _).symm⟩, ⟨_, _, _, i, j, rfl⟩]

def elementaryReading (S : OrientedCurve) (f : Space→Bool) (l r : ℝ) (x : Word A B)
    (s : List LocalState) :=
   ElementaryStrip S l r x ∧ ReadsStates S f l r x s

lemma elementaryReading.split {s} (p : elementaryReading S f l r x s)
    (u : ContinuousOn f (S.band l r)) (b : l < a) (d : a < r) (e : RegularFiber S a) :
   ∃ (D : OrientedBoundary)(y : Word A D)(z : Word D B)(t v : List LocalState),
     elementaryReading S f l a y t ∧ elementaryReading S f a r z v ∧ x = y.cat z ∧ s = t++v := by
 obtain ⟨D, y, z, m, n, rfl⟩ := p.1.split b d e
 rw [S.band_union b d] at u
 obtain ⟨i, q⟩ := m.exists_mark (u.mono subset_union_left)
 obtain ⟨j, t⟩ := n.exists_mark (u.mono subset_union_right)
 refine ⟨_, _, _, _, _, ⟨m, q.1⟩, ⟨n, t.1⟩, rfl, ?_⟩
 obtain ⟨i, l, k, g⟩ := p.2.exists_state
 obtain ⟨j, l', k', g'⟩ := (q.1.chain t.1).exists_state
 obtain ⟨_, ⟨c, _⟩, _⟩ := p.1.unique_color_extension ..
 cases (c i j ⟨(toBoundaryColors _).injective (l.trans l'.symm), (toBoundaryColors _).injective (k.trans k'.symm)⟩)
 exact g.symm.trans g'

lemma ReadsStates.split {s} (p : ReadsStates S f l r x s) (u : ContinuousOn f (S.band l r))
    (b : l < a) (d : a < r) (e : RegularFiber S a) :
   ∃ (D : OrientedBoundary)(y : Word A D)(z : Word D B)(t v : List LocalState),
     ReadsStates S f l a y t ∧ ReadsStates S f a r z v ∧ x = y.cat z ∧ s = t++v := by
 induction p with
 | box v i j k=>
    obtain ⟨_, _, _, _, _, p, q, h, g⟩ := elementaryReading.split ⟨v, .box v i j k⟩ u b d e
    exact ⟨_, _, _, _, _, p.2, q.2, h, g⟩
 | @chain _ _ _ _ m _ _ _ _ _ p q ih jh=>
   rw [S.band_union p.ends.1 q.ends.1] at u
   obtain v|rfl|v:=lt_trichotomy a m
   · obtain ⟨_, _, _, _, _, p₁, p₂, h, g⟩ := ih (u.mono subset_union_left) b v
     exact ⟨_, _, _, _, _, p₁, p₂.chain q, by rw [h, Word.cat_assoc], by rw [g, List.append_assoc]⟩
   · exact ⟨_, _, _, _, _, p, q, rfl, rfl⟩
   obtain ⟨_, _, _, _, _, q₁, q₂, h, g⟩ := jh (u.mono subset_union_right) v d
   exact ⟨_, _, _, _, _, p.chain q₁, q₂, by rw [h, Word.cat_assoc], by rw [g, List.append_assoc]⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

open Lee.BasedTangle
variable {A B D : OrientedBoundary} {l r a : ℝ} {S : OrientedCurve}
variable {x : Word A B} {y : Word B D} {f g : Space→Bool}

structure ReadingAgreement (S : OrientedCurve) (f g : Space→Bool) (l r : ℝ)
   {A B : OrientedBoundary} (x y : Word A B) (s t : List LocalState) : Prop where
  word : x = y
  colors_congr : EqOn f g (S.band l r) → s = t
  separates : s = t → fiberColors S l A f = fiberColors S l A g → EqOn f g (S.band l r)
  ends : ∃b, OrderedFiber S r B b
  lt : l < r
  length_eq : (s.length = x.len ∧ t.length = y.len)

variable {s t : List LocalState} {x' : Word A B} {y' : Word B D} {i j : List LocalState}

lemma ReadingAgreement.glue (p : ReadingAgreement S f g l a x x' s t)
    (q : ReadingAgreement S f g a r y y' i j) :
    ReadingAgreement S f g l r (x.cat y) (x'.cat y') (s++i) (t++j) where
  word:=by rw [p.word,q.word]
  colors_congr := by
    rw [S.band_union p.lt q.lt]; intro h; rw [p.colors_congr (h.mono subset_union_left), q.colors_congr (h.mono subset_union_right)]
  separates := by
    intro e h
    have u := List.append_inj e (by rw [p.length_eq.1, p.length_eq.2, p.word])
    have w := p.separates u.1 h
    have k : fiberColors S a B f = fiberColors S a B g := by
       unfold fiberColors; rw [OrderedFiber.orderedPoint_eq (p.ends.choose_spec)]
       exact funext fun _ => w ⟨p.ends.choose_spec.mem _, right_mem_uIcc⟩
    rw [S.band_union p.lt q.lt]; exact fun _ b => b.elim (fun x => w x) (fun x => q.separates u.2 k x)
  ends := q.ends
  lt := p.lt.trans q.lt
  length_eq := by
    have len :
        {A B D : OrientedBoundary}→(x : Word A B)→(y : Word B D)→ (x.cat y).len = x.len+y.len := by
      intro _ _ _ x
      induction x
      · intro y; simp [Word.cat, Word.len]
      rename_i h; intro y; dsimp [Word.cat, Word.len]; rw [h]; omega
    simp [len, p.length_eq.1, p.length_eq.2, q.length_eq.1, q.length_eq.2]

lemma readingAgreement_of_elementaryReading (p : elementaryReading S f l r x s)
    (q : elementaryReading S g l r x' t)
     (u : ContinuousOn f (S.band l r)) (v : ContinuousOn g (S.band l r)) :
     ReadingAgreement S f g l r x x' s t := by
 cases p.1.eq q.1
 obtain ⟨a, w, j, rfl⟩ := p.2.exists_state
 obtain ⟨b, k, h, rfl⟩ := q.2.exists_state
 obtain ⟨d, i, c⟩ := p.1.unique_color_extension ..
 refine ⟨rfl, ?_, ?_, p.2.ends.2.2, p.2.ends.1, x.length_localStates _, x.length_localStates _⟩
 · intro e
   cases i.1 a b
      ⟨(toBoundaryColors _).injective ((w.trans (p.2.fiberColors_congr e).1).trans k.symm),
       (toBoundaryColors _).injective ((j.trans (p.2.fiberColors_congr e).2).trans h.symm)⟩;rfl
 intro n t
 cases (Subtype.ext (x.state_ext ((toBoundaryColors _).injective ((w.trans t).trans k.symm)) n) : a = b)
 exact c.unique_coloring u v t (j.symm.trans h)

lemma ReadsStates.compare_small (p : elementaryReading S f l r x s) (q : ReadsStates S g l r x' t)
     (u : ContinuousOn f (S.band l r)) (v : ContinuousOn g (S.band l r)) :
     ReadingAgreement S f g l r x x' s t := by
 induction q generalizing s with
 | box i a b c=> exact readingAgreement_of_elementaryReading p ⟨i,.box i a b c⟩ u v
 | chain q r ih ig=>
    obtain ⟨D, x, y, b, c, m, n, rfl, rfl⟩ := p.split u q.ends.1 r.ends.1 ⟨_, q.ends.2.2⟩
    cases q.ends.2.2.choose_spec.boundary_eq m.2.ends.2.2.choose_spec
    rw [OrientedCurve.band_union _ q.ends.1 r.ends.1] at u v
    exact (ih m (u.mono subset_union_left) (v.mono subset_union_left)).glue
        (ig n (u.mono subset_union_right) (v.mono subset_union_right))

lemma ReadsStates.compare (p : ReadsStates S f l r x s) (q : ReadsStates S g l r x' t)
     (u : ContinuousOn f (S.band l r)) (v : ContinuousOn g (S.band l r)) :
     ReadingAgreement S f g l r x x' s t := by
 induction p generalizing t with
 | box i a b c=> exact ReadsStates.compare_small ⟨i,.box i a b c⟩ q u v
 | chain p r ih ig=>
    obtain ⟨D, x, y, b, c, m, n, rfl, rfl⟩ := q.split v p.ends.1 r.ends.1 ⟨_, p.ends.2.2⟩
    cases p.ends.2.2.choose_spec.boundary_eq m.ends.2.2.choose_spec
    rw [OrientedCurve.band_union _ p.ends.1 r.ends.1] at u v
    exact (ih m (u.mono subset_union_left) (v.mono subset_union_left)).glue
        (ig n (u.mono subset_union_right) (v.mono subset_union_right))

lemma ReadsStates.word_eq (p : ReadsStates S f l r x s) (q : ReadsStates S g l r x' t) : x = x' :=
   (p.read.compare q.read continuousOn_const continuousOn_const).word

lemma ColoredReading.state_eq_iff_colors_eq {k w} (p : ColoredReading S f l r x k)
    (u : ContinuousOn f (S.band l r))
    (q : ColoredReading S g l r x w) (v : ContinuousOn g (S.band l r)) :
    k = w ↔ EqOn f g (S.band l r) := by
  have c := p.1.compare q.1 u v
  exact ⟨fun e => c.separates (by rw [e]) ((p.2.symm.trans (by rw [e])).trans q.2), fun e =>
   Subtype.ext (x.state_ext ((toBoundaryColors _).injective ((p.2.trans (p.1.fiberColors_congr e).1).trans q.2.symm))
    (c.colors_congr e))⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

open Lee.BasedTangle
variable {A B D : OrientedBoundary} {l r a : ℝ} {S : OrientedCurve}
variable {x : Word A B} {y : Word B D} {f g : Space→Bool}

def nand (x y : Bool) := !(x && y)

def nandColor (f g : Space→Bool) (x : Space) : Bool := nand (f x) (g x)

lemma nand_table (A : OrientedBoundary) (x y : A.basedBoundary.Points→Bool) i :
   toBoundaryColors A (fun j => basedNand (A.basedBoundary.base j) (x j) (y j)) i =
     nand (toBoundaryColors A x i) (toBoundaryColors A y i) := by
   rw [←(colour A.n).symm_apply_apply x, ←(colour A.n).symm_apply_apply y]
   conv => lhs; change toBoundaryColors A (fun j => basedNand ((colour A.n).symm A.directions j)
     ((colour A.n).symm (colour _ x) j) ((colour A.n).symm (colour _ y) j)) i
   rw [←orient_nand]
   simp [toBoundaryColors, twistByDirection, Lee.Diagram.pointwiseNand, checkerboardColor]
   cases colour A.n x i <;> cases colour A.n y i<;> cases A.directions i<;>rfl

variable {i j : x.basedComplex.IsolatedState}

lemma ElementaryStrip.coloredReading_nand (p : ElementaryStrip S l r x)
    (h : ColoredReading S f l r x i)
   (k : ColoredReading S g l r x j) :
    ColoredReading S (nandColor f g) l r x (x.basedComplex.nand i j) := by
   have a :
       LeftColors x (x.basedComplex.nand i j) = fiberColors S l A
         (_root_.OAI.Geometry.Skein.Projection.nandColor f g) := by
      unfold LeftColors
      rw [x.basedComplex.nandL]
      funext z; rw (transparency := .default) [nand_table]; change nand (LeftColors x i z) (LeftColors x j z) = _; rw [h.2, k.2];rfl
   refine ⟨.box p _ a ?_, a⟩
   unfold RightColors
   rw [x.basedComplex.nandR]
   funext z; rw (transparency := .default) [nand_table]; change nand (RightColors x i z) (RightColors x j z) = _;rw [h.right, k.right];rfl

lemma ColoredReading.append_iff (k : (x.basedComplex⋆y.basedComplex).IsolatedState)
    (p : ReadsMovie S l a x) (q : ReadsMovie S a r y) (h : ContinuousOn f (S.band l r)) :
    ColoredReading S f l r (x.cat y) (concatState x y k) ↔
      ColoredReading S f l a x (x.basedComplex.fst y.basedComplex k) ∧ ColoredReading S f a r y
        (x.basedComplex.snd y.basedComplex k) := by
   refine ⟨fun e => ?_, fun j => append k j.1 j.2⟩
   rw [S.band_union p.ends.1 q.ends.1] at h
   obtain ⟨_, m⟩ := p.exists_coloredReading (h.mono subset_union_left)
   obtain ⟨_, u⟩ := q.exists_coloredReading (h.mono subset_union_right)
   obtain ⟨_, z, rfl, rfl⟩ := exists_append_coloring m u
   rw [←S.band_union p.ends.1 q.ends.1] at h
   cases (concatState ..).injective ((e.state_eq_iff_colors_eq h z h).mpr (fun _ _ => rfl))
   exact ⟨m, u⟩

lemma ReadsStates.nand {o s} (read : ReadsStates S o l r x s)
    (p : ColoredReading S f l r x i) (h : ContinuousOn f (S.band l r))
    (q : ColoredReading S g l r x j) (k : ContinuousOn g (S.band l r)) :
     ColoredReading S (nandColor f g) l r x (x.basedComplex.nand i j) := by
  induction read with
  | box m => exact m.coloredReading_nand p q
  | @chain _ _ _ _ _ _ x y _ _ m n b d=>
     obtain ⟨i, rfl⟩ := (concatState _ _).surjective i
     obtain ⟨j, rfl⟩ := (concatState _ _).surjective j
     rcases (ColoredReading.append_iff _ m.read n.read h).mp p with ⟨p₁, p₂⟩
     rcases (ColoredReading.append_iff _ m.read n.read k).mp q with ⟨q₁, q₂⟩
     rw [OrientedCurve.band_union _ m.ends.1 n.ends.1] at h k
     unfold concatState; rw [←BasedEquiv.map_nand]
     have z := b p₁ (h.mono subset_union_left) q₁ (k.mono subset_union_left)
     have w := d p₂ (h.mono subset_union_right) q₂ (k.mono subset_union_right)
     exact ColoredReading.append _ (first_nand x.basedComplex y.basedComplex .. ▸ z)
       (second_nand x.basedComplex y.basedComplex .. ▸ w)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram
open scoped Classical _root_.Topology
open Set Filter

section
variable {l r : ℝ}

/-- Local intervals suffice. -/
lemma interval_induction {C : ℝ→Prop} {P : ℝ→ℝ→Prop} (l r : ℝ) (e : l < r) (a : C l) (b : C r)
   (comb : ∀{c d}, l < c→ c < d→ d ≤ r→ C c→P l c→P c d→P l d)
   (many : ∀z ∈ Ico l r, ∃ᶠ u in 𝓝[>] z, C u)
   (localP : ∀ z ∈ Icc l r, ∃ U ∈ 𝓝 z, ∀ i ∈ U, ∀ j ∈ U, l ≤ i → i < j → j ≤ r → C i → C j →
       P i j) : P l r := by
 let X:= {u∈Icc l r | C u ∧ (l<u → P l u)}
 have hx : l ∈ X := ⟨⟨le_rfl, e.le⟩, a, fun h => (lt_irrefl _ h).elim⟩
 have bdd : BddAbove X := ⟨r, fun _ m => m.1.2⟩
 let z := sSup X
 have rz : z ∈ Icc l r := ⟨le_csSup bdd hx, csSup_le ⟨_, hx⟩ (fun _ h => h.1.2)⟩
 obtain ⟨U, m, p⟩ := localP z rz
 have k : ∃i ∈ U, i ∈ X := by
   have h := csSup_mem_closure (s := X) ⟨_, hx⟩ bdd
   obtain ⟨u, a, b⟩ := ((mem_closure_iff_frequently.mp h).and_eventually (eventually_mem_set.mpr m)).exists; exact ⟨_, b, a⟩
 obtain ⟨i, y, h⟩ := k
 have w : i ≤ z := le_csSup bdd h
 have go (j) (u : j ∈ U) (d : i < j) (v : j ≤ r) (t : C j) : P l j := by
    have h' := p _ y _ u h.1.1 d v h.2.1 t
    rcases lt_or_eq_of_le h.1.1 with g|rfl
    exacts [comb g d v h.2.1 (h.2.2 g) h', h']
 have t : z = r := by
    apply le_antisymm rz.2; by_contra! q
    obtain ⟨j, c, u, t, v⟩ : ∃ j, C j ∧ j ∈ U ∧ z < j ∧ j < r := by
      exact ((many z ⟨rz.1, q⟩).and_eventually
        (((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds m))).and
        ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi z))).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds q))))).exists
    exact t.not_ge (le_csSup bdd ⟨⟨le_trans rz.1 t.le, v.le⟩, c, fun _ => go j u
          (w.trans_lt t) v.le c⟩)
 rcases lt_or_eq_of_le (w.trans t.le) with v|rfl
 · exact go _ (t ▸ mem_of_mem_nhds m) v le_rfl b
 exact h.2.2 e

end

variable {J : Type} [TopologicalSpace J] (σ : J→OrientedCurve)

def StableOrder (p : J) (z : ℝ) :=
   ∃ (A : OrientedBoundary) (w : J → Fin A.n→TransversePlane),
     (∀ᶠ q in 𝓝 p, OrderedFiber (σ q) z A (w q)) ∧
     ∀i, ContinuousAt (fun t => w t i) p

def StableStep (p : J) (u v : ℝ) :=
   ∃ (A B : OrientedBoundary) (x : Word A B), ∀ᶠ q in 𝓝 p, ElementaryStrip (σ q) u v x

structure LocalStability (p : J) (z : ℝ) : Prop where
  frequently_regular : ∃ᶠ x in 𝓝[>] z, RegularFiber (σ p) x
  stableOrder : RegularFiber (σ p) z → StableOrder σ p z
  stableStep : ∃U∈𝓝 z, ∀ i ∈ U, ∀ j ∈ U, i < j → RegularFiber (σ p) i → RegularFiber (σ p) j → StableStep σ p i j

lemma stable_coloredReading {l r : ℝ} {p}
     (a : l < r) (u : RegularFiber (σ p) l) (v : RegularFiber (σ p) r)
     (t : ∀z ∈ Icc l r, LocalStability σ p z)
     (D : J×Space→Bool) (d : ∀ x ∈ (σ p).band l r, ContinuousAt D (p, x)) :
     ∃ (A B : OrientedBoundary) (w : Word A B) (i : w.basedComplex.IsolatedState), ∀ᶠ j in 𝓝 p,
       ColoredReading (σ j) (fun x => D (j, x)) l r w i := by
 have hD{a b} (h : l ≤ a) (w : a < b) (k : b ≤ r) :
     ContinuousOn (fun x => D (p, x)) ((σ p).band a b) := by
    have le:uIcc a b⊆uIcc l r:=by rw [uIcc_of_lt w,uIcc_of_lt ‹l<r›];exact Icc_subset_Icc h k
    exact fun x b => ((d _ ⟨b.1, le b.2⟩).comp (continuousAt_const.prodMk
          continuousAt_id)).continuousWithinAt
 apply interval_induction (P := fun l r => ∃ (A B : OrientedBoundary) (w : Word A B)
     (i : w.basedComplex.IsolatedState), ∀ᶠ j in 𝓝 p, ColoredReading (σ j)
     (fun x => D (j, x)) l r w i)
    l r a u v
 · rintro c g w k m b ⟨A, B, x, i, j⟩ ⟨B', C, y, k', s⟩
   have w₁ := j.self_of_nhds;have g := s.self_of_nhds
   cases w₁.1.ends.2.2.choose_spec.boundary_eq g.1.ends.2.1.choose_spec
   obtain ⟨z, o, f, h⟩ := exists_append_coloring j.self_of_nhds g
   exact ⟨_, _, _, _, (j.and s).mono fun _ u => ColoredReading.append z (f.symm ▸ u.1)
       (h.symm ▸ u.2)⟩
 · exact fun _ i => (t _ ⟨i.1, i.2.le⟩).frequently_regular
 intro z k; obtain ⟨U, m, e⟩ := (t z k).stableStep
 refine ⟨_, m, fun i u j q h w b c g => ?_⟩
 obtain ⟨A, B, x, y⟩ := e _ u _ q w c g
 obtain ⟨d₁, i₁⟩ := y.self_of_nhds.exists_mark (hD h w b)
 have trace {i} {A : OrientedBoundary} (v : i ∈ Icc l r) (b : RegularFiber (σ p) i)
     (e : ∃x, OrderedFiber (σ p) i A x) :
       ∀ᶠ t in 𝓝 p, fiberColors (σ p) i A (fun x => D (p, x)) = fiberColors (σ t) i A (fun x => D (t, x)) := by
   obtain ⟨_, g, n, f⟩ := (t _ v).stableOrder b
   cases e.choose_spec.boundary_eq n.self_of_nhds
   have h : ∀k, ∀ᶠ x in 𝓝 p, D (p, i, g p k) = D (x, i, g x k) := by
      intro k
      have h := (d _ ⟨n.self_of_nhds.mem k, uIcc_of_lt a ▸ v⟩).comp (f := fun x => (x, i, g x k))
            (continuousAt_id.prodMk (continuousAt_const.prodMk (f k)))
      have j :=
        h.eventually (eventually_mem_set.mpr ((isOpen_discrete _).mem_nhds (mem_singleton _)))
      exact j.mono fun _ t => Eq.symm t
   exact ((eventually_all.mpr h).and n).mono fun _ j => by
      unfold fiberColors;rw [n.self_of_nhds.orderedPoint_eq, j.2.orderedPoint_eq]
      exact funext j.1
 refine ⟨_, _, _, d₁, ?_⟩
 filter_upwards [y, trace ⟨h, w.le.trans b⟩ c y.self_of_nhds.ends.2.1,
    trace ⟨h.trans w.le, b⟩ g y.self_of_nhds.ends.2.2] with s t n m
 exact ⟨.box t d₁ (i₁.2.trans n) (i₁.right.trans m), i₁.2.trans n⟩

end

end OAI.Geometry.Skein.Projection
