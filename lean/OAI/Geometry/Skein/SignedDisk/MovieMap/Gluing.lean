import OAI.Geometry.Skein.SignedDisk.MovieMap.Intervals

/-!
Conormal fields glue across matching collars and combine on separated supports.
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

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

lemma restrict_add (s t : ConormalField (ℝ × E)) (x) :
    restrict (s+t) x = restrict s x + restrict t x := rfl

lemma restrict_sub (s t : ConormalField (ℝ × E)) (x) :
    restrict (s-t) x = restrict s x - restrict t x := rfl

lemma IsProductAt.add {s t : ConormalField (ℝ × E)} {x u v}
    (h : IsProductAt s x u) (k : IsProductAt t x v) : IsProductAt (s+t) x (u+v) := by
  intro p; rw [Pi.add_apply, h, k]; rfl

lemma IsProductAt.sub {s t : ConormalField (ℝ × E)} {x u v}
    (h : IsProductAt s x u) (k : IsProductAt t x v) : IsProductAt (s-t) x (u-v) := by
  intro p; rw [Pi.sub_apply, h, k]; rfl

variable {ι : Type}

lemma ProductEnds.add {s t : ι → ConormalField (ℝ × E)} (h : ProductEnds s) (k : ProductEnds t) :
    ProductEnds (fun i => s i + t i) :=
  .of_rays fun b => ((h.rays b).and (k.rays b)).mono
    fun _ e i => (e.1 i).add (e.2 i)

lemma ProductEnds.sub {s t : ι → ConormalField (ℝ × E)} (h : ProductEnds s) (k : ProductEnds t) :
    ProductEnds (fun i => s i - t i) :=
  .of_rays fun b => ((h.rays b).and (k.rays b)).mono
    fun _ e i => (e.1 i).sub (e.2 i)

@[ext] structure AdjacentIntervals where
  left : Subinterval
  right : Subinterval
  gap : left.hi ≤ right.lo

namespace AdjacentIntervals

def join (a : AdjacentIntervals) (s t : ConormalField (ℝ × E)) : ConormalField (ℝ × E) :=
  a.left.send s + a.right.send t - productRegion (restrict s 1)

def juxtaposed (d : ℝ) (L : -1 < d) (R : d < 1) : AdjacentIntervals :=
  ⟨.span (-1) d le_rfl L R.le, .span d 1 L.le R le_rfl, by
    dsimp only [Subinterval.span]; rw [Scale.hi_span, Scale.lo_span]⟩

def mid : AdjacentIntervals := juxtaposed 0 (by norm_num) (by norm_num)

structure plot (a : J → AdjacentIntervals) : Prop where
  left : Subinterval.plot (fun i => (a i).left)
  right : Subinterval.plot (fun i => (a i).right)

lemma plot_const (a : AdjacentIntervals) : plot (fun _ : J => a) :=
  ⟨a.left.plot_const, a.right.plot_const⟩

lemma plot.comp {a : J → AdjacentIntervals} (h : plot a) {f : K → J} (d : ContDiff ℝ ∞ f) :
    plot (a ∘ f) := ⟨h.left.comp d, h.right.comp d⟩

lemma join_productRegion_l (a : AdjacentIntervals) (v : ConormalField E)
    (t : ConormalField (ℝ × E)) :
    a.join (productRegion v) t = a.right.send t := by
  rw [join, Scale.send_productRegion, productRegion_restrict]
  exact add_sub_cancel_left _ _

lemma join_productRegion_r (a : AdjacentIntervals) (s : ConormalField (ℝ × E)) :
    a.join s (productRegion (restrict s 1)) = a.left.send s := by
  rw [join, Scale.send_productRegion, add_sub_cancel_right]

lemma join_add (a : AdjacentIntervals) (s t u v : ConormalField (ℝ × E)) :
    a.join (s+u) (t+v) = a.join s t + a.join u v := by
  unfold join
  rw [Scale.send_add, Scale.send_add, restrict_add,
    show productRegion (restrict s 1 + restrict u 1) =
      productRegion (restrict s 1) + productRegion (restrict u 1) from rfl]
  abel

lemma sweep (a : AdjacentIntervals) (s t : ConormalField SpaceTime) (x) :
    restrict (transpose (a.join s t)) x =
      a.join (restrict (transpose s) x) (restrict (transpose t) x) := rfl

end AdjacentIntervals

/-- Seam condition with collars. -/
structure Mate (s t : ConormalField (ℝ × E)) : Prop where
  l : ProductEnds (fun _ : ℝ => s)
  r : ProductEnds (fun _ : ℝ => t)
  agree : restrict s 1 = restrict t (-1)

namespace Mate

variable {s t : ConormalField (ℝ × E)} (h : Mate s t) {a : AdjacentIntervals} {x : ℝ}

include h

lemma bot (a : AdjacentIntervals) : restrict (a.join s t) (-1) = restrict s (-1) := by
  rw [AdjacentIntervals.join, restrict_sub, restrict_add, productRegion_restrict,
    show restrict (a.left.send s) (-1) = _ from h.l.edge_send a.left false 0,
    show restrict (a.right.send t) (-1) = restrict t (-1) from h.r.edge_send a.right false 0,
    ← h.agree, add_sub_cancel_right]; rfl

lemma top (a : AdjacentIntervals) : restrict (a.join s t) 1 = restrict t 1 := by
  rw [AdjacentIntervals.join, restrict_sub, restrict_add, productRegion_restrict,
    show restrict (a.left.send s) 1 = restrict s 1 from h.l.edge_send a.left true 0,
    show restrict (a.right.send t) 1 = restrict t 1 from h.r.edge_send a.right true 0,
    add_sub_cancel_left]

lemma left_of (k : IsProductAt t (a.right.read x) (restrict t (-1))) (p) :
    a.join s t (x, p) = a.left.send s (x, p) := by
  rw [AdjacentIntervals.join, Pi.sub_apply, Pi.add_apply, a.right.send_holds k, h.agree,
      productRegion]
  exact add_sub_cancel_right _ _

omit h in
lemma right_of (k : IsProductAt s (a.left.read x) (restrict s 1)) (p) :
    a.join s t (x, p) = a.right.send t (x, p) := by
  rw [AdjacentIntervals.join, Pi.sub_apply, Pi.add_apply, a.left.send_holds k, productRegion]
  exact add_sub_cancel_left _ _

lemma left (k : x ≤ a.right.lo) (p) :
    a.join s t (x, p) = a.left.send s (x, p) := by
  obtain ⟨d, g, f, _⟩ := h.r
  refine h.left_of (f 0 _ ?_) p
  exact a.right.mono.lt_iff_lt.mp ((a.right.at_read x).le.trans k |>.trans_lt
    (a.right.mono (by linarith)))

lemma right (k : a.left.hi ≤ x) (p) :
    a.join s t (x, p) = a.right.send t (x, p) := by
  obtain ⟨d, g, _, f⟩ := h.l
  refine right_of (f 0 _ ?_) p
  exact a.left.mono.lt_iff_lt.mp ((a.left.mono g).trans_le
    (k.trans (a.left.at_read x).ge))

lemma either (a : AdjacentIntervals) (x) :
    (∀ p, a.join s t (x, p) = a.left.send s (x, p)) ∨
    (∀ p, a.join s t (x, p) = a.right.send t (x, p)) :=
  (le_total x a.right.lo).imp h.left (fun k => h.right (a.gap.trans k))

end Mate

lemma PreservesOrder.congr_slice {s t : ConormalField Space} {x} (h : PreservesOrder s A)
    (e : ∀ p, t (x, p) = s (x, p)) :
    HasBoundary (restrict t x) A ∧ ∀ p, (x, p) ∈ support t → p ∈ support (restrict t x) := by
  have k : restrict t x = restrict s x := by
    funext p; unfold restrict; rw [e]
  rw [k]
  exact ⟨(h x).1, fun p m => (h x).2 p (by rw [mem_support, ← e]; exact m)⟩

lemma PreservesOrder.join {s t : ConormalField Space} (h : PreservesOrder s A)
    (g : PreservesOrder t A)
    (m : Mate s t) (a : AdjacentIntervals) : PreservesOrder (a.join s t) A := by
  intro x
  rcases m.either a x with e | e
  · exact (h.send _).congr_slice e
  · exact (g.send _).congr_slice e

variable {s t : J → ConormalField (ℝ × E)} {a : J → AdjacentIntervals}

lemma ProductEnds.join (h : ProductEnds s) (g : ProductEnds t) (d : AdjacentIntervals.plot a) :
    ProductEnds (fun i => (a i).join (s i) (t i)) :=
  ((h.send d.left).add (g.send d.right)).sub (productEnds_productRegion _)

lemma ProductEnds.point {s : ι → ConormalField (ℝ × E)} (h : ProductEnds s) (i) :
    ProductEnds (fun _ : ℝ => s i) :=
  h.comp (fun _ => i)

lemma BoundedFamily.join {view : E → TransversePlane} (h : BoundedFamily (fun p => view p.2) s)
    (g : BoundedFamily (fun p => view p.2) t) (l : ProductEnds s) (r : ProductEnds t)
    (d : AdjacentIntervals.plot a) (m : ∀ i, MovieMap.restrict (s i) 1 = MovieMap.restrict (t i) (-1)) :
    BoundedFamily (fun p => view p.2) (fun i => (a i).join (s i) (t i)) := by
  have L := h.send d.left.tosmooth
  have R := g.send d.right.tosmooth
  have b : ∀ i, Mate (s i) (t i) := fun i => ⟨l.point i, r.point i, m i⟩
  constructor
  · rintro i ⟨x, p⟩
    rcases le_total x (a i).right.lo with k|k
    · refine RegularAt.congr (L.regularFamily i (x, p)) ?_
      have c : ContinuousAt (fun z : J × (ℝ × E) => (a z.1).right.read z.2.1) (i, x, p) :=
        ((d.right.tosmooth.inv.comp contDiff_fst).atX contDiff_snd.fst).continuous.continuousAt
      obtain ⟨w, u, f, _⟩ := r
      have K := (a i).right.mono.le_iff_le.mp (((a i).right.at_read x).le.trans k)
      exact (c.eventually (gt_mem_nhds
        (show (a i).right.read x < -w from K.trans_lt (by linarith)))).mono
          fun z e => ((b z.1).left_of (f _ _ e) z.2.2).symm
    · refine RegularAt.congr (R.regularFamily i (x, p)) ?_
      have c : ContinuousAt (fun z : J × (ℝ × E) => (a z.1).left.read z.2.1) (i, x, p) :=
        ((d.left.tosmooth.inv.comp contDiff_fst).atX contDiff_snd.fst).continuous.continuousAt
      obtain ⟨w, u, _, f⟩ := l
      have K := (a i).left.mono.le_iff_le.mp
        (((a i).gap.trans k).trans ((a i).left.at_read x).ge)
      exact (c.eventually (lt_mem_nhds (u.trans_le K))).mono
        fun z e => (Mate.right_of (f _ _ e) z.2.2).symm
  · obtain ⟨U, c, F⟩ := L.uniformlyBounded
    obtain ⟨W, e, G⟩ := R.uniformlyBounded
    refine ⟨_, c.union e, ?_⟩
    rintro i ⟨x, p⟩ M
    rw [mem_support] at M
    rcases (b i).either (a i) x with k | k <;> rw [k] at M
    · exact Or.inl (F i M)
    · exact Or.inr (G i M)

lemma TangleFamily.join {s t : J → ConormalField Space} (h : TangleFamily s) (g : TangleFamily t)
    (d : AdjacentIntervals.plot a) (m : ∀ i, restrict (s i) 1 = restrict (t i) (-1)) :
    TangleFamily (fun i => (a i).join (s i) (t i)) :=
  ⟨h.toBoundedFamily.join (view := id) g.toBoundedFamily h.productEnds g.productEnds d m,
      h.productEnds.join g.productEnds d⟩

lemma MovieFamily.join {s t : J → ConormalField SpaceTime} (h : MovieFamily s) (g : MovieFamily t)
    (d : AdjacentIntervals.plot a) (m : ∀ i, restrict (s i) 1 = restrict (t i) (-1)) :
    MovieFamily (fun i => (a i).join (s i) (t i)) :=
  ⟨h.toBoundedFamily.join g.toBoundedFamily h.productEnds g.productEnds d m,
      h.productEnds.join g.productEnds d,
    ((h.send d.left).side.add (g.send d.right).side).sub
      (h.edge true).productRegion.side⟩

lemma tangle_mate (X : Tangle A B) (Y : Tangle B C) (e : X.rightEnd = Y.leftEnd) :
    Mate X.field Y.field := ⟨X.tangleFamily.productEnds, Y.tangleFamily.productEnds, e⟩

def Tangle.stack (X : Tangle A B) (Y : Tangle B C) (e : X.rightEnd = Y.leftEnd)
    (a : AdjacentIntervals) :
    Tangle A C :=
  ⟨a.join X.field Y.field, X.tangleFamily.join Y.tangleFamily a.plot_const (fun _ => e),
    ((tangle_mate X Y e).bot a).symm ▸ X.west, ((tangle_mate X Y e).top a).symm ▸ Y.east⟩

lemma Tangle.stack_w (X : Tangle A B) (Y : Tangle B C) (e : X.rightEnd = Y.leftEnd)
    (a : AdjacentIntervals) :
    (X.stack Y e a).leftEnd = X.leftEnd := (tangle_mate X Y e).bot a

lemma Tangle.stack_e (X : Tangle A B) (Y : Tangle B C) (e : X.rightEnd = Y.leftEnd)
    (a : AdjacentIntervals) :
    (X.stack Y e a).rightEnd = Y.rightEnd := (tangle_mate X Y e).top a

lemma Tangle.IsFamily.stack {X : J → Tangle A B} {Y : J → Tangle B C}
    (h : Tangle.IsFamily X) (g : Tangle.IsFamily Y) (e : ∀ i, (X i).rightEnd = (Y i).leftEnd)
    (d : AdjacentIntervals.plot a) : Tangle.IsFamily (fun i => (X i).stack (Y i) (e i) (a i)) :=
  h.tangleFamily.join g.tangleFamily d e

namespace Movie

variable {X Y Z : Tangle A B} {U W : Tangle B C}

lemma mate (m : Movie X Y) (n : Movie Y Z) : Mate m.field n.field :=
  ⟨m.movieFamily.productEnds, n.movieFamily.productEnds, m.top_eq.trans n.bottom.symm⟩

lemma mate_w (m : Movie X Y) (n : Movie Y Z) : Mate m.leftEdge n.leftEdge :=
  ⟨(m.movieFamily.transpose.edge false).productEnds,
      (n.movieFamily.transpose.edge false).productEnds,
    m.wt.trans n.wb.symm⟩

lemma mate_e (m : Movie X Y) (n : Movie Y Z) : Mate m.rightEdge n.rightEdge :=
  ⟨(m.movieFamily.transpose.edge true).productEnds, (n.movieFamily.transpose.edge true).productEnds,
    m.et.trans n.eb.symm⟩

/-- Time concatenation. -/
def cat (m : Movie X Y) (n : Movie Y Z) (a : AdjacentIntervals) : Movie X Z :=
  ⟨a.join m.field n.field, m.movieFamily.join n.movieFamily a.plot_const
      (fun _ => (m.mate n).agree),
    m.west.join n.west (m.mate_w n) a, m.east.join n.east (m.mate_e n) a,
    ((m.mate n).bot a).trans m.bottom, ((m.mate n).top a).trans n.top_eq⟩

lemma IsFamily.cat {X Y Z : J → Tangle A B} {m : ∀ i, Movie (X i) (Y i)}
    {n : ∀ i, Movie (Y i) (Z i)}
    (h : Movie.IsFamily m) (g : Movie.IsFamily n) (d : AdjacentIntervals.plot a) :
    Movie.IsFamily (fun i => (m i).cat (n i) (a i)) :=
  h.movieFamily.join g.movieFamily d (fun i => ((m i).mate (n i)).agree)

variable (m : Movie X Y) (n : Movie U W) (k : m.rightEdge = n.leftEdge)

include k in
lemma side_mate : Mate (transpose m.field) (transpose n.field) :=
  ⟨m.movieFamily.side, n.movieFamily.side, k⟩

include k in
lemma match_bot : X.rightEnd = U.leftEnd := by rw [← m.eb, ← n.wb, k]

include k in
lemma match_top : Y.rightEnd = W.leftEnd := by rw [← m.et,← n.wt,k]

/-- Stack takes left to right when the entire side movie matches. -/
def stack (a : AdjacentIntervals) :
    Movie (X.stack U (m.match_bot n k) a) (Y.stack W (m.match_top n k) a) :=
  ⟨transpose (a.join (transpose m.field) (transpose n.field)),
    (m.movieFamily.transpose.join n.movieFamily.transpose a.plot_const (fun _ => k)).transpose,
    by rw [left,transpose_transpose,(m.side_mate n k).bot]; exact m.west,
    by rw [right,transpose_transpose,(m.side_mate n k).top]; exact n.east,
    by have f := congrArg₂ a.join m.bottom n.bottom; exact f,
    by have f := congrArg₂ a.join m.top_eq n.top_eq; exact f⟩

lemma stack_w (a : AdjacentIntervals) : (m.stack n k a).leftEdge = m.leftEdge :=
  (m.side_mate n k).bot a

lemma stack_e (a : AdjacentIntervals) : (m.stack n k a).rightEdge = n.rightEdge :=
  (m.side_mate n k).top a

lemma IsFamily.stack {X Y : J → Tangle A B} {U W : J → Tangle B C}
    {m : ∀ i, Movie (X i) (Y i)} {n : ∀ i, Movie (U i) (W i)}
    (h : Movie.IsFamily m) (g : Movie.IsFamily n) (k : ∀ i, (m i).rightEdge = (n i).leftEdge)
      (d : AdjacentIntervals.plot a) :
    Movie.IsFamily (fun i => (m i).stack (n i) (k i) (a i)) :=
  (h.movieFamily.transpose.join g.movieFamily.transpose d k).transpose

end Movie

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

variable {J K E F : Type}
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A B C : OrientedBoundary}

def Apart (s t : ConormalField E) : Prop :=
  ∀ ⦃p⦄, p ∈ support s → p ∉ support t

def Below (y : E → ℝ) (s t : ConormalField E) : Prop :=
  ∀ ⦃p⦄, p ∈ support s → ∀ ⦃q⦄, q ∈ support t → y p < y q

lemma Below.apart {y : E → ℝ} {s t : ConormalField E} (h : Below y s t) : Apart s t :=
  fun _ m n => lt_irrefl _ (h m n)

lemma Below.edge {y : E → ℝ} {s t : ConormalField (ℝ × E)} (h : Below (fun p => y p.2) s t) (x) :
    Below y (restrict s x) (restrict t x) :=
  fun _ m _ n => h (support_restrict m) (support_restrict n)

abbrev y₀ (p : TransversePlane) := p.1

abbrev y₁ (p : Space) := y₀ p.2

abbrev y₂ (p : SpaceTime) := y₁ p.2

lemma Below.transpose {s t : ConormalField SpaceTime} (h : Below y₂ s t) :
    Below y₂ (transpose s) (transpose t) :=
  fun p m q n => @h (swapTimeSpace p) (support_transpose.mp m) (swapTimeSpace q)
    (support_transpose.mp n)

lemma Apart.edge {s t : ConormalField (ℝ × E)} (h : Apart s t) (x) :
    Apart (restrict s x) (restrict t x) :=
  fun _ m n => h (support_restrict m) (support_restrict n)

lemma Apart.transpose {s t : ConormalField SpaceTime} (h : Apart s t) :
    Apart (transpose s) (transpose t) :=
  fun _ m n => h (support_transpose.mp m) (support_transpose.mp n)

namespace Apart

variable {s t : ConormalField E}

lemma symm (h : Apart s t) : Apart t s := fun _ m n => h n m

lemma fst (h : Apart s t) {p} (m : p ∈ support s) : (s+t) p = s p := by
  rw [Pi.add_apply, off_support.mp (h m), add_zero]

lemma snd (h : Apart s t) {p} (m : p ∈ support t) : (s+t) p = t p := by
  rw [add_comm, h.symm.fst m]

lemma add_sub : support (s+t) ⊆ support s ∪ support t := by
  intro p m
  by_cases n : p ∈ support s
  · exact Or.inl n
  rw [mem_support, Pi.add_apply, off_support.mp n, zero_add] at m
  exact Or.inr m

lemma union (h : Apart s t) : support (s+t) = support s ∪ support t := by
  refine Subset.antisymm add_sub ?_
  rintro p (m | m)
  · rw [mem_support, h.fst m]; exact m
  · rw [mem_support, h.snd m]; exact m

end Apart

lemma RegularFamily.add {s t : J → ConormalField E} (h : RegularFamily s) (g : RegularFamily t)
    (d : ∀ i, Apart (s i) (t i)) : RegularFamily (fun i => s i + t i) := by
  intro i p
  by_cases m : p ∈ support (s i)
  · refine RegularAt.congr (h i p) ?_
    filter_upwards [(g i p).away (d i m)] with z n
    rw [Pi.add_apply, off_support.mp n, add_zero]
  refine RegularAt.congr (g i p) ?_
  filter_upwards [(h i p).away m] with z n
  rw [Pi.add_apply, off_support.mp n, zero_add]

lemma BoundedFamily.add {s t : J → ConormalField E} {view : E → TransversePlane}
    (h : BoundedFamily view s) (g : BoundedFamily view t)
    (d : ∀ i, Apart (s i) (t i)) : BoundedFamily view (fun i => s i + t i) := by
  refine ⟨h.regularFamily.add g.regularFamily d, ?_⟩
  obtain ⟨U, c, f⟩ := h.uniformlyBounded
  obtain ⟨W, e, k⟩ := g.uniformlyBounded
  exact ⟨_, c.union e, fun i _ m => Or.imp (fun m => f i m) (fun m => k i m) (Apart.add_sub m)⟩

lemma TangleFamily.add {s t : J → ConormalField Space} (h : TangleFamily s) (g : TangleFamily t)
    (d : ∀ i, Apart (s i) (t i)) : TangleFamily (fun i => s i + t i) :=
  ⟨h.toBoundedFamily.add g.toBoundedFamily d, h.productEnds.add g.productEnds⟩

lemma MovieFamily.add {s t : J → ConormalField SpaceTime} (h : MovieFamily s) (g : MovieFamily t)
    (d : ∀ i, Apart (s i) (t i)) : MovieFamily (fun i => s i + t i) :=
  ⟨h.toBoundedFamily.add g.toBoundedFamily d, h.productEnds.add g.productEnds, h.side.add g.side⟩

def both (A B : OrientedBoundary) : OrientedBoundary :=
  ⟨A.n+B.n, Fin.append A.directions B.directions⟩

def nil : OrientedBoundary := ⟨0, Fin.elim0⟩

lemma HasBoundary.add {s t : ConormalField TransversePlane} (h : HasBoundary s A)
    (g : HasBoundary t B) (d : Below y₀ s t) :
    HasBoundary (s+t) (both A B) := by
  obtain ⟨p, m, o, e⟩ := h
  obtain ⟨q, n, b, f⟩ := g
  have Pm (i) : p i ∈ support s := m.symm ▸ mem_range_self _
  have Qn (i) : q i ∈ support t := n.symm ▸ mem_range_self _
  unfold both
  refine ⟨Fin.append p q, ?_, ?_, ?_⟩
  · rw [d.apart.union, m, n]
    apply Subset.antisymm
    · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨Fin.castAdd B.n i, Fin.append_left ..⟩
      · exact ⟨Fin.natAdd A.n i, Fin.append_right ..⟩
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases ?_ ?_ i
    · intro j; rw [Fin.append_left]; exact Or.inl (mem_range_self _)
    · intro j; rw [Fin.append_right]; exact Or.inr (mem_range_self _)
  · dsimp only [StrictMono]
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · refine Fin.addCases (fun j lt => ?_) (fun j _ => ?_)
      · rw [Fin.append_left, Fin.append_left]; exact o lt
      · rw [Fin.append_left, Fin.append_right]; exact d (Pm i) (Qn j)
    · refine Fin.addCases (fun j lt => ?_) (fun j lt => ?_)
      · change A.n + i.val < j.val at lt
        omega
      · rw [Fin.append_right, Fin.append_right]; exact b (Nat.lt_of_add_lt_add_left lt)
  · dsimp only
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simp only [Fin.append_left, d.apart.fst (Pm i)]
      exact e i
    · simp only [Fin.append_right, d.apart.snd (Qn i)]
      exact f i

lemma PreservesOrder.add {s t : ConormalField Space} (h : PreservesOrder s A)
    (g : PreservesOrder t B)
    (d : Apart s t) (b : ∀ x, Below y₀ (restrict s x) (restrict t x)) :
    PreservesOrder (s+t) (both A B) := by
  intro x; rw [restrict_add]; refine ⟨(h x).1.add (g x).1 (b x), fun p m => ?_⟩
  rw [(d.edge x).union]
  exact Or.imp ((h x).2 p) ((g x).2 p) (Apart.add_sub m)

variable {A' B' : OrientedBoundary}

abbrev Tangle.lower (X : Tangle A B) (Y : Tangle A' B') := Below y₁ X.field Y.field

def Tangle.pair (X : Tangle A B) (Y : Tangle A' B') (d : X.lower Y) :
    Tangle (both A A') (both B B') :=
  ⟨X.field + Y.field, X.tangleFamily.add Y.tangleFamily (fun _ => d.apart),
    X.west.add Y.west (Below.edge d (-1)), X.east.add Y.east (Below.edge d 1)⟩

variable {X Y : Tangle A B} {U W : Tangle A' B'}

abbrev Movie.lower (m : Movie X Y) (n : Movie U W) := Below y₂ m.field n.field

lemma Movie.lower.bot {m : Movie X Y} {n : Movie U W} (d : m.lower n) : X.lower U := by
  unfold Tangle.lower; rw [← m.bottom, ← n.bottom]; exact Below.edge d _

lemma Movie.lower.top {m : Movie X Y} {n : Movie U W} (d : m.lower n) : Y.lower W := by
  unfold Tangle.lower; rw [← m.top_eq, ← n.top_eq]; exact Below.edge d _

def Movie.pair (m : Movie X Y) (n : Movie U W) (d : m.lower n) :
    Movie (X.pair U d.bot) (Y.pair W d.top) :=
  ⟨m.field + n.field, m.movieFamily.add n.movieFamily (fun _ => d.apart),
    m.west.add n.west (d.apart.transpose.edge (-1)) (Below.edge (Below.edge d.transpose (-1))),
    m.east.add n.east (d.apart.transpose.edge 1) (Below.edge (Below.edge d.transpose 1)),
    by have b := congrArg₂ (· + ·) m.bottom n.bottom; exact b,
    by have b := congrArg₂ (· + ·) m.top_eq n.top_eq; exact b⟩

lemma Tangle.IsFamily.pair {X : J → Tangle A B} {Y : J → Tangle A' B'}
    (h : Tangle.IsFamily X) (g : Tangle.IsFamily Y) (d : ∀ i, (X i).lower (Y i)) :
    Tangle.IsFamily (fun i => (X i).pair (Y i) (d i)) :=
  h.tangleFamily.add g.tangleFamily (fun i => (d i).apart)

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
