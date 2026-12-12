import OAI.Geometry.Skein.Cylinder.PhaseAdjustment
import OAI.Geometry.Skein.DiskDensity.Refinement

/-!
A layout is realized by the framed pieces on its tiles and product framings in the intervening gaps.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open LittleDisks

variable {P : Topology.Prism}
  {I J : Type} {X : I → Manifold.Collars.OrientedManifold 2} {Y : J →
      Manifold.Collars.OrientedManifold 2} {Z : Manifold.Collars.OrientedManifold 2}
  {p : P}

abbrev heightRange : Set ℝ := Icc (-1) 1

lemma west_heightRange : -1 ∈ heightRange := ⟨le_rfl, by norm_num⟩

lemma east_heightRange : 1 ∈ heightRange := ⟨by norm_num, le_rfl⟩

namespace SlotTile

variable (r : SlotTile P X Z)

abbrev framePost (p : P) := (r.box.rect p).post

lemma body_heightRange (p : P) : r.body p ⊆ heightRange :=
  Icc_subset_Icc (r.left p) (r.right p)

lemma f_body {x : ℝ} : (r.interval p).f x ∈ r.body p ↔ x ∈ heightRange :=
  and_congr (r.interval p).mono.le_iff_le (r.interval p).mono.le_iff_le

lemma f_core {x : ℝ} : (r.interval p).f x ∈ r.core p ↔ x ∈ Ioo (-1) 1 :=
  and_congr (r.interval p).mono.lt_iff_lt (r.interval p).mono.lt_iff_lt

variable (t : SlotTile P Y Z) (s : SlotTile P X (Y t.i))

lemma insert_framePost (p : P) : (t.insert s).framePost p = (s.framePost p).comp (t.framePost p) :=
  Rect.post_seq (s.box.rect p) (t.box.rect p)

lemma insert_lo (p : P) : (t.insert s).lo p = (t.interval p).f (s.lo p) :=
  LittleDisk.lo_mul ..

lemma insert_hi (p : P) : (t.insert s).hi p = (t.interval p).f (s.hi p) :=
  LittleDisk.hi_mul ..

lemma insert_body {x : ℝ} : (t.interval p).f x ∈ (t.insert s).body p ↔ x ∈ s.body p := by
  rw [body, insert_lo, insert_hi]
  exact and_congr (t.interval p).mono.le_iff_le (t.interval p).mono.le_iff_le

end SlotTile

open TransverseSlice

/-- Reads as the straight frame d here. -/
def Level (w : DiskDensity.Frame Z) (t : ℝ) (d : TangleCategory.Frame Z.toOpenManifold) :=
  ∀ z, w (z, t) = productFrame Z.toOpenManifold d (z, t)

lemma Level.slice {w : DiskDensity.Frame Z} {t : ℝ} {d : TangleCategory.Frame Z.toOpenManifold}
    (h : Level w t d) :
    sliceW w t = d := slice_through h

lemma Straight.level {w : DiskDensity.Frame Z} {K : Set ℝ} {x y : ℝ}
    (h : DiskDensity.Straight w K) (hx : x ∈ K) (hy : y ∈ K) :
    Level w y (sliceW w x) :=
  h.matches_height hx _ hy

lemma level_back (r : SlotTile P X Z) (p : P) (d : TangleCategory.Frame Z.toOpenManifold) :
    pullFrame (infiniteCylinder _) (r.framePost p).f (productFrame Z.toOpenManifold d) =
      productFrame (X r.i).toOpenManifold (pullFrame _ (r.place p).f d) := by
  funext z
  exact (((r.framePost p).smoothAt z).smoothAt.pullFrame_comp smoothAt_fst d).trans
    (smoothAt_fst.pullFrame_comp (place_here (r.place p) _).smoothAt d).symm

structure FitsTile (r : SlotTile P X Z) (p : P) (u : DiskDensity.Frame (X r.i))
    (w : DiskDensity.Frame Z) :
    Prop where
  pack : ∀ z, z.2 ∈ r.body p → z ∈ TangleCategory.support w → z.1 ∈ r.image p
  read : SameOn u (pullFrame (infiniteCylinder _) (r.framePost p).f w) heightRange

namespace FitsTile

variable {r : SlotTile P X Z} {u : DiskDensity.Frame (X r.i)} {w w' : DiskDensity.Frame Z}

lemma off (h : FitsTile r p u w) (z) (hz : z.2 ∈ r.body p) (hy : z.1 ∉ r.image p) :
    w z = 0 :=
  not_not.mp fun ne => hy (h.pack z hz ne)

lemma same (h : FitsTile r p u w) (h' : FitsTile r p u w') :
    SameOn w w' (r.body p) := by
  suffices ∀ z, z.2 ∈ r.body p → w z = w' z from fun _ hz _ => this _ hz
  intro z hz
  by_cases hy : z.1 ∈ r.image p
  · obtain ⟨x, rfl⟩ := ((r.box.rect p).post_range z).mpr hy
    have hx := r.f_body.mp hz
    exact ((r.framePost p).smoothAt x).cancel.mp ((h.read _ hx _).symm.trans (h'.read _ hx _))
  exact (h.off z hz hy).trans (h'.off z hz hy).symm

lemma back_level (h : FitsTile r p u w) {x : ℝ} (hx : x ∈ heightRange)
    {d : TangleCategory.Frame Z.toOpenManifold} (hd : Level w ((r.interval p).f x) d) :
    Level u x (pullFrame _ (r.place p).f d) := by
  intro y
  rw [h.read _ hx, ← level_back]
  exact pullFrame_mono (hd _)

lemma send_level (h : FitsTile r p u w) {x : ℝ} (hx : x ∈ heightRange)
    (d : Configuration (X r.i)) (hd : Level u x d.w) :
    Level w ((r.interval p).f x) (pushConfig (r.place p) d).w := by
  intro y
  by_cases hy : y ∈ r.image p
  · obtain ⟨z, rfl⟩ := hy
    refine ((r.framePost p).smoothAt (z, x)).cancel.mp ?_
    rw [← h.read _ hx, level_back, pushConfig_read]
    exact hd z
  rw [h.off _ (r.f_body.mpr hx) hy]
  exact pullFrame_mono (b := 0) (pushConfig_off hy d).symm

lemma factor {t : SlotTile P Y Z} {s : SlotTile P X (Y t.i)}
    {u : DiskDensity.Frame (X s.i)} {v : DiskDensity.Frame (Y t.i)}
    (h : FitsTile (t.insert s) p u w) (i : FitsTile t p v w) :
    FitsTile s p u v := by
  constructor
  · intro z hz hv
    have hw : (t.framePost p).f z ∈ TangleCategory.support w := by
      intro e
      exact hv ((i.read _ (s.body_heightRange p hz) _).trans (pullFrame_mono (b' := 0) e))
    obtain ⟨x, he⟩ := h.pack _ ((t.insert_body s).mpr hz) hw
    exact ⟨x, (t.place p).inj he⟩
  · intro x hx y
    rw [h.read _ hx y, t.insert_framePost]
    exact (((s.framePost p).smoothAt (y, x)).smoothAt.pullFrame_comp
      ((t.framePost p).smoothAt _).smoothAt w).symm.trans (pullFrame_mono
        (i.read _ (s.body_heightRange p (s.f_body.mpr hx)) _).symm)

end FitsTile

/-- A track starting at a, continuing to 1. Across any closed gap in this range, w is straight. -/
structure RealizesTiles (l : List (SlotTile P X Z)) (p : P)
    (u : ∀ i, DiskDensity.Frame (X i)) (w : DiskDensity.Frame Z) (a : ℝ) : Prop where
  sorted : l.Pairwise SlotTile.Before
  le : a ≤ 1
  left : ∀ r ∈ l, a ≤ r.lo p
  fitsTile : ∀ r ∈ l, FitsTile r p (u r.i) w
  gap {x y : ℝ} (ax : a ≤ x) (xy : x ≤ y) (hy : y ≤ 1)
    (free : ∀ r ∈ l, r.hi p ≤ x ∨ y ≤ r.lo p) :
    DiskDensity.Straight w (Icc x y)

abbrev Runs (l : List (SlotTile P X Z)) (p : P)
    (u : ∀ i, DiskDensity.Frame (X i)) (w : DiskDensity.Frame Z) :=
  RealizesTiles l p u w (-1)

namespace RealizesTiles

variable {l : List (SlotTile P X Z)} {u : ∀ i, DiskDensity.Frame (X i)} {w w' : DiskDensity.Frame Z}
  {a : ℝ} {r : SlotTile P X Z}

lemma head_fitsTile (h : RealizesTiles (r :: l) p u w a) : FitsTile r p (u r.i) w :=
  h.fitsTile _ List.mem_cons_self

lemma head_base (h : RealizesTiles (r :: l) p u w a) : a ≤ r.lo p :=
  h.left _ List.mem_cons_self

lemma tail (h : RealizesTiles (r :: l) p u w a) : RealizesTiles l p u w (r.hi p) where
  sorted := (List.pairwise_cons.mp h.sorted).2
  le := r.right p
  left s hs := (List.pairwise_cons.mp h.sorted).1 s hs p
  fitsTile s hs := h.fitsTile s (List.mem_cons_of_mem _ hs)
  gap ax xy hy free := h.gap
    (h.head_base.trans ((r.lt p).le.trans ax)) xy hy
    (List.forall_mem_cons.mpr ⟨Or.inl ax, free⟩)

lemma head (h : RealizesTiles (r :: l) p u w a) : DiskDensity.Straight w (Icc a (r.lo p)) :=
  h.gap le_rfl h.head_base ((r.lt p).le.trans (r.right p))
    (List.forall_mem_cons.mpr ⟨Or.inr le_rfl,
      fun s hs => Or.inr ((r.lt p).le.trans (h.tail.left s hs))⟩)

lemma nil (h : RealizesTiles ([] : List (SlotTile P X Z)) p u w a) :
    DiskDensity.Straight w (Icc a 1) :=
  h.gap le_rfl h.le le_rfl (by simp)

private lemma straight_same {K : Set ℝ} (h : DiskDensity.Straight w K)
    (h' : DiskDensity.Straight w' K)
    (ha : a ∈ K) (e : sliceW w a = sliceW w' a) : SameOn w w' K := by
  intro x hx z
  rw [h.matches_height ha x hx z, h'.matches_height ha x hx z, e]

lemma same (h : RealizesTiles l p u w a) (h' : RealizesTiles l p u w' a)
    (e : sliceW w a = sliceW w' a) :
    SameOn w w' (Icc a 1) := by
  induction l generalizing a with
  | nil => exact straight_same h.nil h'.nil (left_mem_Icc.mpr h.le) e
  | cons r l ih =>
    intro x hx
    rcases le_total x (r.lo p) with ha|ha
    · exact straight_same h.head h'.head (left_mem_Icc.mpr h.head_base) e x ⟨hx.1, ha⟩
    have k := h.head_fitsTile.same h'.head_fitsTile
    rcases le_total x (r.hi p) with hb|hb
    · exact k x ⟨ha, hb⟩
    exact ih h.tail h'.tail (slice_eq (k _ (r.hi_body p))) x ⟨hb, hx.2⟩

end RealizesTiles

lemma runs_factor
    {b : List (SlotTile P Y Z)} {c : ∀ j, List (SlotTile P X (Y j))}
    {u : ∀ i, DiskDensity.Frame (X i)} {v : ∀ j, DiskDensity.Frame (Y j)} {w : DiskDensity.Frame Z}
    (ha : Runs (InputRect.sub b c) p u w) (hb : Runs b p v w)
    {t : SlotTile P Y Z} (ht : t ∈ b) (hc : (c t.i).Pairwise SlotTile.Before) :
    Runs (c t.i) p u (v t.i) := by
  refine ⟨hc, by norm_num, fun s _ => s.left _, fun s hs => ?_, ?_⟩
  · exact (ha.fitsTile (t.insert s) ((SlotTile.mem_sub ..).mpr ⟨t, ht, s, hs, rfl⟩)).factor
      (hb.fitsTile t ht)
  intro x y ax xy hy free
  let f := (t.interval p).f
  have l : t.lo p ≤ f x := (t.interval p).mono.monotone ax
  have r : f y ≤ t.hi p := (t.interval p).mono.monotone hy
  suffices st : DiskDensity.Straight w (Icc (f x) (f y)) by
    obtain ⟨d, hd⟩ := st
    exact ⟨_, fun z hz => (hb.fitsTile t ht).back_level
      ⟨ax.trans hz.1, hz.2.trans hy⟩ (hd _ ⟨(t.interval p).mono.monotone hz.1,
        (t.interval p).mono.monotone hz.2⟩)⟩
  refine ha.gap ((t.left p).trans l) ((t.interval p).mono.monotone xy)
    (r.trans (t.right p)) ?_
  intro q hq
  obtain ⟨t', ht', s, hs, rfl⟩ := (SlotTile.mem_sub ..).mp hq
  by_cases e : t' = t
  · subst t'
    rw [SlotTile.insert_hi, SlotTile.insert_lo]
    exact (free s hs).imp (fun h => (t.interval p).mono.monotone h)
      (fun h => (t.interval p).mono.monotone h)
  rcases (Layout.basic _ hb.sorted).strictlyOrdered ht' ht e with h|h
  · exact Or.inl (((t'.interval p).nest_hi _).trans ((h p).trans l))
  · exact Or.inr (r.trans ((h p).trans ((t'.interval p).nest_lo _)))

lemma MultiLayout.Binds.runs
    {n m k : ℕ} {X : Fin n → Manifold.Collars.OrientedManifold 2} {Y : Fin m →
        Manifold.Collars.OrientedManifold 2} {Z : Fin k → Manifold.Collars.OrientedManifold 2}
    {a : MultiLayout P X Z} {b : MultiLayout P Y Z} {c : MultiLayout P X Y}
    {u : ∀ i, DiskDensity.Frame (X i)} {v : ∀ j, DiskDensity.Frame (Y j)} {w : ∀ j,
        DiskDensity.Frame (Z j)}
    (h : a.Binds b c) (ha : ∀ j, Runs (a.rows j) p u (w j))
    (hb : ∀ j, Runs (b.rows j) p v (w j)) :
    ∀ j, Runs (c.rows j) p u (v j) := by
  intro j
  obtain ⟨k, t, ht, rfl⟩ := b.occurs j
  exact runs_factor ((h k).symm ▸ ha k) (hb k) ht (c.sorted _)

variable {w : DiskDensity.Frame Z}

lemma Straight.join {x y z : ℝ} (h : DiskDensity.Straight w (Icc x y))
    (h' : DiskDensity.Straight w (Icc y z)) (hx : x ≤ y) (hz : y ≤ z) :
    DiskDensity.Straight w (Icc x z) := by
  refine ⟨sliceW w y, fun t ht => ?_⟩
  rcases le_total t y with hy|hy
  · exact h.level (right_mem_Icc.mpr hx) ⟨ht.1, hy⟩
  · exact h'.level (left_mem_Icc.mpr hz) ⟨hy, ht.2⟩

private lemma strip_join {x y z u t ε : ℝ}
    (l : DiskDensity.Straight w (Icc x y)) (m : DiskDensity.Straight w (Icc y z))
      (r : DiskDensity.Straight w (Icc z u))
    (xy : x ≤ y) (yz : y ≤ z) (zu : z ≤ u)
    (lo : x ≤ t - ε) (hi : t + ε ≤ u) :
    DiskDensity.Straight w (strip t ε) := by
  refine ((l.join m xy yz).join r (xy.trans yz) zu).mono ?_
  rw [strip, Real.ball_eq_Ioo]
  exact Ioo_subset_Icc_self.trans (Icc_subset_Icc lo hi)

private lemma RealizesTiles.strip {l : List (SlotTile P X Z)} {u : ∀ i, DiskDensity.Frame (X i)}
    {a x y t ε : ℝ} (h : RealizesTiles l p u w a) (he : 0 ≤ ε)
    (caps : ∀ r ∈ l, DiskDensity.Straight w (Icc (r.lo p) (r.lo p + ε)) ∧
      DiskDensity.Straight w (Icc (r.hi p - ε) (r.hi p)))
    (gap : ∀ r ∈ l, t ∉ r.core p)
    (left : DiskDensity.Straight w (Icc x a)) (right : DiskDensity.Straight w (Icc 1 y))
    (lx : x ≤ a) (ry : 1 ≤ y)
    (tx : x ≤ t - ε) (ty : t + ε ≤ y) :
    DiskDensity.Straight w (strip t ε) := by
  induction l generalizing a x with
  | nil => exact strip_join left h.nil right lx h.le ry tx ty
  | cons r l ih =>
    obtain ⟨⟨hl, hr⟩, caps'⟩ := List.forall_mem_cons.mp caps
    obtain ⟨gt, gap'⟩ := List.forall_mem_cons.mp gap
    rcases le_or_gt t (r.lo p) with k|k
    · exact strip_join left h.head hl lx h.head_base (le_add_of_nonneg_right he)
        tx (add_le_add_left k _)
    have i : r.hi p ≤ t := le_of_not_gt fun j => gt ⟨k, j⟩
    exact ih h.tail caps' gap' hr (sub_le_self _ he) (sub_le_sub_right i ε)

lemma FitsTile.image {r : SlotTile P X Z} {u : DiskDensity.Frame (X r.i)}
    (h : FitsTile r p u w) {x y : ℝ} (hx : -1 ≤ x) (hy : y ≤ 1)
    (d : Configuration (X r.i)) (hd : ∀ t ∈ Icc x y, Level u t d.w) :
    DiskDensity.Straight w (Icc ((r.interval p).f x) ((r.interval p).f y)) := by
  refine ⟨(pushConfig (r.place p) d).w, fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ := (show Surjective (r.interval p).f from fun t => ⟨_, (r.interval p).f_inv t⟩) t
  have i : t ∈ Icc x y :=
    ⟨(r.interval p).mono.le_iff_le.mp ht.1, (r.interval p).mono.le_iff_le.mp ht.2⟩
  exact h.send_level ⟨hx.trans i.1, i.2.trans hy⟩ d (hd t i)

def StraightNearEnds (W : P → DiskDensity.Frame Z) :=
  ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ p,
    (∃ a : Configuration Z, ∀ t ≤ -d, Level (W p) t a.w) ∧
    (∃ b : Configuration Z, ∀ t, d ≤ t → Level (W p) t b.w)

lemma SlotTile.interval_f_ct (r : SlotTile P X Z) (x : ℝ) :
    Continuous (fun p => (r.interval p).f x) :=
  (height_center _).add ((height_radius _).smul continuous_const)

lemma SlotTile.wide (r : SlotTile P X Z) {x y : ℝ} (lt : x < y) :
    ∀ᶠ ε in widths, ∀ p, ε < (r.interval p).f y - (r.interval p).f x := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn ⟨P.point, mem_univ _⟩
    ((r.interval_f_ct y).sub (r.interval_f_ct x)).continuousOn
  filter_upwards [widths_small (sub_pos.mpr ((r.interval q).mono lt))] with ε he p
  exact he.trans_le (hq (mem_univ p))

variable {W : P → DiskDensity.Frame Z}

lemma StraightNearEnds.caps (r : SlotTile P X Z) {U : P → DiskDensity.Frame (X r.i)}
    (h : StraightNearEnds U)
    (feed : ∀ p, FitsTile r p (U p) (W p)) :
    ∀ᶠ ε in widths, ∀ p,
      DiskDensity.Straight (W p) (Icc (r.lo p) (r.lo p + ε)) ∧
      DiskDensity.Straight (W p) (Icc (r.hi p - ε) (r.hi p)) := by
  obtain ⟨d, pos, lt, k⟩ := h
  filter_upwards [r.wide (neg_lt_neg lt), r.wide lt] with ε l u p
  obtain ⟨⟨a, A⟩, ⟨b, B⟩⟩ := k p
  refine ⟨(FitsTile.image (y := -d) (feed p) le_rfl (by linarith)
    a (fun t ht => A t ht.2)).mono (Icc_subset_Icc le_rfl ?_),
    (FitsTile.image (x := d) (feed p) (by linarith) le_rfl
    b (fun t ht => B t ht.1)).mono (Icc_subset_Icc ?_ le_rfl)⟩
  · change (r.interval p).f (-1) + ε ≤ _
    linarith [l p]
  · change _ ≤ (r.interval p).f 1 - ε
    linarith [u p]

structure Framed (l : List (SlotTile P X Z)) (W : P → DiskDensity.Frame Z) : Prop where
  pack : ∀ r ∈ l, ∀ (p : P) z, z.2 ∈ r.body p → z ∈ TangleCategory.support (W p) → z.1 ∈ r.image p
  straight : ∀ᶠ ε in widths, ∀ p t, (∀ r ∈ l, t ∉ r.core p) → DiskDensity.Straight (W p) (strip t ε)

lemma framed_runs {l : List (SlotTile P X Z)} {U : ∀ i, P → DiskDensity.Frame (X i)}
    (hu : ∀ i, StraightNearEnds (U i)) (hw : StraightNearEnds W)
    (run : ∀ p, Runs l p (fun i => U i p) (W p)) : Framed l W := by
  refine ⟨fun r hr p => ((run p).fitsTile r hr).pack, ?_⟩
  filter_upwards [widths_pos, (eventually_all_finite l.finite_toSet).mpr
    (fun r hr => (hu r.i).caps r fun p => (run p).fitsTile r hr)] with ε he cap p t gap
  obtain ⟨d, _, lt, k⟩ := hw
  obtain ⟨⟨a, A⟩, ⟨b, B⟩⟩ := k p
  exact (run p).strip he.le (fun r hr => cap r hr p) gap
    ⟨_, fun _ hx => A _ (hx.2.trans (neg_le_neg lt.le))⟩
    ⟨_, fun _ hx => B _ (lt.le.trans hx.1)⟩
    (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)

lemma Framed.runs {l : List (SlotTile P X Z)} (h : Framed l W)
    (s : l.Pairwise SlotTile.Before) {u : ∀ i, DiskDensity.Frame (X i)}
    (feed : ∀ r ∈ l, FitsTile r p (u r.i) (W p)) :
    Runs l p u (W p) := by
  refine ⟨s, by norm_num, fun r _ => r.left _, feed, ?_⟩
  intro x y _ xy _ free
  obtain ⟨ε, he, k⟩ := widths_exists h.straight
  have st (t) (ht : t ∈ Icc x y) : DiskDensity.Straight (W p) (strip t ε) := by
    apply k
    intro r hr ht'
    rcases free r hr with f|f
    · exact ht'.2.not_ge (f.trans ht.1)
    · exact ht'.1.not_ge (ht.2.trans f)
  let : TopologicalSpace (TangleCategory.Frame Z.toOpenManifold) := ⊥
  let : DiscreteTopology (TangleCategory.Frame Z.toOpenManifold) := ⟨rfl⟩
  have ct : ContinuousOn (sliceW (W p)) (Icc x y) := by
    intro t ht U hU
    apply mem_nhdsWithin_of_mem_nhds
    refine mem_of_superset (Metric.ball_mem_nhds t he) fun z hz => ?_
    change sliceW (W p) z ∈ U
    rw [(st t ht).eq hz (strip_self he)]
    exact mem_of_mem_nhds hU
  refine ⟨sliceW (W p) x, fun t ht => ?_⟩
  rw [isPreconnected_Icc.constant ct (left_mem_Icc.mpr xy) ht]
  exact (st t ht).level (strip_self he) (strip_self he)

lemma framed_pre (ρ : J → I) (l : List (SlotTile P (X ∘ ρ) Z)) :
    Framed (l.map (InputRect.pre X ρ)) W ↔ Framed l W := by
  constructor
  · intro h
    refine ⟨fun r hr => h.pack _ (List.mem_map_of_mem hr), h.straight.mono
      fun _ k p t a => k p t ?_⟩
    intro _ h0
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h0
    exact a r hr
  · intro h
    refine ⟨?_, h.straight.mono fun _ k p t a => k p t fun r hr =>
      a _ (List.mem_map_of_mem hr)⟩
    intro _ h0
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h0
    exact h.pack r hr

/-- Slot field of a stack. -/
def windows (l : List (SlotTile P X Z)) (p : P) : Set (Z.X × ℝ) :=
  {z | ∃ r ∈ l, z.1 ∈ r.image p ∧ z.2 ∈ r.core p}

lemma windows_pre (ρ : J → I) (l : List (SlotTile P (X ∘ ρ) Z)) (p : P) :
    windows (l.map (InputRect.pre X ρ)) p = windows l p := by
  ext z
  constructor
  · rintro ⟨_, h, j⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact ⟨r, hr, j⟩
  · rintro ⟨_, hr, j⟩
    exact ⟨_, List.mem_map_of_mem hr, j⟩

lemma strictlyCompatible_iff_framed {ι : Type} {h : PhaseMode} {s : Slots h ι}
    {e : P → Cylinder.Boundary h Z}
    (a : Layout P X Z) (f : DiskDensity.PlacementFamily s P e) :
    StrictlyCompatible a f ↔ Framed a.rows f.frame ∧ ∀ p, f.slotRegion p ⊆ windows a.rows p := by
  constructor
  · intro g
    refine ⟨⟨fun _ hr _ _ ht hz => g.packs _ hr _ _ ht (Or.inl hz),
      g.straight.mono fun _ j _ _ gap => j _ _ gap (notMem_empty _)⟩, fun p z hz => ?_⟩
    obtain ⟨r, hr, ht⟩ := a.slotTile (g.avoids p z hz)
    exact ⟨r, hr, g.packs r hr p z (Ioo_subset_Icc_self ht) (Or.inr hz), ht⟩

  · rintro ⟨g, h⟩
    refine strictlyCompatible_of ?_ ?_ g.straight
    · rintro r hr p z ht (w|s)
      · exact g.pack _ hr _ _ ht w
      obtain ⟨r', hr', i, j⟩ := h p s
      obtain rfl := a.disjoint hr hr' ht j
      exact i
    · intro p z hv gap
      obtain ⟨r, hr, _, ht⟩ := h p hv
      exact gap r hr ht

end

end OAI.Geometry.Skein.DiskDensity
