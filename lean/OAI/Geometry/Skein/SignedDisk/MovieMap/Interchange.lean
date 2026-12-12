import OAI.Geometry.Skein.SignedDisk.MovieMap.MovingEnds

/-!
Separation of the supports gives the associativity, unit and interchange comparisons for
juxtaposition.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

def Under (U V : Set TransversePlane) : Prop := ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ V → x.1 < y.1

lemma Under.mono {U V U' V'} (h : Under U V) (i : U' ⊆ U) (j : V' ⊆ V) :
    Under U' V' :=
  fun _ x _ y => h (i x) (j y)

lemma Under.left {U V W} (h : Under U W) (k : Under V W) : Under (U ∪ V) W :=
  fun _ x _ y => x.elim (h · y) (k · y)

lemma Under.right {U V W} (h : Under U V) (k : Under U W) : Under U (V ∪ W) :=
  fun _ x _ y => y.elim (h x ·) (k x ·)

variable {p : Tangle C D} {z' : Tangle L R}

lemma Tangle.lower.under (d : u.lower p) : Under u.range p.range := by
  rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩
  exact d m n

lemma Under.lower (d : Under u.range p.range) : u.lower p :=
  fun _ m _ n => d ⟨_, m, rfl⟩ ⟨_, n, rfl⟩

lemma Juxtaposed.range (h : Juxtaposed u p z') : z'.range = u.range ∪ p.range := by
  unfold Tangle.range; rw [h.conormalField, h.gap.apart.union, image_union]

lemma Tangle.range_slab (u : Tangle A B) {q} (m : q ∈ u.range) :
    ∃ x ∈ Icc (-1 : ℝ) 1, (x, q) ∈ support u.field := by
  obtain ⟨d, g, h, k⟩ := u.tangleFamily.productEnds
  rcases m with ⟨⟨x, q⟩, m, rfl⟩
  rcases le_or_gt (-1) x with l|l; swap
  · exact ⟨-1, left_mem_Icc.mpr (by norm_num),
      support_restrict ((h 0 x (by linarith)).mem.mp m)⟩
  rcases le_or_gt x 1 with r|r
  · exact ⟨_, ⟨l, r⟩, m⟩
  exact ⟨1, right_mem_Icc.mpr (by norm_num),
    support_restrict ((k 0 x (by linarith)).mem.mp m)⟩

lemma Subinterval.send_here (a : Subinterval) {x q} (m : (x, q) ∈ support u.field) :
    (a.atX x, q) ∈ support (a.send u.field) := by
  rw [Scale.support_send]
  change (a.read (a.atX x), q) ∈ _
  rw [Scale.read_at]; exact m

lemma Tangle.range_stack (u : Tangle A B) (r : Tangle B C) (e a) :
    (u.stack r e a).range = u.range ∪ r.range := by
  have h := tangle_mate u r e
  apply Subset.antisymm
  · rintro _ ⟨⟨x, q⟩, m, rfl⟩
    change _ ∈ support (a.join u.field r.field) at m
    rcases h.either a x with i|i <;> rw [mem_support,i,← mem_support,Scale.support_send] at m
    · exact Or.inl ⟨_, m, rfl⟩
    · exact Or.inr ⟨_, m, rfl⟩
  rintro q (m | m)
  · obtain ⟨x, g, f⟩ := u.range_slab m
    refine ⟨(a.left.atX x, q), ?_, rfl⟩
    change _ ∈ support (a.join u.field r.field)
    rw [mem_support, h.left ((a.left.mono.monotone g.2).trans a.gap)]
    exact a.left.send_here f
  · obtain ⟨x, g, f⟩ := r.range_slab m
    refine ⟨(a.right.atX x, q), ?_, rfl⟩
    change _ ∈ support (a.join u.field r.field)
    rw [mem_support, h.right (a.gap.trans (a.right.mono.monotone g.1))]
    exact a.right.send_here f

lemma Tangle.lower.routes (d : u.lower p) : ∃ (i : Sharpening u) (j : Sharpening p), i.Gap j := by
  obtain ⟨_, _, m, n, e, h, k, s, t, g⟩ := d.reach
  obtain ⟨_, a⟩ := s.readsWord; obtain ⟨_, b⟩ := t.readsWord
  exact ⟨⟨_, m, h, _, a⟩, ⟨_, n, k, _, b⟩, Isotopy.aligned.mp e, s.separate t g⟩

namespace Sharpening

def Inside (i : Sharpening u) (U : Set TransversePlane) :=
  ∀ t, (i.step t).range ⊆ U

structure Near (i : Sharpening u) (U : Set TransversePlane) (a : Subinterval) : Prop where
  inside : i.Inside U
  bound : i.sharpTangle.criticalLevels ⊆ Ioo a.lo a.hi

variable {i : Sharpening u} {j : Sharpening p} {U V W : Set TransversePlane} {a b : Subinterval}

lemma near (o : IsOpen U) (s : u.range ⊆ U) (a : Subinterval) :
    ∃ i : Sharpening u, i.Near U a := by
  obtain ⟨_, h, r, m, g, k⟩ := u.reach o s a
  obtain ⟨_, n⟩ := h.readsWord
  exact ⟨⟨_, m, g, _, n⟩, k, r⟩

lemma Near.gap (x : i.Near U a) (y : j.Near V b) (d : Under U V)
    (e : a.hi ≤ b.lo) : i.Gap j :=
  ⟨fun t => (d.mono (x.inside t) (y.inside t)).lower,
    Set.disjoint_left.mpr fun _ m n =>
      lt_asymm (x.bound m).2 (e.trans_lt (y.bound n).1)⟩

lemma Inside.stack {r : Tangle B C} {k : Sharpening r}
    (x : i.Inside U) (y : k.Inside U) (e a) :
    (i.stack k e a).Inside U := by
  intro t
  rw [Sharpening.step_stack, Tangle.range_stack]
  exact union_subset (x t) (y t)

lemma triple {r : Tangle E F} (d : u.lower p) (g : p.lower r) (h : u.lower r) :
    ∃ (i : Sharpening u) (j : Sharpening p) (k : Sharpening r), i.Gap j ∧ j.Gap k ∧ i.Gap k := by
  obtain ⟨_, _, x, y, s, t, xy⟩ := d.exists_separated_neighborhoods
  obtain ⟨_, _, y', z, t', v, yz⟩ := g.exists_separated_neighborhoods
  obtain ⟨_, _, x', z', s', v', xz⟩ := h.exists_separated_neighborhoods
  let a := AdjacentIntervals.mid
  let b := a.outer a.left
  obtain ⟨i, m⟩ := near (x.inter x') (subset_inter s s') b.left
  obtain ⟨j, n⟩ := near (y.inter y') (subset_inter t t') b.right
  obtain ⟨k, o⟩ := near (z.inter z') (subset_inter v v') a.right
  have l : b.right.hi ≤ a.right.lo := by
    change (a.left.comp a.right).atX 1 ≤ _
    rw [Subinterval.at_comp]
    exact (a.left.mono.monotone a.right.ceil).trans a.gap
  exact ⟨i, j, k,
    m.gap n (fun _ a _ b => xy _ a.1 _ b.1) b.gap,
    n.gap o (fun _ a _ b => yz _ a.2 _ b.1) l,
    m.gap o (fun _ a _ b => xz _ a.2 _ b.2)
      (b.gap.trans (b.right.order.le.trans l))⟩

end Sharpening

lemma Juxtaposed.criticalLevels_sharpening (h : Juxtaposed u p z') {i : Sharpening u}
    {j : Sharpening p} (d : i.Gap j) :
    (h.sharpening d).sharpTangle.criticalLevels = i.sharpTangle.criticalLevels ∪
      j.sharpTangle.criticalLevels := by
  induction h using Juxtaposed.reduce
  exact Tangle.criticalLevels_pair i.readsWord.sharp j.readsWord.sharp d.tip

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! y associativity and units. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

section
namespace Juxtaposed

variable {G H K N : OrientedBoundary} {u₂ : Tangle C D} {u₃ : Tangle E F}
variable {u12 : Tangle G H} {u23 : Tangle K N} {w' : Tangle L R}

lemma gap_left (h : Juxtaposed u u₂ u12)
    {i : Sharpening u} {j : Sharpening u₂} {k : Sharpening u₃}
    (d : i.Gap j) (e : j.Gap k) (f : i.Gap k) :
    (h.sharpening d).Gap k := by
  constructor
  · intro t
    apply Under.lower
    rw [(h.step d t).range]
    exact (f.step t).under.left (e.step t).under
  rw [h.criticalLevels_sharpening]
  exact Disjoint.union_left f.separate e.separate

lemma gap_right (h : Juxtaposed u₂ u₃ u23)
    {i : Sharpening u} {j : Sharpening u₂} {k : Sharpening u₃}
    (d : i.Gap j) (e : j.Gap k) (f : i.Gap k) :
    i.Gap (h.sharpening e) := by
  constructor
  · intro t
    apply Under.lower
    rw [(h.step e t).range]
    exact (d.step t).under.right (f.step t).under
  rw [h.criticalLevels_sharpening]
  exact Disjoint.union_right d.separate f.separate

variable (h : Juxtaposed u u₂ u12) (g : Juxtaposed u12 u₃ w')
    (m : Juxtaposed u₂ u₃ u23) (n : Juxtaposed u u23 w')

abbrev trioLeft :
    WebSector.TripleSum (boundaryDegree A) (boundaryDegree C) (boundaryDegree E)
      (boundaryDegree L) :=
  ⟨_, _, h.left, m.left, g.left⟩

abbrev trioRight :
    WebSector.TripleSum (boundaryDegree B) (boundaryDegree D) (boundaryDegree F)
      (boundaryDegree R) :=
  ⟨_, _, h.right, m.right, g.right⟩

include h g in
lemma outer_separation : u.lower u₃ := by
  have d := g.gap.under
  rw [h.range] at d
  exact (d.mono subset_union_left (Subset.refl _)).lower

lemma baseChange_assoc :
    (sideIsos g.left g.right (h.baseChange τ) (identityIso _)).trans (g.baseChange τ) =
    (sideAssocIso (trioLeft h g m) (trioRight h g m) _ _ _).trans
      ((sideIsos n.left n.right (identityIso _) (m.baseChange τ)).trans (n.baseChange τ)) := by
  obtain ⟨i, j, k, d, e, f⟩ := Sharpening.triple h.gap m.gap (h.outer_separation g)
  have x := h.gap_left d e f
  have y := m.gap_right d e f
  exact Sharpening.compare_end (g.sharpening x) (n.sharpening y)
    (by
      intro t
      apply Tangle.ext
      rw [(g.step x t).conormalField, (n.step y t).conormalField, (h.step d t).conormalField, (m.step e t).conormalField, add_assoc])
    (((h.cert τ d _).side g.left g.right (.identityIso _)).trans (g.cert τ x _))
    ((LiftsToMarkedLayout.yAssoc (trioLeft h g m) (trioRight h g m) _ _ _).trans
      (((LiftsToMarkedLayout.identityIso _).side n.left n.right (m.cert τ e _)).trans (n.cert τ y _)))

end Juxtaposed
end

lemma via_criticalLevels (u : Tangle A A) (h : PreservesOrder u.field A) :
    u.criticalLevels = ∅ := by
  have n := via_readsWord u h
  have e : scanOrder u.criticalLevels = [] :=
    List.length_eq_zero_iff.mp (scan_length n.reads)
  ext x
  rw [← (scan_order n.sharp.finite).mem, e]
  simp

section
variable {a : Tangle A A} {b : Tangle B B} {c : Tangle C C}

lemma Juxtaposed.via (h : Juxtaposed a b c) (p : PreservesOrder a.field A)
    (q : PreservesOrder b.field B) :
    PreservesOrder c.field C := by
  rw [h.conormalField]

  rw [h.docks.1]
  exact p.add q h.gap.apart (fun x => Below.edge h.gap x)

lemma Juxtaposed.baseChange_wire (h : Juxtaposed a b c) (p : PreservesOrder a.field A)
    (q : PreservesOrder b.field B) :
    (sideIsos h.left h.right (BaseChange.wire τ a p) (BaseChange.wire τ b q)).trans
      (h.baseChange τ) =
    (sideUnitIso h.left τ).trans (BaseChange.wire τ c (h.via p q)) := by
  have d : (Sharpening.wire a p).Gap (Sharpening.wire b q) := by
    constructor
    · intro; simpa only [Sharpening.step_wire] using h.gap
    change Disjoint a.criticalLevels b.criticalLevels
    rw [via_criticalLevels a p]; exact empty_disjoint _
  exact Sharpening.compare_end (h.sharpening d) (Sharpening.wire c (h.via p q))
    (by
      intro t
      apply Tangle.ext
      rw [(h.step d t).conormalField]
      simp only [Sharpening.step_wire, h.conormalField])
    (((Sharpening.baseChange_wire τ a p _).side h.left h.right
      (Sharpening.baseChange_wire τ b q _)).trans (h.cert τ d _))
    ((LiftsToMarkedLayout.yProductRegion _ _).trans (Sharpening.baseChange_wire ..))

end

lemma empty_via : PreservesOrder Tangle.empty.field nil := Ends.empty.edge.via

lemma juxtaposed_left (u : Tangle A B) : Juxtaposed Tangle.empty u u :=
  ⟨fun _ m => (m rfl).elim, (zero_add _).symm⟩

lemma juxtaposed_right (u : Tangle A B) : Juxtaposed u Tangle.empty u :=
  ⟨fun _ _ _ m => (m rfl).elim, (add_zero _).symm⟩

lemma Sharpening.empty_gap (i : Sharpening u) : (Sharpening.wire _ empty_via).Gap i := by
  constructor
  · intro; rw [Sharpening.step_wire]; exact (juxtaposed_left _).gap
  change Disjoint Tangle.empty.criticalLevels _
  rw [via_criticalLevels _ empty_via]; exact empty_disjoint _

lemma Sharpening.empty_separated (i : Sharpening u) : i.Gap (Sharpening.wire _ empty_via) := by
  constructor
  · intro; rw [Sharpening.step_wire]; exact (juxtaposed_right _).gap
  exact i.empty_gap.separate.symm

namespace BaseChange

lemma empty_left (u : Tangle A B) :
    (sideIsos (juxtaposed_left u).left (juxtaposed_left u).right (strand τ Ends.empty)
        (identityIso _)).trans
      ((juxtaposed_left u).baseChange τ) =
    sideLeftUnitIso (u.value τ) := by
  obtain ⟨i⟩ := Sharpening.some u
  exact Sharpening.compare_end ((juxtaposed_left u).sharpening i.empty_gap) i
    (by
      intro t
      apply Tangle.ext
      rw [((juxtaposed_left u).step i.empty_gap t).conormalField, Sharpening.step_wire]
      exact zero_add _)
    (((Sharpening.baseChange_wire τ _ empty_via _).side (juxtaposed_left u).left (juxtaposed_left u).right (.identityIso _)).trans
      ((juxtaposed_left u).cert τ i.empty_gap _))
    (.yLeft _)

lemma empty_right (u : Tangle A B) :
    (sideIsos (juxtaposed_right u).left (juxtaposed_right u).right (identityIso _)
        (strand τ Ends.empty)).trans
      ((juxtaposed_right u).baseChange τ) =
    sideRightUnitIso (u.value τ) := by
  obtain ⟨i⟩ := Sharpening.some u
  exact Sharpening.compare_end ((juxtaposed_right u).sharpening i.empty_separated) i
    (by
      intro t
      apply Tangle.ext
      rw [((juxtaposed_right u).step i.empty_separated t).conormalField, Sharpening.step_wire]
      exact add_zero _)
    (((LiftsToMarkedLayout.identityIso _).side (juxtaposed_right u).left (juxtaposed_right u).right
      (Sharpening.baseChange_wire τ _ empty_via _)).trans ((juxtaposed_right u).cert τ i.empty_separated _))
    (.yRight _)

end BaseChange

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! y-layout commutes with fit/place. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {p : Tangle C D} {z' : Tangle L R}

lemma Tangle.lower.fit (d : u.lower p) (a b) : (u.fit a).lower (p.fit b) :=
  (d.under.mono (u.range_fit _) (p.range_fit _)).lower

lemma Tangle.lower.place (d : u.lower p) (a) : (u.place a).lower (p.place a) := by
  rintro ⟨x, q⟩ m ⟨y, r⟩ n
  have h := d (a.support_strand.mp m) (a.support_strand.mp n)
  exact a.y.inv.mono.lt_iff_lt.mp h

lemma Juxtaposed.place (h : Juxtaposed u p z') (a) :
    Juxtaposed (u.place a) (p.place a) (z'.place a) :=
  ⟨h.gap.place _, congrArg a.strand h.conormalField⟩

variable {i : Sharpening u} {j : Sharpening p}

lemma Sharpening.Gap.fit (d : i.Gap j) (a) : (i.fit a).Gap (j.fit a) := by
  constructor
  · intro t; rw [Sharpening.step_fit, Sharpening.step_fit]
    exact (d.step t).fit ..
  change Disjoint (i.sharpTangle.fit _).criticalLevels (j.sharpTangle.fit _).criticalLevels
  rw [Tangle.criticalLevels_fit, Tangle.criticalLevels_fit]
  exact (disjoint_image_iff a.mono.injective).mpr d.separate

lemma Sharpening.Gap.place (d : i.Gap j) (a) : (i.place a).Gap (j.place a) := by
  constructor
  · intro t; rw [Sharpening.step_place, Sharpening.step_place]
    exact (d.step t).place _
  change Disjoint (i.sharpTangle.place _).criticalLevels (j.sharpTangle.place _).criticalLevels
  rw [Tangle.criticalLevels_place, Tangle.criticalLevels_place]
  exact d.separate

lemma Juxtaposed.baseChange_place (h : Juxtaposed u p z') (a) :
    (h.baseChange τ).trans (BaseChange.place τ z' a) =
    (sideIsos h.left h.right (BaseChange.place τ u a) (BaseChange.place τ p a)).trans
      ((h.place a).baseChange τ) := by
  obtain ⟨i, j, d⟩ := h.gap.routes
  exact Sharpening.compare_end ((h.sharpening d).place a) ((h.place a).sharpening (d.place a))
    (by
      intro t
      rw [Sharpening.step_place]
      have s := (h.place a).step (d.place a) t

      apply Tangle.ext
      rw [s.conormalField, Sharpening.step_place, Sharpening.step_place]
      exact ((h.step d t).place a).conormalField)
    ((h.cert τ d _).trans ((h.sharpening d).baseChange_place τ a _))
    (((i.baseChange_place τ _ _).side h.left h.right (j.baseChange_place τ _ _)).trans
      ((h.place a).cert τ (d.place a) _))

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 60000

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG
open ResolutionCube
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T : Morita.BundledCategory}
open Projection
open Lee.Diagram (OrientedBoundary Word)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff
variable {A B C D E F L R : OrientedBoundary} {x y z : Word A B} {u v w : Tangle A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

variable (τ : WebSector.Base)
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {M : OrientedBoundary}
  {p : Tangle B C} {q : Tangle D E} {r : Tangle E F}
  {l : Tangle L M} {s : Tangle M R}
  (h : Juxtaposed u q l) (k : Juxtaposed p r s)
  (e : u.rightEnd = p.leftEnd) (d : q.rightEnd = r.leftEnd) (a : AdjacentIntervals)

lemma Juxtaposed.meet (h : Juxtaposed u q l) (k : Juxtaposed p r s)
    (e : u.rightEnd = p.leftEnd) (d : q.rightEnd = r.leftEnd) :
    l.rightEnd = s.leftEnd := by rw [h.east,k.west,e,d]

lemma Juxtaposed.stack (g : (u.stack p e a).lower (q.stack r d a)) :
    Juxtaposed (u.stack p e a) (q.stack r d a) (l.stack s (h.meet k e d) a) := by
  refine ⟨g, ?_⟩
  change a.join l.field s.field = _
  rw [h.conormalField, k.conormalField]
  exact a.join_add _ _ _ _

namespace Sharpening

private lemma separated_l {x : Tangle A B} {y : Tangle C D} :
    Disjoint (x.fit a.left).criticalLevels (y.fit a.right).criticalLevels :=
  Set.disjoint_left.mpr fun _ m n =>
    lt_asymm (Tangle.width_fit m).2 (a.gap.trans_lt (Tangle.width_fit n).1)

lemma grid (g : (u.stack p e a).lower (q.stack r d a)) :
    ∃ (i : Sharpening u) (j : Sharpening p) (f : Sharpening q) (n : Sharpening r),
      i.Gap f ∧ j.Gap n ∧ (i.stack j e a).Gap (f.stack n d a) := by
  obtain ⟨_, _, o, w, x, y, z⟩ := g.exists_separated_neighborhoods
  rw [Tangle.range_stack, union_subset_iff] at x y
  obtain ⟨i, b⟩ := near o x.1 a.left
  obtain ⟨j, c⟩ := near o x.2 a.left
  obtain ⟨f, t⟩ := near w y.1 a.right
  obtain ⟨n, m⟩ := near w y.2 a.right
  have Z : Under _ _ := fun _ x _ y => z _ x _ y
  have L := b.gap t Z a.gap
  have R := c.gap m Z a.gap
  refine ⟨i, j, f, n, L, R,
    fun h => (Z.mono (b.inside.stack c.inside _ _ h) (t.inside.stack m.inside _ _ h)).lower,
    ?_⟩
  dsimp only [Sharpening.stack]
  rw [Tangle.criticalLevels_stack, Tangle.criticalLevels_stack]
  exact Disjoint.union_left
    (Disjoint.union_right (L.fit a.left).separate (separated_l a))
    (Disjoint.union_right (separated_l a).symm (R.fit a.right).separate)

end Sharpening

lemma Juxtaposed.baseChange_stack (g : (u.stack p e a).lower (q.stack r d a)) :
    (sideIsos h.left k.right (BaseChange.stack τ u p e a) (BaseChange.stack τ q r d a)).trans
      ((h.stack k e d a g).baseChange τ) =
    (interchangeIso h.left h.right k.right _ _ _ _).trans
      ((stackIsos (h.baseChange τ) (k.baseChange τ)).trans (BaseChange.stack τ l s
            (h.meet k e d) a)) := by
  obtain ⟨i, j, f, n, x, y, z⟩ := Sharpening.grid e d a g
  exact Sharpening.compare_end ((h.stack k e d a g).sharpening z)
    ((h.sharpening x).stack (k.sharpening y) (h.meet k e d) a)
    (by
      intro t
      apply Tangle.ext
      rw [((h.stack k e d a g).step z t).conormalField, Sharpening.step_stack,
        Sharpening.step_stack, Sharpening.step_stack]
      change a.join _ _ + a.join _ _ = a.join _ _
      rw [(h.step x t).conormalField, (k.step y t).conormalField]
      exact (a.join_add ..).symm)
    (((i.baseChange_stack τ j _ _ _).side h.left k.right (f.baseChange_stack τ n _ _ _)).trans
      ((h.stack k e d a g).cert τ z _))
    ((LiftsToMarkedLayout.crossXY h.left h.right k.right _ _ _ _).trans
      (((h.cert τ x _).stack (k.cert τ y _)).trans (Sharpening.baseChange_stack τ _ _ _ _ _)))

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
