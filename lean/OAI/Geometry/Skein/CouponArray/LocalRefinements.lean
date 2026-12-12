import OAI.Geometry.Skein.CouponArray.RegularHeights

/-!
Compatible local choices of cuts give eventual refinements of a subdivision.
-/

/-! Paneling criterion for local refinement. -/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {P : Topology.Prism} {m : ℕ} {atomic : Prop} {I : Type}

lemma footprint_dvd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {a b : CouponArray.PlacementFamily E P} (h : ∀ p, (b.get p).closedBall ⊆ (a.get p).closedBall) :
    a ∣ b := by
  choose c k using fun p => LittleDisk.factor _ _ (h p)
  refine ⟨⟨c, Continuity.isPlot_disk_iff.mpr ?_⟩, PlacementFamily.ext k⟩
  have eq :
      LittleDisk.toHomothety ∘ c = fun p => (a.get p).toHomothety⁻¹ * (b.get p).toHomothety := by
    funext p
    rw [k p]
    exact (inv_mul_cancel_left _ _).symm
  filter_upwards [Continuity.isPlot_disk_iff.mp a.pp, Continuity.isPlot_disk_iff.mp b.pp] with r u v p hp
  rw [← Function.comp_assoc, eq]
  exact ((u _ hp).inv hp).mul (v _ hp)

structure RefinementProblem (m : ℕ) (I : Type) where
  parameters : Topology.Prism
  columns : Fin m → parameters → DiagramData
  partitions : I → SlabPartition parameters m

namespace RefinementProblem
variable (H : RefinementProblem m I) {a b z : ℝ}

def IsFamily := ∀ i, DiagramFamily (H.columns i)

def RegularCut (z : ℝ) :=
  ∀ i p, AvoidsSlots (H.columns i p) z ∧ RegularHeight (H.columns i p) z

def Refined (atomic : Prop) :=
  ∃ s, (∀ i, AdmissibleOffCuts atomic i (H.columns i) s) ∧ ∀ j,
    (H.partitions j).refinedBy s.slabPartition

def VerticalGap (a b : ℝ) :=
  ∀ z ∈ Icc a b, H.RegularCut z ∧ ∀ i p, VerticalSlice (H.columns i) p z

def HasPacking (atomic : Prop) (a b : ℝ) :=
  ∃ n : ColumnPackings H.parameters m,
    (∀ i p, SlabCover atomic (H.columns i p) (Icc a b) ((n i).disksAt p)) ∧
    ∀ j, ∃ r ∈ (H.partitions j).labels, (∀ p, Icc a b ⊆ (r.base.get p).closedBall) ∧
      ColumnPackings.refinedBy r.payload n

structure Cover (atomic : Prop) (a b : ℝ) (c : SlabPartition H.parameters m) : Prop where
  bound : ∀ r ∈ c.labels, ∀ p,
    a ≤ (r.base.get p).lo ∧ (r.base.get p).hi ≤ b
  smaller (j) : (H.partitions j).refinedBy c
  coversSlabs (i) : CoversSlabs atomic (H.columns i) c i
  gap (p) : ∀ z ∈ Icc a b, Gap c p z →
    H.RegularCut z ∧ ∀ i, ¬ VerticalSlice (H.columns i) p z →
      (a < z → ∃ r ∈ c.labels, ∀ q, (r.base.get q).hi = z) ∧
      (z < b → ∃ r ∈ c.labels, ∀ q, (r.base.get q).lo = z)

def HasCover (atomic : Prop) (a b : ℝ) := ∃ c, H.Cover atomic a b c

variable {H}

lemma cut_end (s : H.IsFamily) (n : z ∉ Ioo (-1 : ℝ) 1) : H.RegularCut z :=
  fun i p => ⟨avoidsSlots_end _ n, VerticalSlice.regularHeight (s i) ((s i).verticalSlice_end p n)
      (avoidsSlots_end _ n)⟩

lemma HasCover.refined (s : H.IsFamily) (r : H.HasCover atomic (-1) 1) :
    H.Refined atomic := by
  obtain ⟨c, h⟩ := r
  have k (p z) (g : Gap c p z) : H.RegularCut z := by
    by_cases m : z ∈ Ioo (-1 : ℝ) 1
    · exact (h.gap p z (Ioo_subset_Icc_self m) g).1
    · exact cut_end s m

  refine ⟨⟨c,{z | SharedEndpoint c z}⟩,fun i => ⟨fun _ => id,h.coversSlabs i,
    fun p z g => (k p z g i p).1, fun p z g => (k p z g i p).2, ?_⟩, h.smaller⟩
  intro p z g n
  by_cases m : z ∈ Ioo (-1 : ℝ) 1
  · by_contra u
    obtain ⟨l, r⟩ := (h.gap p z (Ioo_subset_Icc_self m) g).2 i u
    exact n ⟨l m.1, r m.2⟩
  · exact (s i).verticalSlice_end p m

lemma VerticalGap.reach (d : H.VerticalGap a b) : H.HasCover atomic a b :=
  ⟨⟨∅, finite_empty, pairwise_empty _⟩, fun _ n => n.elim, fun _ _ n => n.elim,
    fun _ _ _ n => n.elim, fun p z m _ => ⟨(d z m).1,
      fun i n => (n ((d z m).2 i p)).elim⟩⟩

lemma RegularCut.reach (h : H.RegularCut a) : H.HasCover atomic a a := by
  refine ⟨⟨∅, finite_empty, pairwise_empty _⟩, fun _ n => n.elim, fun _ _ n => n.elim,
    fun _ _ _ n => n.elim, ?_⟩
  intro p z m _
  obtain rfl := le_antisymm m.1 m.2
  exact ⟨h, fun _ _ => ⟨fun e => (lt_irrefl _ e).elim, fun e => (lt_irrefl _ e).elim⟩⟩

lemma HasPacking.reach (h : H.HasPacking atomic a b)
    (l : -1 ≤ a) (u : b ≤ 1) (ab : a ≤ b) (x : H.RegularCut a) (y : H.RegularCut b) :
    H.HasCover atomic a b := by
  rcases ab.eq_or_lt with rfl|ab
  · exact x.reach
  obtain ⟨n, k, s⟩ := h
  let r : PackedSlab H.parameters m :=
    ⟨PlacementFamily.stationary H.parameters (LittleDisk.interval l u ab), n⟩
  have e (p) : (r.base.get p).lo = a := LittleDisk.lo_interval l u ab
  have f (p) : (r.base.get p).hi = b := LittleDisk.hi_interval l u ab
  have g (p) : (r.base.get p).closedBall = Icc a b := by rw [Homothety.closedBall_real,e,f]
  refine ⟨⟨{r}, finite_singleton _, pairwise_singleton _ _⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl p
    exact ⟨(e p).ge, (f p).le⟩
  · rintro j _ rfl
    obtain ⟨_, mr, v, s⟩ := s j
    exact ⟨_, mr, footprint_dvd (fun p => (g p).subset.trans (v p)), s⟩
  · rintro i p _ rfl
    rw [g]
    exact k i p

  · intro p z mz gap
    have i := gap r rfl
    rw [Homothety.openBall_real, e, f] at i
    rcases mz.1.eq_or_lt with eq|lt
    · subst z
      exact ⟨x, fun _ _ => ⟨fun k => (lt_irrefl _ k).elim, fun _ => ⟨r, rfl, e⟩⟩⟩
    rcases mz.2.eq_or_lt with eq|lt'
    · subst z
      exact ⟨y, fun _ _ => ⟨fun _ => ⟨r, rfl, f⟩, fun k => (lt_irrefl _ k).elim⟩⟩
    · exact (i ⟨lt, lt'⟩).elim

lemma HasCover.join {w} (l : a ≤ w) (u : w ≤ b) (h : H.HasCover atomic a w)
    (k : H.HasCover atomic w b) :
    H.HasCover atomic a b := by
  obtain ⟨c, h⟩ := h
  obtain ⟨d, k⟩ := k
  have sep {r : PackedSlab _ _} (mr : r ∈ c.labels) {s} (ms : s ∈ d.labels) :
      SeparatePlacements r.base s.base :=
    Or.inl (fun p => (h.bound r mr p).2.trans (k.bound s ms p).1)
  let e : SlabPartition H.parameters m :=
    ⟨c.labels ∪ d.labels, c.finite.union d.finite, by
      rintro r (mr|mr) s (ms|ms) ne
      · exact c.sep mr ms ne
      · exact sep mr ms
      · exact (sep ms mr).symm
      · exact d.sep mr ms ne⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩

  · rintro r (m|m) p
    · exact ⟨(h.bound r m p).1, (h.bound r m p).2.trans u⟩
    · exact ⟨l.trans (k.bound r m p).1, (k.bound r m p).2⟩
  · exact fun j r g => g.elim (h.smaller j r) (k.smaller j r)
  · exact fun i p r g => g.elim (h.coversSlabs i p r) (k.coversSlabs i p r)
  · intro p z mz gap
    have left (zw : z ≤ w) := h.gap p z ⟨mz.1, zw⟩
      (fun _ mr => gap _ (.inl mr))
    have right (wz : w ≤ z) := k.gap p z ⟨wz, mz.2⟩
      (fun _ mr => gap _ (.inr mr))
    refine ⟨(le_total z w).elim (fun t => (left t).1) (fun t => (right t).1), ?_⟩
    intro i n
    constructor
    · intro az
      rcases le_or_gt z w with t|t
      · obtain ⟨_, mr, g⟩ := ((left t).2 i n).1 az
        exact ⟨_, .inl mr, g⟩
      · obtain ⟨_, mr, g⟩ := ((right t.le).2 i n).1 t
        exact ⟨_, .inr mr, g⟩
    · intro zb
      rcases le_or_gt w z with t|t
      · obtain ⟨_, mr, g⟩ := ((right t).2 i n).2 zb
        exact ⟨_, .inr mr, g⟩
      · obtain ⟨_, mr, g⟩ := ((left t.le).2 i n).2 t
        exact ⟨_, .inl mr, g⟩

def EventualCut (l : Filter (RefinementProblem m I)) (z : ℝ) :=
  ∀ᶠ H in l, H.RegularCut z

def RespectsCut (l : Filter (RefinementProblem m I)) (z : ℝ) (e : ℝ × ℝ) :=
  z ∈ Icc e.1 e.2 ∧ (EventualCut l z → e.1 = z ∨ z = e.2)

structure LocalRefinements (atomic : Prop) (l : Filter (RefinementProblem m I)) : Prop where
  diagramFamily : ∀ᶠ H in l, H.IsFamily
  dense : ∀ a b : ℝ, a < b → ∃ z ∈ Ioo a b, EventualCut l z
  mesh : ∀ z ∈ Icc (-1 : ℝ) 1,
    ∀ᶠ e in 𝓝 (z, z), RespectsCut l z e →
      ∀ᶠ H in l, H.VerticalGap e.1 e.2 ∨ H.HasPacking atomic e.1 e.2

namespace LocalRefinements
variable {l : Filter (RefinementProblem m I)}
variable (h : LocalRefinements atomic l)
include h

lemma ends (n : z ∉ Ioo (-1 : ℝ) 1) : EventualCut l z :=
  h.diagramFamily.mono fun _ k => cut_end k n

lemma around (z) (mz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, -1 ≤ a → b ≤ 1 → z ∈ Icc a b →
      EventualCut l a → EventualCut l b → ∀ᶠ H in l, H.HasCover atomic a b := by
  have m := h.mesh z mz
  rw [nhds_prod_eq] at m
  obtain ⟨U, A, V, B, S⟩ := mem_prod_iff.mp m

  have r (a b : ℝ) (u : a ∈ U) (v : b ∈ V)
      (p : -1 ≤ a) (q : b ≤ 1) (c : RespectsCut l z (a, b))
      (x : EventualCut l a) (y : EventualCut l b) : ∀ᶠ H in l, H.HasCover atomic a b := by
    filter_upwards [@S (a, b) ⟨u, v⟩ c, x, y]
    exact fun _ e i j => e.elim VerticalGap.reach
      (fun w => w.reach p q (c.1.1.trans c.1.2) i j)
  refine ⟨U ∩ V, inter_mem A B, ?_⟩
  intro a u b v p q c x y
  by_cases e : EventualCut l z
  · filter_upwards [r a z u.1 (mem_of_mem_nhds B) p mz.2
        ⟨⟨c.1, le_rfl⟩, fun _ => Or.inr rfl⟩ x e,
      r z b (mem_of_mem_nhds A) v.2 mz.1 q
        ⟨⟨le_rfl, c.2⟩, fun _ => Or.inl rfl⟩ e y]
    exact fun _ => HasCover.join c.1 c.2
  · exact r a b u.1 v.2 p q ⟨c, fun i => (e i).elim⟩ x y

lemma eventually_refined : ∀ᶠ H in l, H.Refined atomic := by
  let S := {a ∈ Icc (-1:ℝ) 1 | EventualCut l a ∧ ∀ᶠ H in l, H.HasCover atomic (-1) a}
  have ne : S.Nonempty := by
    have e := h.ends (z := -1) (by simp)
    exact ⟨-1, by norm_num, e, Eventually.mono e fun _ c => c.reach⟩
  have bd : BddAbove S := ⟨1, fun _ i => i.1.2⟩
  let z := sSup S
  have c : z ∈ closure S := csSup_mem_closure ne bd
  have mz : z ∈ Icc (-1 : ℝ) 1 := closure_minimal (fun _ => And.left) isClosed_Icc c
  obtain ⟨U, u, r⟩ := h.around z mz
  obtain ⟨a, t, g⟩ := mem_closure_iff_nhds.mp c U u
  have az : a ≤ z := le_csSup bd g
  have extend (b) (v : b ∈ U) (e : z ≤ b) (f : b ≤ 1) (w : EventualCut l b) :
      b ∈ S := by
    refine ⟨⟨mz.1.trans e, f⟩, w, ?_⟩
    filter_upwards [g.2.2, r a t b v g.1.1 f ⟨az, e⟩ g.2.1 w]
    exact fun _ => HasCover.join g.1.1 (az.trans e)

  have top : 1 ∈ S := by
    rcases mz.2.eq_or_lt with eq|lt
    · exact extend 1 (eq ▸ mem_of_mem_nhds u) mz.2 le_rfl (h.ends (by simp))
    · obtain ⟨ε, pos, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem u (gt_mem_nhds lt))
      obtain ⟨b, ⟨bz, bε⟩, w⟩ := h.dense z (z + ε) (by linarith)
      obtain ⟨v, f⟩ := @sub b (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact (bz.not_ge (le_csSup bd (extend b v bz.le (le_of_lt f) w))).elim
  filter_upwards [h.diagramFamily, top.2.2]
  exact fun _ => HasCover.refined

end LocalRefinements
end RefinementProblem

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
