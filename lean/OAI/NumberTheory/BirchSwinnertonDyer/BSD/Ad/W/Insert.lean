module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Tint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Feed

/-!
# Two-scale comparison

A fixed certificate provides an asymptotic lower bound for all sample
costs. Drop the sample holes touching the certificate's smaller collars;
insert the certificate holes one-by-one. On insertion, the previous
paint of distance to the new value is bounded throughout the smaller
collar by the certificate discrepancy plus o(1):
the sample holes retained in the outer band suffice by killing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal


namespace W
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Fintype ι] [Nonempty ι]

namespace Insert

structure Ticket (S : Type) [MetricSpace S] [Surface S] (ι : Type) where
  H : Config S ι
  t : ℝ
  pos : 0 < t
  room : H.Room (Real.exp (2*t))

namespace Ticket
variable (A : Ticket S ι)

section
omit [GoodMetric S] [CompactSpace S] [ConnectedSpace S] [Fintype ι] [Nonempty ι]

abbrev c (i) := (A.H.hole i).map
abbrev r := Real.exp A.t
abbrev R := Real.exp (2*A.t)
abbrev m := Real.exp (1.5*A.t)

lemma rm : A.r < A.m := Real.exp_lt_exp.mpr (by linarith [A.pos])
lemma mR : A.m < A.R := Real.exp_lt_exp.mpr (by linarith [A.pos])

/-- Widened disk, and full disk. -/
def core (i) := A.c i '' closedBall 0 A.r
def zone (i) := A.c i '' closedBall 0 A.R

lemma disk (i) : (A.H.hole i).disk ⊆ A.core i :=
  image_mono (closedBall_subset_closedBall (Real.one_le_exp A.pos.le))

lemma sub (i) : A.core i ⊆ A.zone i :=
  image_mono (closedBall_subset_closedBall (A.rm.trans A.mR).le)

lemma sep {i j} (h : i ≠ j) : Disjoint (A.zone i) (A.zone j) :=
  A.room.disjoint h

lemma dom (i) : closedBall 0 A.m ⊆ (A.c i).source :=
  (closedBall_subset_closedBall A.mR.le).trans (A.room.domain i)

lemma buffer (i) :
    ∃ δ > 0,
      (∀ z ∈ closedBall 0 A.m, closedBall (A.c i z) δ ⊆ A.zone i) ∧
      (∀ z ∈ sphere 0 A.m, Disjoint (closedBall (A.c i z) δ) (A.core i)) := by
  have hc := (A.c i).continuousOn.mono (A.dom i)
  obtain ⟨d,hd,h⟩ := ((isCompact_closedBall ..).image_of_continuousOn hc).exists_cthickening_subset_open
    ((A.c i).isOpen_image isOpen_ball (ball_subset_closedBall.trans (A.room.domain i)))
    (image_mono (closedBall_subset_ball A.mR))
  have hc' : IsCompact (A.core i) :=
    (isCompact_closedBall ..).image_of_continuousOn (hc.mono (closedBall_subset_closedBall A.rm.le))
  obtain ⟨e,he,k⟩ := ((isCompact_sphere ..).image_of_continuousOn
    (hc.mono sphere_subset_closedBall)).exists_cthickening_subset_open
    hc'.isClosed.isOpen_compl (by
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,hwz⟩
      rcases (A.c i).injOn (A.dom i (closedBall_subset_closedBall A.rm.le hw))
        (A.dom i (sphere_subset_closedBall hz)) hwz with rfl
      exact (hw.trans_lt A.rm).ne hz)
  refine ⟨min d e, lt_min hd he, fun z hz => ?_, fun z hz => ?_⟩
  · exact ((closedBall_subset_closedBall (min_le_left d e)).trans
      (closedBall_subset_cthickening (mem_image_of_mem _ hz) _)).trans
      (h.trans (image_mono ball_subset_closedBall))
  · exact disjoint_left.mpr fun _ hx => k (closedBall_subset_cthickening
      (mem_image_of_mem _ hz) _ (closedBall_subset_closedBall (min_le_right ..) hx))

/-- Retain the sample holes disjoint from all cores. -/
def keep (s : Sample S) : Set s.ι :=
  {k | ∀ i, Disjoint (s.H.hole k).disk (A.core i)}

/-- Control on a collar, using killing on the retained sample holes. -/
def Blocks (i : ι) (s : Sample S) (D ε : ℝ) : Prop :=
  ∀ (b : ℝ) (g : S → ℝ), Continuous g → (∀ p, g p ≤ b + D) →
    (∀ p ∈ A.zone i, (∀ k, p ∈ (s.H.hole k).disk → s.center k ∈ A.zone i) →
      b < g p → SubAt g p ∧ ∀ k ∈ A.keep s, p ∉ (s.H.hole k).disk) →
    ∀ p ∈ A.core i, g p ≤ b + ε

end

omit [ConnectedSpace S] [Fintype ι] [Nonempty ι] in
lemma blocks (i) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in feed S, A.Blocks i s D ε := by
  obtain ⟨δ,hδ,hz,hd⟩ := A.buffer i
  have h₁ := half_pos hδ
  apply feed_shape
  filter_upwards [kill S h₁ D,
    (tiny_pow 10).eventually (ge_mem_nhds hε),
    (tiny_pow 3).eventually (ge_mem_nhds (half_pos h₁))]
    with h kill he hsiz s hs b g hc hD hg
  have disk {z p k} (hp : p ∈ closedBall (A.c i z) (δ/2))
      (hk : p ∈ (s.H.hole k).disk) :
      (s.H.hole k).disk ⊆ closedBall (A.c i z) δ := by
    have hm := hs.ball k hk
    rw [mem_closedBall,dist_comm] at hm
    exact (hs.ball k).trans (closedBall_subset_closedBall' (by
      linarith [mem_closedBall.mp hp, dist_triangle (s.center k) p (A.c i z)]))
  have hgood {z} (hz' : z ∈ closedBall 0 A.m) {p}
      (hp : p ∈ closedBall (A.c i z) (δ/2)) :=
    hg p (hz z hz' (closedBall_subset_closedBall (by linarith) hp)) fun k hk =>
      hz z hz' (disk hp hk (s.H.hole k).center_disk)
  have bound (z) (hz' : z ∈ sphere 0 A.m) : g (A.c i z) ≤ b + ε := by
    refine (kill s hs _ g b hc.continuousOn ?_ (fun p _ => hD p)).trans (add_le_add le_rfl he)
    intro p hp hhi
    have hm := sphere_subset_closedBall hz'
    obtain ⟨hgood,hfree⟩ := hgood hm hp hhi
    refine ⟨s.H.mem_free.mpr (fun k hk => hfree k ?_ hk), hgood⟩
    intro j
    by_cases e : i = j
    · subst j; exact (hd z hz').mono_left (disk hp hk)
    · exact (A.sep e).mono ((disk hp hk).trans (hz z hm)) (A.sub j)
  rintro _ ⟨w,hw,rfl⟩
  refine compact_max (isCompact_closedBall ..) (isCompact_closedBall ..).ne_univ
    (hc.comp_continuousOn ((A.c i).continuousOn.mono (A.dom i)))
    ?_ w (closedBall_subset_closedBall A.rm.le hw)
  intro z hz' hhi
  have hp := (hgood hz' (mem_closedBall_self h₁.le)
    (lt_trans (by linarith) hhi)).1
  have hi : z ∈ ball 0 A.m :=
    lt_of_le_of_ne hz' fun e => hhi.not_ge (bound z e)
  exact ⟨mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall,
    (hp.comp ((A.c i).holAt (A.dom i hz'))).eq_of_max⟩

omit [ConnectedSpace S] [Fintype ι] in
lemma keeps : ∀ᶠ s in feed S, (A.keep s).Nonempty := by
  let i := Classical.arbitrary ι
  filter_upwards [A.blocks i 2 zero_lt_one] with s hs
  by_contra h
  have hh := hs 0 (fun _ => 2) continuous_const (by simp)
    (fun _ _ _ _ => ⟨subAt_const, fun k hk => (h ⟨k,hk⟩).elim⟩)
    _ (A.disk i (A.H.hole i).center_disk)
  norm_num at hh

variable (s : Sample S)

def stage (B : Finset ι) : Config S (A.keep s ⊕ B) where
  hole := Sum.elim (fun k => s.H.hole k) (fun i => A.H.hole i)
  disjoint := by
    rintro (k|i) (l|j) h
    · exact s.H.disjoint (fun e => h (congrArg _ (Subtype.ext e)))
    · exact (k.property j).mono_right (A.disk j)
    · exact (l.property i).symm.mono_left (A.disk i)
    · exact A.H.disjoint (fun e => h (congrArg _ (Subtype.ext e)))

variable (f : S → X) (x : ι → X)

def data (B : Finset ι) : A.keep s ⊕ B → X :=
  Sum.elim (fun k => f (s.center k)) (fun i => x i)

variable [Nonempty (A.keep s)]

def cost (B : Finset ι) : ℝ := j (A.stage s B) (A.data s f x B)

omit [Nonempty ι] in
lemma start : A.cost s f x ∅ ≤ s.cost f := by
  let e : A.keep s ⊕ (∅ : Finset ι) ↪ s.ι :=
    ⟨Sum.elim Subtype.val (fun i => (Finset.notMem_empty _ i.property).elim), by
      rintro (k|i) (l|j) h
      · exact congrArg _ (Subtype.ext h)
      · exact (Finset.notMem_empty _ j.property).elim
      · exact (Finset.notMem_empty _ i.property).elim
      · exact (Finset.notMem_empty _ i.property).elim⟩
  have hs : A.stage s ∅ = s.H.reindex e := by
    apply Config.ext
    funext k
    cases k with
    | inl => rfl
    | inr i => exact (Finset.notMem_empty _ i.property).elim
  have hd : A.data s f x ∅ = (f ∘ s.center) ∘ e := by
    funext k
    cases k with
    | inl => rfl
    | inr i => exact (Finset.notMem_empty _ i.property).elim
  rw [cost,hs,hd]
  exact j_reindex_le s.H e _

lemma finish : j A.H x ≤ A.cost s f x Finset.univ := by
  let e : ι ↪ A.keep s ⊕ (Finset.univ : Finset ι) :=
    ⟨fun i => Sum.inr ⟨i,Finset.mem_univ i⟩,
      fun _ _ h => congrArg Subtype.val (Sum.inr.inj h)⟩
  exact j_reindex_le (A.stage s Finset.univ) e (A.data s f x Finset.univ)

omit [Nonempty ι] in
lemma step [DecidableEq ι] {i} {D ε b : ℝ}
    (h : A.Blocks i s D ε)
    (hb : ∀ p ∈ A.zone i, dist (f p) (x i) ≤ b)
    (hd : ∀ p, dist (x i) (f p) ≤ D)
    (hd' : ∀ j, dist (x i) (x j) ≤ D)
    {B} (hi : i ∉ B) :
    A.cost s f x (insert i B) ≤ A.cost s f x B + (2*π / A.t) * (b+ε)^2 := by
  classical
  let C := insert i B
  let m : A.keep s ⊕ C := Sum.inr ⟨i,Finset.mem_insert_self ..⟩
  let e : A.keep s ⊕ B ↪ A.keep s ⊕ C :=
    (Function.Embedding.refl _).sumMap
      ⟨fun j => ⟨j,Finset.mem_insert_of_mem j.property⟩,
        fun _ _ h => Subtype.ext (congrArg (fun j : C => j.val) h)⟩
  let G := A.stage s B
  let d k := dist (x i) (A.data s f x B k)
  have outside {p} (hp : p ∈ A.zone i) (j : B) :
      p ∉ (G.hole (.inr j)).disk := fun hx =>
    disjoint_left.mp (A.sep (ne_of_mem_of_not_mem j.property hi)) (A.sub j (A.disk j hx)) hp
  have hb0 := dist_nonneg.trans (hb _ (A.sub i (A.disk i (A.H.hole i).center_disk)))
  have he : A.data s f x C ∘ e = A.data s f x B := by ext k; cases k <;> rfl
  unfold cost
  rw [← he]
  have := Fintype.ofFinite (A.keep s)
  refine j_insertion (A.stage s C) G _ m e ?_ (by rintro (_|_) <;> rfl)
    _ A.pos ((closedBall_subset_closedBall A.rm.le).trans (A.dom i)) ?_ _ ?_
  · rintro (k|j) hn
    · exact ⟨.inl k,rfl⟩
    · rcases Finset.mem_insert.mp j.property with hj|hj
      · exact (hn (congrArg Sum.inr (Subtype.ext hj))).elim
      exact ⟨.inr ⟨j,hj⟩,rfl⟩
  · intro z hz
    have hm : A.c i z ∈ A.core i := ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩
    apply G.mem_free.mpr
    rintro (k|j)
    · exact disjoint_right.mp (k.property i) hm
    · exact outside (A.sub i hm) j
  · intro z hz
    change G.paint (fun k => dist (x i) ((A.data s f x C ∘ e) k)) (A.c i z) ≤ _
    rw [he]
    refine h b (G.paint d) (G.paint_continuous d) ?_ ?_ _
      ⟨z,mem_closedBall_zero_iff.mpr hz,rfl⟩
    · have mono := G.paint_mono (show d ≤ fun _ => D from by
        rintro (k|j)
        · exact hd _
        · exact hd' j)
      rw [G.paint_const] at mono
      exact fun p => (mono p).trans (le_add_of_nonneg_left hb0)
    · intro p hp hc hhi
      have hk (k : A.keep s) : p ∉ (s.H.hole k).disk := by
        intro hx
        rw [G.paint_disk d (.inl k) hx] at hhi
        exact hhi.not_ge ((dist_comm ..).le.trans (hb _ (hc k hx)))
      refine ⟨(G.paint_harm d p (G.mem_free.mpr ?_)).1, fun k h => hk ⟨k,h⟩⟩
      rintro (k|j)
      · exact hk k
      · exact outside hp j

lemma lower (hf : Continuous f) {b : ι → ℝ}
    (hb : ∀ i, ∀ p ∈ A.zone i, dist (f p) (x i) ≤ b i)
    {a} (ha : a < j A.H x - (2*π/A.t) * ∑ i, (b i)^2) :
    ∀ᶠ s in feed S, a < s.cost f := by
  classical
  obtain ⟨ε,hε,ha'⟩ : ∃ ε > 0, a < j A.H x - (2*π/A.t) * ∑ i, (b i + ε)^2 := by
    have h : Continuous (fun ε => j A.H x - (2*π/A.t) * ∑ i, (b i + ε)^2) := by fun_prop
    exact (eventually_mem_nhdsWithin.and (((h.tendsto 0).comp tiny_tendsto).eventually
      (lt_mem_nhds (by simpa)))).exists
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp
    (((finite_range x).isCompact.union (isCompact_range hf)).isBounded)
  filter_upwards [A.keeps, eventually_all.mpr fun i => A.blocks i D hε] with s hne h
  have := hne.coe_sort
  have bound (B) : A.cost s f x B ≤
      s.cost f + (2*π/A.t) * ∑ i ∈ B, (b i + ε)^2 := by
    induction B using Finset.induction_on with
    | empty => simpa using A.start s f x
    | @insert i B hi ih =>
      have hd := @hD (x i) (Or.inl (mem_range_self i))
      have hs := A.step s f x (h i) (hb i)
        (fun p => hd (Or.inr (mem_range_self p))) (fun j => hd (Or.inl (mem_range_self j))) hi
      rw [Finset.sum_insert hi]
      linarith only [ih,hs]
  have endpt := (A.finish s f x).trans (bound _)
  linarith only [ha',endpt]

end Ticket
end Insert

lemma lower {f : S → X} (hf : ∀ z, NiceAt f z) : Lower f := by
  intro d a hc ha
  cases hc with
  | zero => exact .of_forall fun _ => ha.trans_le (j_nonneg ..)
  | @hole κ _ _ H x t ht hr b hb =>
    let := Fintype.ofFinite κ
    let A : Insert.Ticket S κ := ⟨H,t,ht,hr⟩
    rw [finsum_eq_sum_of_fintype] at ha
    refine A.lower f x (continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt)
      (b := b) ?_ ha
    rintro i _ ⟨z,hz,rfl⟩
    exact hb i z (mem_closedBall_zero_iff.mp hz)

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
