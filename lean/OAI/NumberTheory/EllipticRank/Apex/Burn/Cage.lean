module
public import OAI.NumberTheory.EllipticRank.Apex.Shape
public import OAI.NumberTheory.RankCircuits.Virtual.Dominated

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

open Momentum MeasureTheory
open scoped RealInnerProductSpace

/-- A west line below all slot windows and wall presentations of them. -/
structure Cage (D : F.Slot → Set C.M) where
  gates : F.Slot → Gates C
  path (s) : Virtual.Path (D s) (gates s)
  r : ℝ
  pos : 0 < r
  warm (s) : west C r ∈ gates s

lemma Cage.nonempty {D : F.Slot → Set C.M} (h : ∀ s, C.Window (D s)) :
    Nonempty (Cage D) := by
  choose b hb using fun s => (h s).bounded
  obtain ⟨r,pos,low⟩ : ∃ r, 0 < r ∧ ∀ s, r ≤ (b s).a :=
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x).and
      (eventually_all.mpr fun s => eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (b s).pos))).exists
  choose g hg using fun s => Virtual.path (h s).cell
  exact ⟨⟨fun s => insert (west C r) (g s),fun s => (hg s).append _
    (fun _ hk => (west_side ..).mpr ((low s).trans_lt (hb s hk).1)),
    r,pos,fun _ => Finset.mem_insert_self ..⟩⟩

namespace Cage
variable {D : F.Slot → Set C.M} (c : Cage D)

variable (C) in
def center (a : ℝ) : Pair C.M := ⟨0,a⟩

variable (n : ℕ)

def walls (s : F.Slot) :=
  insert (center C 0) ((c.gates s).image (fun f => f.line 0 0 n))

lemma higher : ∃ a : ℝ, (n:ℝ) < a ∧ ∀ s p, p ∈ c.walls n s → p.score < a :=
  ((eventually_gt_atTop _).and (eventually_all.mpr fun s =>
    (eventually_all_finset (c.walls n s)).mpr fun _ _ => eventually_gt_atTop _)).exists

/-- Common top tap: very high score but profile nonpositive in
desired windows. -/
def row : Pair C.M :=
  ⟨(-(c.higher n).choose / c.r) • C.H,(c.higher n).choose⟩

lemma high : (n:ℝ) < (c.row n).score := (c.higher n).choose_spec.1

variable (s : F.Slot)

/-- Tap book: row, steep walls, center at score zero. -/
def book : Book C.M where
  row := c.row n
  other := c.walls n s
  strict := (c.higher n).choose_spec.2 s

lemma center_mem : center C 0 ∈ (c.book n s).pairs :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self ..)

lemma wall_mem (f) (h : f ∈ c.gates s) :
    f.line 0 0 n ∈ (c.book n s).pairs :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))

/-- Split specification. The low tap already occurs in the book;
the blank split thus subtracts the rent for exactly the book. -/
def cut : Split C.M where
  B := c.book n s
  lo := center C 0
  strict := (Nat.cast_nonneg n).trans_lt (c.high n)

lemma nonneg (k : C.M) : 0 ≤ (c.book n s).profile k := by
  change 0 ≤ (c.book n s).pairs.sup' _ (fun p => p.profile k)
  have h : 0 ≤ (center C 0).profile k := by simp [center, Pair.profile]
  exact h.trans (Finset.le_sup' (fun p => p.profile k) (c.center_mem n s))

lemma zero (k : C.M) (hk : k ∈ D s) : (c.book n s).profile k = 0 := by
  rw [←(c.path s).eq] at hk
  refine le_antisymm (Finset.sup'_le _ _ (fun p hp => ?_)) (c.nonneg n s k)
  rcases Finset.mem_insert.mp hp with rfl|h
  · have lo := (west_side ..).mp (hk _ (c.warm s))
    change (c.row n).profile k ≤ 0
    simp only [row,Pair.profile,real_inner_smul_left,Frame.inner_H]
    cash [c.pos,(c.higher n).choose_spec.1]
  · rcases Finset.mem_insert.mp h with rfl|h
    · simp [Pair.profile,center]
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    rw [Fence.line_profile]
    have : ⟪f.u,k⟫ < f.b := hk _ hf
    cash

lemma grow (k : C.M) (f) (hf : f ∈ c.gates s) (h : f.b < ⟪f.u,k⟫) :
    Tendsto (fun z => (c.book z.1 s).profile z.2) (atTop ×ˢ 𝓝 k) atTop :=
  tendsto_atTop_mono (fun z => Finset.le_sup' (fun p => p.profile z.2)
    (c.wall_mem z.1 s f hf)) (escapes _ _ _ h)

variable (a : ℝ)

lemma good (ha : a ≤ n) : TapGood C (c.book n s) (center C a) :=
  ⟨⟨_,c.center_mem n s,rfl⟩,ha.trans_lt (c.high n)⟩

/-- Steep limit of the integrated excess profile of a center tap:
book profile zero inside, grows to infinity a.e. outside. -/
lemma bill (ha : 0 ≤ a) :
    Tendsto (fun i => tapBill C (c.book i s) (center C a)) atTop (𝓝 (a*C.mass (D s))) := by

  have eq : a*C.mass (D s) = ∫ k, (D s).indicator (fun _ => a) k ∂Λ C.M := by
    rw [integral_indicator (c.path s).cell.isOpen.measurableSet,
      setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  rw [eq]
  simp only [tapBill,Pair.profile,center,inner_zero_left,add_zero]
  have near := (c.grow s 0 _ (c.warm s) (by
    rw [inner_zero_right]
    exact neg_neg_of_pos c.pos)).eventually (eventually_ge_atTop a)
  obtain ⟨u,hu,v,hv,h⟩ := eventually_prod_iff.mp near
  obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp hv
  let Tail := {k : C.M | r/2 < ‖k‖}
  refine tendsto_integral_filter_of_dominated_convergence
    (Tail.indicator (fun _ => a))
    (.of_forall fun _ => (continuous_const.max
      (continuous_const.sub (book_cont _))).aestronglyMeasurable) ?_ ?_ ?_
  · refine hu.mono fun i hi => .of_forall fun k => ?_
    by_cases hk : k ∈ Tail
    · rw [indicator_of_mem hk]; cash [c.nonneg i s k]
    · have hk' : dist k 0 < r := by rw [dist_zero_right]; exact (not_lt.mp hk).trans_lt (half_lt_self rp)
      have : a ≤ (c.book i s).profile k := h hi (ball hk')
      rw [indicator_of_notMem hk]; cash
  · exact (integrable_indicator_iff
      (measurableSet_lt measurable_const measurable_norm)).mpr
      (integrableOn_const (Λ_tail_lt_top _ (half_pos rp)).ne)

  · filter_upwards [clean (c.gates s)] with k hk
    refine tendsto_const_nhds.congr' ?_
    by_cases hD : k ∈ D s
    · exact .of_forall fun i => by dsimp only; rw [indicator_of_mem hD,c.zero i s k hD,sub_zero,max_eq_right ha]
    obtain ⟨f,hf,ge⟩ : ∃ f ∈ c.gates s, f.b ≤ ⟪f.u,k⟫ := by
      by_contra! all
      apply hD
      rw [←(c.path s).eq]; exact all
    have high : ∀ᶠ i in atTop, a ≤ (c.book i s).profile k :=
      ((c.grow s k f hf (ge.lt_of_ne (hk f hf).symm)).comp
        (tendsto_id.prodMk tendsto_const_nhds)).eventually (eventually_ge_atTop a)
    filter_upwards [high] with i hi
    rw [indicator_of_notMem hD,max_eq_left (sub_nonpos.mpr hi)]

end Cage
end OAI.NumberTheory.EllipticRank.Apex
