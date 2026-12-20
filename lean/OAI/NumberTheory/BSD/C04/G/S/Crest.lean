module
public import OAI.NumberTheory.BSD.C04.G.Planner.Address
public import OAI.NumberTheory.BSD.C04.G.P.PartitionFacts
public import OAI.NumberTheory.BSD.C04.Indep

/-!
# The crest of a stock

Prefix arithmetic and length rules for joins taken over stocks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Search
open Round HeckeWeil.AR

variable {b : GRW} {r : Round b} {i : Fin b.D}

/-- Lane: one label and column. -/
def lane (q : r.Req i) := (q.1, q.2.col)

/-- Cumulative mass up to and including a request in its lane. -/
def depth (q : r.Req i) : ℝ :=
  (r.col i).len q.2.col * (r.age i).hi q.2.age / r.denom i

lemma depth_sum (ha : (r.age i).first = 0) {s : r.Stock i} (hs : s.Valid)
    (q : r.Req i) (hq : q ∈ s)
    (h : ∀ p ∈ s, lane p = lane q → p.2.age ≤ q.2.age) :
    depth q = ∑ p ∈ s with lane p = lane q, r.mass i p.2 := by
  let z := r.age i
  have mk := z.mark_hi q.2.age
  have eq := z.sum_len_cells z.mark_first mk mk.first_le
  rw [ha, sub_zero] at eq
  rw [depth, ← eq, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_bij (fun j _ => (q.1, ⟨q.2.col, j⟩)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hi := z.hi_strictMono.le_iff_le.mp (z.mem_cells.mp hj).2
    exact Finset.mem_filter.mpr ⟨hs.2 q.1 _ q.2 rfl hi hq, rfl⟩
  · exact fun _ _ _ _ e => congrArg (fun p : r.Req i => p.2.age) e
  · intro p hp
    obtain ⟨hm, e⟩ := Finset.mem_filter.mp hp
    refine ⟨p.2.age, z.mem_cells.mpr
      ⟨ha ▸ z.first_le_lo _, z.hi_strictMono.monotone (h p hm e)⟩, ?_⟩
    exact Prod.ext (show q.1 = p.1 from (Prod.mk.inj e.symm).1) (Cell.ext (congrArg Prod.snd e.symm) rfl)

/-- Decompose the stock into its crest: one request per used lane. -/
lemma crest (ha : (r.age i).first = 0) {s : r.Stock i} (hs : s.Valid) :
    ∃ (ι : Type) (_ : Fintype ι) (peak : ι → r.Req i),
      (∀ j, peak j ∈ s) ∧ Function.Injective (lane ∘ peak) ∧
      (∀ q ∈ s, ∃ j, lane q = lane (peak j) ∧ q.2.age ≤ (peak j).2.age) ∧
      ∑ j, depth (peak j) = s.mass := by
  let t := s.image lane
  have aux (j : t) : ∃ q ∈ s, lane q = j ∧
      ∀ p ∈ s, lane p = j → p.2.age ≤ q.2.age := by
    have ne : {q ∈ s | lane q = j}.Nonempty := by
      obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp j.2
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, eq⟩⟩
    obtain ⟨q, hq, max⟩ := Finset.exists_max_image _ (fun q => q.2.age) ne
    obtain ⟨hq, eq⟩ := Finset.mem_filter.mp hq
    exact ⟨q, hq, eq, fun p hp e => max p (Finset.mem_filter.mpr ⟨hp, e⟩)⟩
  choose peak mem lane_eq age_le using aux
  refine ⟨t, inferInstance, peak, mem, ?_, ?_, ?_⟩
  · rw [show lane ∘ peak = Subtype.val from funext lane_eq]
    exact Subtype.val_injective
  · intro q hq
    let j : t := ⟨lane q, Finset.mem_image_of_mem _ hq⟩
    exact ⟨j, (lane_eq j).symm, age_le j q hq rfl⟩
  · rw [Stock.mass, ← Finset.sum_fiberwise_of_maps_to
      (show ∀ q ∈ s, lane q ∈ t from fun _ h => Finset.mem_image_of_mem _ h),
      ← Finset.sum_attach t]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [depth_sum ha hs _ (mem j) (fun p hp e => age_le j p hp (e.trans (lane_eq j))), lane_eq]

variable {L : Type*} [RankLat L]

/-- Front length reduced to crest configurations. -/
lemma of_crest_length (ha : (r.age i).first = 0)
    (f : r.Req i → L) (hf : ∀ p q, lane p = lane q → p.2.age ≤ q.2.age → f p ≤ f q)
    {B : L} {w : ℝ} {s : r.Stock i} (hs : s.Valid)
    (h : ∀ (ι : Type) [Fintype ι] (q : ι → r.Req i), Function.Injective (lane ∘ q) →
      (∑ j, depth (q j)) ≤ 1 → gap (⨆ j, f (q j)) B = (∑ j, depth (q j)) * w) :
    len (B ⊔ s.sup f) = len B + s.mass * w := by
  obtain ⟨ι, _, q, mem, inj, cover, sum⟩ := crest ha hs
  have e : s.sup f = ⨆ j, f (q j) := by
    refine le_antisymm (Finset.sup_le fun p hp => ?_)
      (iSup_le fun j => Finset.le_sup (mem j))
    obtain ⟨j, h₁, h₂⟩ := cover p hp
    exact le_iSup_of_le j (hf _ _ h₁ h₂)
  rw [e, ← sum, ← h ι q inj (sum.trans_le hs.1), gap_eq_sup, sup_comm]
  abel

/-- Immediately previous request in the lane already belongs to the stock. -/
lemma prior_cell (ha : (r.age i).first = 0) {s : r.Stock i} {l : r.Label i} {c : r.Cell i}
    (hs : Stock.Valid (insert (l, c) s)) :
    (r.age i).lo c.age = 0 ∨ ∃ c' : r.Cell i, (l, c') ∈ s ∧ c'.col = c.col ∧
      (r.age i).hi c'.age = (r.age i).lo c.age := by
  by_cases hc : c.age.val = 0
  · left; rw [Partition.lo, show c.age.castSucc = 0 from Fin.ext hc]; exact ha
  let k : (r.age i).Idx := ⟨c.age.val - 1, by omega⟩
  let c' : r.Cell i := ⟨c.col, k⟩
  have lt : c'.age < c.age := by simp [c', k, Fin.lt_def]; omega
  have hi := hs.2 l c' c rfl lt.le (Finset.mem_insert_self ..)
  have hne : (l, c') ≠ (l, c) := by rintro e; exact lt.ne (congrArg Cell.age (Prod.mk.inj e).2)
  right
  refine ⟨c', (Finset.mem_insert.mp hi).resolve_left hne, rfl, congrArg (r.age i).x ?_⟩
  ext; simp [c', k]; omega

lemma gap_by_filling {ι : Type*} [Fintype ι] (p : Option ι → L) (w : Option ι → ℝ)
    {D B : L} (hb : B ≤ D) (hw : ∑ i, w i = 1)
    (ind : iSupIndep p) (hp : ∀ i, p i ≤ D)
    (hl : ∀ i, len (p i) = w i * len D)
    (hg : ∀ i, gap (p i) B = w i * (len D - len B)) :
    gap (⨆ i, p (some i)) B = (∑ i, w (some i)) * (len D - len B) := by
  have span : (⨆ i, p i) = D :=
    ind.iSup_eq_of_len hp (by simp only [hl, ← Finset.sum_mul, hw, one_mul, le_refl])
  refine le_antisymm ?_ ?_
  · rw [Finset.sum_mul]
    simp_rw [← hg]
    simpa [Finset.sup_eq_iSup] using gap_sup_sum Finset.univ (fun i => p (some i)) B
  · have le : D ≤ p none ⊔ ⨆ i, p (some i) := by
      rw [← span]
      refine iSup_le ?_
      rintro (_ | i)
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup (fun j => p (some j)) i)
    have cover := (gap_mono_left le B).trans (gap_add_source ..)
    rw [gap_of_ge hb, hg] at cover
    rw [Fintype.sum_option] at hw
    rw [show ∑ i, w (some i) = 1 - w none by linarith]
    linarith

end OAI.NumberTheory.BSD.C04.G.Search
