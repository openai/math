module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Pin

/-!
# Nearest clear via pin costs

In a lattice with supermodular usc degree nonpositive in a bounded
domain, distance to the degree-zero locus is a limiting derivative
of the pin cost.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

variable {L : Type*} [ValLat L] [PseudoMetricSpace L] [DistRank L] [OrderBot L]

/-- Meet a family of closed constraints. Although we have no compactness,
if the constraints asymptotically absorb binary joins, we get an
asymptotically largest solution. -/
lemma DistRank.exists_of_join {ι : Type*} [Nonempty ι] {s : ι → Set L}
    {u : L} (hc : IsComplete (Iic u))
    (closed : ∀ i, IsClosed (s i)) (bound : ∀ i, s i ⊆ Iic u)
    (ne : ∀ i, (s i).Nonempty) (directed : Directed (· ⊇ ·) s)
    (join : ∀ i, ∃ j, ∀ x ∈ s j, ∀ y ∈ s j, x ⊔ y ∈ s i) :
    ∃ x, ∀ i, x ∈ s i := by
  let r (i : ι) := sSup (len '' s i)
  have rle (i) (x) (hx : x ∈ s i) : len x ≤ r i := by
    refine le_csSup ⟨len u, ?_⟩ (mem_image_of_mem _ hx)
    rintro _ ⟨y, hy, rfl⟩
    exact len_mono (bound i hy)
  let R := ⨅ i, r i
  have Rle (i) : R ≤ r i := by
    refine ciInf_le ⟨len (⊥ : L), ?_⟩ i
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, hy⟩ := ne j
    exact (len_mono bot_le).trans (rle j y hy)
  have : Nonempty (Iio R) := (nonempty_Iio).to_subtype
  let t (p : ι × Iio R) := {x ∈ s p.1 | p.2.val < len x}
  let l := ⨅ p, 𝓟 (t p)
  have basis : l.HasBasis (fun _ => True) t := by
    refine hasBasis_iInf_principal ?_
    rintro ⟨i, a⟩ ⟨j, b⟩
    obtain ⟨k, hi, hj⟩ := directed i j
    exact ⟨(k, ⟨max a.val b.val, mem_Iio.mpr (max_lt a.2 b.2)⟩),
      fun x hx => ⟨hi hx.1, (max_lt_iff.mp hx.2).1⟩,
      fun x hx => ⟨hj hx.1, (max_lt_iff.mp hx.2).2⟩⟩
  have : l.NeBot := by
    refine basis.neBot_iff.mpr ?_
    rintro ⟨i, a⟩ -
    have lt : a.val < r i := lt_of_lt_of_le a.2 (Rle i)
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_lt_csSup ((ne i).image _) lt
    exact ⟨x, hx, h⟩
  have smem (i : ι) : s i ∈ l :=
    basis.mem_iff.mpr ⟨(i, Classical.ofNonempty), trivial, fun x hx => hx.1⟩
  have cauchy : Cauchy l := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (show R < R + ε/4 by linarith)
    obtain ⟨j, hj⟩ := join i
    refine ⟨t (j, ⟨R - ε/4, mem_Iio.mpr (by linarith)⟩), basis.mem_iff.mpr ⟨_, trivial, le_rfl⟩, ?_⟩
    rintro x ⟨hx, (hx' : R - ε/4 < len x)⟩ y ⟨hy, (hy' : R - ε/4 < len y)⟩
    rw [DistRank.eq, d1_eq_sub]
    linarith only [hx', hy', (rle i _ (hj x hx y hy)).trans_lt hi, len_val x y]
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨x, -, hx⟩ := hc l cauchy (le_principal_iff.mpr (mem_of_superset (smem i) (bound i)))
  have hx' : Tendsto id l (𝓝 x) := tendsto_id.mono_right hx
  exact ⟨x, fun j => (closed j).mem_of_tendsto hx' (smem j)⟩

namespace Deg.Good

variable [LenZero L] {D : Deg L ℝ}

/-- There is a clear point whose distance from x is
the supremum of the pin cost quotients. This is the nearest
distance since every clear point gives an upper bound. -/
theorem exists_flat_pinCost (h : D.Good)
    (hc : ∀ u : L, IsComplete (Iic u))
    (hn : ∀ y, D.Reg y → D.deg y ≤ 0)
    (x : L) : ∃ y, D.Reg y ∧ D.deg y = 0 ∧
      IsLUB ((fun t => D.pinCost x t t / t) '' Ioi 0) (dist x y) := by
  let v (t : ℝ) := D.pinCost x t t / t
  let c (t : ℝ) (y : L) := dist x y + (- D.deg y) / t
  have lev (t a : ℝ) (ht : 0 < t) :
      a ≤ v t ↔ ∀ y, D.Reg y → a ≤ c t y := by
    rw [show v t = _ / t from rfl, le_div_iff₀ ht, h.feasible.le_pinCost_diag_iff]
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    rw [show c t y = _ + _ from rfl, ← sub_le_iff_le_add' (a := a), le_div_iff₀ ht, DistRank.eq]
    constructor <;> intro <;> linarith
  have vc (t y) (ht : 0 < t) (hy : D.Reg y) : v t ≤ c t y :=
    (lev t _ ht).mp le_rfl y hy
  have anti {t t' : ℝ} (ht : 0 < t) (ht' : t ≤ t') {y} (hy : D.Reg y) :
      c t' y ≤ c t y := by
    have ny : 0 ≤ - D.deg y := neg_nonneg.mpr (hn _ hy)
    exact add_le_add le_rfl (div_le_div_of_nonneg_left ny ht ht')
  have submod {t : ℝ} (ht : 0 < t) {y z} (hy : D.Reg y) (hz : D.Reg z) :
      c t (y ⊓ z) + c t (y ⊔ z) ≤ c t y + c t z := by
    have d := d1_sort x x y z
    rw [inf_idem, sup_idem] at d
    simp only [c, DistRank.eq]
    rw [add_add_add_comm, add_add_add_comm (d1 x y), ← add_div, ← add_div,
      ← neg_add, ← neg_add]
    exact add_le_add d (div_le_div_of_nonneg_right (neg_le_neg (h.supermod hy hz)) ht.le)
  let V := v '' Ioi 0
  have upper {y} (hy : D.Reg y) (flat : D.deg y = 0) : dist x y ∈ upperBounds V := by
    rintro _ ⟨t, ht, rfl⟩
    simpa [c, flat] using vc t y ht hy
  obtain ⟨a, ha⟩ : ∃ a, IsLUB V a :=
    ⟨_, isLUB_csSup (nonempty_Ioi.image v) ⟨_, upper h.bot h.deg_bot⟩⟩
  have : Nonempty (Ioi a) := nonempty_Ioi.to_subtype
  have : Nonempty (Ioi (0 : ℝ)) := nonempty_Ioi.to_subtype
  let s (p : Ioi (0 : ℝ) × Ioi a) := {y | D.Reg y ∧ c p.1 y ≤ p.2}
  have meet : ∃ y, ∀ p, y ∈ s p := by
    obtain ⟨u, hu⟩ := h.host
    refine DistRank.exists_of_join (hc u) ?_ (fun p y hy => hu hy.1) ?_ ?_ ?_
    · rintro ⟨⟨t, (ht : 0 < t)⟩, ⟨b, _⟩⟩
      let f (y : L) := (y, - ((b - dist x y) * t))
      convert h.closed.preimage (f := f) (by unfold f; fun_prop) using 1
      ext y
      change D.Reg y ∧ dist x y + _ ≤ b ↔ D.Reg y ∧ - _ ≤ D.deg y
      rw [← le_sub_iff_add_le', div_le_iff₀ ht, neg_le]
    · rintro ⟨t, b⟩
      have lt : v t < b := lt_of_le_of_lt (ha.1 (mem_image_of_mem v t.2)) b.2
      rw [← not_le, lev _ _ t.2] at lt
      push Not at lt
      obtain ⟨y, hy, low⟩ := lt
      exact ⟨y, hy, low.le⟩
    · have mono : Monotone s :=
        fun {p _} le _ hy => ⟨hy.1, (anti p.1.2 le.1 hy.1).trans (hy.2.trans le.2)⟩
      exact mono.directed_ge
    · rintro ⟨t, ⟨b, (hb : a < b)⟩⟩
      let δ := (b - a) / 3
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨_, ⟨t', ht', rfl⟩, lt, -⟩ :=
        ha.exists_between (show a - δ < a by linarith)
      let w := min t.val t'
      have hw : 0 < w := lt_min t.2 ht'
      refine ⟨(⟨w, hw⟩, ⟨a + δ, mem_Ioi.mpr (by linarith)⟩), ?_⟩
      rintro y ⟨hy, (lowy : c w y ≤ _)⟩ z ⟨hz, (lowz : c w z ≤ _)⟩
      have high : a - δ ≤ c w (y ⊓ z) :=
        lt.le.trans ((vc t' _ ht' (h.inf hy hz)).trans (anti hw (min_le_right ..) (h.inf hy hz)))
      refine ⟨h.sup hy hz, (anti hw (min_le_left ..) (h.sup hy hz)).trans ?_⟩
      change c w (y ⊔ z) ≤ b
      change _ ≤ a + δ at lowy lowz
      linarith only [submod hw hy hz, high, lowy, lowz, show δ = (b - a) / 3 from rfl]
  obtain ⟨y, hy⟩ := meet
  have reg := (hy Classical.ofNonempty).1
  have low (t) (ht : 0 < t) : c t y ≤ a :=
    le_of_forall_gt_imp_ge_of_dense fun b hb => (hy (⟨t, ht⟩, ⟨b, hb⟩)).2
  have flat : D.deg y = 0 := by
    refine (hn _ reg).antisymm ?_
    suffices -(D.deg y) ≤ (a - dist x y) * 0 by simpa using this
    apply ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (tendsto_const_nhds.mul tendsto_id))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (div_le_iff₀ ht).mp (le_sub_iff_add_le'.mpr (low t ht))
  have near : dist x y ≤ a := by simpa [c, flat] using low 1 zero_lt_one
  exact ⟨y, reg, flat, upper reg flat, fun _ h' => near.trans (ha.2 h')⟩

end Deg.Good
end OAI.NumberTheory.BSD.RADCOM
