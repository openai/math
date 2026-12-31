module

public import OAI.NumberTheory.Langlands.BLine.Dirichlet

/-! # Boundary averages and subharmonicity at a point -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K] [IsAlgClosed K] {u v : BLine K → ℝ} {x y : BLine K}

def Box.avg (b : Box K) (u : BLine K → ℝ) (x : BLine K) : ℝ :=
  ∑ y ∈ b.bd, b.weight x y * u y

/-- A local mean inequality at a point. Useful also when `u` is not (yet) known
to be the limsup extension from classical points. -/
structure SHPt (u : BLine K → ℝ) (x : BLine K) : Prop where
  upper : UpperSemicontinuousAt u x
  local_avg : ∃ U ∈ 𝓝 x, ∀ b : Box K, x ∈ interior b.set → b.set ⊆ U → u x ≤ b.avg u x

namespace Box

variable (b : Box K)

theorem avg_congr (h : ∀ y ∈ b.bd, u y = v y) : b.avg u x = b.avg v x :=
  Finset.sum_congr rfl fun y hy => by rw [h y hy]

theorem avg_le (hx : x ∈ b.set) (h : ∀ y ∈ b.bd, u y ≤ v y) :
    b.avg u x ≤ b.avg v x :=
  Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (b.weight_nonneg hx y)

theorem avg_const (hx : x ∈ b.set) (c : ℝ) : b.avg (fun _ => c) x = c := by
  rw [avg, ← Finset.sum_mul, b.sum_weight hx, one_mul]

theorem avg_le_const (hx : x ∈ b.set) {c : ℝ} (h : ∀ y ∈ b.bd, u y ≤ c) :
    b.avg u x ≤ c :=
  (b.avg_le hx h).trans_eq (b.avg_const hx c)

theorem const_le_avg (hx : x ∈ b.set) {c : ℝ} (h : ∀ y ∈ b.bd, c ≤ u y) :
    c ≤ b.avg u x :=
  (b.avg_const hx c).symm.trans_le (b.avg_le hx h)

theorem avg_add (u v : BLine K → ℝ) (x) :
    b.avg (fun y => u y + v y) x = b.avg u x + b.avg v x := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (u v : BLine K → ℝ) (x) :
    b.avg (fun y => u y - v y) x = b.avg u x - b.avg v x := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_const_mul (c : ℝ) (u : BLine K → ℝ) (x) :
    b.avg (fun y => c * u y) x = c * b.avg u x := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_of_mem_bd (u : BLine K → ℝ) (hx : x ∈ b.bd) : b.avg u x = u x :=
  (b.extend_interp u (b.bd_subset hx)).symm.trans (b.extend_interp_of_mem_bd u hx)

theorem continuousAt_avg (u : BLine K → ℝ) (hx : x ∈ b.set) :
    ContinuousAt (b.avg u) x :=
  tendsto_finsetSum _ fun y _ => (b.continuousAt_weight hx y).mul tendsto_const_nhds

/-- Tower identity along nested boxes. -/
theorem avg_avg {c : Box K} (h : b.set ⊆ c.set) (u : BLine K → ℝ) (hx : x ∈ b.set) :
    b.avg (c.avg u) x = c.avg u x := by
  have e (y) (hy : y ∈ b.set) : c.avg u y = extend (c.interp u) y :=
    (c.extend_interp u (h hy)).symm
  rw [b.avg_congr (fun y hy => e y (b.bd_subset hy)), e x hx]
  exact (((c.harmOn_interp u).mono h).extend_eq_sum hx).symm

/-- Change in average when cutting through one more vertex. -/
theorem avg_cut {c : Box K} (h : b.set ⊆ c.set) (hy : y ∈ b.bd)
    (hd : ∀ z ∈ b.bd, z ≠ y → z ∈ c.bd)
    (u : BLine K → ℝ) (hx : x ∈ b.set) :
    c.avg u x - b.avg u x = b.weight x y * (c.avg u y - u y) := by
  rw [← b.avg_avg h u hx, ← b.avg_sub]
  apply Finset.sum_eq_single_of_mem y hy
  intro z hz hne
  dsimp only
  rw [c.avg_of_mem_bd _ (hd z hz hne), sub_self, mul_zero]

end Box

theorem HarmAt.shPt {f : K → ℝ} (hf : HarmAt x f) : SHPt (extend f) x :=
  ⟨hf.continuousAt.upperSemicontinuousAt, _, hf.eventually, fun _ hx h =>
    (HarmOn.extend_eq_sum (f := f) (fun _ hy => h hy) (interior_subset hx)).le⟩

namespace SHPt

/-- A local minorant suffices, provided usc. -/
theorem of_minorant (hu : SHPt u x) (hv : UpperSemicontinuousAt v x)
    (hle : ∀ᶠ y in 𝓝 x, u y ≤ v y) (he : u x = v x) : SHPt v x := by
  obtain ⟨U, hU, hu⟩ := hu.local_avg
  refine ⟨hv, _, inter_mem hU hle, ?_⟩
  intro b hx h
  rw [← he]
  exact (hu b hx (h.trans inter_subset_left)).trans
    (b.avg_le (interior_subset hx) (fun _ hy => (h (b.bd_subset hy)).2))

theorem congr (hu : SHPt u x) (h : u =ᶠ[𝓝 x] v) : SHPt v x := by
  refine hu.of_minorant ?_ h.le h.eq_of_nhds
  intro c hc
  filter_upwards [h, hu.upper c (h.eq_of_nhds.trans_lt hc)] with y he hy using he.symm.trans_lt hy

theorem const (c : ℝ) : SHPt (fun _ => c) x :=
  (harmAt_const c).shPt.congr (Eventually.of_forall (extend_const c))

theorem max (hu : SHPt u x) (hv : SHPt v x) : SHPt (fun y => Max.max (u y) (v y)) x := by
  have h : UpperSemicontinuousAt (fun y => Max.max (u y) (v y)) x := by
    intro c hc
    filter_upwards [hu.upper c (max_lt_iff.mp hc).1, hv.upper c (max_lt_iff.mp hc).2]
      with y hy hy' using max_lt hy hy'
  rcases le_total (u x) (v x) with h' | h'
  · exact hv.of_minorant h (Eventually.of_forall fun _ => le_max_right ..) (max_eq_right h').symm
  · exact hu.of_minorant h (Eventually.of_forall fun _ => le_max_left ..) (max_eq_left h').symm

theorem add (hu : SHPt u x) (hv : SHPt v x) : SHPt (fun y => u y + v y) x := by
  obtain ⟨U, hU, hu'⟩ := hu.local_avg
  obtain ⟨V, hV, hv'⟩ := hv.local_avg
  refine ⟨hu.upper.add hv.upper, _, inter_mem hU hV, ?_⟩
  intro b hx h
  rw [b.avg_add]
  exact add_le_add (hu' b hx (h.trans inter_subset_left)) (hv' b hx (h.trans inter_subset_right))

theorem sub_harm {f : K → ℝ} (hu : SHPt u x) (hf : HarmAt x f) :
    SHPt (fun y => u y - extend f y) x := by
  refine (hu.add hf.neg.shPt).congr ?_
  filter_upwards [hf.eventually] with y hy
  rw [hy.extend_neg, sub_eq_add_neg]

theorem const_mul (hu : SHPt u x) {c : ℝ} (hc : 0 ≤ c) : SHPt (fun y => c * u y) x := by
  obtain ⟨U, hU, hu'⟩ := hu.local_avg
  refine ⟨?_, U, hU, ?_⟩
  · rcases hc.eq_or_lt with rfl | h
    · simpa using (const (x := x) 0).upper
    · intro d hd
      exact (hu.upper _ ((lt_div_iff₀' h).mpr hd)).mono (fun _ hy => (lt_div_iff₀' h).mp hy)
  · intro b hx h
    rw [b.avg_const_mul]
    exact mul_le_mul_of_nonneg_left (hu' b hx h) hc

end SHPt

end OAI.NumberTheory.Langlands.BLine
