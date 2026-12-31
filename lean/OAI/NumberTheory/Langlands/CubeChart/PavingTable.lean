module

public import OAI.NumberTheory.Langlands.CubeChart.Cube
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Nonlinear errors for mixed paving. Summarized in PavingTable at side w.
-/

namespace OAI.NumberTheory.Langlands.CubeChart

open Filter Topology

variable {H : Type} [Group H] {d : ℕ}
local notation "V" => Fin d → ℝ

/-- At side w, the nonlinear translations behave like the translations
in the L model up to distortion 1+O(w). -/
public structure PavingTable (C D : CubeChart H d) (L : V ≃ₗ[ℝ] V) (u v k w : ℝ) :
    Prop where
  /-- Read the target cube in the D coordinates. -/
  read (g) : g ∈ C.cube w → ‖L (D.coord g)‖ ≤ (1 + k * w) * w / 2
  /-- Relative displacement is controlled by coordinate difference. -/
  shift (g p) : g ∈ C.cube w → ‖L p‖ ≤ w →
    (D.atPt p)⁻¹ * g ∈ D.cube ((1 + v * w) * (2 * ‖D.coord g - p‖))
  /-- Translate a D tile. -/
  write (p x) : ‖L p‖ ≤ w → x ∈ D.cube w →
    ‖D.coord (D.atPt p * x) - p‖ ≤ (1 + u * w) * ‖D.coord x‖ ∧
    (‖L (D.coord (D.atPt p * x))‖ ≤ (1 - k * w) * w / 2 →
      D.atPt p * x ∈ C.cube w)

variable {C D : CubeChart H d} [TopologicalSpace H] [IsTopologicalGroup H]

public lemma table_linear_bound (L : V ≃ₗ[ℝ] V) : ∃ B > 0, ∀ p, ‖L p‖ ≤ B * ‖p‖ :=
  L.toContinuousLinearEquiv.toContinuousLinearMap.bound

/-! Coordinate comparisons in both directions, before localizing. -/

omit [IsTopologicalGroup H] in
private lemma compare (c : C.Local) (d' : D.Local) {L : V ≃ₗ[ℝ] V} {R : ℝ}
    (hR : 0 < R)
    (err : ∀ᶠ g in 𝓝 1, ‖C.coord g - L (D.coord g)‖ ≤ R * ‖D.coord g‖ ^ 2) :
    ∃ k > 0, ∀ᶠ g in 𝓝 1, ∀ w : ℝ,
      (‖C.coord g‖ ≤ w / 2 → ‖L (D.coord g)‖ ≤ (1 + k * w) * w / 2) ∧
      (‖L (D.coord g)‖ ≤ (1 - k * w) * w / 2 → g ∈ C.cube w) := by
  obtain ⟨A, hA, Ale⟩ := table_linear_bound L.symm
  let K := R * A ^ 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨2 * K, by positivity, ?_⟩
  have lim : Tendsto (fun g => K * ‖L (D.coord g)‖) (𝓝 1) (𝓝 0) := by
    have lc : Continuous L := L.toContinuousLinearEquiv.continuous
    simpa using ((lc.tendsto _).comp d'.tendsto_coord).norm.const_mul K
  filter_upwards [err, c.test,
    lim.eventually (gt_mem_nhds (show (0 : ℝ)<1 / 2 by norm_num))]
    with g e test small w
  have b : ‖D.coord g‖ ≤ A * ‖L (D.coord g)‖ := by simpa using Ale (L (D.coord g))
  have e : ‖C.coord g - L (D.coord g)‖ ≤ K * ‖L (D.coord g)‖ ^ 2 :=
    calc
      _ ≤ R * ‖D.coord g‖ ^ 2 := e
      _ ≤ R * (A * ‖L (D.coord g)‖) ^ 2 := by gcongr
      _ = _ := by unfold K; ring
  have l := norm_sub_norm_le (L (D.coord g)) (C.coord g)
  rw [norm_sub_rev] at l
  have h := norm_sub_norm_le (C.coord g) (L (D.coord g))
  constructor
  · intro hw
    have bw : ‖L (D.coord g)‖ ≤ w := by
      linarith only [hw, e, l, mul_le_mul_of_nonneg_right small.le (norm_nonneg (L (D.coord g)))]
    have : K * ‖L (D.coord g)‖ ^ 2 ≤ K * w ^ 2 := by gcongr
    linarith only [hw, e, l, this]
  · intro hw
    have bw : ‖L (D.coord g)‖ ≤ w := by
      linarith only [hw, norm_nonneg (L (D.coord g)), show 0 ≤ K * w ^ 2 by positivity]
    have : K * ‖L (D.coord g)‖ ^ 2 ≤ K * w ^ 2 := by gcongr
    apply test
    linarith only [hw, e, h, this]

omit [IsTopologicalGroup H] in
private lemma guard_pair (c : C.Local) {P : V × H → Prop}
    (h : ∀ᶠ z in 𝓝 (0, 1), P z) (L : V ≃ₗ[ℝ] V) :
    ∀ᶠ w in 𝓝 0, ∀ p g, ‖L p‖ ≤ w → g ∈ C.cube w → P (p, g) := by
  rw [nhds_prod_eq] at h
  obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp h
  have lim : Tendsto L.symm (𝓝 0) (𝓝 0) := by
    have lc : Continuous L.symm := L.symm.toContinuousLinearEquiv.continuous
    simpa using lc.tendsto 0
  obtain ⟨r, hr, rle⟩ := Metric.eventually_nhds_iff.mp (lim.eventually (eventually_mem_set.mpr hs))
  filter_upwards [gt_mem_nhds hr, c.near_cube (eventually_mem_set.mpr ht)] with w hw e p g a b
  apply h
  constructor
  · change p ∈ s
    simpa using rle (y := L p) (by simpa using lt_of_le_of_lt a hw)
  · exact e g b

/-- The nonlinear error table applies at all sufficiently small widths. -/
public lemma paving_table (c : C.Local) (d' : D.Local) {L : V ≃ₗ[ℝ] V} {R : ℝ}
    (hR : 0 < R)
    (err : ∀ᶠ g in 𝓝 1, ‖C.coord g - L (D.coord g)‖ ≤ R * ‖D.coord g‖ ^ 2) :
    ∃ u > 0, ∃ v > 0, ∃ k > 0, ∀ᶠ w in 𝓝 0, PavingTable C D L u v k w := by
  obtain ⟨A, hA, Ale⟩ := table_linear_bound L.symm
  have bound {w} {p} (h : ‖L p‖ ≤ w) : ‖p‖ ≤ A * w :=
    (by simpa using Ale (L p) : ‖p‖ ≤ A * ‖L p‖).trans (by gcongr)
  obtain ⟨k, hk, compares⟩ := compare c d' hR err
  obtain ⟨u, hu, push⟩ := d'.mul
  obtain ⟨v, hv, pull⟩ := d'.rel
  refine ⟨u * A, by positivity, v * A, by positivity, k, hk, ?_⟩
  let f := 𝓝 ((0, 1) : V × H)
  have h₁ : Tendsto Prod.fst f (𝓝 0) := continuous_fst.tendsto _
  have h₂ : Tendsto Prod.snd f (𝓝 1) := continuous_snd.tendsto _
  have h₃ : Tendsto (fun z => D.atPt z.1) f (𝓝 1) := d'.tendsto_atPt.comp h₁
  have h₄ : Tendsto (fun z => D.atPt z.1 * z.2) f (𝓝 1) := by simpa using h₃.mul h₂
  have h₅ : Tendsto (fun z => (D.atPt z.1)⁻¹ * z.2) f (𝓝 1) := by simpa using h₃.inv.mul h₂
  have right := h₃.prodMk_nhds h₂
  filter_upwards [c.near_cube compares, c.bound,
    guard_pair c ((h₁.eventually d'.exact).and
      ((right.eventually pull).and (h₅.eventually d'.test))) L,
    guard_pair d' ((h₁.eventually d'.exact).and
      ((right.eventually push).and (h₄.eventually compares))) L]
    with w e b shift write
  constructor
  · exact fun g h => (e g h w).1 (b g h)
  · intro g p hg hp
    obtain ⟨l, h, test⟩ := shift p g hp hg
    rw [l] at h
    apply test
    have : v * ‖p‖ * ‖D.coord g - p‖ ≤ v * (A * w) * ‖D.coord g - p‖ := by
      have := bound hp
      gcongr
    linarith only [h, this,
      norm_sub_norm_le (D.coord ((D.atPt p)⁻¹ * g)) (D.coord g - p)]
  · intro p x hp hx
    obtain ⟨l, h, test⟩ := write p x hp hx
    refine ⟨?_, (test w).2⟩
    rw [l, ← sub_sub] at h
    have : u * ‖p‖ * ‖D.coord x‖ ≤ u * (A * w) * ‖D.coord x‖ := by
      have := bound hp
      gcongr
    linarith only [h, this,
      norm_sub_norm_le (D.coord (D.atPt p * x) - p) (D.coord x)]

end OAI.NumberTheory.Langlands.CubeChart
