module

public import OAI.NumberTheory.Langlands.CubeChart.Cube
public import Mathlib.LinearAlgebra.Determinant
import OAI.NumberTheory.Langlands.CubeChart.Pavement
import OAI.NumberTheory.Langlands.CubeChart.PavingTable
import Mathlib.Tactic.FieldSimp

/-!
# Mixed-chart paving

The big cube uses one frame (C); tiles use another (D).
Use linear coordinates `L (D.coord ·)` second-order close
to C coordinates. A D grid in this model already sees
the correct volume, even if it doesn't align with C's axes.
Thus take the grid and pay only

* boundary loss of order the tile side;
* relative distortion O(big side) for curvature
  (including the nonlinear translations from tile centers).

The slack in `pave_pack` covers both losses and
buys separation. In `pave_cover` no rate is needed.
-/

namespace OAI.NumberTheory.Langlands.CubeChart

open Filter Topology

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {d : ℕ} {C D : CubeChart H d}
variable {J : Type*} {U : Filter J}

section Packing

omit [TopologicalSpace H] [IsTopologicalGroup H] in
private lemma pack_one {L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)}
    (hL : |LinearMap.det L.toLinearMap| = 1)
    {u v k B w t s pitch : ℝ}
    (hu : 0 < u) (hk : 0 < k) (hB : 0 < B) (bound : ∀ x, ‖L x‖ ≤ B * ‖x‖)
    (table : PavingTable C D L u v k w)
    (ht : 0 < t) (htw : t ≤ w) (dsmall : ∀ x ∈ D.cube t, ‖D.coord x‖ ≤ t / 2)
    {m : ℕ} (hm : 0 < m)
    (margin : (1 + u * w) * t + |s| ≤ pitch)
    (side : (m + 2 * B) * pitch ≤ (1 - k * w) * w) :
    ∃ o : (Fin d → Fin m) → H,
      (∀ j x, x ∈ D.cube t → o j * x ∈ C.cube w) ∧
      ∀ j k, j ≠ k → ∀ x ∈ D.cube t, ∀ y ∈ D.cube t,
        s ≤ ‖D.coord (o j * x) - D.coord (o k * y)‖ := by
  have hw := ht.trans_le htw
  have hp : 0 < pitch := lt_of_lt_of_le (by positivity) margin
  obtain ⟨n, p, hpave⟩ := pavement hL hB bound (a := m * pitch) (by positivity) hp

  -- Tiles centered at the D-grid points
  let g (i) := D.atPt (p i)
  have tile (i x) (hx : x ∈ D.cube t) :
      ‖D.coord (g i * x) - p i‖ ≤ (1 + u * w) * t / 2 ∧ g i * x ∈ C.cube w := by
    have bp : ‖L (p i)‖ ≤ w := by
      linarith only [hw, side, hpave.fits i,
        show 0 ≤ k * w ^ 2 by positivity, show 0 ≤ B * pitch by positivity]
    obtain ⟨move, on⟩ := table.write (p i) x bp (D.cube_mono htw hx)
    have shift : ‖D.coord (g i * x) - p i‖ ≤ (1 + u * w) * t / 2 :=
      move.trans (by rw [mul_div_assoc]; gcongr; exact dsmall x hx)
    refine ⟨shift, on ?_⟩
    have delta : ‖L (D.coord (g i * x)) - L (p i)‖ ≤ B * (pitch / 2) := by
      rw [← map_sub]
      refine (bound _).trans ?_
      gcongr
      linarith only [shift, margin, abs_nonneg s]
    change ‖L (D.coord (g i * x))‖ ≤ _
    linarith only [delta, hpave.fits i, side, norm_sub_norm_le (L (D.coord (g i * x))) (L (p i))]

  -- Have enough tiles by volume.
  have card : Fintype.card (Fin d → Fin m) ≤ Fintype.card (Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have lo := hpave.lower
    rw [mul_pow] at lo
    exact_mod_cast le_of_mul_le_mul_right lo (by positivity)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le card

  refine ⟨fun j => g (f j), fun j x hx => (tile (f j) x hx).2, ?_⟩
  intro i j h x hx y hy
  have tri := dist_triangle4 (p (f i)) (D.coord (g (f i) * x))
    (D.coord (g (f j) * y)) (p (f j))
  simp only [dist_eq_norm] at tri
  rw [norm_sub_rev _ (D.coord (g (f i) * x))] at tri
  linarith only [tri, (tile (f i) x hx).1, (tile (f j) y hy).1, hpave.sep _ _ (f.injective.ne h),
    margin, le_abs_self s]

/- The pitch is (1+r)*t. Thus the nominal count along one axis
  w / ((1 + 2*r) * t)
leaves a spare w * r / (1+2*r); use it to pay for rounding up,
boundary, and distortions. -/
private lemma pack_spare {u k B w t r s : ℝ}
    (hw : 0 < w) (ht : 0 < t) (hr : 0 < r)
    (sep : u * (w / r) + |s / t / r| ≤ 1)
    (vol : (1 + 2 * r) * ((1 + 2 * B) * (1 + r) * (t / w / r) + k * (w / r)) ≤ 1) :
    (1 + u * w) * t + |s| ≤ (1 + r) * t ∧
    (↑(⌊w / t / (1 + 2 * r)⌋₊ + 1 : ℕ) + 2 * B) * ((1 + r) * t) ≤ (1 - k * w) * w := by
  constructor
  · rw [abs_div, abs_div, abs_of_pos ht, abs_of_pos hr] at sep
    field_simp at sep
    linarith only [sep]
  · have m := Nat.floor_le (show 0 ≤ w / t / (1 + 2 * r) by positivity)
    generalize ⌊w / t / (1 + 2 * r)⌋₊ = n at *
    push_cast
    field_simp at m vol
    apply le_of_mul_le_mul_left _ (show 0 < 1 + 2 * r by positivity)
    linarith only [vol, mul_le_mul_of_nonneg_right m (show 0 ≤ 1 + r by positivity)]

end Packing

omit [TopologicalSpace H] [IsTopologicalGroup H] in
private lemma cover_one {L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)}
    (hL : |LinearMap.det L.toLinearMap| = 1)
    {u v k B w t : ℝ}
    (hv : 0 < v) (hk : 0 < k) (hB : 0 < B) (bound : ∀ x, ‖L x‖ ≤ B * ‖x‖)
    (table : PavingTable C D L u v k w)
    (hw : 0 < w) (ht : 0 < t)
    (fits : (1 + k * w) + B * (t / w) ≤ 2) :
    ∃ (n : ℕ) (o : Fin n → H),
      (n : ℝ) * t ^ d ≤ ((1 + k * w) * (1 + v * w) + 2 * B * (t / w)) ^ d * w ^ d ∧
      ∀ g ∈ C.cube w, ∃ j, (o j)⁻¹ * g ∈ D.cube t := by
  have hvw : 0 < 1 + v * w := by positivity
  obtain ⟨n, p, hpave⟩ := pavement hL hB bound
    (show 0 < (1 + k * w) * w by positivity) (show 0 < t / (1 + v * w) by positivity)
  have pitch : t / (1 + v * w) * (1 + v * w) = t := div_mul_cancel₀ t hvw.ne'
  refine ⟨n, fun i => D.atPt (p i), ?_, fun g hg => ?_⟩
  · have count := mul_le_mul_of_nonneg_right hpave.upper (show 0 ≤ (1 + v * w) ^ d by positivity)
    rw [mul_assoc, ← mul_pow, pitch, ← mul_pow] at count
    refine count.trans_eq ?_
    rw [← mul_pow]
    congr 1
    field_simp
  · obtain ⟨j, h⟩ := hpave.cover _ (table.read g hg)
    have bp : ‖L (p j)‖ ≤ w := by
      field_simp at fits
      have t' : t / (1 + v * w) ≤ t := div_le_self ht.le (by simp; positivity)
      linarith only [fits, hpave.fits j, mul_le_mul_of_nonneg_left t' hB.le]
    refine ⟨j, D.cube_mono ?_ (table.shift _ _ hg bp)⟩
    linarith only [pitch, mul_le_mul_of_nonneg_left h hvw.le]

private lemma unratio {f g : J → ℝ}
    (hg : Tendsto g U (𝓝 0)) (h : Tendsto (fun i => f i / g i) U (𝓝 0))
    (pos : ∀ᶠ i in U, 0 < g i) :
    Tendsto f U (𝓝 0) := by
  have lim := h.mul hg
  rw [mul_zero] at lim
  refine lim.congr' (pos.mono ?_)
  exact fun i hi => div_mul_cancel₀ _ hi.ne'

variable (c : C.Local) (d' : D.Local)
variable (shape : ∃ L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ), |LinearMap.det L.toLinearMap| = 1 ∧
    ∃ B > 0, ∀ᶠ g in 𝓝 1, ‖C.coord g - L (D.coord g)‖ ≤ B * ‖D.coord g‖ ^ 2)

include c d' shape

/-- Pack separated D tiles of side t into a C cube of side ℓ, for a pair
of coupled frames. The slack scale r → 0 pays for boundary loss,
nonlinearity, and separation: require t/ℓ, ℓ, and s/t negligible
relative to r. Gives a count suited to losing order r in each dimension.
Separation by s in D coordinates (take s positive for genuine packing). -/
public lemma pave_pack (ℓ t s r : J → ℝ)
    (pos : ∀ᶠ i in U, 0 < ℓ i ∧ 0 < t i ∧ 0 < r i)
    (hr : Tendsto r U (𝓝 0))
    (hℓ : Tendsto (fun i => ℓ i / r i) U (𝓝 0))
    (ht : Tendsto (fun i => t i / ℓ i / r i) U (𝓝 0))
    (hs : Tendsto (fun i => s i / t i / r i) U (𝓝 0)) :
    ∀ᶠ i in U, ∃ o : (Fin d → Fin (⌊ℓ i / t i / (1 + 2 * r i)⌋₊ + 1)) → H,
      (∀ j x, x ∈ D.cube (t i) → o j * x ∈ C.cube (ℓ i)) ∧
      ∀ j k, j ≠ k → ∀ x ∈ D.cube (t i), ∀ y ∈ D.cube (t i),
        s i ≤ ‖D.coord (o j * x) - D.coord (o k * y)‖ := by
  obtain ⟨L, hL, R, hR, err⟩ := shape
  obtain ⟨B, hB, bound⟩ := table_linear_bound L
  obtain ⟨u, hu, v, -, k, hk, table⟩ := paving_table c d' hR err
  have posr := pos.mono fun i h => h.2.2
  have w := unratio hr hℓ posr
  have tw := unratio hr ht posr
  have tlim := unratio w tw (pos.mono fun i h => h.1)
  have sep := (hℓ.const_mul u).add hs.abs
  have vol := (((hr.const_add 1).const_mul (1 + 2 * B)).mul ht).add (hℓ.const_mul k)
  have vol := ((hr.const_mul 2).const_add 1).mul vol
  filter_upwards [pos, w.eventually table, tlim.eventually d'.bound,
    tw.eventually (ge_mem_nhds zero_lt_one),
    sep.eventually (ge_mem_nhds (a := 1) (by simp)),
    vol.eventually (ge_mem_nhds (a := 1) (by simp))]
    with i p hw hd le hs hv
  have le : t i ≤ ℓ i := (div_le_one p.1).mp le
  obtain ⟨margin, side⟩ := pack_spare p.1 p.2.1 p.2.2 hs hv
  exact pack_one hL hu hk hB bound hw p.2.1 le hd (Nat.succ_pos _) margin side

/-- Cover a C cube by translates of D tiles with asymptotically sharp cost. -/
public lemma pave_cover (ℓ t : J → ℝ)
    (pos : ∀ᶠ i in U, 0 < ℓ i ∧ 0 < t i)
    (hℓ : Tendsto ℓ U (𝓝 0))
    (ht : Tendsto (fun i => t i / ℓ i) U (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, ∃ (n : ℕ) (o : Fin n → H), (n : ℝ) * t i ^ d ≤ (1 + ε) * ℓ i ^ d ∧
      ∀ g ∈ C.cube (ℓ i), ∃ j, (o j)⁻¹ * g ∈ D.cube (t i) := by
  obtain ⟨L, hL, R, hR, err⟩ := shape
  obtain ⟨B, hB, bound⟩ := table_linear_bound L
  obtain ⟨u, -, v, hv, k, hk, table⟩ := paving_table c d' hR err
  have buf := (hℓ.const_mul k).const_add 1
  have cost := ((buf.mul ((hℓ.const_mul v).const_add 1)).add (ht.const_mul (2 * B))).pow d
  have pad := buf.add (ht.const_mul B)
  filter_upwards [pos, hℓ.eventually table,
    pad.eventually (ge_mem_nhds (a := 2) (by norm_num)),
    cost.eventually (ge_mem_nhds (a := 1 + ε) (by simpa))]
    with i p hw fits expense
  obtain ⟨n, o, h, cover⟩ := cover_one hL hv hk hB bound hw p.1 p.2 fits
  exact ⟨n, o, h.trans (mul_le_mul_of_nonneg_right expense (pow_nonneg p.1.le _)), cover⟩

end OAI.NumberTheory.Langlands.CubeChart
