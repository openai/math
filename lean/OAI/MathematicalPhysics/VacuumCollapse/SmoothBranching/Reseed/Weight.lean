module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WideNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Strong

/-!
# Rest weights through the splice

This is the strong topology part of Ig1; it provides `WeightAPI` of
`Seed`. See `Launch.Strong` for conventions
(in particular subtracting the exact isotropic model here). In this file
we need no geometry of that variant: after stitching in a single dyadic
annulus, we keep the datum unchanged in the interior, and only need an
exact Kerr end with suitable bounds on parameters,
besides estimates in the annulus itself.

We explain the key argument `Splice.stay`. Work nonstandardly, writing
R_i = 2^i and τ_i = R_i^(-1/2).

* Start at `d`, strong of order j with mass m. Suppose we change to a
  vacuum `e` at a far scale n. They agree inside radius 0.75 R_n. Beyond
  1.4 R_n, `e` has an exact Kerr end, with bounded center and spin per
  unit mass, and mass a = m + O(τ_n²) (more than sufficient accuracy
  is available to us in `joined_splice`).
* For u = remainder(a,e) - remainder(m,d), we need infinitesimal strong
  norm. We write the Strong (also Wide) squared norms as sums of payments,
  one per annulus (index i+1) and one for the core (`strong`, `wide`).
  The Strong annular payment is R_i³ times a Sobolev energy for the zoom
  (including factor R_i on second form); thus o(1) corresponds to
  Sobolev smallness o(τ_i³) (`tiny_iff`). Remainders O(τ_i⁴) in classical
  norm pay only O(τ_i²), summable geometric (`pays_geom`).
  For standard annuli and core use compact C^j convergence.
* For huge i with |i−n| ≥ 2, majorize u payments by a summable series.
  Indeed, the zoomed model is isotropic with error O(τ_i⁴) beyond first
  order I + 2mτ_i²/r I (`model_first`); that's also the accuracy for
  the Kerr ends (`match_model`, using `TailAPI.weak`). In an exterior
  annulus (`Change.far`) the new remainder thus pays geometrically;
  the original remainder payments are summable by hypothesis. In an interior
  annulus (`Splice.inner_pay`) we just pay for the difference of models,
  again O(τ_i⁴) since the mass gap is O(τ_i²).
* For the exceptional i=n (`Splice.center`), mere infinitesimal payment
  suffices. The zoomed new data are Sobolev o(τ_n³) from the Schwarzschild
  Kerr end (by hypothesis; in the application piece together estimates
  via `patch_small`). Likewise the original data (`input_small`, using
  summability). Again model differences are O(τ_n⁴).
* And we can simply skip i=n±1! Their payments are covered by neighbors
  via the missing annulus estimate below. See `skip` for the dominated
  convergence argument: the pointwise hypothesis at huge indices unfolds
  to a tail estimate up to a uniform standard constant (`uniform`).
* Hence we stay inside any strong neighborhood. New data are themselves
  strong (`finite_exact`, by geometric estimates). Compare also
  `Change.fixed_radius`, the simpler argument under local convergence
  with a uniform standard radius for the exact ends.
* `close` gives a single such neighborhood enforcing all required Wide
  as well as Strong tests; this also handles Spark (essentially since
  Gaussian remainders have finite strong norm).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section

section
namespace Weight
open SmoothBranching.Extensions

open _root_.Set _root_.Filter MeasureTheory Ultra PDE
open ENNReal (ofReal)
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open WideNorm (scale zone)

variable {j : ℕ}

section Payments

/-! ## Payments -/

/-- Core and annuli indexed as in WideNorm (`n+1` at radius `2^n`). -/
@[expose] public def pay (j w : ℕ) (d : Data) (n : ℕ) : ENNReal :=
  ofReal (scale n) ^ w * energy j (zone n) (zoom (scale n) d)

section Scale
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : V 3 → F}

def piece (j w : ℕ) (f : V 3 → F) (n : ℕ) : ENNReal :=
  ofReal (scale n) ^ w * ∫⁻ x in zone n, WideNorm.energy j (WideNorm.scaled n f) x

lemma energy_const_smul {c : ℝ} (hc : 0 ≤ c) (hf : ContDiff ℝ j f) (x) :
    WideNorm.energy j (c • f) x = ofReal c ^ 2 * WideNorm.energy j f x := by
  rw [WideNorm.energy, WideNorm.energy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (Nat.cast_le.mpr hi)).contDiffAt,
    enorm_smul, Real.enorm_of_nonneg hc, mul_pow]

end Scale

variable {d : Data}

lemma pay_eq (hd : ContDiff ℝ ∞ d) (w n : ℕ) :
    pay j w d n = piece j w d.h n + piece (j - 1) (w + 2) d.k n := by
  have hk := WideNorm.scaled_cd (contDiff_infty.mp hd.snd (j - 1)) n
  have hc := (WideNorm.scale_pos n).le
  have he : (zoom (scale n) d).k = scale n • WideNorm.scaled n d.k := rfl
  simp_rw [pay, energy, he, energy_const_smul hc hk]
  rw [lintegral_const_mul', mul_add, piece, piece, pow_add, mul_assoc]
  · rfl
  · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma strong (hd : ContDiff ℝ ∞ d) : strongSq j d = ∑' n, pay j 3 d n := by
  simp_rw [pay_eq hd]
  rw [ENNReal.tsum_add]
  rfl

public lemma wide (hd : ContDiff ℝ ∞ d) : wideSq j d = ∑' n, pay j 1 d n := by
  simp_rw [pay_eq hd]
  rw [ENNReal.tsum_add]
  rfl

/-! ## Missing annulus estimate

If one scale at radius 2R is skipped, its energy in the physical annulus
(R, 4R) is captured by the two neighbors at R and 4R (sphere null).
Write contributions in physical variables: scale-R energy has weight
`R^(v+2i)` on squared derivatives of order i. Here v=0 for the metric
and v=2 for second form.
-/

section Physical
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : V 3 → F} {r s : ℝ}

def density (j v : ℕ) (f : V 3 → F) (r : ℝ) (x : V 3) : ENNReal :=
  ∑ i ∈ Finset.range (j + 1),
    ofReal r ^ (v + 2 * i) * ‖iteratedFDeriv ℝ i f x‖ₑ ^ 2

def physical (r : ℝ) : Set (V 3) := {x | r / 2 < rad x ∧ rad x < 2 * r}

lemma dilate (hr : 0 < r) :
    MeasurePreserving (fun x : V 3 => r • x) (ofReal r ^ 3 • volume) volume := by
  refine ⟨measurable_const_smul _, ?_⟩
  rw [Measure.map_smul _ (measurable_const_smul r).aemeasurable, Measure.map_addHaar_smul _ hr.ne',
    show Module.finrank ℝ (V 3) = 3 by simp [V], smul_smul, abs_of_pos (by positivity),
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]

lemma piece_eq (hf : ContDiff ℝ ∞ f) (j v k : ℕ) :
    piece j (3 + v) f (k + 1) = ∫⁻ x in physical (2 ^ k), density j v f (2 ^ k) x := by
  let r := scale (k + 1)
  have hr : 0 < r := WideNorm.scale_pos _
  have hphysical : (r • ·) ⁻¹' physical r = zone (k + 1) := by
    ext x
    change _ / 2 < rad (r • x) ∧ _ ↔ _
    rw [rad_smul, abs_of_pos hr, ← mul_one_div, mul_comm 2, mul_lt_mul_iff_right₀ hr,
      mul_lt_mul_iff_right₀ hr]
    rfl
  rw [show (2 : ℝ) ^ k = r from rfl]
  rw [← (dilate hr).setLIntegral_comp_preimage_emb (measurableEmbedding_const_smul₀ hr.ne'),
    setLIntegral_smul_measure, hphysical, smul_eq_mul, piece, pow_add, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro x
  rw [density, WideNorm.energy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm, WideNorm.scaled_norm (contDiff_infty.mp hf i),
    ENNReal.ofReal_mul (pow_nonneg hr.le _), ENNReal.ofReal_pow hr.le, ofReal_norm, mul_pow,
    ← pow_mul, mul_comm i, pow_add, mul_assoc]

lemma density_le {v m : ℕ} (hm : v + 2 * j ≤ m) (h : r ≤ 2 * s) (x) :
    density j v f r x ≤ 2 ^ m * density j v f s x := by
  rw [density, density, Finset.mul_sum]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h'
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ((pow_le_pow_left' h' _).trans ?_) _
  rw [mul_pow]
  have := Finset.mem_range.mp hi
  exact mul_le_mul_left (pow_le_pow_right' (by norm_num) (by omega)) _

lemma physical_cover (hr : 0 < r) :
    physical (2 * r) ≤ᵐ[volume] (physical r ∪ physical (2 * (2 * r)) : Set _) := by
  have h : ∀ᵐ x ∂radialLaw 3, x ≠ 2 * r := by
    simp [ae_iff, radialLaw]
  filter_upwards [Round.split.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae h)]
    with x hx ⟨hl, hu⟩
  rcases lt_or_gt_of_ne (show rad x ≠ 2 * r from hx) with h | h
  · exact Or.inl ⟨by linarith only [hl, hr], h⟩
  · exact Or.inr ⟨by linarith only [h], by linarith only [hu, hr]⟩

lemma missing_piece (hf : ContDiff ℝ ∞ f) {v m : ℕ} (hm : v + 2 * j ≤ m) (k : ℕ) :
    piece j (3 + v) f (k + 1 + 1) ≤
      2 ^ m * (piece j (3 + v) f (k + 1) + piece j (3 + v) f (k + 2 + 1)) := by
  simp_rw [piece_eq hf]
  rw [pow_succ' _ (k + 1), pow_succ', mul_add]
  apply (lintegral_mono' (Measure.restrict_mono_ae (physical_cover (by positivity))) le_rfl).trans
  apply (lintegral_union_le _ _ _).trans
  simp_rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by norm_num : (2 : ENNReal) ≠ ⊤))]
  refine add_le_add (lintegral_mono (density_le hm le_rfl)) (lintegral_mono (density_le hm ?_))
  linarith only [show (0 : ℝ) < 2 ^ k by positivity]

end Physical

lemma missing_pay (hd : ContDiff ℝ ∞ d) (k : ℕ) :
    pay j 3 d (k + 2) ≤ 2 ^ (2 * j + 2) * (pay j 3 d (k + 1) + pay j 3 d (k + 3)) := by
  simp_rw [pay_eq hd]
  rw [add_add_add_comm, mul_add]
  exact add_le_add (missing_piece hd.fst (v := 0) (by omega) k)
    (missing_piece hd.snd (by omega) k)

/-! ## Summation

`Pays x y`: x bounded by y up to a finite constant (ENNReal costs).
`Null x`: x infinitesimal.
-/

def Pays (x y : Hy ENNReal) : Prop :=
  ∃ C : ENNReal, C < ⊤ ∧ Ev (x ≤ C * y)

abbrev Null (x : Hy ENNReal) := Near (𝓝 0) x

section
variable {x y z u : Hy ENNReal}

lemma Pays.of_le (h : Ev (x ≤ y)) : Pays x y :=
  ⟨1, by simp, h.mono fun h => h.trans_eq (one_mul _).symm⟩

lemma Pays.trans (p : Pays x y) (q : Pays y z) : Pays x z := by
  obtain ⟨C, hC, p⟩ := p
  obtain ⟨D, hD, q⟩ := q
  refine ⟨C * D, ENNReal.mul_lt_top hC hD, ?_⟩
  filter_upwards [p, q] with i p q
  rw [mul_assoc]
  exact p.trans (mul_le_mul_right q _)

lemma Pays.add (p : Pays x y) (q : Pays z u) : Pays (x + z) (y + u) := by
  obtain ⟨C, hC, p⟩ := p
  obtain ⟨D, hD, q⟩ := q
  refine ⟨max C D, max_lt hC hD, ?_⟩
  filter_upwards [p, q] with i p q
  rw [mul_add]
  exact add_le_add (p.trans (mul_le_mul_left (le_max_left ..) _))
    (q.trans (mul_le_mul_left (le_max_right ..) _))

lemma Null.add (p : Null x) (q : Null y) : Null (x + y) := by
  simpa only [add_zero] using! p.tendsto.add q.tendsto

lemma Pays.null (p : Pays x y) (h : Null y) : Null x := by
  obtain ⟨C, hC, p⟩ := p
  have h := ENNReal.Tendsto.const_mul h.tendsto (.inr hC.ne)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) p
end

variable {q : Hy (ℕ → ENNReal)} {r : ℕ → ENNReal}

lemma cut (f : ℕ → ENNReal) (N : ℕ) :
    ∑ i ∈ Finset.range N, f i + ∑' i, f (i + N) = ∑' i, f i :=
  ENNReal.summable.sum_add_tsum_nat_add'

/-- Uniformize the majorant at huge indices. -/
lemma uniform
    (large : ∀ k : Hy ℕ, Near atTop k → Pays (q k) (r k)) :
    ∃ C : ENNReal, C < ⊤ ∧ ∃ N : ℕ, Ev (∀ k ≥ N, q k ≤ C * r k) := by
  obtain ⟨n, s, hs, h⟩ := uniformize_near (l := atTop)
    (fun n k => q k ≤ n * r k) (.of_forall fun k _ _ h h' =>
      h'.trans (mul_le_mul_left (Nat.cast_le.mpr h) _))
    (by
      intro k hk
      obtain ⟨C, hC, h⟩ := large k hk
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hC.ne
      exact ⟨n, h.mono fun h => h.trans (mul_le_mul_left hn.le _)⟩)
  obtain ⟨N, hN⟩ := mem_atTop_sets.mp hs
  exact ⟨n, by simp, N, h.mono fun h k hk => h k (hN _ hk)⟩

/-- A Tannery lemma. -/
lemma sum_null (hr : ∑' k, r k < ⊤)
    (small : ∀ k : ℕ, Null (q k))
    (large : ∀ k : Hy ℕ, Near atTop k → Pays (q k) (r k)) :
    Null (∑' k, q k) := by
  obtain ⟨C, hC, N, h⟩ := uniform large
  have ht := ENNReal.Tendsto.const_mul (ENNReal.tendsto_sum_nat_add r hr.ne) (.inr hC.ne)
  rw [mul_zero] at ht
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨k, hk, hlt⟩ := ((eventually_ge_atTop N).and (ht.eventually (gt_mem_nhds hε))).exists
  let T := C * ∑' i, r (i + k)
  have hm : Null (∑ i ∈ Finset.range k, q i) := by
    simpa only [Finset.sum_const_zero] using! tendsto_finsetSum (Finset.range k)
      (fun i _ => (small i).tendsto)
  have lt : 0 + T < ε := (zero_add T).trans_lt hlt
  filter_upwards [h, (hm.tendsto.add_const T).eventually (ge_mem_nhds lt)] with i h hlt
  rw [← cut _ k]
  apply (add_le_add le_rfl _).trans hlt
  unfold T
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun j => h _ (by omega))

lemma sum_finite (hr : ∑' k, r k < ⊤) {p : ℕ → ENNReal}
    (small : ∀ k : ℕ, p k < ⊤)
    (large : ∀ k : Hy ℕ, Near atTop k → Pays (p k) (r k)) :
    ∑' k, p k < ⊤ := by
  obtain ⟨C, hC, N, h⟩ := uniform (q := p) large
  have h := ev_const.mp h
  rw [← cut _ N] at hr ⊢
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun k _ => small k), ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mp hr).2)
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i => h _ (by omega))

lemma sum_bound (f : ℕ → ENNReal) (n : ℕ) :
    ∑' k, f k ≤ (∑' k, if k < n ∨ n + 2 < k then f k else 0) +
      (f n + f (n + 1) + f (n + 2)) := by
  rw [← tsum_ite_eq n f, ← tsum_ite_eq (n + 1) f, ← tsum_ite_eq (n + 2) f]
  simp_rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases h : k < n ∨ n + 2 < k
  · rw [ite_eq_left h]
    exact le_self_add
  · have : k = n ∨ k = n + 1 ∨ k = n + 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp

lemma middle_null {d : Hy Data} (hd : Ev (ContDiff ℝ ∞ d))
    {k₁ k₂ k₃ : Hy ℕ} (hk : Ev (0 < k₁ ∧ k₂ = k₁ + 1 ∧ k₃ = k₂ + 1))
    (hl : Null (pay j 3 d k₁)) (hr : Null (pay j 3 d k₃)) :
    Null (pay j 3 d k₂) := by
  refine Pays.null ⟨2 ^ (2 * j + 2), ENNReal.pow_lt_top (by norm_num), ?_⟩ (hl.add hr)
  filter_upwards [hd, hk] with i hd hk
  obtain ⟨h, l, r⟩ := hk
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [r, l, hk]
  exact missing_pay hd k

/-- To get infinitesimal total on annuli and core, handle standard scales
individually. Among the far scales, allow one exceptional annulus (index
`n+1`) with mere infinitesimal contribution; **ignore** both its neighbors.
Require summable domination on all other annuli. -/
lemma skip {d : Hy Data} (hd : Ev (ContDiff ℝ ∞ d))
    (hr : ∑' k, r k < ⊤) {n : Hy ℕ} (hn : Near atTop n)
    (small : ∀ k : ℕ, Null (pay j 3 d k))
    (center : Null (pay j 3 d (n + 1)))
    (large : ∀ k : Hy ℕ, Near atTop k → Ev (k < n ∨ n + 2 < k) →
      Pays (pay j 3 d k) (r k)) :
    Null (∑' k, pay j 3 d k) := by
  let piece : Hy (ℕ → ENNReal) := fun k =>
    if k < n ∨ n + 2 < k then pay j 3 d k else 0
  have mono (k : Hy ℕ) : Pays (piece k) (pay j 3 d k) :=
    Pays.of_le (.of_forall (by intro; dsimp [piece]; split; exact le_rfl; exact zero_le))
  have rest : Null (∑' k, piece k) := by
    apply sum_null hr (fun k => (mono k).null (small k))
    intro k hk
    by_cases h : Ev (k < n ∨ n + 2 < k)
    · exact (mono k).trans (large k hk h)
    · refine Pays.of_le ?_
      filter_upwards [ev_not.mpr h] with i h
      simpa only [piece, ite_eq_right h] using (zero_le : (0 : ENNReal) ≤ r k)
  have far (k : Hy ℕ) (h : Ev (k < n ∨ n + 2 < k)) : Null (pay j 3 d k) := by
    refine (Pays.of_le ?_).null rest
    filter_upwards [h] with i h
    conv_lhs => rw [show pay j 3 d k = piece k from (ite_eq_left h).symm]
    exact ENNReal.le_tsum k
  have hn := near_atTop.mp hn 2
  have lo : Null (pay j 3 d n) := by
    refine middle_null hd ?_ (far (n - 1) ?_) center
    all_goals filter_upwards [hn] with i h; omega
  have hi : Null (pay j 3 d (n + 2)) := by
    refine middle_null hd ?_ center (far (n + 3) ?_)
    all_goals filter_upwards; omega
  exact (Pays.of_le (.of_forall (sum_bound _ _))).null
    (rest.add ((lo.add center).add hi))

end Payments

/-! ## Payment estimates -/

variable {n : Hy ℕ}

/-- The tariff on a dyadic annulus. -/
def fee (n : ℕ) : ENNReal := ofReal (R n) ^ 3

lemma pay_next (n : ℕ) (d : Data) :
    pay j 3 d (n + 1) = fee n * energy j shell (zoom (R n) d) := by
  rw [pay, show zone (n + 1) = shell by norm_num [zone, shell, ringSet]]
  rfl

lemma scale_fee (n : ℕ) (b : ℝ) :
    fee n * ofReal (τ n ^ 3 * b) ^ 2 = ofReal b ^ 2 := by
  rw [ENNReal.ofReal_mul (pow_nonneg (τ_pos n).le _), mul_pow, ← mul_assoc,
    ← ENNReal.ofReal_pow (pow_nonneg (τ_pos n).le _), pow_right_comm, τ_sq, fee,
    ← ENNReal.ofReal_pow (R_pos n).le, ← ENNReal.ofReal_mul (pow_nonneg (R_pos n).le _),
    ← mul_pow, mul_inv_cancel₀ (R_pos n).ne', one_pow, ENNReal.ofReal_one, one_mul]

lemma tiny_iff {x : Hy ENNReal} :
    TinySq x (τ n ^ 3) ↔ Null (fee n * x) := by
  constructor
  · rintro ⟨b, hb, h⟩
    have h0 : Null (ofReal (b / τ n ^ 3) ^ 2) := by
      simpa using! ENNReal.Tendsto.pow (n := 2)
        (ENNReal.tendsto_ofReal hb.little.littleO.tendsto_div_nhds_zero)
    refine (Pays.of_le ?_).null h0
    filter_upwards [h] with i h
    rw [← scale_fee n, mul_div_cancel₀ _ (pow_ne_zero _ (τ_pos n).ne')]
    exact mul_le_mul_right h _
  · intro h
    let b : Hy ℝ := √(fee n * x).toReal
    have h0 : b ≺ 1 := by
      apply near_zero_iff.mp
      simpa only [ENNReal.toReal_zero, Real.sqrt_zero] using!
        ((ENNReal.tendsto_toReal (by simp)).comp h.tendsto).sqrt
    refine ⟨τ n ^ 3 * b, ?_, ?_⟩
    · simpa only [mul_one] using (Bound.refl (τ n ^ 3)).mul_strict h0
        (.of_forall fun [_] => pow_ne_zero _ (τ_pos n).ne')
    · filter_upwards [h.tendsto.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hx
      have hn := R_pos n
      apply (ENNReal.mul_le_mul_iff_right (a := fee n) (by unfold fee; positivity)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp
      rw [scale_fee, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]

def geom : ℕ → ENNReal
  | 0 => 0
  | n + 1 => ofReal (τ n) ^ 2

lemma geom_sum : ∑' k, geom k < ⊤ := by
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := geom) (k := 1), Finset.sum_range_one]
  simp_rw [geom, ← ENNReal.ofReal_pow (τ_pos _).le, τ_sq,
    ENNReal.ofReal_inv_of_pos (R_pos _), R, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat, ENNReal.inv_pow, ENNReal.tsum_geometric_two]
  norm_num

lemma shell_bd : Bornology.IsBounded shell := bounded_ringSet ..

lemma vol_coeff (j : ℕ) {s : Set (V 3)} (h : volume s < ⊤) :
    2 * ((j : ENNReal) + 1) * volume s < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (by simp)) h

/-- Remainders of order two (`R^(-2) = τ^4`) give geometric bounds. -/
lemma pays_geom {d : Hy Data} (h : BigC j shell (zoom (R n) d) (τ n ^ 4)) :
    Pays (pay j 3 d (n + 1)) (geom (n + 1)) := by
  obtain ⟨b, ⟨C, hC, hb⟩, h⟩ := h
  have hcoef := ENNReal.mul_lt_top (vol_coeff j shell_bd.measure_lt_top)
    (ENNReal.pow_lt_top (n := 2) (ENNReal.ofReal_lt_top (r := C)))
  refine ⟨_, hcoef, ?_⟩
  filter_upwards [hb, h] with i hb h
  rw [abs_of_pos (pow_pos (τ_pos n) _)] at hb
  have hb : b ≤ τ n ^ 3 * (C * τ n) :=
    (le_abs_self _).trans (hb.trans_eq (by ring))
  rw [pay_next, geom, mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul hC.le, ← scale_fee n,
    mul_left_comm _ (fee n)]
  gcongr
  apply (energy_of_cBall isOpen_shell.measurableSet h).trans
  gcongr

public lemma zoom_sub (c : ℝ) (d e : Data) :
    zoom c (d - e) = zoom c d - zoom c e :=
  funext fun _ => Prod.ext rfl (smul_sub ..)

lemma zoom_smooth (c : ℝ) {d : Data} (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (zoom c d) :=
  contDiff_iff_contDiffAt.mpr fun _ => Data.contDiffAt_zoom hd.contDiffAt

/-! ### Standard scales -/

def core : Set (V 3) := {x | rad x ≤ 2}

lemma compact_core : IsCompact core := isCompact_rad_le _

lemma pay_bound (j k : ℕ) :
    ∃ C : ENNReal, C < ⊤ ∧ ∀ (d : Data) (b : ℝ), CBall j core (zoom (scale k) d) b →
      pay j 3 d k ≤ C * ofReal b ^ 2 := by
  have hcoef := ENNReal.mul_lt_top
    (ENNReal.pow_lt_top (n := 3) (ENNReal.ofReal_lt_top (r := scale k)))
    (vol_coeff j compact_core.measure_lt_top)
  refine ⟨_, hcoef, ?_⟩
  intro d b h
  rw [pay, mul_assoc]
  exact mul_le_mul_right ((energy_mono _ _ (fun _ hx => (WideNorm.rad_lt hx).le)).trans
    (energy_of_cBall compact_core.measurableSet h)) _

lemma pay_finite {d : Data} (hd : ContDiff ℝ ∞ d) (k) : pay j 3 d k < ⊤ := by
  obtain ⟨C, hC, h⟩ := pay_bound j k
  have hz := contDiff_infty.mp (zoom_smooth (scale k) hd) j
  obtain ⟨b, hb⟩ := exists_cBall compact_core (fun _ _ => hz.contDiffAt)
  exact (h d b hb).trans_lt (ENNReal.mul_lt_top hC (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))

lemma pay_null {d : Hy Data} {e : Data} (h : ∀ x, TendsCAt j uf @d e x)
    (hd : Ev (ContDiff ℝ ∞ (d - e))) (k) :
    Null (pay j 3 (d - e) k) := by
  let r := scale k
  let f : Hy Data := zoom r d
  have hz (x) : TendsCAt j uf @f (zoom r e) x := by
    have hx := ((tendsCAt_fixed (c := r)).smul (tendsCAt_id (x := x))).andThen (h _)
    exact hx.fst.prodMk (tendsCAt_fixed.smul hx.snd)
  obtain ⟨C, hC, hpay⟩ := pay_bound j k
  have ht : Tendsto (fun b => C * ofReal b ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_ofReal (a := 0)
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))) (.inr hC.ne)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨b, hb, hb'⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (ge_mem_nhds hε))).exists
  have hjet : Ev (∀ x ∈ core, jnorm j (f - zoom r e) x ≤ b) :=
    compact_core.eventually_all fun x _ =>
      ((hz x).tendsto_jnorm_sub le_rfl).eventually (ge_mem_nhds hb)
  filter_upwards [hd, hjet] with i hd hjet
  refine (hpay _ b ⟨le_of_lt hb, fun _ _ =>
    (contDiff_infty.mp (zoom_smooth r hd) j).contDiffAt, ?_⟩).trans hb'
  rw [zoom_sub]
  exact hjet

/-! ## On far scales the models differ only at second order -/

structure Mass (m : ℝ) (a : Hy ℝ) : Prop where
  pos : 0 < m
  near : Near (𝓝 m) a

variable {m : ℝ} {a : Hy ℝ}

lemma Mass.fixed (hm : 0 < m) : Mass m m := ⟨hm, tendsto_const_nhds⟩

lemma Mass.positive (h : Mass m a) : Ev (0 < a) :=
  h.near.ev (lt_mem_nhds h.pos)

lemma Mass.moderate (h : Mass m a) : a ≐ 1 := by
  refine ⟨.of_big (h.near.tendsto.isBigO_one _), .of_at (2 / m) ?_⟩
  filter_upwards [h.near.ev (le_mem_nhds (half_lt_self h.pos))] with i hi
  rw [abs_one, div_mul_eq_mul_div, le_div_iff₀ h.pos]
  linarith [le_abs_self a]

lemma reaches (hn : Huge n) (b : ℝ) :
    Ev (∀ x ∈ shell, b < rad (R n • x)) := by
  filter_upwards [(tends_R.comp hn).eventually (eventually_ge_atTop (2 * b))] with i hi x hx
  change _ ≤ R n at hi
  rw [rad_smul, abs_of_pos (R_pos n)]
  linarith [mul_lt_mul_of_pos_left hx.1 (R_pos n)]

def radial (k : ℕ) : Data := fun x => (((rad x)⁻¹ ^ k) • 1, 0)

lemma radial_big (k : ℕ) (j : ℕ) {c t : Hy ℝ} (h : c ≲ t) :
    BigC j shell (c • radial k) t := by
  let s := core ∩ {x | 0.5 ≤ rad x}
  have sc : IsCompact s := compact_core.inter_right (isClosed_le continuous_const continuous_rad)
  have cd (x) (hx : x ∈ s) : ContDiffAt ℝ j (radial k) x := by
    have hp : 0 < rad x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.5) hx.2
    have hz : x ≠ 0 := by intro he; simp [he] at hp
    exact ((((contDiffAt_rad hz).inv hp.ne').pow _).smul contDiffAt_const).prodMk contDiffAt_const
  obtain ⟨b, hb⟩ := exists_cBall sc cd
  have hb := hb.restrict (show shell ⊆ s from fun _ hx => ⟨hx.2.le, hx.1.le⟩)
  exact ⟨_, by simpa only [mul_one] using h.abs.mul (.const b), .of_forall fun [_] => hb.smul c⟩

lemma first_difference (h : a - m ≲ τ n ^ 2) (j : ℕ) :
    BigC j shell (first a n - first m n) (τ n ^ 4) := by
  have hb : 2 * (a - m) * τ n ^ 2 ≲ τ n ^ 4 := by
    refine ((h.const_mul 2).mul (.refl (τ n ^ 2))).trans (.of_ev_eq (.of_forall ?_))
    exact fun [_] => (pow_add _ 2 2).symm
  refine (radial_big 1 j hb).congr isOpen_shell (.of_forall ?_)
  intro i x _
  refine Prod.ext ?_ ?_
  · dsimp [first, radial]
    rw [← sub_smul, ← mul_smul, τ_sq]
    simp only [div_eq_mul_inv, mul_inv_rev]
    congr 1
    ring
  · simp [first, radial]

abbrev T (m) := Strong.model m 0

lemma model_first [Static.API] (ha : Mass m a) (hn : Huge n) (j : ℕ) :
    BigC j shell (zoom (R n) (T a) - first a n) (τ n ^ 4) := by
  let c : Hy ℝ := (1 / 2) * a * τ n ^ 2
  have c2 : c ≲ τ n ^ 2 := by
    simpa only [one_mul] using (ha.moderate.1.const_mul (1 / 2)).mul (.refl (τ n ^ 2))
  have cp (p : ℕ) (hp : 2 ≤ p) : c ^ p ≲ τ n ^ 4 := by
    have := c2.pow p
    simp only [← pow_mul] at this
    rcases hp.eq_or_lt with rfl | h
    · exact this
    · exact this.trans (hn.τ_pow (by omega)).bound
  have h2 := radial_big 2 j ((cp 2 le_rfl).const_mul 6)
  have h3 := radial_big 3 j ((cp 3 (by decide)).const_mul 4)
  have h4 := radial_big 4 j (cp 4 (by decide))
  refine ((h2.add h3).add h4).congr isOpen_shell ?_
  filter_upwards [ha.positive, ha.near.ev (ge_mem_nhds (lt_add_one m)),
    reaches hn (3 * (m + 1))] with i hp hle hr x hx
  have hmod := Strong.rest hp (le_trans (by gcongr) (hr x hx).le)
  refine Prod.ext ?_ ?_
  · dsimp [zoom, T, Data.h, first, radial, c]
    rw [hmod, Data.schwarzschild, rad_smul, abs_of_pos (R_pos n)]
    simp only [← mul_smul, ← add_smul, ← sub_smul, τ_sq, div_eq_mul_inv, mul_inv_rev]
    congr 1
    ring
  · simp [zoom, T, Data.k, first, radial, hmod, Data.schwarzschild]

lemma model_difference [Static.API] (ha : Mass m a) (hn : Huge n) (j : ℕ)
    (h : a - m ≲ τ n ^ 2) :
    BigC j shell (zoom (R n) (T a) - zoom (R n) (T m)) (τ n ^ 4) := by
  simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using
    ((model_first ha hn j).add (first_difference h j)).sub
      (model_first (.fixed ha.pos) hn j)

/-- This is where the Kerr expansion enters the weight estimates. -/
lemma match_model [Static.API] [TailAPI] (ha : Mass m a) (hn : Huge n) {q : Hy Dip}
    (hq : ‖q‖ ≲ 1) (j : ℕ) :
    BigC j shell (zoom (R n) (rest a q.1 q.2) - zoom (R n) (T a)) (τ n ^ 4) := by
  simpa only [sub_sub_sub_cancel_right] using
    (TailAPI.weak ha.positive ha.moderate hn hq j).sub (model_first ha hn j)

lemma big_small {d : Hy Data} (hn : Huge n) (h : BigC j shell d (τ n ^ 4)) :
    SmallH j shell d (τ n ^ 3) :=
  (h.small (hn.τ_pow (by decide))).smallH isOpen_shell.measurableSet shell_bd

section Input

variable [Static.API] [SecondAPI] {d : Data}

/-! ## Payments for Strong data -/

lemma smooth_rem (hm : 0 < m) (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (remainder m d) :=
  hd.sub (contDiff_iff_contDiffAt.mpr fun _ =>
    Strong.cd_model contDiffAt_const contDiffAt_const contDiffAt_id hm)

lemma paid (hd : Strong j m 0 d) :
    ∑' k, pay j 3 (remainder m d) k < ⊤ := by
  rw [← strong (smooth_rem hd.pos hd.cd)]
  exact hd.finite

lemma input_small [TailAPI] (hd : Strong j m 0 d) (hn : Huge n) :
    SmallH j shell (zoom (R n) d - base m n) (τ n ^ 3) := by
  have h : SmallH j shell (zoom (R n) (remainder m d)) (τ n ^ 3) := by
    refine ⟨.of_forall (fun [_] => (contDiff_infty.mp (zoom_smooth _
      (smooth_rem hd.pos hd.cd)) j).contDiffOn), tiny_iff.mpr ?_⟩
    simp only [← pay_next]
    exact (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (paid hd).ne).comp
      ((tendsto_add_atTop_nat 1).comp hn)
  simp only [remainder, zoom_sub] at h
  have h0 := match_model (.fixed hd.pos) hn (q := 0) (.const _) j
  simpa only [sub_sub_sub_cancel_right] using! h.sub (big_small hn h0) isOpen_shell

lemma incoming [TailAPI] (hj : 100 ≤ j) (hd : Strong j m 0 d) (hn : Huge n) :
    Stock j m n (zoom (R n) d) := by
  have h := input_small hd hn
  have vac : Ev ((zoom (R n) d).SmoothVac) :=
    .of_forall fun [_] => hd.toSmoothVac.zoom _
  exact
    { vac := vac.mono fun h => (vac_univ.mpr h).mono (subset_univ _)
      near := h.ring (by norm_num) (by norm_num) (by omega)
      global_vac := vac
      small := h }

end Input

/-- Shift from the payment index to the annulus index. -/
lemma shift {f g : Hy (ℕ → ENNReal)} {k : Hy ℕ} (hk : Near atTop k)
    (h : ∀ i : Hy ℕ, Huge i → Ev (k = i + 1) → Pays (f (i + 1)) (g (i + 1))) :
    Pays (f k) (g k) := by
  let i : Hy ℕ := k - 1
  have hi : Huge i := tendsto_atTop.mpr fun m =>
    (near_atTop.mp hk (m + 1)).mono fun h => Nat.le_sub_of_add_le h
  have hs : Ev (k = i + 1) := (near_atTop.mp hk 1).mono fun h => (Nat.sub_add_cancel h).symm
  obtain ⟨C, hC, h⟩ := h i hi hs
  exact ⟨C, hC, (hs.and h).mono fun ⟨hi, h⟩ => by dsimp only; rw [hi]; exact h⟩

lemma zoom_congr {d e : Data} {c : ℝ} {x} (h : d (c • x) = e (c • x)) :
    zoom c d x = zoom c e x := by
  unfold zoom Data.h Data.k
  rw [h]

/-! ## Far payments and exact ends -/

lemma far_payment [Static.API] [TailAPI]
    (ha : Mass m a) {q : Hy Dip} (hq : ‖q‖ ≲ 1) (hn : Huge n) {e : Hy Data}
    (h : Ev (∀ x ∈ shell, e (R n • x) = rest a q.1 q.2 (R n • x))) :
    Pays (pay j 3 (remainder a e) (n + 1)) (geom (n + 1)) := by
  apply pays_geom
  simp only [remainder, zoom_sub]
  exact (match_model ha hn hq j).congr isOpen_shell
    (h.mono fun h x hx => congrArg₂ (· - ·) (zoom_congr (h x hx)) rfl)

section AllOrders
variable [Static.API] [SecondAPI] [TailAPI]
variable {d : Data} {z l : V 3}

lemma finite_exact (hm : 0 < m) (hd : ContDiff ℝ ∞ d) (he : Exact m z l d) :
    strongSq j (remainder m d) < ⊤ := by
  have cr := smooth_rem hm hd
  rw [strong cr]
  apply sum_finite geom_sum (pay_finite cr)
  intro k hk
  obtain ⟨b, hb⟩ := he
  exact shift hk fun i hi _ => far_payment (.fixed hm) (q := (z, l)) (.const _) hi
    ((reaches hi b).mono fun h x hx => hb _ (h x hx).le)

omit [Static.API] [SecondAPI] in
lemma smooth_end (hm : 0 < m) (z l : V 3) :
    ∃ g : Data, ContDiff ℝ ∞ g ∧ ∃ b, ∀ x, b ≤ rad x → g =ᶠ[𝓝 x] rest m z l := by
  obtain ⟨r, hr⟩ := TailAPI.stable hm (z, l)
  have cd : ContDiffOn ℝ ∞ (rest m z l) {x | r < rad x} := fun x hx =>
    ((hr.self_of_nhds x hx).2.comp x (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  obtain ⟨g, hg, he⟩ := exists_global_contDiff le_rfl (isClosed_le continuous_const continuous_rad)
    (isOpen_lt continuous_const continuous_rad) (fun _ hx => (lt_add_one r).trans_le hx) cd
  exact ⟨_, hg, _, he⟩

lemma finite_spark (hm : 0 < m) (hd : ContDiff ℝ ∞ d) (hs : Spark m z l d) :
    strongSq j (remainder m d) < ⊤ := by
  obtain ⟨g, hg, b, he⟩ := smooth_end hm z l
  have eg : Exact m z l g := ⟨b, fun x hx => (he x hx).self_of_nhds⟩
  have cd : ContDiff ℝ j (d - g) := contDiff_infty.mp (hd.sub hg) j
  have cr := contDiff_infty.mp (smooth_rem hm hg) j
  rw [show remainder m d = (d - g) + remainder m g from (sub_add_sub_cancel ..).symm]
  refine (Strong.sq_add cd cr).trans_lt (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨?_, finite_exact hm hg eg⟩))
  obtain ⟨_, _, r, C, _, h⟩ := hs
  obtain ⟨r', hr⟩ := Strong.rapid (R := r) (d := d - rest m z l)
    (fun n => C * (C * n) ^ n) (fun n x hx => h n x hx.le) j
  apply Strong.rapid_finite (R := max b r') cd
  intro i hi x hx
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hx
  have he' : d - g =ᶠ[𝓝 x] d - rest m z l := EventuallyEq.rfl.sub (he x h₁.le)
  rw [(he'.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hr i hi x h₂

lemma all_orders (hm : 0 < m) (hd : d.SmoothVac) (h : Exact m z l d ∨ Spark m z l d)
    (j : ℕ) : Strong j m 0 d := by
  refine ⟨hd, hm, ?_⟩
  rcases h with h | h
  · exact finite_exact hm hd.cd h
  · exact finite_spark hm hd.cd h

/-- Stabilize both topologies in a strong neighborhood. -/
lemma close [WideAPI] (hd : Strong j m 0 d) {ε : ENNReal} (he : 0 < ε) :
    ∃ v, StrongOpen j v ∧ (m, 0, d) ∈ v ∧
      ∀ m' z a d', (m', 0, d') ∈ v →
        (Exact m' z a d' ∨ Spark m' z a d') →
        Close j m d ε m' d' := by
  obtain ⟨v, hv, hd, h⟩ := Strong.wide_small (x := (m, 0, d)) hd he
  refine ⟨v, hv, hd, fun m' z a d' hx htail => ?_⟩
  have h' := hv.strong _ _ _ hx
  have hk := all_orders h'.pos h'.toSmoothVac htail
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h _ hx
  exact ⟨fun k => ⟨(hk k).wide, hk k⟩, h₁, fun k hkj =>
    ⟨(WideNorm.wideSq_mono hkj _).trans_lt h₃, (Strong.sq_mono hkj _).trans_lt h₂⟩⟩

end AllOrders

/-! ## Staying inside the strong open set -/

lemma pays_sub {d e : Hy Data} (he : Ev (ContDiff ℝ ∞ e)) (hd : Ev (ContDiff ℝ ∞ d)) :
    Pays (pay j 3 (e - d) (n + 1)) (pay j 3 e (n + 1) + pay j 3 d (n + 1)) := by
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [he, hd] with i he hd
  rw [pay_next, pay_next, pay_next, ← mul_add, mul_left_comm, zoom_sub]
  refine mul_le_mul_right ?_ _
  have ce := (contDiff_infty.mp (zoom_smooth (R n) he) j).contDiffOn (s := shell)
  have cd := (contDiff_infty.mp (zoom_smooth (R n) hd) j).contDiffOn (s := shell)
  rw [sub_eq_add_neg, ← energy_neg (zoom (R n) d)]
  exact energy_add isOpen_shell ce cd.neg

/-- Changing data with local convergence and bounds on the new parameters.
For use with either fixed or growing radius of the exact end. -/
structure Change (j : ℕ) (m : ℝ) (d : Data) (a : Hy ℝ) (q : Hy Dip) (e : Hy Data) : Prop where
  start : Strong j m 0 d
  mass : Near (𝓝 m) a
  params : ‖q‖ ≲ 1
  vac : Ev (e.SmoothVac)
  limit (x) : TendsCAt j uf @e d x

variable {d : Data} {q : Hy Dip} {e : Hy Data} {v : Set (ℝ × V 3 × Data)}

/-- Summable majorant (up to constants), apart from exceptional payments. -/
def bill (j : ℕ) (m : ℝ) (d : Data) (k : ℕ) := geom k + pay j 3 (remainder m d) k

namespace Change
variable (h : Change j m d a q e)
include h

lemma pos : Mass m a := ⟨h.start.pos, h.mass⟩

variable [Static.API] [SecondAPI]

lemma sum : ∑' k, bill j m d k < ⊤ := by
  unfold bill
  rw [ENNReal.tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨geom_sum, paid h.start⟩

lemma old_smooth : ContDiff ℝ ∞ (remainder m d) := smooth_rem h.start.pos h.start.cd

lemma new_smooth : Ev (ContDiff ℝ ∞ (remainder a e)) :=
  (h.pos.positive.and h.vac).mono fun hv => smooth_rem hv.1 hv.2.cd

lemma cd : Ev (ContDiff ℝ ∞ (remainder a e - remainder m d)) :=
  h.new_smooth.mono fun he => he.sub h.old_smooth

lemma standard (k : ℕ) :
    Null (pay j 3 (remainder a e - remainder m d) k) := by
  refine pay_null (fun x => (h.limit x).sub ?_) h.cd k
  have model : ContDiffAt ℝ ∞ (fun y : ℝ × V 3 => T y.1 y.2) (m, x) :=
    Strong.cd_model contDiffAt_fst contDiffAt_const contDiffAt_snd h.start.pos
  exact ((tendsCAt_const h.mass.tendsto).prodMk tendsCAt_id).post
    (model.of_le (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))

variable [TailAPI]

lemma far (hn : Huge n)
    (he : Ev (∀ x ∈ shell, e (R n • x) = rest a q.1 q.2 (R n • x))) :
    Pays (pay j 3 (remainder a e - remainder m d) (n + 1)) (bill j m d (n + 1)) :=
  (pays_sub h.new_smooth (.of_forall fun [_] => h.old_smooth)).trans
    ((far_payment h.pos h.params hn he).add (.of_le (.of_forall fun [_] => le_rfl)))

lemma member (hv : StrongOpen j v) (hd : (m, 0, d) ∈ v) (he : Ev (Exact a q.1 q.2 e))
    (hz : Null (∑' k, pay j 3 (remainder a e - remainder m d) k)) :
    Ev ((a, 0, e) ∈ v) := by
  obtain ⟨ε, hε, hb⟩ := hv.isOpen _ _ _ hd
  have hm : Near (𝓝 (m, (0 : V 3))) (a, 0) := h.mass.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.pos.positive, h.vac, h.cd, he, EMetric.tendsto_nhds.mp hm ε hε,
    hz.ev (gt_mem_nhds hε)] with i hp hv cd he hm hz
  exact hb _ _ _ (all_orders hp hv (.inl he) j) hm ((strong cd).trans_lt hz)

lemma fixed_radius (hv : StrongOpen j v) (hd : (m, 0, d) ∈ v) {r : ℝ}
    (tail : Ev (∀ x, r ≤ rad x → e x = rest a q.1 q.2 x)) :
    Ev ((a, 0, e) ∈ v) := by
  apply h.member hv hd (tail.mono fun h => ⟨_, h⟩)
  exact sum_null h.sum h.standard fun _ hk => shift hk fun i hi _ =>
    h.far hi ((tail.and (reaches hi r)).mono fun ⟨he, hr⟩ x hx => he _ (hr x hx).le)

end Change

/-! ## Growing radius -/

/-- Data stitched on annulus `n`, then unzoomed (`e` lives at physical scale). -/
structure Splice (j : ℕ) (m : ℝ) (d : Data)
    (n : Hy ℕ) (a : Hy ℝ) (q : Hy Dip) (e : Hy Data) : Prop where
  huge : Huge n
  gap : a - m ≲ τ n ^ 2
  params : ‖q‖ ≲ 1
  vac : Ev (e.SmoothVac)
  inner : Ev (∀ x, rad x < 0.75 * R n → e x = d x)
  outer : Ev (∀ x, 1.4 * R n ≤ rad x → e x = rest a q.1 q.2 x)
  small : SmallH j shell (zoom (R n) e - base m n) (τ n ^ 3)

lemma one_le (n : ℕ) : 1 ≤ R n := WideNorm.scale_one_le (n + 1)

lemma four_le {i n : ℕ} (h : i + 2 ≤ n) : 4 * R i ≤ R n := by
  unfold R
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, mul_comm, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

namespace Splice
variable (s : Splice j m d n a q e)
include s

lemma exact : Ev (Exact a q.1 q.2 e) := s.outer.mono fun h => ⟨_, h⟩

lemma mass : Near (𝓝 m) a := by
  have h : τ n ^ 2 ≺ 1 := by simpa using s.huge.τ_pow (show 0 < 2 by decide)
  exact tendsto_sub_nhds_zero_iff.mp (near_zero_iff.mpr (s.gap.trans_strict h))

lemma change (hd : Strong j m 0 d) : Change j m d a q e := by
  refine ⟨hd, s.mass, s.params, s.vac, fun x => ?_⟩
  refine (contDiff_infty.mp hd.cd j).contDiffAt.tendsCAt.congr ?_ .rfl
  have h : Ev (rad x + 1 ≤ 0.75 * R n) :=
    ((tends_R.comp s.huge).const_mul_atTop (by norm_num)).eventually (eventually_ge_atTop _)
  exact ((s.inner.and h).prod_mk
    (continuous_rad.continuousAt.eventually (gt_mem_nhds (lt_add_one (rad x))))).mono
      fun _ ⟨⟨eq, hn⟩, hx⟩ => (eq _ (lt_of_lt_of_le hx hn)).symm

lemma witness (hw : Launch.SpliceWitness d) : Ev (Launch.SpliceWitness e) := by
  obtain ⟨U, hne, ho, hr, h⟩ := hw
  filter_upwards [s.inner] with i eq
  refine ⟨U, hne, ho, hr, fun y hy => h y (hy.congr ho ?_)⟩
  intro x hx
  exact eq _ ((hr x hx).2.trans (by linarith [one_le n]))

lemma seed (hm : 0 < m) (hw : Launch.SpliceWitness d) : Ev (Seed a q e) := by
  filter_upwards [s.mass.ev (lt_mem_nhds hm), s.vac, s.witness hw, s.exact] with i hp hv hw he
  exact ⟨hp, hv, hw, he⟩

lemma inner_pay [Static.API] (hm : 0 < m) {i : Hy ℕ} (hi : Huge i) (h : Ev (i + 2 ≤ n)) :
    Pays (pay j 3 (remainder a e - remainder m d) (i + 1)) (bill j m d (i + 1)) := by
  have gap : a - m ≲ τ i ^ 2 := by
    refine s.gap.trans (.of_le (.of_forall fun [_] => sq_nonneg _) (h.mono fun h => ?_))
    rw [τ_sq, τ_sq]
    exact inv_anti₀ (R_pos i) (by linarith [four_le h, R_pos i])
  refine (pays_geom ?_).trans (.of_le (.of_forall fun [_] => le_self_add))
  apply (model_difference ⟨hm, s.mass⟩ hi j gap).neg.congr isOpen_shell
  filter_upwards [h, s.inner] with k hi eq x hx
  have hx : rad (R i • x) < 0.75 * R n := by
    rw [rad_smul, abs_of_pos (R_pos i)]
    linarith [four_le hi, R_pos i, mul_lt_mul_of_pos_left hx.2 (R_pos i)]
  simp only [remainder, zoom_sub, Pi.sub_apply, Pi.neg_apply, zoom_congr (eq _ hx)]
  unfold T
  abel

variable [Static.API] [SecondAPI] [TailAPI]

lemma center (hd : Strong j m 0 d) :
    Null (pay j 3 (remainder a e - remainder m d) (n + 1)) := by
  simp only [pay_next]
  apply tiny_iff.mp
  have h := s.small.sub (input_small hd s.huge) isOpen_shell
  have gap := big_small s.huge (model_difference ⟨hd.pos, s.mass⟩ s.huge j s.gap)
  simp only [sub_sub_sub_cancel_right] at h
  simp only [remainder, zoom_sub]
  simpa only [T, sub_sub_sub_comm] using! (h.sub gap isOpen_shell).tiny

lemma stay (hv : StrongOpen j v) (hd : (m, 0, d) ∈ v) :
    Ev ((a, 0, e) ∈ v) := by
  have hd' := hv.strong _ _ _ hd
  have h := s.change hd'
  apply h.member hv hd s.exact
  refine skip h.cd h.sum s.huge h.standard (s.center hd') ?_
  intro k hk far
  refine shift hk fun i hi he => ?_
  rcases ev_or.mp far with lt | gt
  · exact s.inner_pay hd'.pos hi ((he.and lt).mono fun ⟨_, _⟩ => by omega)
  · apply h.far hi
    filter_upwards [he, gt, s.outer] with _ he gt eq x hx
    apply eq
    rw [rad_smul, abs_of_pos (R_pos i)]
    have h4 := four_le (show n + 2 ≤ i by omega)
    linarith only [h4, R_pos n, mul_lt_mul_of_pos_left hx.1 (R_pos i)]

end Splice

/-! ## Unzooming -/

lemma zoom_inv {c : ℝ} (hc : 0 < c) (d : Data) : zoom c⁻¹ (zoom c d) = d := by
  funext x
  simp [zoom, Data.h, Data.k, hc.ne']

def unzoom (n : ℕ) (w : Data) := zoom (R n)⁻¹ w

lemma zoom_unzoom (n : ℕ) (w : Data) : zoom (R n) (unzoom n w) = w := by
  simpa only [inv_inv] using! zoom_inv (inv_pos.mpr (R_pos n)) w

variable {w : Hy Data}

lemma splice (hn : Huge n) (ha : a - m ≲ τ n ^ 2) (hq : ‖q‖ ≲ 1)
    (hw : Ev w.SmoothVac)
    (inner : Ev (∀ x, rad x < 0.75 → w x = zoom (R n) d x))
    (outer : Ev (∀ x, 1.4 ≤ rad x → w x = zoom (R n) (rest a q.1 q.2) x))
    (small : SmallH j shell (w - base m n) (τ n ^ 3)) :
    Splice j m d n a q (unzoom n w) := by
  refine ⟨hn, ha, hq, hw.mono (fun hw => hw.zoom _), ?_, ?_, ?_⟩
  · filter_upwards [inner] with _ h x hx
    rw [← zoom_inv (R_pos n) d]
    apply zoom_congr
    apply h
    rw [rad_smul, abs_of_pos (inv_pos.mpr (R_pos n)), ← div_eq_inv_mul]
    exact (div_lt_iff₀ (R_pos n)).mpr hx
  · filter_upwards [outer] with _ h x hx
    rw [← zoom_inv (R_pos n) (rest _ _ _)]
    apply zoom_congr
    apply h
    rw [rad_smul, abs_of_pos (inv_pos.mpr (R_pos n)), ← div_eq_inv_mul]
    exact (le_div_iff₀ (R_pos n)).mpr hx
  · simpa only [zoom_unzoom] using small

lemma patch_small {i o : Hy Data} (join : Join j m n i o w)
    (in_ok : SmallH j shell (i - base m n) (τ n ^ 3))
    (out_ok : SmallH j shell (o - base m n) (τ n ^ 3)) :
    SmallH j shell (w - base m n) (τ n ^ 3) := by
  have inner : SmallH j (ringSet 0.5 0.75) (w - base m n) (τ n ^ 3) := by
    refine (in_ok.restrict ?_).congr (isOpen_ringSet ..) ?_
    · exact fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩
    · exact join.joined.mono fun j x hx => congrArg₂ (· - ·) (j.inner x hx.2) rfl
  have outer : SmallH j (ringSet 0.95 2) (w - base m n) (τ n ^ 3) := by
    refine (out_ok.restrict ?_).congr (isOpen_ringSet ..) ?_
    · exact fun _ h => ⟨h.1.trans' (by norm_num), h.2⟩
    · exact join.joined.mono fun j x hx => congrArg₂ (· - ·) (j.outer x hx.1) rfl
  refine ((inner.union outer (isOpen_ringSet ..) (isOpen_ringSet ..)).union join.small
    ((isOpen_ringSet ..).union (isOpen_ringSet ..)) (isOpen_ringSet ..)).restrict ?_
  intro x hx
  by_cases h : rad x < 0.75
  · exact .inl (.inl ⟨hx.1, h⟩)
  by_cases h : 0.95 < rad x
  · exact .inl (.inr ⟨h, hx.2⟩)
  right; constructor <;> linarith

variable [Static.API] [SecondAPI] [TailAPI]

lemma joined_splice (hd : Strong j m 0 d) (hn : Huge n)
    {p : Hy Ten} (hp : ‖p‖ ≲ 1) (hp0 : ‖p.1‖ ≺ 1) {o : Hy Data}
    (out_ok : Sends m n p o)
    (join : Join j m n (zoom (R n) d) o w) (zero : Ev (charge w = 0)) :
    Splice j m d n (mass m n p) p.2 (unzoom n w) := by
  apply splice hn
  · have hp : p.1.1 ≲ 1 := (Bound.of_abs_le (.of_forall fun [_] =>
      (show |p.1.1| ≤ ‖p.1‖ from le_max_left ..).trans (le_abs_self _))).trans hp0.bound
    simpa only [mass, add_sub_cancel_left, mul_one] using
      (hn.τ_pow (show 2 < 3 by decide)).bound.mul hp
  · exact (Bound.of_le (.of_forall fun [_] => norm_nonneg _)
      (.of_forall fun [_] => show ‖p.2‖ ≤ ‖p‖ from le_max_right ..)).trans hp
  · exact (join.joined.and zero).mono fun h => h.1.solves h.2
  · exact join.joined.mono fun j => j.inner
  · exact (join.joined.and out_ok.far).mono fun ⟨j, h⟩ x hx =>
      (j.outer x (lt_of_lt_of_le (by norm_num) hx)).trans (h x hx)
  · exact patch_small join (input_small hd hn)
      ((out_ok.bend j hp0).smallH isOpen_shell.measurableSet shell_bd)

end Weight

/-! ## Outputs -/

open Ultra Weight

variable [Static.API] [SecondAPI] [TailAPI]

/-- Also for the static-end examples: no charges to solve for if a smooth vacuum
interpolation is given directly, and exactly the zero-shift zero-spin parameters. -/
public lemma static_harvest
    {j v} (hv : StrongOpen j v) {m d} (hd : (m, 0, d) ∈ v) (hw : Launch.SpliceWitness d)
    {n : Hy ℕ} (hn : Huge n) {w : Hy Data}
    (vac : Ev w.SmoothVac)
    (inner : Ev (∀ x, rad x < 0.75 → w x = zoom (R n) d x))
    (outer : Ev (∀ x, 1.4 ≤ rad x → w x = base m n x))
    (small : SmallC j shell (w - base m n) (τ n ^ 3)) :
    ∃ d', (m, 0, d') ∈ v ∧ Seed m 0 d' := by
  have s := splice (a := m) (q := 0) hn (by simp only [sub_self]; exact .zero)
    (.const _) vac inner outer (small.smallH isOpen_shell.measurableSet shell_bd)
  apply ev_const.mp
  filter_upwards [s.stay hv hd, s.seed (hv.strong _ _ _ hd).pos hw] with i h hs
  exact ⟨_, h, hs⟩

open scoped Matrix.Norms.Elementwise

/-- Global weight estimates for the Kerr density construction. -/
public theorem weights [WideAPI] : WeightAPI where
  incoming hj _ _ hd _ hn := incoming hj hd hn
  close hd _ he := close hd he
  harvest _ _ hv _ _ hd hw _ hn _ hp hp0 _ _ out_ok join zero := by
    have hd' := hv.strong _ _ _ hd
    have s := joined_splice hd' hn hp hp0 out_ok join zero
    apply ev_const.mp
    filter_upwards [s.stay hv hd, s.seed hd'.pos hw] with i h hs
    exact ⟨_, _, _, h, hs⟩
  move := by
    intro j v hv m q d hd _ a q' e hm hq vac conv tail
    obtain ⟨r, tail⟩ := tail
    refine eventually_iff_near.mpr fun n hn => ?_
    have h : Change j m d (a n) (q' n) (e n) :=
      { start := hv.strong _ _ _ hd
        mass := hn.map hm
        params := .of_big ((hn.map hq).tendsto.norm.isBigO_one _)
        vac := hn.ev vac
        limit x := (conv x).reindex hn.tendsto }
    exact h.fixed_radius hv hd (hn.ev tail)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Reseed.weights

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
