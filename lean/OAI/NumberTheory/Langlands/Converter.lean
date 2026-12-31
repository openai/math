module

public import OAI.NumberTheory.Langlands.Digit.CatalystAPI
public import OAI.NumberTheory.Langlands.Digit.Sheet
import OAI.NumberTheory.Langlands.Digit.RowAPI
import OAI.ArithmeticGeometry.Langlands.AinfPhysicalLetter
import OAI.ArithmeticGeometry.Langlands.RectangleRegularity
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Conversion of the theta quotient into a cyclic digit

We use the elementary regularity of p modulo a bracket in cancelling: if
`converter * a = p^k * x` there, then multiplying by (p-bracket) gives
`p^k * a = p^k * (p-bracket) * x`. Hence theta of a vanishes mod bracket.
The other direction uses the kernel computation.

For real cuts we also need that nonzero norms in Cp have rational
depth in p-units (via the spectral norm formula).

This gives, for t ≤ k log p, an injection of DepthRing t into the
standard k-cyclic digit modulo the shift at t. Composing with a reading
therefore gives a map to a cyclic digit modulo a shift. The lifting lemma
for rows then gives an integral row. Its tests at *all* depths s ≤ t agree
with the reading because the converter at t is compatible with s
(just multiply by the same element, and apply the same criterion at s).
Then finite-generation at rational depths and validity as a shell for
measurable depth profiles follow by our general results.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit.CatalystProof

open ArithmeticGeometry.Langlands

open Real Set Function

variable (p : ℕ) [Fact p.Prime]

/-- Rationality of the value group of Cp in logarithmic p-normalization. -/
lemma norm_rat {p : ℕ} [Fact p.Prime] {x : Cp p} (hx : x ≠ 0) : ∃ q : ℚ, ‖x‖ = pRad p q := by
  obtain ⟨y, hy⟩ := (Cp.denseRange p).exists_dist_lt x (norm_pos_iff.mpr hx)
  rw [dist_comm, ← dist_zero_right] at hy
  have e := IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hy.ne
  rw [max_eq_right hy.le, dist_zero_right, dist_zero_right, norm_algebraMap, norm_one,
    mul_one, NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] at e
  let f := minpoly ℚ_[p] y
  obtain ⟨n, hn⟩ := (range_nonempty _).csSup_mem (spectralValueTerms_finite_range f)
  have h : ‖x‖ = spectralValueTerms f n := e.symm.trans hn.symm
  rw [spectralValueTerms] at h
  split at h
  swap
  · exact (hx (norm_eq_zero.mp h)).elim
  rename_i hn'
  have h0 : 0 < (f.natDegree : ℝ) - n := sub_pos.mpr (Nat.cast_lt.mpr hn')
  have nz : f.coeff n ≠ 0 := by
    intro hh
    rw [hh, norm_zero, zero_rpow (one_div_pos.mpr h0).ne'] at h
    exact hx (norm_eq_zero.mp h)
  refine ⟨(f.coeff n).valuation / (f.natDegree - n : ℚ), ?_⟩
  rw [h, Padic.norm_eq_zpow_neg_valuation nz, ← Real.rpow_intCast_mul
    (Nat.cast_nonneg _), Int.cast_neg, mul_one_div, neg_div, pRad]
  push_cast
  rfl

variable {p} {q : ℚ}

lemma pRad_exp (p : ℕ) [Fact p.Prime] (s : ℝ) :
    pRad p s = exp (-(s * logP p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [pRad, Real.rpow_def_of_pos hp, mul_neg, mul_comm (log p)]

variable (p)

lemma theta_norm (hq : 0 ≤ q) :
    ‖Ainf.theta p (Cp p) (boxBracket p q)‖ = exp (-(q * logP p)) := by
  change ‖(Ainf.theta p (Cp p) _ : Cp p)‖ = _
  rw [theta_boxBracket p hq, norm_algebraMap, QpBar.norm_scale, norm_one, mul_one, pRad_exp]

def rel : AinfC p := p - boxBracket p 1

variable {p}

lemma alg_surj (p : ℕ) [Fact p.Prime] (t : ℝ) :
    Surjective (algebraMap (AinfC p) (DepthRing p t)) := by
  intro z
  obtain ⟨x, rfl⟩ := depthMk_surjective p t z
  obtain ⟨y, rfl⟩ := Ainf.theta_surjective p (Cp p) x
  exact ⟨y, rfl⟩

private lemma mem_pair {R : Type} [CommRing R] (a x y : R) :
    a ∈ boxPair x y ↔ ∃ z, y ∣ a - x*z := by
  rw [mem_boxPair]
  constructor
  · rintro ⟨z, w, rfl⟩
    exact ⟨z, w, by rw [mul_comm z, add_sub_cancel_left, mul_comm]⟩
  · rintro ⟨z, w, h⟩
    exact ⟨z, w, by rw [mul_comm z, mul_comm w, ← h, add_sub_cancel]⟩

private lemma cancellation {R : Type} [CommRing R] {x y c r : R}
    (eq : y ∣ x - c*r) (reg : BoxRegularMod x y) (a : R) :
    c*a ∈ boxPair x y ↔ a ∈ boxPair r y := by
  rw [mem_pair, mem_pair]
  refine exists_congr fun z => ⟨fun h => reg _ ?_, fun h => ?_⟩
  · rw [show x*(a-r*z) = (c*a-x*z)*r + (x-c*r)*a by ring]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left eq _)
  · rw [show c*a-x*z = c*(a-r*z) - (x-c*r)*z by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left eq _)

lemma formula (p : ℕ) [Fact p.Prime] (k : ℕ) :
    converter p k * rel p = (p : AinfC p)^k - boxBracket p k := by
  have e (n : ℕ) : boxBracket p n = boxBracket p 1 ^ n := by
    simpa only [mul_one] using boxBracket_nat_mul p n zero_le_one
  rw [rel, e, ← geom_sum₂_mul, geom_sum₂_comm, converter]
  apply congrArg (· * _)
  exact Finset.sum_congr rfl fun i _ => by rw [e, mul_comm]

lemma convert_q (hq : 0 ≤ q) (k : ℕ) (hk : q ≤ k) (a : AinfC p) :
    inc p _ (DA.ofCoeff p k (converter p k * a)) ∈ qshift q (std p _) ↔
      algebraMap (AinfC p) (DepthRing p (q * logP p)) a = 0 := by
  rw [depthRing_algebraMap, depthMk_eq_zero, ← pRad_exp, ← boxSlice_theta,
    DA.ofCoeff_mem_qshift p hq]
  refine cancellation (r := rel p) ?_ ((boxP_regular_mod p q).pow k) a
  rw [formula, sub_sub_cancel]
  exact boxBracket_dvd p hk

variable {t : ℝ}

lemma convert_iff (k : ℕ) (ht : t ≤ k * logP p) (a : AinfC p) :
    inc p _ (DA.ofCoeff p k (converter p k * a)) ∈ shift t (std p _) ↔
      algebraMap (AinfC p) (DepthRing p t) a = 0 := by
  obtain ht'|ht' := le_total t 0
  · exact iff_of_true (le_shift ht' ⟨_, rfl⟩) ((depth_nonpos p ht').allEq ..)
  have nonneg {q : ℚ} (hq : t ≤ q * logP p) : 0 ≤ q :=
    Rat.cast_nonneg.mp (nonneg_of_mul_nonneg_left (ht'.trans hq) (logP_pos p))
  have cut {q : ℚ} (hq : t ≤ q * logP p) : t ≤ (↑(min q (k : ℚ)) : ℝ) * logP p := by
    rw [Rat.cast_min, Rat.cast_natCast, min_mul_of_nonneg _ _ (logP_pos p).le]
    exact le_min hq ht
  rw [mem_shift, depthRing_algebraMap, depthMk_eq_zero]
  constructor
  · rintro ⟨q, hq, hx⟩
    have := (convert_q (nonneg (cut hq)) k (min_le_right ..) a).mp
      (qshift_anti (min_le_left ..) hx)
    rw [depthRing_algebraMap, depthMk_eq_zero] at this
    exact this.trans (exp_le_exp.mpr (neg_le_neg (cut hq)))
  · intro ha
    obtain ⟨q, hq, eq⟩ : ∃ q : ℚ, t ≤ q * logP p ∧
        ‖Ainf.theta p (Cp p) a‖ ≤ exp (-(q * logP p)) := by
      rcases eq_or_ne (Ainf.theta p (Cp p) a) 0 with h|h
      · exact ⟨k, by rwa [Rat.cast_natCast], by rw [h, norm_zero]; exact (exp_pos _).le⟩
      obtain ⟨q, eq⟩ := norm_rat (x := (Ainf.theta p (Cp p) a : Cp p))
        (fun e => h (Subtype.ext e))
      change ‖Ainf.theta p (Cp p) a‖ = _ at eq
      rw [pRad_exp] at eq
      exact ⟨q, neg_le_neg_iff.mp (exp_le_exp.mp (eq.symm.trans_le ha)), eq.le⟩
    refine ⟨_, cut hq, (convert_q (nonneg (cut hq)) k (min_le_right ..) a).mpr ?_⟩
    rw [depthRing_algebraMap, depthMk_eq_zero]
    exact eq.trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (Rat.cast_le.mpr (min_le_left ..)) (logP_pos p).le)))

/-! ### Lift readings to rows -/

lemma rect_lift (k : ℕ) (ht : t ≤ k * logP p) :
    ∃ f : DepthRing p t →ₗ[AinfC p] DA.Sheet p (ZMod (p^k)) t,
      ∀ a, f (algebraMap (AinfC p) (DepthRing p t) a) =
        DA.thin p _ t (DA.ofCoeff p k (converter p k * a)) := by
  let g : AinfC p →ₗ[AinfC p] DA.Sheet p (ZMod (p^k)) t :=
    DA.thin p _ t ∘ₗ DA.ofCoeff p k ∘ₗ LinearMap.mulLeft _ (converter p k)
  refine descend_linear (Algebra.linearMap (AinfC p) (DepthRing p t)) (alg_surj p t) g ?_
  exact fun a ha => (DA.thin_eq_zero ..).mpr ((convert_iff k ht a).mpr ha)

variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]

lemma conversion (d : D →+ DepthRing p t) (k : ℕ) (ht : t ≤ k * logP p) :
    ∃ f : DA p D →ₗ[AinfC p] DA p (ZMod (p^k)), Converts d f := by
  obtain ⟨g, hg⟩ := rect_lift k ht
  obtain ⟨f, hf⟩ := DA.thin_lift p D _ (g.comp (DA.extend p d))
  have coeff (x : DA p D) (a : AinfC p)
      (ha : algebraMap (AinfC p) (DepthRing p t) a = DA.extend p d x) :
      inc p _ (f x - DA.ofCoeff p k (converter p k * a)) ∈ shift t (std p _) := by
    rw [← DA.thin_eq_zero, map_sub, sub_eq_zero, hf, ← hg, ha]
    rfl
  refine ⟨f, coeff, ?_⟩
  intro s hs
  have mem (x : DA p D) :
      inc p _ x ∈ readLat d s ↔ locMap f (inc p _ x) ∈ shift s (std p _) := by
    obtain ⟨a, ha⟩ := alg_surj p t (DA.extend p d x)
    have e := shift_anti hs (coeff x a ha)
    rw [← DA.thin_eq_zero, map_sub, sub_eq_zero] at e
    rw [inc_mem_readLat, ← ha, depthRing_algebraMap, depthMap_depthMk, min_eq_left hs,
      locMap_inc, ← DA.thin_eq_zero, e, DA.thin_eq_zero, convert_iff k (hs.trans ht)]
    rfl
  apply le_antisymm
  · refine le_inf (readLat_le_std d s) fun y hy => ?_
    obtain ⟨x, rfl⟩ := readLat_le_std d s hy
    exact (mem x).mp hy
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact (mem x).mpr hx

lemma cap (d : D →+ DepthRing p t) (s : ℝ) :
    readLat d (min s t) = readLat d s := by
  have mem (x : DA p D) : inc p _ x ∈ readLat d (min s t) ↔ inc p _ x ∈ readLat d s := by
    obtain ⟨a, ha⟩ := depthMk_surjective p t (DA.extend p d x)
    rw [inc_mem_readLat, inc_mem_readLat, ← ha, depthMap_depthMk,
      depthMap_depthMk, min_assoc, min_self]
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := readLat_le_std _ _ hy
    exact (mem x).mp hy
  · intro y hy
    obtain ⟨x, rfl⟩ := readLat_le_std _ _ hy
    exact (mem x).mpr hy

lemma floor_zero (d : D →+ DepthRing p t) (s : ℝ) :
    readLat d (max s 0) = readLat d s := by
  rcases le_total s 0 with h|h
  · rw [max_eq_right h, readLat_nonpos d le_rfl, readLat_nonpos d h]
  · rw [max_eq_left h]

lemma between (d : D →+ DepthRing p t) {s : ℝ} (hs : 0 ≤ s) :
    Between 0 s (readLat d s) := by
  obtain ⟨k, hk⟩ := exists_k_mul_logP p t
  obtain ⟨f, hf⟩ := conversion d k hk
  rw [← cap d s, hf.lat _ (min_le_right ..)]
  exact Row.between ⟨k, f, fun _ => min s t⟩ (u := 0) hs (min_le_left ..)

lemma isLat (d : D →+ DepthRing p t) (s : ℝ) : IsLat (readLat d s) := by
  rw [← floor_zero d s]
  exact (between d (le_max_right ..)).isLat

lemma fg [API] (d : D →+ DepthRing p t) (q : ℚ) (hq : q * logP p ≤ t) :
    (readLat d (q * logP p)).FG := by
  obtain ⟨k, hk⟩ := exists_k_mul_logP p t
  obtain ⟨f, hf⟩ := conversion d k hk
  rw [hf.lat _ hq, shift_q]
  exact Coherent.fg_inf_comap ((isLat_std ..).qshift q) (fg_qshift fg_std q) fg_std _

lemma read_shell [API] (d : D →+ DepthRing p t) {g : ℝ → ℝ} (hg : Measurable g) (a b : ℝ) :
    IsShellOn (fun u => readLat d (g u)) a b := by
  obtain ⟨k, hk⟩ := exists_k_mul_logP p t
  obtain ⟨f, hf⟩ := conversion d k hk
  let r : Row p D := ⟨k, f, fun u => min (max (g u) 0) t⟩
  have hm : Measurable r.depth := (hg.max measurable_const).min measurable_const
  have hb (u) : |r.depth u| ≤ |t| := abs_le.mpr
    ⟨le_min ((neg_nonpos.mpr (abs_nonneg t)).trans (le_max_right ..)) (neg_abs_le t),
      (min_le_right ..).trans (le_abs_self _)⟩
  refine (r.shell hm.aemeasurable (fun u _ => hb u)).congr fun u _ => ?_
  rw [← floor_zero d (g u), ← cap d (max (g u) 0), hf.lat _ (min_le_right ..)]
  rfl

end OAI.NumberTheory.Langlands.Digit.CatalystProof
