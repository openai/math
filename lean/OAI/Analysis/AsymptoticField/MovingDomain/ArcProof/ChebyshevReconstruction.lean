module

public import OAI.Analysis.AsymptoticField.MovingDomain.ArcProof.SpectralCutoff
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.Scalar
import OAI.Analysis.AsymptoticField.Regular


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain.ArcProof

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-! ## Fourier multipliers and damping -/

lemma avg_add {f g : 𝓡 → 𝓒} (hf : NearlyInternal f) (hg : NearlyInternal g) :
    avg (fun t => f t + g t) = avg f + avg g := by
  rw [avg, intervalIntegral_add (short hf) (short hg), smul_add]; rfl

/-- Act by a Fourier multiplier on translates, using packet pairing. -/
def test (c g : 𝓡 → 𝓒) (t : 𝓡) := avg (fun u => packet c u * g (t + u))

variable {c g : 𝓡 → 𝓒} {k : 𝓡}

lemma ni_test (hc : NearlyInternalOn c band) (hg : NearlyInternal g) : NearlyInternal (test c g) :=
  (NearlyInternalOn.const _).smul (NearlyInternalOn.intervalIntegral_const
    (((ni_packet hc).after NearlyInternalOn.id.snd).mul
    (hg.after (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd))))

lemma per_test (hp : Function.Periodic g P) : Function.Periodic (test c g) P := by
  intro t
  simp only [test, add_right_comm t P, hp _]

lemma pcf_test (hc : NearlyInternalOn c band) (hg : NearlyInternal g) (hp : Function.Periodic g P)
    (hk : k ∈ cInt) (hz : k ∉ band → c k = 0) :
    pcf P (test c g) k = c k * pcf P g k := by
  have e : test c g = fun t => isum (-N) N (fun j => cchar P j t * (c j * pcf P g j)) := by
    funext t
    rw [test, pairing hc (hg.after ((NearlyInternalOn.const t).add NearlyInternalOn.id))]
    exact isum_congr fun j hj => by rw [pcf_translate hg hp hj.1, mul_left_comm]
  rw [e]
  exact pcf_synthesis Ppos.ne' (hc.mul ((ni_pcf (short hg)).mono (subset_univ _))) hk
    (fun h => by rw [hz h, zero_mul])

variable {r : ℝ}

/-- Parameter on the circle of radius $ρ=e^{-r}$. -/
def v (r : ℝ) (t : 𝓡) : 𝓒 := (fixed (Real.exp (-r)) : 𝓡) * wave t

/-- Center the geometric series for a symmetric identity. -/
def geom (r : ℝ) (t : 𝓡) := (1 - v r t)⁻¹ - 1 / 2

lemma regular_v (r) : Regular (v r) := (RegularOn.const _).mul RegularOn.id.wave

lemma cabs_v (r t) : cabs (v r t) = fixed (Real.exp (-r)) := by
  rw [v, cabs_mul, cabs_wave, mul_one, cabs_of_nonneg (fixed_nonneg_iff.mpr (Real.exp_pos _).le)]

omit [Scale] in
lemma gap_pos (hr : 0 < r) : 0 < 1 - Real.exp (-r) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr))

lemma gap_v (r t) : fixed (1 - Real.exp (-r)) ≤ cabs (1 - v r t) := by
  rw [fixed_sub, fixed_one, ← cabs_v _ t]
  simpa only [cabs_one] using (le_abs_self _).trans (abs_cabs_sub_cabs_le 1 (v r t))

lemma ne_v (hr : 0 < r) (t) : 1 - v r t ≠ 0 :=
  cabs_pos.mp ((fixed_pos_iff.mpr (gap_pos hr)).trans_le (gap_v ..))

lemma ni_geo (hr : 0 < r) : NearlyInternal (fun t => (1 - v r t)⁻¹) :=
  ((NearlyInternalOn.const 1).sub (regular_v r).ni).inv (fun _ _ => ne_v hr _)

lemma ni_geom (hr : 0 < r) : NearlyInternal (geom r) := (ni_geo hr).sub (.const _)

lemma per_geom (r) : Function.Periodic (geom r) P :=
  fun t => by simp only [geom, v, wave_periodic t]

lemma ni_damp (hr : 0 < r) : NearlyInternal (damp r) :=
  ((NearlyInternalOn.const _).mul ni_abs).cexp (fun _ _ => damp_ok hr _)

lemma damp_neg (r k) : damp r (-k) = damp r k := by rw [damp, abs_neg]; rfl

lemma damp_origin (r) : damp r 0 = 1 := by rw [damp, abs_zero, mul_zero, cexp_zero]

lemma damp_step (hr : 0 < r) (hk : 0 ≤ k) :
    damp r (k + 1) = damp r k * fixed (Real.exp (-r)) := by
  rw [damp, damp, ← cexp_fixed, ← cexp_add (damp_ok hr k) (.fixed _),
    abs_of_nonneg (add_nonneg hk zero_le_one), abs_of_nonneg hk, mul_add, mul_one, fixed_neg]

/-- The geometric series terminates! -/
lemma geo_sum (hr : 0 < r) (t : 𝓡) :
    (1 - v r t)⁻¹ = isum 0 N (fun k => cchar P k t * damp r k) := by
  let f (k : 𝓡) := cchar P k t * damp r k
  have h : NearlyInternal f := (NearlyInternalOn.cchar P .id (.const t)).mul (ni_damp hr).ofReal
  have step k (hk : k ∈ irange 0 N) : -f (k + 1) - -f k = (1 - v r t) * f k := by
    unfold f
    rw [cchar_add_left, damp_step hr hk.2.1, map_mul, cchar_two_cpi 1, one_mul, v]
    ring
  apply mul_left_cancel₀ (ne_v hr t)
  change _ = _ * isum 0 N f
  rw [mul_inv_cancel₀ (ne_v hr t),
    ← isum_map (h.mono (subset_univ _))
      ((NearlyInternalOn.const _).mul NearlyInternalOn.id) (mul_sub _),
    isum_of_primitive (h.neg.mono (subset_univ _)) step]
  rw [cfloor_eq_self Nint, cceil_eq_self (zero_mem _),
    max_eq_left (add_nonneg (zero_le_one.trans one_le_N) zero_le_one)]
  have ge : N ≤ |N + 1| := (le_add_of_nonneg_right zero_le_one).trans (le_abs_self _)
  unfold f
  rw [damp_zero hr ge, damp_origin, cchar_zero_left, map_one, map_zero, mul_zero, one_mul,
    neg_zero, sub_neg_eq_add, zero_add]

lemma pcf_geo (hr : 0 < r) (hk : k ∈ cInt) :
    pcf P (fun t => (1 - v r t)⁻¹) k = if 0 ≤ k then (damp r k : 𝓒) else 0 := by
  let c (j : 𝓡) : 𝓒 := if 0 ≤ j then damp r j else (0 : 𝓒)
  have eq j (hj : j ∈ irange 0 N) : c j = damp r j := ite_eq_left hj.2.1
  have hc : NearlyInternalOn c (irange 0 N) :=
    ((ni_damp hr).ofReal.mono (subset_univ _)).congr eq
  have e t : (1 - v r t)⁻¹ = isum 0 N (fun j => cchar P j t * c j) := by
    rw [geo_sum hr]
    exact isum_congr fun j hj => by rw [eq j hj]
  simp only [e]
  apply pcf_synthesis Ppos.ne' hc hk
  intro hn
  unfold c
  split
  · rename_i h
    have hk' : N < k := lt_of_not_ge fun h' => hn ⟨hk, h, h'⟩
    rw [damp_zero hr (hk'.le.trans (le_abs_self _)), map_zero]
  · rfl

lemma pcf_geom_pair (hr : 0 < r) (hk : k ∈ cInt) :
    pcf P (geom r) k + pcf P (geom r) (-k) = damp r k := by
  unfold geom
  rw [pcf_sub (short (ni_geo hr)) (.const _), pcf_sub (short (ni_geo hr)) (.const _),
    pcf_geo hr hk, pcf_geo hr (neg_mem hk), damp_neg, pcf_const Ppos.ne' _ hk,
    pcf_const Ppos.ne' _ (neg_mem hk)]
  simp only [neg_eq_zero, Left.nonneg_neg_iff]
  rcases lt_trichotomy k 0 with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_right h.not_ge, ite_eq_right h.ne, sub_zero, sub_zero, zero_add]
  · rw [ite_eq_left le_rfl, ite_eq_left rfl, damp_origin, map_one]
    ring
  · rw [ite_eq_left h.le, ite_eq_right h.not_ge, ite_eq_right h.ne', sub_zero, sub_zero, add_zero]

/-- If c is even spectrum in the cutoff and an NI function has
spectrum d·c with Poisson damping d, reconstruct from rational tests. -/
lemma reconstruct (hr : 0 < r) (hc : NearlyInternalOn c band)
    (he : ∀ k ∈ cInt, c (-k) = c k)
    (hz : ∀ k ∈ cInt, k ∉ band → c k = 0)
    (hg : NearlyInternal g) (hp : Function.Periodic g P)
    (hd : ∀ k ∈ cInt, pcf P g k = c k * damp r k) (t : 𝓡) :
    test c (geom r) t + test c (geom r) (-t) = g t := by
  let j := test c (geom r)
  have hj : NearlyInternal j := ni_test hc (ni_geom hr)
  have hj' := hj.after NearlyInternalOn.id.neg (S := univ)
  have pj : Function.Periodic j P := per_test (per_geom r)
  have pj' : Function.Periodic (fun u => j (-u)) P := by
    intro u
    simp only [neg_add, ← sub_eq_add_neg, pj.sub_eq]
  refine congrFun (eq_of_pcf (hj.add hj') hg (pj.add pj') hp Ppos ?_) t
  intro k hk
  have m l (hl : l ∈ cInt) : pcf P j l = c l * pcf P (geom r) l :=
    pcf_test hc (ni_geom hr) (per_geom r) hl (hz l hl)
  rw [pcf_add (short hj) (short hj'), pcf_reflect hj pj hk, m k hk, m _ (neg_mem hk),
    he k hk, hd k hk, ← mul_add, pcf_geom_pair hr hk]

/-! ## Generating function -/

/-- Denominator, cleared of a division by a. -/
def denominator (a r : ℝ) (z : 𝓒) (t : 𝓡) : 𝓒 :=
  (fixed a : 𝓡) * (1 + v r t ^ 2) - 2 * z * v r t

def safe (a r : ℝ) : Set 𝓒 := {z | ∀ t, 1 ≤ ‖denominator a r z t‖}

def kernel (a r : ℝ) (z : 𝓒) (t : 𝓡) : 𝓒 :=
  ((fixed a : 𝓡) * (1 - v r t ^ 2)) / denominator a r z t

/-- Synthesize holomorphic function from spectral data. -/
def generate (a r : ℝ) (c : 𝓡 → 𝓒) (z : 𝓒) : 𝓒 :=
  avg (fun t => packet c t * kernel a r z t)

variable {a : ℝ} {z : 𝓒}

lemma norm_v (r t) : ‖v r t‖ = 1 := by
  rw [← norm_cabs, cabs_v, norm_fixed (Real.exp_pos _).ne']

lemma denom_diff (a r : ℝ) (w z : 𝓒) (t : 𝓡) :
    denominator a r z t - denominator a r w t = 2 * (w - z) * v r t := by
  unfold denominator
  ring

lemma safe_ne (hz : z ∈ safe a r) (t) : denominator a r z t ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (hz t))

lemma open_safe (a r) : IsOpen (safe a r) := by
  rw [Metric.isOpen_iff]
  intro z hz
  refine ⟨1, zero_lt_one, fun w hw t => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  exact (hz t).trans (um_eq_of_near (by
    rw [denom_diff, norm_mul, norm_mul, norm_v, norm_sub_rev]
    simpa using hw.trans_le (hz t))).ge

lemma norm_kernel (ha : 0 < a) (hz : z ∈ safe a r) (t) :
    ‖kernel a r z t‖ ≤ 1 := by
  rw [kernel, norm_div, div_le_iff₀ (zero_lt_one.trans_le (hz t)), one_mul]
  apply le_trans _ (hz t)
  exact um_mul_left (by simp [norm_fixed ha.ne'])
    (um_sub norm_one.le (by simp [norm_v]))

lemma reg_kernel (a r) :
    RegularOn (fun p => kernel a r p.1 p.2) (safe a r ×ˢ univ) := by
  have hv : RegularOn (fun p => v r p.2) (safe a r ×ˢ univ) :=
    (regular_v r).after RegularOn.id.snd
  unfold kernel
  simp only [div_eq_mul_inv]
  exact ((RegularOn.const _).mul ((RegularOn.const _).sub (hv.pow 2))).mul
    (.inv (by unfold denominator; fun_prop) (fun p hp => safe_ne hp.1 p.2))

lemma hol_kernel (a r t) : Hol (fun z => kernel a r z t) (safe a r) := by
  have o := open_safe a r
  have hd : Hol (fun z => denominator a r z t) (safe a r) :=
    (Hol.const ..).sub (((Hol.const ..).mul (.id _) o).mul (.const ..) o) o
  exact (Hol.const ..).divide hd o (fun _ hz => safe_ne hz t)

private lemma hol_weighted {D : Set 𝓒} {K : 𝓒 → 𝓡 → 𝓒}
    (o : IsOpen D) (hK : RegularOn (fun p => K p.1 p.2) (D ×ˢ univ))
    (hf : ∀ t, Hol (fun z => K z t) D) (hg : NearlyInternal g) :
    Hol (fun z => avg (fun t => g t * K z t)) D := by
  have h := Hol.integrate_profile (S := univ) (D := D)
    (f := fun z (p : 𝓡 × 𝓒) => p.2 * K z p.1)
    (RegularOn.id.snd.snd.mul (hK.compRight RegularOn.id.fst (mapsTo_univ ..)))
    (fun _ _ => (Hol.const ..).mul (hf _) o)
    (NearlyInternalOn.id.prod (short hg)) (mapsTo_univ ..) o
  unfold avg
  simp only [Algebra.smul_def]
  exact (Hol.const ..).mul h o

lemma hol_generate (hc : NearlyInternalOn c band) (a r) : Hol (generate a r c) (safe a r) :=
  hol_weighted (open_safe a r) (reg_kernel a r) (hol_kernel a r) (ni_packet hc)

lemma norm_generate (ha : 0 < a) (hc : NearlyInternalOn c band)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ k ∈ band, ‖c k‖ ≤ A)
    (hz : z ∈ safe a r) : ‖generate a r c z‖ ≤ A := by
  apply norm_avg
  · exact (ni_packet hc).mul ((reg_kernel a r).ni.holdLeft hz)
  · exact fun _ => um_mul_right (norm_packet hc hA hb _) (norm_kernel ha hz _)

lemma niOn_generate {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set X} {c : X → 𝓡 → 𝓒} {z : X → 𝓒}
    (hc : NearlyInternalOn (fun p => c p.1 p.2) (S ×ˢ band))
    (hz : NearlyInternalOn z S) (hm : MapsTo z S (safe a r)) :
    NearlyInternalOn (fun x => generate a r (c x) (z x)) S := by
  have hc' : NearlyInternalOn (fun p => packet (c p.1) p.2) (S ×ˢ uIcc 0 P) :=
    niOn_packet (c := fun p : X × 𝓡 => c p.1)
      (hc.compLeft NearlyInternalOn.id.fst mapsTo_fst_prod) NearlyInternalOn.id.snd
  have hk := ((reg_kernel a r).ni.compLeft hz hm).mono
    (prod_mono_right (subset_univ (uIcc 0 P)))
  exact (NearlyInternalOn.const _).smul (.intervalIntegral_const (hc'.mul hk))

lemma v_add (r : ℝ) (t x : 𝓡) : v r (t + x) = wave t * v r x := by
  rw [v, v, wave_add, mul_left_comm]

lemma v_prod (r : ℝ) (t x : 𝓡) :
    v r (t + x) * v r (-t + x) = v r x ^ 2 := by
  rw [v_add, v_add, mul_mul_mul_comm, ← wave_add, add_neg_cancel, wave_zero, one_mul, sq]

lemma v_sum (r : ℝ) (t x : 𝓡) :
    v r (t + x) + v r (-t + x) = 2 * ccos t * v r x := by
  rw [v_add, v_add, ← add_mul, ← star_wave, ← two_cre, ccos]

lemma factor (a r : ℝ) (t x : 𝓡) :
    denominator a r (↑(fixed a * ccos t)) x =
      (fixed a : 𝓡) * ((1 - v r (t + x)) * (1 - v r (-t + x))) := by
  rw [denominator, map_mul, ← v_prod r t x,
    show 2 * (↑(fixed a : 𝓡) * ↑(ccos t)) * v r x = (fixed a : 𝓡) * (2 * ccos t * v r x) by ring,
    ← v_sum]
  ring

lemma kernel_real (ha : 0 < a) (hr : 0 < r) (t x : 𝓡) :
    kernel a r (↑(fixed a * ccos t)) x = geom r (t + x) + geom r (-t + x) := by
  have h : (↑(fixed a : 𝓡) : 𝓒) ≠ 0 := by simpa using (fixed_pos_iff.mpr ha).ne'
  rw [kernel, factor, ← v_prod r t x, mul_div_mul_left _ _ h, geom, geom]
  have aux (u w : 𝓒) (hu : 1 - u ≠ 0) (hw : 1 - w ≠ 0) :
      (1 - u * w) / ((1 - u) * (1 - w)) = ((1 - u)⁻¹ - 1 / 2) + ((1 - w)⁻¹ - 1 / 2) := by
    field_simp
    ring
  exact aux _ _ (ne_v hr _) (ne_v hr _)

lemma generate_real (ha : 0 < a) (hr : 0 < r) (hc : NearlyInternalOn c band) (t : 𝓡) :
    generate a r c (↑(fixed a * ccos t)) =
      test c (geom r) t + test c (geom r) (-t) := by
  simp only [generate, test, kernel_real ha hr t, mul_add]
  have n (s) : NearlyInternal (fun u => packet c u * geom r (s + u)) :=
    (ni_packet hc).mul ((ni_geom hr).after ((NearlyInternalOn.const _).add NearlyInternalOn.id))
  exact avg_add (n t) (n (-t))

/-! ## Patches -/

variable {s : ℝ}

section
omit [Scale]

private lemma nearby {U : Set ℝ} (h : IsOpen U) (h0 : 0 ∈ U) : ∃ x : ℝ, 0 < x ∧ x ∈ U :=
  Filter.nonempty_of_mem (Filter.inter_mem (s := Ioi (0 : ℝ)) self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (h.mem_nhds h0)))

lemma ell_grow (h : Ellipse a r) : ∃ s : ℝ, 0 < s ∧ Ellipse a (r + s) := by
  obtain ⟨s, hs, he⟩ := nearby (U := {s | a * Real.cosh (r + s) < 1})
    (isOpen_lt (by fun_prop) continuous_const) (by simpa using h.small)
  exact ⟨s, hs, h.apos, add_pos h.rpos hs, he⟩

lemma ell_segment (ha : 0 < a) (ha' : a < 1) : ∃ r, Ellipse a r := by
  obtain ⟨r, hr, he⟩ := nearby (U := {r | a * Real.cosh r < 1})
    (isOpen_lt (by fun_prop) continuous_const) (by simpa)
  exact ⟨r, ha, hr, he⟩

private lemma flat_ellipse {b : ℝ} (hb : b < 1) :
    ∃ a r, Ellipse a r ∧ a * Real.exp (-r) ^ 2 + 2 * b * Real.exp (-r) < a := by
  obtain ⟨c, hc, hc'⟩ := exists_between (max_lt hb zero_lt_one)
  obtain ⟨hbc, hc⟩ := max_lt_iff.mp hc
  obtain ⟨x, hx, hx1, h1, h2⟩ := nearby (U := Iio 1 ∩
    ({x | c * (x ^ 2 + 1) < 1} ∩ {x | c * x ^ 2 + b < c}))
    (isOpen_Iio.inter ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const))) (by simp [hc', hbc])
  refine ⟨2 * x * c, -Real.log x, ⟨by positivity, neg_pos.mpr (Real.log_neg hx hx1), ?_⟩, ?_⟩
  · rw [Real.cosh_neg, Real.cosh_eq, Real.exp_neg, Real.exp_log hx]
    apply lt_of_eq_of_lt _ (show c * (x ^ 2 + 1) < 1 from h1)
    field_simp
  · rw [neg_neg, Real.exp_log hx]
    rw [show 2 * x * c * x ^ 2 + 2 * b * x = 2 * x * (c * x ^ 2 + b) by ring]
    exact mul_lt_mul_of_pos_left h2 (by positivity)

end

private lemma appreciable {z w : 𝓒} {a b : ℝ}
    (ha : fixed a ≤ cabs z) (hb : cabs (z - w) ≤ fixed b) (hab : b < a) :
    1 ≤ ‖w‖ := by
  rw [← norm_cabs, ← norm_fixed (sub_pos.mpr hab).ne']
  apply norm_mono (fixed_nonneg_iff.mpr (sub_pos.mpr hab).le)
  rw [fixed_sub, sub_le_comm]
  exact (sub_le_sub_right ha _).trans (((le_abs_self _).trans (abs_cabs_sub_cabs_le ..)).trans hb)

/-- Every subdisk is covered by one patch. -/
lemma broad {b : ℝ} (hb : b < 1) :
    ∃ a r, Ellipse a r ∧ ∀ z, cabs z ≤ fixed b → z ∈ safe a r := by
  obtain ⟨a, r, ha, h⟩ := flat_ellipse hb
  let z0 : 𝓒 := (fixed a : 𝓡)
  have e : cabs z0 = fixed a := cabs_of_nonneg (fixed_nonneg_iff.mpr ha.apos.le)
  refine ⟨a, r, ha, fun z hz t => appreciable e.ge ?_ h⟩
  rw [show z0 - denominator a r z t = -(z0 * v r t ^ 2) + 2 * z * v r t by
    unfold denominator z0; ring]
  apply (cabs_add_le ..).trans
  rw [cabs_neg, cabs_mul, cabs_pow, cabs_mul, cabs_mul, cabs_ofNat, e, cabs_v,
    fixed_add, fixed_mul, fixed_mul, fixed_mul, fixed_ofNat, sq, sq, fixed_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz zero_le_two) (fixed_nonneg_iff.mpr (Real.exp_pos _).le))

variable {x : 𝓡}

lemma slit_cos (hx : |x| ≤ fixed a) : ∃ t, fixed a * ccos t = x := by
  have hi : NearlyInternalOn (fun t => fixed a * ccos t) (uIcc cpi 0) :=
    (NearlyInternalOn.const _).mul NearlyInternalOn.id.ccos
  obtain ⟨t, _, e, _⟩ := hi.hit (by simpa using (abs_le.mp hx).1) (by simpa using (abs_le.mp hx).2)
  exact ⟨_, e⟩

/-- Every patch also covers a tube out to both foci (for agreement via uniqueness).
Here `ha` already took care of fitting the ellipse inside the unit disk;
we don't need its upper bound. -/
lemma tube_cos (ha : Ellipse a r) (hx : |x| ≤ fixed a) :
    Tube (safe a r) x := by
  let d := 1 - Real.exp (-r)
  have hd : 0 < d := gap_pos ha.rpos
  let e := a * (d * d)
  have he : 0 < e := mul_pos ha.apos (mul_pos hd hd)
  obtain ⟨b, hb, hbe⟩ := exists_between (half_pos he)
  refine ⟨b, hb, fun t ht w hw θ => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, fixed a * ccos u = fixed t * x := by
    exact slit_cos (by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (radial_coeff ht)).trans hx)
  have low : fixed e ≤ cabs (denominator a r (fixed t • (x : 𝓒)) θ) := by
    rw [Algebra.smul_def, ← map_mul, ← hu, factor, cabs_mul, cabs_mul,
      cabs_of_nonneg (fixed_nonneg_iff.mpr ha.apos.le)]
    unfold e
    rw [fixed_mul, fixed_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (gap_v ..) (gap_v ..)
      (fixed_nonneg_iff.mpr hd.le) (cabs_nonneg _)) (fixed_nonneg_iff.mpr ha.apos.le)
  apply appreciable low _ ((lt_div_iff₀' zero_lt_two).mp hbe)
  rw [denom_diff, add_sub_cancel_left, cabs_mul, cabs_mul, cabs_ofNat, cabs_v, fixed_mul,
    fixed_ofNat]
  exact (mul_le_of_le_one_right (mul_nonneg zero_le_two (cabs_nonneg _))
    (by simpa using fixed_le.mpr (sub_pos.mp (gap_pos ha.rpos)).le)).trans
      (mul_le_mul_of_nonneg_left hw zero_le_two)

/-! ## Data on patches -/

structure Ready (f : 𝓡 → 𝓡) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  ni : NearlyInternalOn f slit
  test : Cheb f A

def coeff (f : 𝓡 → 𝓡) (a r : ℝ) (k : 𝓡) : 𝓒 :=
  pcf P (profile f a) k / damp r k

def panel (f : 𝓡 → 𝓡) (a r : ℝ) : 𝓒 → 𝓒 :=
  generate a r (coeff f a r)

variable {f : 𝓡 → 𝓡} {A : ℝ}

lemma Ready.coeff_spec (hf : Ready f A) (ha : Ellipse a r) (hk : k ∈ cInt) :
    ‖coeff f a r k‖ ≤ A ∧ pcf P (profile f a) k = coeff f a r k * damp r k := by
  have h : ‖pcf P (profile f a) k‖ ≤ A * ‖(damp r k : 𝓒)‖ := by
    rw [norm_profile hf.ni ha hk]
    simpa only [damp, norm_algebraMap'] using hf.test ha hk
  by_cases h0 : (damp r k : 𝓒) = 0
  · rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at h
    rw [coeff, h0, div_zero, norm_zero, h, zero_mul]
    exact ⟨hf.nonneg, rfl⟩
  · rw [coeff, norm_div, div_mul_cancel₀ _ h0]
    exact ⟨(div_le_iff₀ (norm_pos_iff.mpr h0)).mpr h, rfl⟩

lemma damp_pull (hr : 0 < r) (hs : 0 < s) (k : 𝓡) (z : 𝓒) :
    z * damp (r + s) k / damp r k = z * damp s k := by
  by_cases h : damp r k = 0
  · have h' : damp s k = 0 := by
      by_contra ne
      exact (damp_ne hr k).mpr ((damp_ne hs k).mp ne) h
    rw [h, h', map_zero, div_zero, mul_zero]
  · have d : damp (r + s) k = damp r k * damp s k := by
      rw [damp, fixed_add, neg_add, add_mul, cexp_add (damp_ok hr k) (damp_ok hs k)]
      rfl
    rw [div_eq_iff (by simpa using h), d, map_mul, mul_assoc,
        mul_comm (↑(damp r k) : 𝓒)]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {g : X → 𝓡 → 𝓡}

/-- Division on suitable data by descending along a compact surjection.
Lift to less damped coefficients; the pullback of division just multiplies
by a residual damping factor. -/
private lemma damp_division (hr : 0 < r) (hs : 0 < s)
    {k : X → 𝓡} (hk : NearlyInternalOn k S) (hm : MapsTo k S band)
    {p : X → 𝓒} (hp : NearlyInternalOn p S)
    (hb : ∀ x ∈ S, ∃ z : 𝓒, ‖z‖ ≤ A ∧ p x = z * damp (r + s) (k x)) :
    NearlyInternalOn (fun x => p x / damp r (k x)) S := by
  obtain ⟨T, hT, hBT, -⟩ := cSet_univ.truncate
    (B := Metric.closedBall (0 : 𝓒) A) Metric.isBounded_closedBall
  let U := Icc (-N) N ×ˢ T
  let L (q : 𝓡 × 𝓒) := (q.1, q.2 * damp (r + s) q.1)
  have hl : NearlyInternalOn L U := NearlyInternalOn.id.fst.prod
    (NearlyInternalOn.id.snd.mul (((ni_damp (add_pos hr hs)).after NearlyInternalOn.id.fst).ofReal))
  have hd : NearlyInternalOn (fun q : 𝓡 × 𝓒 => q.2 / damp r q.1) (L '' U) := by
    apply (kSet_Icc.prod hT).descend hl
    exact (NearlyInternalOn.id.snd.mul (((ni_damp hs).after NearlyInternalOn.id.fst).ofReal)).congr
      (fun q _ => damp_pull hr hs q.1 q.2)
  refine hd.comp (hk.prod hp) ?_
  intro x hx
  obtain ⟨z, h1, h2⟩ := hb x hx
  exact ⟨(k x, _), ⟨(hm hx).2, hBT ⟨trivial, mem_closedBall_zero_iff.mpr h1⟩⟩,
    Prod.ext rfl h2.symm⟩

lemma coeff_query (hg : NearlyInternalOn (fun p => g p.1 p.2) (S ×ˢ slit))
    (hb : ∀ x ∈ S, Ready (g x) A) (ha : Ellipse a r)
    {k : X → 𝓡} (hk : NearlyInternalOn k S) (hm : MapsTo k S band) :
    NearlyInternalOn (fun x => coeff (g x) a r (k x)) S := by
  obtain ⟨s, hs, has⟩ := ell_grow ha
  have hp : NearlyInternalOn (fun x => pcf P (profile (g x) a) (k x)) S :=
    .pcf (hg.compRight (U := uIcc 0 P) ((NearlyInternalOn.const _).mul NearlyInternalOn.id.ccos)
      (fun t _ => ha.mem_slit t)).ofReal hk
  exact damp_division (A := A) ha.rpos hs hk hm hp
    (fun x hx => ⟨coeff (g x) a (r + s) (k x), (hb x hx).coeff_spec has (hm hx).1⟩)

lemma Ready.coeff_ni (hf : Ready f A) (ha : Ellipse a r) : NearlyInternalOn (coeff f a r) band :=
  coeff_query (S := band) (g := fun _ => f)
    hf.ni.liftRight
    (fun _ _ => hf) ha .id (fun _ h => h)

lemma panel_query (hg : NearlyInternalOn (fun p => g p.1 p.2) (S ×ˢ slit))
    (hb : ∀ x ∈ S, Ready (g x) A) (ha : Ellipse a r)
    {z : X → 𝓒} (hz : NearlyInternalOn z S) (hm : MapsTo z S (safe a r)) :
    NearlyInternalOn (fun x => panel (g x) a r (z x)) S := by
  apply niOn_generate _ hz hm
  apply coeff_query (g := fun p => g p.1)
    _ (fun _ h => hb _ h.1) ha NearlyInternalOn.id.snd (fun _ h => h.2)
  exact hg.compLeft NearlyInternalOn.id.fst mapsTo_fst_prod

lemma Ready.hol (hf : Ready f A) (ha : Ellipse a r) :
    Hol (panel f a r) (safe a r) :=
  hol_generate (hf.coeff_ni ha) a r

lemma Ready.bound (hf : Ready f A) (ha : Ellipse a r) {z : 𝓒} (hz : z ∈ safe a r) :
    ‖panel f a r z‖ ≤ A :=
  norm_generate ha.apos (hf.coeff_ni ha) hf.nonneg
    (fun _ hk => (hf.coeff_spec ha hk.1).1) hz

lemma Ready.real (hf : Ready f A) (ha : Ellipse a r) (hx : |x| ≤ fixed a) :
    panel f a r x = f x := by
  obtain ⟨t, rfl⟩ := slit_cos hx
  have hg := profile_ni hf.ni ha
  have hc := hf.coeff_ni ha
  rw [panel, generate_real ha.apos ha.rpos hc]
  change _ = profile f a t
  refine reconstruct ha.rpos hc ?_ ?_ hg profile_period
    (fun _ hk => (hf.coeff_spec ha hk).2) t
  · intro k hk
    rw [coeff, coeff, damp_neg, pcf_even hg profile_period profile_even hk]
  · intro k hk hk'
    rw [coeff, damp_off ha.rpos hk hk', map_zero, div_zero]

/-! ## Glue to an extension on the disk -/

def stitch (f : 𝓡 → 𝓡) (z : 𝓒) : 𝓒 :=
  Classical.epsilon fun w => ∃ a r, Ellipse a r ∧ Tube (safe a r) z ∧ w = panel f a r z

lemma Ready.patch (hf : Ready f A) (ha : Ellipse a r)
    {z : 𝓒} (hz : z ∈ disk) (ht : Tube (safe a r) z) :
    stitch f z = panel f a r z := by
  have h : ∃ b s, Ellipse b s ∧ Tube (safe b s) z ∧ stitch f z = panel f b s z :=
    Classical.epsilon_spec
      (p := fun w => ∃ a r, Ellipse a r ∧ Tube (safe a r) z ∧ w = panel f a r z)
      ⟨_, a, r, ha, ht, rfl⟩
  obtain ⟨b, s, hb, ht', e⟩ := h
  refine e.trans (unique_tube (hf.hol hb) (hf.hol ha) (open_safe ..) (open_safe ..)
    (lt_min hb.apos ha.apos) ?_ ht' ht (cabs_lt_of_disk hz).le)
  intro x hx
  rw [hf.real hb (hx.trans (fixed_le.mpr (min_le_left ..))),
    hf.real ha (hx.trans (fixed_le.mpr (min_le_right ..)))]

def part (q : ArcRadii) := {z | cabs z < fixed (q : ℝ)}

lemma part_open (q) : OpenRep (part q) :=
  (OpenRep.Iio _).preimage ni_cabs

lemma part_sub (q) : part q ⊆ disk :=
  fun _ hz => disk_point q.2.2 (le_of_lt hz)

lemma union_part : disk = ⋃ q, part q := by
  ext z
  rw [mem_disk, mem_slit_rat, abs_of_nonneg (cabs_nonneg _), mem_iUnion]
  rfl

lemma part_ellipse (q) : ∃ a r, Ellipse a r ∧ part q ⊆ safe a r ∧
    ∀ z ∈ part q, Tube (safe a r) z := by
  obtain ⟨b, hqb, hb⟩ := exists_between q.2.2
  obtain ⟨a, r, ha, h⟩ := broad hb
  exact ⟨_, _, ha, fun _ hz => h _ ((le_of_lt hz).trans (fixed_le.mpr hqb.le)),
    fun _ hz => tube_of_ball (le_of_lt hz) hqb h⟩

lemma Ready.stitch_hol (hf : Ready f A) : Hol (stitch f) disk := by
  have h q : Hol (stitch f) (part q) := by
    obtain ⟨_, _, ha, hp, ht⟩ := part_ellipse q
    exact ((hf.hol ha).mono hp).congr (part_open q).isOpen
      (fun _ hz => hf.patch ha (part_sub q hz) (ht _ hz))
  rw [union_part]
  exact ⟨regularOn_iUnion part_open (fun q => (h q).reg), fun z hz =>
    let ⟨q, hz⟩ := mem_iUnion.mp hz; (h q).cr z hz⟩

lemma Ready.stitch_real (hf : Ready f A) (hx : x ∈ slit) :
    stitch f x = f x := by
  have hd := ofReal_mem_disk.mpr hx
  obtain ⟨q, h⟩ := mem_slit_rat.mp hx
  obtain ⟨_, he⟩ := ell_segment q.2.1 q.2.2
  exact (hf.patch he hd (tube_cos he h.le)).trans (hf.real he h.le)

lemma Ready.stitch_bound (hf : Ready f A) {z : 𝓒} (hz : z ∈ disk) : ‖stitch f z‖ ≤ A := by
  obtain ⟨q, hq⟩ := mem_iUnion.mp (union_part ▸ hz)
  obtain ⟨_, _, ha, hp, ht⟩ := part_ellipse q
  rw [hf.patch ha hz (ht _ hq)]
  exact hf.bound ha (hp hq)

lemma Ready.fare (hf : Ready f A) : Fare f A :=
  hf.stitch_hol.fare (fun _ => hf.stitch_real) (fun _ => hf.stitch_bound)

lemma stitch_ni (hg : NearlyInternalOn (fun p => g p.1 p.2) (S ×ˢ slit))
    (hb : ∀ x ∈ S, Ready (g x) A) :
    NearlyInternalOn (fun p => stitch (g p.1) p.2) (S ×ˢ disk) := by
  refine niOn_of_pull_cover NearlyInternalOn.id.snd part_open
    (fun _ h => mem_iUnion.mp (union_part ▸ h.2)) (fun q => NearlyInternalOn.mono (S := S ×ˢ part q)
      ?_ (fun _ h => ⟨h.1.1, h.2⟩))
  obtain ⟨a, r, ha, hp, ht⟩ := part_ellipse q
  have h := panel_query (g := fun p : X × 𝓒 => g p.1) (S := S ×ˢ part q)
    (hg.compLeft NearlyInternalOn.id.fst mapsTo_fst_prod)
    (fun _ h => hb _ h.1) ha NearlyInternalOn.id.snd (fun _ h => hp h.2)
  exact h.congr fun _ h => (hb _ h.1).patch ha (part_sub q h.2) (ht _ h.2)

end AsymptoticField.MovingDomain.ArcProof

end

end OAI.Analysis
