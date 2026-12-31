module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.Diff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyIBP

/-!
# Weak approximation by transverse fields

Approximate a continuous STF field, of small weak divergence,
by smooth TT fields. The error estimate follows by inverting
grad-div on off-gap harmonic polynomials.

The basic interface is `Fabric`: real (mirror-conjugation)
continuous STF field with two bounds, `bill` on curl and
`rip` on divergence (we think of this as much smaller).
`approx` gives a mode approximation with `O(rip)` L² error.
`interpolate` can pay for the L² norm squared of the original
field from low regularity control on that approximant together
with the curl bound (up to the approximation error).
`Panel` justifies using this argument on paired hemispheres.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open TT
open MeasureTheory

-- Inner proofs use a common ambient context per section.

set_option linter.unusedSectionVars false
open scoped Real
open scoped ComplexConjugate

section

/-! ## Slice inner product -/

abbrev Linen := S3 → CM 3
abbrev Veil := S3 → CV 3

variable {f g h : Linen}

def sip (f g : Linen) := (sliceIP f g).re

def mass (f : Linen) := √(sip f f)

lemma mass_nonneg (f) : 0 ≤ mass f := Real.sqrt_nonneg _

lemma sip_symm (f g) : sip f g = sip g f := by rw [sip, sip, ← ip_conj, Complex.conj_re]

lemma sip_add (f' : Continuous f) (g' : Continuous g) (h' : Continuous h) :
    sip f (g + h) = sip f g + sip f h := by rw [sip, ip_add f' g' h']; rfl

lemma sip_sub (f' : Continuous f) (g' : Continuous g) (h' : Continuous h) :
    sip f (g - h) = sip f g - sip f h := by rw [sip, ip_sub f' g' h']; rfl

lemma sip_smul (c : ℝ) (f g) : sip f (c • g) = c * sip f g := by
  rw [sip, ← Complex.coe_smul, ip_smul]
  simp [sip]

lemma sip_sum {ι : Type} {s : Finset ι} {v : ι → Linen}
    (cf : Continuous f) (c : ∀ i ∈ s, Continuous (v i)) :
    sip f (∑ i ∈ s, v i) = ∑ i ∈ s, sip f (v i) := by rw [sip, ip_sum cf c, Complex.re_sum]; rfl

lemma sip_nonneg (c : Continuous f) : 0 ≤ sip f f :=
  le_trans (integral_nonneg (fun _ => sq_nonneg _)) (ip_bound_sq c)

lemma sq_mass (c : Continuous f) : mass f ^ 2 = sip f f := Real.sq_sqrt (sip_nonneg c)

lemma sip_expand (a : Continuous f) (b : Continuous g) :
    sip (f + g) (f + g) = sip f f + 2 * sip f g + sip g g := by
  rw [sip_add (a.add b) a b, sip_symm _ f, sip_add a a b,
    sip_symm (f + g), sip_add b a b, sip_symm g f]
  ring

lemma sip_scale (x : ℝ) (f) :
    sip (x • f) (x • f) = x ^ 2 * sip f f := by
  rw [sip_smul, sip_symm, sip_smul]
  ring

lemma sip_cs (a : Continuous f) (b : Continuous g) :
    sip f g ≤ mass f * mass g := by
  apply le_of_sq_le_sq _ (mul_nonneg (mass_nonneg _) (mass_nonneg _))
  rw [mul_pow, sq_mass a, sq_mass b]
  have d : discrim (sip g g) (2 * sip f g) (sip f f) ≤ 0 := by
    apply discrim_le_zero
    intro x
    have c : Continuous (x • g) := continuous_const.smul b
    have e := sip_nonneg (a.add c)
    rw [sip_expand a c, sip_scale, sip_smul] at e
    linarith only [e]
  unfold discrim at d
  linarith only [d]

lemma mass_add (a : Continuous f) (b : Continuous g) :
    mass (f + g) ≤ mass f + mass g := by
  apply le_of_sq_le_sq _ (add_nonneg (mass_nonneg _) (mass_nonneg _))
  rw [sq_mass (a.add b), sip_expand a b, add_sq, sq_mass a, sq_mass b]
  linarith only [sip_cs a b]

lemma mass_smul (x : ℝ) (f) : mass (x • f) = |x| * mass f := by
  rw [mass, sip_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

lemma mass_neg (f) : mass (-f) = mass f := by simpa using mass_smul (-1) f

lemma mass_flip (f g) : mass (f - g) = mass (g - f) := by rw [← mass_neg, neg_sub]

lemma mass_tri (a : Continuous f) (b : Continuous g) (c : Continuous h) :
    mass (f - h) ≤ mass (f - g) + mass (g - h) := by
  simpa using mass_add (a.sub b) (b.sub c)

lemma mass_bound : ∃ C : ℝ, 0 < C ∧
    ∀ f : Linen, ∀ r : ℝ, (∀ p, ‖f p‖ ≤ r) → mass f ≤ C * r := by
  let A := ‖hsB‖ * area3.real univ
  have n : 0 ≤ A := by unfold A; positivity
  refine ⟨√(A + 1), by positivity, fun f r h => ?_⟩
  have z : 0 ≤ r := (norm_nonneg _).trans (h 1)
  rw [mass, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), sip, ip]
  calc
    _ ≤ _ := Complex.re_le_norm _
    _ ≤ ‖hsB‖ * r * r * area3.real univ := norm_integral_le_of_norm_le_const (.of_forall (by
      intro p
      apply (hsB.le_opNorm₂ ..).trans
      gcongr <;> apply h))
    _ ≤ _ := by unfold A; linarith only [sq_nonneg r]

/-! ## Harmonic polynomials -/

def moll (n : ℕ) (f : Linen) (p : S3) := ∫ q, S3.approx n (q⁻¹ * p) • f q ∂prob3

attribute [local instance] S3.topGroup

lemma moll_close (c : Continuous f) {r : ℝ} (rp : 0 < r) :
    ∃ n, ∀ p, dist (moll n f p) (f p) ≤ r := by
  let F : C(S3, C(S3, CM 3)) := ContinuousMap.curry
    ⟨fun x => f (x.2 * x.1⁻¹), c.comp (continuous_snd.mul continuous_fst.inv)⟩
  obtain ⟨n, e⟩ := (Metric.tendsto_nhds.mp (S3.approx_tendsto F.continuous) _ rp).exists
  refine ⟨n, fun p => ?_⟩
  have k := (ContinuousMap.dist_apply_le_dist p).trans e.le
  rw [ContinuousMap.integral_apply] at k
  swap; · exact S3.ci ((S3.continuous_approx n).smul F.continuous)
  change dist (∫ q, S3.approx n q • f (p * q⁻¹) ∂prob3) (f (p * 1⁻¹)) ≤ r at k
  rw [moll, ← S3.int_left p, ← S3.int_inv]
  simpa using k

abbrev STF (f : Linen) := ∀ q, IsSTF (f q)

lemma moll_stf (c : Continuous f) (s : STF f) (n) : STF (moll n f) := by
  intro p
  rw [stf_iff, moll, ← flaw.integral_comp_comm]
  swap; · exact S3.ci (((S3.continuous_approx n).comp (continuous_inv.mul continuous_const)).smul c)
  simp only [map_smul, fun q => (stf_iff _).mp (s q), smul_zero, integral_zero]

lemma dense (c : Continuous f) (s : STF f) {r : ℝ} (rp : 0 < r) :
    ∃ n g, S3.Through n g ∧ STF g ∧ mass (g - f) ≤ r := by
  obtain ⟨C, t, k⟩ := mass_bound
  obtain ⟨n, e⟩ := moll_close c (div_pos rp t)
  refine ⟨n, moll n f, S3.smooth_approx (S3.ci c) n, moll_stf c s n, ?_⟩
  simpa [mul_div_cancel₀ _ t.ne'] using
    k (moll n f - f) (r / C) (fun p => by rw [Pi.sub_apply, ← dist_eq_norm]; exact e p)

/-! ## Removing off-gap tiles -/

abbrev Tile := ℕ × ℕ
abbrev boxcar (t : Tile) := project t.1 t.2

/-- The off-gap support. -/
def Fills (f : Linen) (s : Finset Tile) :=
  ∀ i : Tile, i ∈ s ↔ boxcar i f ≠ 0 ∧ ¬Gap i.1 i.2

lemma tiled {n} (h : S3.Through n f) : ∃ s, Fills f s := by
  classical
  obtain ⟨c, e⟩ := S3.through_iff.mp h
  refine ⟨((Finset.range (n + 1)) ×ˢ (Finset.range (n + 5))).filter
    (fun i => boxcar i f ≠ 0 ∧ ¬ Gap i.1 i.2), ?_⟩
  rintro ⟨m, k⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp, boxcar]
  rintro ⟨t, _⟩
  have d : ¬ m > n := fun y => t (by rw [project, e _ y, left_zero])
  obtain ⟨_, b, _⟩ := (both_project c _ _).band t
  omega

lemma smooth_boxcar (c : Continuous f) (i) : Cm S3 ∞ (boxcar i f) :=
  (both_project c ..).cm

lemma box_box (c : Continuous f) (i j) :
    boxcar i (boxcar j f) = if i = j then boxcar i f else 0 := by
  rw [boxcar, boxcar, (both_project c ..).project_eq]
  simp only [← Prod.ext_iff]
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]

lemma sip_box (a : Continuous f) (b : Continuous g) (i) :
    sip f (boxcar i g) = sip (boxcar i f) (boxcar i g) := by
  have e (x : Linen) (c : Continuous x) : sip f (boxcar i x) = sip (boxcar i f) x :=
    congrArg Complex.re (ip_project a c i.1 i.2)
  simpa only [box_box b, ite_eq_left] using e _ (smooth_boxcar b i).continuous

variable (s : Finset Tile) (slope : Tile → ℝ)

def tiles (f : Linen) := ∑ i ∈ s, slope i • boxcar i f

lemma smooth_tiles (c : Continuous f) : Cm S3 ∞ (tiles s slope f) := by
  unfold tiles
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact cm_const
  | insert i s d h =>
    rw [Finset.sum_insert d]; exact ((cm_const (y := slope i)).smul (smooth_boxcar c i)).add h

lemma stf_tiles (c : Continuous f) (h : STF f) : STF (tiles s slope f) := by
  intro p
  rw [stf_iff, tiles, Finset.sum_apply, map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [← stf_iff]
  exact (stf_project c h i.1 i.2 p).smul (slope i)

lemma box_smul (c : Continuous f) (x : ℝ) (i) :
    boxcar i (x • f) = x • boxcar i f := by
  simpa using project_smul c (x : ℂ) i.1 i.2

lemma box_add (a : Continuous f) (b : Continuous g) (i) :
    boxcar i (f + g) = boxcar i f + boxcar i g := project_add a b ..

lemma box_tiles (c : Continuous f) (i) :
    boxcar i (tiles s slope f) = if i ∈ s then slope i • boxcar i f else 0 := by
  induction s using Finset.induction with
  | empty => simp [tiles, boxcar, project_zero]
  | insert j s e h =>
    have k : tiles (insert j s) slope f = _ + tiles s slope f := Finset.sum_insert e
    have w := (smooth_boxcar c j).continuous
    rw [k, box_add _ (smooth_tiles _ _ c).continuous, box_smul w, box_box c, h]
    · by_cases r : i = j
      · simp [r, e]
      · simp [r]
    · exact continuous_const.smul w

lemma sip_tiles (a : Continuous f) (b : Continuous g) :
    sip f (tiles s slope g) = ∑ i ∈ s, slope i * sip (boxcar i f) (boxcar i g) := by
  rw [tiles, sip_sum (v := fun i => slope i • boxcar i g) a
    (fun i _ => continuous_const.smul (smooth_boxcar b i).continuous)]
  exact Finset.sum_congr rfl (fun i _ => by rw [sip_smul, sip_box a b])

abbrev off := tiles s (fun _ => 1)

lemma box_off_mem (c : Continuous f) {i} (d : i ∈ s) : boxcar i (off s f) = boxcar i f := by
  rw [box_tiles _ _ c, ite_eq_left d, one_smul]

lemma sip_off_tiles (c : Continuous f) :
    sip (off s f) (tiles s slope f) = ∑ i ∈ s, slope i * sip (boxcar i f) (boxcar i f) := by
  rw [sip_tiles _ _ (smooth_tiles _ _ c).continuous c]
  exact Finset.sum_congr rfl (fun i d => by rw [box_off_mem _ c d])

lemma sip_off (c : Continuous f) :
    sip (off s f) (off s f) = sip f (off s f) :=
  (sip_off_tiles s _ c).trans (sip_tiles s _ c c).symm

variable {s}

lemma Fills.reduce (t : Fills f s) (c : Cm S3 ∞ f) :
    IsTT (f - off s f) := by
  have o := smooth_tiles s (fun _ => 1) c.continuous
  apply Gapped.tt _ (c.sub o)
  refine ⟨(c.sub o).continuous, fun m k d => ?_⟩
  change project m k (f - off s f) = 0
  rw [project_sub c.continuous o.continuous]
  change boxcar (m, k) f - boxcar (m, k) _ = 0
  rw [box_tiles _ _ c.continuous]
  split
  · simp
  · rename_i h
    exact sub_eq_zero.mpr (by by_contra e; exact h ((t _).mpr ⟨e, d⟩))

def denom (i : Tile) :=
  let m := (i.1 : ℝ)
  let k := (i.2 : ℝ)
  (m + 4 - k) * (k + 4 - m) * (m + k + 6) * (m + k - 2)

/-- Weight to recover a tile by grad-div. Only used off gap. -/
def invFactor (i : Tile) := -96 / denom i

abbrev solveDiv (s) := tiles s invFactor

lemma defect_eq (m k) : defect m k = - (denom (m, k) : ℂ) / 64 := by
  simp only [defect, κ, denom]
  push_cast
  ring

namespace Fills
variable (t : Fills f s) (c : Continuous f) (sf : STF f)
include t c sf

lemma low {i} (z : i ∈ s) : 1 ≤ denom i := by
  obtain ⟨m, k⟩ := i
  obtain ⟨d, r⟩ := (t _).mp z
  have b := both_project c m k
  obtain ⟨u, v, _⟩ := b.band d
  have j := b.triangle (stf_project c sf m k) d
  change ¬(k = m + 4 ∨ m = k + 4) at r
  suffices e : (1 : ℤ) ≤ ((m : ℤ) + 4 - k) * ((k : ℤ) + 4 - m) * ((m : ℤ) + k + 6) * ((m : ℤ) + k - 2) by
    have u := Int.cast_mono (R := ℝ) e
    push_cast at u
    exact u
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by omega) (by omega)) (by omega)) (by omega)

lemma solve : grad (div (solveDiv s f)) = off s f := by
  have v := smooth_tiles s invFactor c
  refine project_ext (cm_grad (cm_div v)).continuous (smooth_tiles _ _ c).continuous ?_
  intro m k
  apply smul_right_injective _ (by norm_num : (3 / 2 : ℂ) ≠ 0)
  beta_reduce
  rw [project_grad_div v (stf_tiles _ _ c sf)]
  change defect m k • boxcar (m, k) (solveDiv s f) = _ • boxcar (m, k) (off s f)
  rw [box_tiles _ _ c, box_tiles _ _ c]
  split
  · rename_i d
    rw [one_smul, ← Complex.coe_smul, smul_smul, defect_eq]
    congr 1
    have z := (lt_of_lt_of_le zero_lt_one (t.low c sf d)).ne'
    have dz : (denom (m, k) : ℂ) ≠ 0 := by exact_mod_cast z
    unfold invFactor
    push_cast
    field_simp
    ring
  · simp

lemma price_solveDiv : -sip (off s f) (solveDiv s f) ≤ 10 ^ 2 * sip (off s f) (off s f) := by
  rw [sip_off_tiles _ _ c, sip_off_tiles _ _ c, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i d => ?_)
  rw [one_mul, ← neg_mul]
  apply mul_le_mul_of_nonneg_right _ (sip_nonneg (smooth_boxcar c i).continuous)
  have b := t.low c sf d
  rw [invFactor, ← neg_div, div_le_iff₀ (by linarith only [b])]
  linarith only [b]

end Fills

def bulk (u : Veil) := √((∫ p, star (u p) ⬝ᵥ u p ∂area3).re)

lemma Fills.potential (t : Fills f s) (c : Continuous f) (h : STF f) :
    ∃ u : Veil, Cm S3 ∞ u ∧ grad u = off s f ∧ bulk u ≤ 10 * mass (off s f) := by
  have v := smooth_tiles s invFactor c
  refine ⟨div (solveDiv s f), cm_div v, t.solve c h, ?_⟩
  rw [bulk, Real.sqrt_le_iff, div_ibp v (stf_tiles _ _ c h) (cm_div v),
    t.solve c h, mul_pow, sq_mass (smooth_tiles _ _ c).continuous]
  refine ⟨mul_nonneg (by norm_num) (mass_nonneg _), ?_⟩
  rw [Complex.neg_re, ← sip, sip_symm]
  exact t.price_solveDiv c h

structure Fabric (f : Linen) (bill rip : ℝ) : Prop where
  cont : Continuous f
  stf : STF f
  reality : dual f = f
  pos : 0 < rip
  nonneg : 0 ≤ bill
  warp (u : Veil) : Cm S3 ∞ u → sip f (grad u) ≤ rip * bulk u
  weft (a : Linen) : Cm S3 ∞ a → sip f (curl a) ≤ bill * mass a

variable {bill rip : ℝ}

lemma Fabric.small_off (p : Fabric f bill rip) (t : Fills g s)
    (c : Continuous g) (h : STF g) (r : mass (g - f) ≤ rip) :
    mass (off s g) ≤ 11 * rip := by
  obtain ⟨u, e, z, l⟩ := t.potential c h
  have a := (p.warp u e).trans (mul_le_mul_of_nonneg_left l p.pos.le)
  rw [z] at a
  have o : Continuous (off s g) := (smooth_tiles _ _ c).continuous
  have b := (sip_cs (c.sub p.cont) o).trans (mul_le_mul_of_nonneg_right r (mass_nonneg _))
  rw [sip_symm, sip_sub o c p.cont, sip_symm _ g, sip_symm _ f,
    ← sip_off _ c, ← sq_mass o] at b
  by_contra! y
  have d : 0 < mass (off s g) := lt_trans (mul_pos (by norm_num) p.pos) y
  linarith only [a, b, mul_lt_mul_of_pos_right y d]

lemma Fabric.close (p : Fabric f bill rip) : ∃ g, IsTT g ∧ mass (f - g) ≤ 12 * rip := by
  obtain ⟨n, g, h, s, r⟩ := dense p.cont p.stf p.pos
  obtain ⟨z, t⟩ := tiled h
  have c : Cm S3 ∞ g := h.cm
  have e := t.reduce c
  refine ⟨_, e, (mass_tri p.cont c.continuous e.smooth.continuous).trans ?_⟩
  rw [sub_sub_cancel, mass_flip]
  linarith only [r, p.small_off t c.continuous s r]

lemma sip_dual (f g) : sip (dual f) (dual g) = sip f g := by rw [sip, ip_dual]; rfl

lemma mass_dual (f) : mass (dual f) = mass f := by rw [mass, sip_dual]; rfl

def half (f : Linen) := (2 : ℝ)⁻¹ • (f + dual f)

lemma dual_scale (x : ℝ) (f) : dual (x • f) = x • dual f := by simpa using dual_smul (x : ℂ) f

lemma dual_sub (f g) : dual (f - g) = dual f - dual g := by
  rw [eq_sub_iff_add_eq, ← dual_add, sub_add_cancel]

lemma mirror_half (f) : mirror (half f) = bar (half f) := by
  have e : dual (half f) = half f := by rw [half, dual_scale, dual_add, dual_twice, add_comm]
  rw [← bar_twice (mirror _), ← dual, e]

lemma contract (c : Continuous f) : mass (half f) ≤ mass f := by
  have b := mass_add c (cont_dual c)
  rw [mass_dual] at b
  rw [half, mass_smul, abs_of_pos (by norm_num)]
  linarith only [b]

lemma Fabric.close_real (p : Fabric f bill rip) :
    ∃ g, IsTT g ∧ mirror g = bar g ∧ mass (f - g) ≤ 12 * rip := by
  obtain ⟨g, h, r⟩ := p.close
  refine ⟨half g, ?_, mirror_half _, ?_⟩
  · rw [half, ← Complex.coe_smul]
    exact (h.add h.mirror.bar).smul _
  rw [show f - half g = half (f - g) by
    rw [half, half, dual_sub, p.reality]
    module]
  exact (contract (p.cont.sub h.smooth.continuous)).trans r

/-! ## Spectrum and interpolation -/

variable [Theory] (t : ℝ)

def mode (k : GMode) := TT.slice t (graviton k.fock)

def beatPhase (k : GMode) := Complex.exp (-Complex.I * k.freq * t)

lemma mode_eq (k) : mode t k = beatPhase t k • k.spatial :=
  funext fun p => Theory.graviton_fock k (t, p)

lemma mode_cm (k) : Cm S3 ∞ (mode t k) := by
  rw [mode_eq]
  exact zcm (both_spatial k).cm _

lemma mode_curl (k) : curl (mode t k) = (k.freq : ℂ) • mode t k := by
  have e : curl k.spatial = (k.freq : ℂ) • k.spatial := by
    simpa [note, wave, sign, pitch] using curl_wave (true, k)
  rw [mode_eq, curl_smul (both_spatial k).cm, e, smul_comm]

variable (A : Finset GMode) (c : GMode → ℂ)

/-- Positive-gap half of the approximation. -/
def packet := ∑ k ∈ A, c k • mode t k

lemma packet_cm : Cm S3 ∞ (packet t A c) := by
  unfold packet
  induction A using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact cm_const
  | insert k A e h => rw [Finset.sum_insert e]; exact (zcm (mode_cm _ _) _).add h

/-- Divide coefficients by frequency to invert curl. -/
def invFreq (k : GMode) := c k / k.freq

lemma freq_pos (k : GMode) : 0 < (k.freq : ℝ) := by unfold GMode.freq; positivity

lemma curl_zero : curl 0 = 0 := by simpa using curl_smul (f := 0) cm_const 0

lemma packet_ins {k} (e : k ∉ A) :
    packet t (insert k A) c = c k • mode t k + packet t A c := Finset.sum_insert e

lemma packet_curl : curl (packet t A (invFreq c)) = packet t A c := by
  induction A using Finset.induction with
  | empty => simp [packet, curl_zero]
  | insert k A e h =>
    rw [packet_ins _ _ _ e, packet_ins _ _ _ e, curl_add (zcm (mode_cm t k) _) (packet_cm _ _ _),
      h, curl_smul (mode_cm t k), mode_curl, smul_smul]
    rw [invFreq, div_mul_cancel₀ _ (by exact_mod_cast (freq_pos k).ne')]

lemma sip_z (z : ℂ) (f) : sip (z • f) (z • f) = ‖z‖ ^ 2 * sip f f := by
  rw [sip, ip_smul, ← ip_conj, ip_smul, map_mul, ip_conj, ← mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
  rfl

lemma mode_sq (z) (k) : sip ((z : ℂ) • mode t k) (z • mode t k) = ‖z‖ ^ 2 * power k.1 := by
  have n : ‖beatPhase t k‖ = 1 := by simp [beatPhase, Complex.norm_exp]
  rw [sip_z, mode_eq, sip_z, n, one_pow, one_mul, sip, ip_spatial, ite_eq_left rfl, Complex.ofReal_re]

lemma mode_orth (k) (z : ℂ) (r : k ∉ A) : sip (z • mode t k) (packet t A c) = 0 := by
  rw [packet, sip_sum (zcm (mode_cm _ _) _).continuous (fun i _ => (zcm (mode_cm _ _) _).continuous)]
  refine Finset.sum_eq_zero (fun l d => ?_)
  rw [mode_eq, mode_eq, smul_smul, smul_smul, sip, ip_smul, ← ip_conj, ip_smul]
  simp [ip_spatial, show l ≠ k by rintro rfl; exact r d]

lemma parseval :
    sip (packet t A c) (packet t A c) = ∑ k ∈ A, ‖c k‖ ^ 2 * power k.1 := by
  induction A using Finset.induction with
  | empty => simp [packet, sip, ip_zero]
  | insert k A e h =>
    rw [packet_ins _ _ _ e, sip_expand (zcm (mode_cm _ _) _).continuous (packet_cm _ _ _).continuous,
      mode_sq, mode_orth _ _ _ _ _ e, mul_zero, add_zero, h, Finset.sum_insert e]

/-- Target charge up to normalization. -/
def energySum : ℝ := ∑ k ∈ A, k.freq * ‖c k‖ ^ 2

def powerScale : ℝ := 512 * π ^ 4

lemma divided_cost : mass (packet t A (invFreq c)) ^ 2 ≤ powerScale * energySum A c := by
  rw [sq_mass (packet_cm _ _ _).continuous, parseval, energySum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => (mul_le_mul_of_nonneg_left (power_le k) (sq_nonneg _)).trans ?_)
  apply le_of_eq
  rw [invFreq, norm_div, Complex.norm_natCast, powerScale]
  have e := freq_pos k
  field_simp

def fabricSum := packet t A c + dual (packet t A c)

lemma fabricSum_cont : Continuous (fabricSum t A c) :=
  let d := (packet_cm t A c).continuous
  d.add (cont_dual d)

lemma Fabric.approx (p : Fabric f bill rip) :
    ∃ B : ℝ, ∀ A : Finset GMode, (∀ k : GMode, k.freq < B → k ∈ A) →
      ∃ c, mass (f - fabricSum t A c) ≤ 13 * rip := by
  obtain ⟨g, h, d, e⟩ := p.close_real
  obtain ⟨C, u, ap⟩ := Theory.tt_approx
  obtain ⟨D, v, w⟩ := mass_bound

  obtain ⟨B, b, z⟩ : ∃ B : ℝ, 0 < B ∧ D * (C / B * qSup 100 g univ) ≤ rip := by
    let x := D * C * qSup 100 g univ / rip
    refine ⟨max 1 x, by positivity, ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc', ← mul_assoc, div_le_iff₀ (by positivity),
      mul_comm rip, ← div_le_iff₀ p.pos]
    exact le_max_right ..
  refine ⟨B, fun A l => ?_⟩
  obtain ⟨c, k⟩ := ap g h d t B b A l
  refine ⟨c, (mass_tri p.cont h.smooth.continuous (fabricSum_cont t A c)).trans ?_⟩
  have j := (w (g - fabricSum t A c) _ k).trans z
  linarith only [j, e]

lemma Fabric.interpolate (p : Fabric f bill rip)
    (k : mass (f - fabricSum t A c) ≤ 13 * rip) :
    mass f ^ 2 ≤ 2 * (bill * mass (packet t A (invFreq c))) + mass f * (13 * rip) := by
  have e := (sip_cs p.cont (p.cont.sub (fabricSum_cont t A c))).trans (mul_le_mul_of_nonneg_left k (mass_nonneg _))
  have j := (packet_cm t A c).continuous
  have m : sip f (dual (packet t A c)) = sip f (packet t A c) := by
    simpa only [p.reality] using sip_dual f (packet t A c)
  rw [sip_sub p.cont p.cont (fabricSum_cont ..), fabricSum, sip_add p.cont j (cont_dual j), m] at e
  have d := p.weft _ (packet_cm t A (invFreq c))
  rw [packet_curl] at d
  rw [sq_mass p.cont]
  linarith only [e, d]

end

/-!
## Weak bounds on a quilt

Two smooth branches meeting continuously define a global field
on the double. The needed first-order weak bounds, including
the small-divergence estimate, with no matching of derivatives.
-/

open Matrix

def cap := {p : S3 | 0 ≤ S3.z p}

def splice {α : Type} (a b : S3 → α) (q) := if 0 ≤ S3.z q then a q else b q

def Matched {α : Type} (a b : S3 → α) :=
  ∀ q, S3.z q = 0 → a q = b q

variable {a b : S3 → ℂ}

lemma Qcancel (x : Cm S3 ∞ a) (y : Cm S3 ∞ b) (e : Matched a b) (i) :
    Integrable (splice (Qderiv i a) (Qderiv i b)) area3 ∧
    ∫ p, splice (Qderiv i a) (Qderiv i b) p ∂area3 = 0 := by
  have h : splice (Qderiv i a) (Qderiv i b) =
      cap.indicator (Qderiv i (a - b)) + Qderiv i b := by
    funext p
    rw [splice, Pi.add_apply]
    split
    · rename_i h
      rw [indicator_of_mem (show p ∈ cap from h), ← sub_eq_iff_eq_add]
      exact (frD_sub _ x.cmAt.one y.cmAt.one i).symm
    · rename_i h
      rw [indicator_of_notMem (show p ∉ cap from h), zero_add]
  have d : Cm S3 ∞ (a - b) := x.sub y
  have m : MeasurableSet cap := (isClosed_le continuous_const S3.continuous_z).measurableSet
  have v := (S3.ci (μ := area3) (d.Qderiv i).continuous).indicator m
  have w := S3.ci (μ := area3) (y.Qderiv i).continuous
  rw [h]
  refine ⟨v.add w, ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add v w, integral_Qderiv_eq_zero y.one, add_zero,
    integral_indicator m, cap, integral_Qderiv_half (fun _ _ => d.cmAt.one)]
  simp [fun u => e _ (S3.z_equator u)]

/-! ## Flux transfer -/

def GoodFace (r s : ℝ) (f : Linen) (p) :=
  IsSTF (f p) ∧ ‖TT.row f p‖ ≤ r ∧ ‖TT.div f p‖ ≤ s

structure Panel (r s : ℝ) (f g : Linen) : Prop where
  n : Cm S3 ∞ f
  s' : Cm S3 ∞ g
  sew : Matched f g
  north (p) : 0 ≤ S3.z p → GoodFace r s f p
  south (p) : S3.z p < 0 → GoodFace r s g p

variable {r s : ℝ} {f g : Linen} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Press (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin 3 → CM 3 →L[ℝ] E →L[ℝ] ℂ

/-- Remainder when subtracting a bare divergence from
the test product. In our applications target is an operator
applied to u, and the remainder does not see derivatives of u. -/
def smear (f : Linen) (J : Press E) (u : S3 → E) (target : Linen) (p) :=
  hsB (f p) (target p) -
    ∑ i, (J i (Qderiv i f p) (u p) + J i (f p) (Qderiv i u p))

lemma Panel.cont (h : Panel r s f g) : Continuous (splice f g) :=
  h.n.continuous.if_le h.s'.continuous continuous_const S3.continuous_z fun p e => h.sew p e.symm

lemma Panel.transfer (h : Panel r s f g) {u : S3 → E} (smooth : Cm S3 ∞ u)
    {target : Linen} (ct : Continuous target) (J : Press E) (b : ℝ)
    (bill : ∀ a p, GoodFace r s a p → ‖smear a J u target p‖ ≤ b * ‖u p‖) :
    sip (splice f g) target ≤ b * ∫ p, ‖u p‖ ∂area3 := by
  let Q (a : Linen) i := Qderiv i (fun p => J i (a p) (u p))
  have eq {a : Linen} (c : Cm S3 ∞ a) p : hsB (a p) (target p) - ∑ i, Q a i p = smear a J u target p :=
    congrArg (_ - ·) (Finset.sum_congr rfl (fun i _ => frD_bilin c.cmAt.one smooth.cmAt.one (J i) i))
  let R i := splice (Q f i) (Q g i)
  have k (i) : Integrable (R i) area3 ∧ ∫ p, R i p ∂area3 = 0 :=
    Qcancel (fun _ => h.n.cmAt.bilin smooth.cmAt (J i))
      (fun _ => h.s'.cmAt.bilin smooth.cmAt (J i))
      (fun p e => by simp only [h.sew p e]) i
  have e : sliceIP (splice f g) target = ∫ p, hsB (splice f g p) (target p) - ∑ i, R i p ∂area3 := by
    rw [integral_sub (S3.ci (cont_hs h.cont ct)) (integrable_finsetSum _ (fun i _ => (k i).1)),
      integral_finsetSum _ (fun i _ => (k i).1), Finset.sum_eq_zero (fun i _ => (k i).2), sub_zero]
    rfl
  rw [sip, e, ← integral_const_mul]
  refine (Complex.re_le_norm _).trans (norm_integral_le_of_norm_le
    ((S3.ci smooth.continuous.norm).const_mul _) (.of_forall fun p => ?_))
  by_cases t : 0 ≤ S3.z p
  · simp only [R, splice, ite_eq_left t, eq h.n]
    exact bill f p (h.north p t)
  · simp only [R, splice, ite_eq_right t, eq h.s']
    exact bill g p (h.south p (not_le.mp t))

def areaC := √(area3.real univ) + 1

lemma areaC_pos : 0 < areaC := by unfold areaC; positivity

lemma lOne {u : S3 → E} (c : Continuous u) :
    ∫ p, ‖u p‖ ∂area3 ≤ areaC * √(∫ p, ‖u p‖ ^ 2 ∂area3) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))
  obtain ⟨B, h⟩ := S3.cont_bound c
  have k := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := area3) (f := fun _ => 1) (g := fun p => ‖u p‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
    (memLp_const _) (MemLp.of_bound c.norm.aestronglyMeasurable B
      (.of_forall fun p => by simpa using h p))
  simpa [Real.sqrt_eq_rpow] using k

lemma massOne (c : Continuous f) :
    ∫ p, ‖f p‖ ∂area3 ≤ areaC * mass f :=
  (lOne c).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ip_bound_sq c)) areaC_pos.le)

lemma dot_eq (v : CV 3) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (conj (v i) * v i).re = _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma dot_dominates (v : CV 3) : ‖v‖ ^ 2 ≤ (star v ⬝ᵥ v).re := by
  rw [dot_eq, ← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  exact fun i => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma bulkOne {u : Veil} (c : Continuous u) :
    ∫ p, ‖u p‖ ∂area3 ≤ areaC * bulk u := by
  refine (lOne c).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) areaC_pos.le)
  have i := S3.ci (μ := area3) (c.star.dotProduct c)
  change _ ≤ RCLike.re (∫ p, star (u p) ⬝ᵥ u p ∂area3)
  rw [← integral_re i]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) i.re
    (.of_forall fun p => dot_dominates (u p))

/-! ## Grad flux

Reproducing also the short local stress calculation in
`Wave.WBase.TT.Diff`, which is private there.
-/

def stressB (i : Fin 3) : CM 3 →L[ℝ] CV 3 →L[ℝ] ℂ :=
  blin (LinearMap.mk₂ ℝ (fun A v => star (A i) ⬝ᵥ v)
    (by intro A B v; change star (A i + B i) ⬝ᵥ v = _; rw [star_add, add_dotProduct])
    (by intro r A v; change star (r • A i) ⬝ᵥ v = _; simp)
    (by simp)
    (by simp))

lemma stressA (d : Fin 3 → CM 3) (v : CV 3) :
    ∑ i, stressB i (d i) v = star (WCart.div d) ⬝ᵥ v := by
  rw [show WCart.div d = ∑ i, d i i from funext fun _ => (Finset.sum_apply ..).symm,
    star_sum, sum_dotProduct]
  rfl

lemma stressP (M : CM 3) (d : CM 3) :
    ∑ i, stressB i M (d i) = (Mᴴ * d).trace := by
  rw [Matrix.trace]
  simp only [diag_apply, mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  rfl

lemma stressU (u : Veil) (p : S3) {M : CM 3} (h : IsSTF M) :
    ∑ i, stressB i M (Qderiv i u p) = hsB M (grad u p) := by
  let d : CM 3 := of fun i => Qderiv i u p
  change (∑ i, stressB i M (d i)) =
    (Mᴴ * ((2 : ℂ)⁻¹ • (d + dᵀ) - _ • (1 : CM 3))).trace
  have ht : (Mᴴ * dᵀ).trace = (Mᴴ * d).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose,
      show Mᴴᵀ = Mᴴ from (congrArg conjTranspose h.1), trace_mul_comm]
  rw [stressP, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, mul_one,
    trace_sub, trace_smul, trace_smul, trace_conjTranspose, h.2, star_zero, smul_zero,
    trace_add, ht, smul_eq_mul]
  ring

lemma dot_less (v w : CV 3) : ‖star v ⬝ᵥ w‖ ≤ 3 * ‖v‖ * ‖w‖ := by
  refine (norm_sum_le _ _).trans ?_
  have h (i : Fin 3) : ‖star v i * w i‖ ≤ ‖v‖ * ‖w‖ := by
    change ‖star (v i) * w i‖ ≤ _
    rw [norm_mul, norm_star]
    exact mul_le_mul (norm_le_pi_norm ..) (norm_le_pi_norm ..) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  simp [mul_assoc]

lemma grad_remainder {p} (h : GoodFace r s f p) (u : Veil) :
    ‖smear f stressB u (grad u) p‖ ≤ 3 * s * ‖u p‖ := by
  rw [smear, Finset.sum_add_distrib, stressU _ _ h.1, stressA,
    add_comm, ← sub_sub, sub_self, zero_sub, norm_neg]
  apply (dot_less (TT.div f p) _).trans
  gcongr
  exact h.2.2

def ripC := 3 * areaC

lemma ripC_pos : 0 < ripC := mul_pos (by norm_num) areaC_pos

lemma Panel.grad_bill (h : Panel r s f g) (ss : 0 ≤ s)
    {u : Veil} (hu : Cm S3 ∞ u) :
    sip (splice f g) (grad u) ≤ ripC * s * bulk u := by
  refine (h.transfer hu (cm_grad hu).continuous stressB _ (fun _ _ d => grad_remainder d u)).trans ?_
  refine (mul_le_mul_of_nonneg_left (bulkOne hu.continuous) (by positivity)).trans ?_
  unfold ripC; apply le_of_eq; ring

/-! ## Curl flux -/

open ContinuousLinearMap

abbrev M3 := CM 3
abbrev Bundle := Row M3

def injectVal : M3 →L[ℝ] Bundle := .inl ℝ _ _

def injectDer (i : Fin 3) : M3 →L[ℝ] Bundle :=
  (inr ℝ _ _).comp (.single ℝ (fun _ => M3) i)

lemma rebuild (x : Bundle) : injectVal x.1 + ∑ i, injectDer i (x.2 i) = x := by
  have k : ∑ i, injectDer i (x.2 i) = inr ℝ M3 _ x.2 :=
    (map_sum (inr ℝ M3 _) (fun i => Pi.single i (x.2 i)) Finset.univ).symm.trans (by rw [Finset.univ_sum_single])
  rw [k]; exact Prod.ext (add_zero _) (zero_add _)

def fromCurl (T : M3 →L[ℝ] Bundle) : M3 →L[ℝ] M3 →L[ℝ] ℂ :=
  (hsB.flip.comp ((curlL.restrictScalars ℝ).comp T)).flip

/-- Flux form for moving curl. -/
def stressCurl : Press M3 := fun i => fromCurl (injectDer i)

lemma curl_split (A : M3) (x : Bundle) :
    hsB A (curlL x) = fromCurl injectVal A x.1 + ∑ i, stressCurl i A (x.2 i) := by
  conv_lhs => rw [← rebuild x, map_add, map_add, map_sum, map_sum]
  rfl

def readDer (i : Fin 3) : Bundle →L[ℝ] M3 := (ContinuousLinearMap.proj i).comp (.snd ℝ _ _)

/-- Its bilinear remainder. -/
def curlCost : Bundle →L[ℝ] M3 →L[ℝ] ℂ :=
  (fromCurl injectVal).comp (.fst ℝ _ _) - ∑ i, (stressCurl i).comp (readDer i)

lemma curl_remainder (f u : Linen) (p) :
    smear f stressCurl u (curl u) p = curlCost (TT.row f p) (u p) := by
  rw [smear, curl_op, Function.comp_apply, curl_split, Finset.sum_add_distrib]
  change (_ + (∑ i, stressCurl i (f p) (Qderiv i u p))) - _ = _
  rw [add_sub_add_right_eq_sub, curlCost, _root_.sub_apply, _root_.sub_apply,
    _root_.sum_apply, _root_.sum_apply]
  rfl

def billC := ‖curlCost‖ * areaC

lemma Panel.curl_bill (h : Panel r s f g) (rr : 0 ≤ r) {u : Linen} (c : Cm S3 ∞ u) :
    sip (splice f g) (curl u) ≤ billC * r * mass u := by
  refine (h.transfer c (cm_curl c).continuous stressCurl (‖curlCost‖ * r) ?_).trans ?_
  swap
  · refine (mul_le_mul_of_nonneg_left (massOne c.continuous) (by positivity)).trans ?_
    unfold billC; apply le_of_eq; ring
  intro a p e
  rw [curl_remainder]
  apply (curlCost.le_opNorm₂ ..).trans
  gcongr
  exact e.2.1

/-! ## Doubling -/

lemma dual_local {p} (e : f (S3.mirror p) = g (S3.mirror p)) :
    dual f p = dual g p := by
  simp only [dual, bar, mirror_turn, e]

def quilt (f) := splice f (dual f)

lemma dual_quilt (e : Matched f (dual f)) : dual (quilt f) = quilt f := by
  funext p
  change dual _ p = if _ then _ else _
  split
  · rename_i h
    refine Eq.trans (b := dual (dual f) p) (dual_local ?_) (congrFun (dual_twice _) _)
    rw [quilt, splice]
    split
    · rename_i k
      exact e _ (le_antisymm (by rw [S3.z_mirror]; exact neg_nonpos.mpr h) k)
    rfl
  · rename_i h
    apply dual_local
    rw [quilt, splice, ite_eq_left (by rw [S3.z_mirror]; linarith)]

lemma Panel.fabric (h : Panel r s f (dual f)) (rr : 0 ≤ r) (ss : 0 < s) :
    Fabric (quilt f) (billC * r) (ripC * s) where
  cont := h.cont
  stf := by
    intro p
    rw [quilt, splice]
    split
    · exact (h.north _ (by assumption)).1
    · exact (h.south _ (not_le.mp (by assumption))).1
  reality := dual_quilt h.sew
  pos := mul_pos ripC_pos ss
  nonneg := mul_nonneg (mul_nonneg (norm_nonneg curlCost) areaC_pos.le) rr
  warp _ := h.grad_bill ss.le
  weft _ := h.curl_bill rr

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal.Weigh
