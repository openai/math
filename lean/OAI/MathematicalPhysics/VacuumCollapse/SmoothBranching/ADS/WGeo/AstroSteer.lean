module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro.Barrier
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro.Rank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.AstroBelt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.DetectBelt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.AstroRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroFine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Astroid steering

Reflecting proof, ADS §I. Here we choose the steering shape, and
eventually read the resulting axial velocity and its finite shear
type. The fine steering signal provided by the station has to be
accurate *relative* to its amplitude; see `MicroFine`. But we don't
have to produce a regular family of station solutions. The avoidance
argument is robust and applied before solving the station.

* `makeStencil` constructs the steering target.
* `makeRudder` and associated providers read off the resulting current.
* `clearance_diag` transfers current properties to diagonal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped ZoomCalc.KGrow Ultra.Auction

@[expose] public section

/-!
## Scalar polynomials for axial vector fields

Astroid steering, reflecting proof (ADS, Chapters H and I).
To control the optical flow we need smooth axial coefficients and
derivative estimates. Angular analyticity gives us real polynomial
representatives of controlled degree, by Fourier inversion on
a meridian circle. This avoids coordinate singularities (we can
differentiate in latitude sine z even at the poles).
-/

section
namespace Astro

open Ultra ZoomCalc Set
open scoped Matrix ContDiff

lemma Degree.reverse {n : ℕ} {f : ℝ → ℝ} (h : Degree n f) : Degree n (fun z => f (-z)) :=
  (h.comp id.neg).mono (Nat.mul_one n).le

lemma Degree.sum_mem {ι : Type*} {n : ℕ} {f : ι → ℝ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Degree n (f i)) : Degree n (fun z => ∑ i ∈ s, f i z) := by
  rw [show (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s.attach, f i.val z from
    funext fun _ => (s.sum_attach ..).symm]
  exact sum _ fun i => h i i.property

open scoped Real
open Polynomial.Chebyshev

private lemma cheb (n : ℕ) (g : ℝ → ℂ) :
    ∃ a b : ℝ → ℝ, Degree n a ∧ Degree n b ∧ ∀ t : ℝ,
      (∑ i ∈ Finset.Icc (-(n:ℤ)) (n:ℤ),
        Complex.exp (↑((i:ℝ)*t)*Complex.I) * g i).re =
          a (Real.cos t) + Real.sin t * b (Real.cos t) := by
  let l := Finset.Icc (-(n:ℤ)) (n:ℤ)
  refine ⟨fun z => ∑ i ∈ l, (T ℝ i).eval z * (g i).re,
    fun z => ∑ i ∈ l, (Polynomial.Chebyshev.U ℝ (i-1)).eval z * -(g i).im, ?_, ?_, ?_⟩
  · refine Degree.sum_mem _ fun i hi => Degree.mul_const ⟨_, ?_, rfl⟩ _
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    rw [natDegree_T]
    omega
  · refine Degree.sum_mem _ fun i hi => Degree.mul_const ⟨_, ?_, rfl⟩ _
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi
    rw [natDegree_U]
    omega
  intro t
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have w := U_real_cos t (i-1)
  push_cast at w
  rw [sub_add_cancel] at w
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, T_real_cos, ← w]
  ring

section
open scoped ZoomCalc.ZRead
variable [Zoom]

def Wide (n : Hy ℕ) (p : ℝ) :=
  ∃ N : K, Reads N (fun [UIdx] => ((n:ℤ):ℝ)) ∧ ∀ k : K, Price (-p) k → |k| ≤ N

/-! Fourier synthesis in K (the zoom field of the exterior
calculus), producing hyperreal polynomial data in latitude. The
function F here is one-periodic. We evaluate at angle s (radians),
i.e. argument s/(2π). For the even and odd parts we use respectively
the Chebyshev polynomials T and U. -/
private theorem cosine [FourierTheory] [IntegrationTheory] {n : Hy ℕ} {p : ℝ}
    (wn : Wide n p) (F : K → KC) (hf : RegularZ p F univ) (hp : PeriodicZ F) :
    ∃ a b : Hy (ℝ → ℝ), Ev (Degree n a) ∧ Ev (Degree n b) ∧
      ∀ (s : K) (t : Hy ℝ), Reads s t → Reads (F (s / (2*K.pi))).re
        (a (Real.cos t) + Real.sin t * b (Real.cos t)) := by
  have hol : ∀ x, Hol F (disc p x) := fun x => hf.hol x trivial
  obtain ⟨N, r, hi⟩ := wn
  obtain ⟨g, m⟩ := lifts_fourierCoeffZ hf.liftsOn
  obtain ⟨a, d⟩ := ev_exists.mp (.of_forall (cheb n g))
  obtain ⟨b, d⟩ := ev_exists.mp d
  refine ⟨a, b, d.mono fun h => h.1, d.mono fun h => h.2.1, fun s t h => ?_⟩
  let x := s / (2*K.pi)
  have md : Models (fun k => waveZ k x • fourierCoeffZ F k)
      (fun k : ℝ => Complex.exp (↑(k*t)*Complex.I) * g k) := by
    intro k _ y hy
    simp only [smul_eq_mul, waveZ, KC.wave, pairZ_k, show 2*K.pi*(k*x) = k*s by
      unfold x; field_simp [K.pi_ne_zero]]
    exact (hy.mul h).phase.mul (m trivial hy)
  conv_lhs => rw [← synthZ_fourierCoeffZ_of_hol hf.liftsOn hp hol, synthZ_apply]
  rw [gridZ_eq_gridBoxZ (a:=-N) (b:=N) ⟨_, md.mono (subset_univ _)⟩]
  · refine (reads_gridBoxZ_k (md.mono (subset_univ _)) (a':=-(n:ℤ))
        (r.neg.congr (.of_forall (by intro; push_cast; rfl))) r).re.congr (d.mono fun h => ?_)
    exact h.2.2 _
  · intro k hk hn
    have ne : fourierCoeffZ F k ≠ 0 := fun e => hn (by rw [e, smul_zero])
    exact mem_gridBoxZ_set_k.mpr ⟨cartInt_k.mp hk,
      abs_le.mp (hi k ((hol_iff_fourierCoeffZ hf.liftsOn hp).mp hol k hk ne))⟩

def meridian (s : K) : KS2 :=
  ⟨arr3 s.sin 0 s.cos, by
    simpa [dotProduct, Fin.sum_univ_three, arr3, pow_two] using
      K.sin_sq_add_cos_sq s⟩

private lemma mer_map (p : ℝ) (x : K) :
    MapsTo (fun y => meridian (2*K.pi*y)) (kBall p x) (kBall p (meridian (2*K.pi*x))) := by
  intro y hy
  change High p (y-x) at hy
  have h : High p (2*K.pi*y - 2*K.pi*x) := by rw [← mul_sub]; zprice [hy]
  change High p ((meridian _).val - (meridian _).val)
  refine high_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact h.of_abs_le (K.abs_sin_sub_sin_le ..)
  · change High p ((0:K)-0)
    zprice []
  · exact h.of_abs_le (K.abs_cos_sub_cos_le ..)

private lemma mer_val (x : K) : (meridian (2*K.pi*x)).val =
    arr3 (KC.wave x).im 0 (KC.wave x).re := by simp [meridian, KC.wave]

private lemma mer_reg [ElemTheory] {p : ℝ} (hp : 0 ≤ p) :
    RegularZ p (fun x => meridian (2*K.pi*x)) univ := by
  refine ⟨⟨fun x => sph.toSph (arr3 (Real.sin (2*π*x)) 0 (Real.cos (2*π*x))), ?_⟩, ?_⟩
  · intro a _ x hx
    dsimp only
    rw [← KSph.toSph_val_self (meridian _)]
    apply Reads.toSph
    · unfold meridian; dsimp only
      exact Reads.arr3 (by zread [hx]) .zero (by zread [hx])
    · exact KSph.val_ne_zero _
  · intro x _ m h k
    have a := (hol_wave x).arc h (k.mono_right (disc_anti hp))
    rw [KSph.arc_iff]
    simp only [mer_val]
    intro i
    fin_cases i
    · exact a.im
    · exact Arc.const (0:K)
    · exact a.re

private lemma mer_periodic : PeriodicZ (fun x => meridian (2*K.pi*x)) := by
  intro x z hz
  apply Subtype.ext
  simp only [mer_val]
  rw [KC.wave_add_int x (cartInt_k.mp hz)]

structure Azimuthal (p : ℝ) (F : KS2 → Fin 3 → K) : Prop where
  nonneg : 0 ≤ p
  reg : RegularZ p F univ
  odd : Function.Odd F
  spin (a k) : F (KS2.rotate (KS3.az a) k) = KS3.rotate (KS3.az a) *ᵥ F k

variable {p : ℝ} {F : KS2 → Fin 3 → K}

private lemma antipodal (s : K) : meridian (s+K.pi) = -meridian s := by
  apply Subtype.ext
  change arr3 _ _ _ = -arr3 _ _ _
  rw [K.cos_add_pi, K.sin_add_pi]
  refine ext3 rfl ?_ rfl
  exact (neg_zero (G := K)).symm

private lemma mirror (s : K) :
    meridian (-s) = KS2.rotate (KS3.az K.pi) (meridian s) := by
  apply Subtype.ext
  simp [KS2.rotate, meridian, KS3.az_mulVec, arr3]

private lemma half {a : K} {x y z : Hy ℝ} (h : Reads a x) (g : Reads a y)
    (e : Ev ((x+y)/2 = z)) : Reads a z := by
  simpa only [add_self_div_two] using ((h.add g).div (.ofNat 2) two_ne_zero).congr e

variable [FourierTheory] [IntegrationTheory] [ElemTheory] {n : Hy ℕ}

private lemma pair (wn : Wide n p) (h : Azimuthal p F) (i : Fin 3) :
    ∃ a b : Hy (ℝ → ℝ), Ev (Degree n a ∧ Function.Odd a) ∧
      Ev (Degree n b ∧ Function.Even b) ∧
      ∀ (s : K) (t : Hy ℝ), Reads s t → Reads (F (meridian s) i)
        (a (Real.cos t) + Real.sin t * b (Real.cos t)) := by
  have hf := h.reg.comp (mer_reg h.nonneg) (mapsTo_univ ..) (fun x _ => mer_map p x)
  obtain ⟨a, b, da, db, r⟩ := cosine wn _ (hf.apply i).ofK (fun x z hz => by
    exact congrArg (fun v => KC.ofK (F v i)) (mer_periodic x z hz))
  simp only [KC.ofK_re, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)] at r
  refine ⟨fun z => (a z - a (-z)) * 2⁻¹, fun z => (b z + b (-z)) * 2⁻¹,
    da.mono fun d => ⟨(d.sub d.reverse).mul_const _, fun z => by simp; ring⟩,
    db.mono fun d => ⟨(d.add d.reverse).mul_const _, fun z => by simp [add_comm]⟩,
    fun s t ht => ?_⟩
  have rr := (r _ _ (ht.add (show Reads K.pi (fun [UIdx] => π) by zread []))).neg
  rw [antipodal, h.odd, Pi.neg_apply, neg_neg] at rr
  exact half (r _ _ ht) rr (.of_forall (by
    intro; simp only [Real.cos_add_pi, Real.sin_add_pi]; ring))

/-! On a meridian, the horizontal components now have the form
sin(angle) times an even polynomial in z, the vertical component is
an odd polynomial in z. -/
private lemma horizontal (wn : Wide n p) (h : Azimuthal p F) (i : Fin 3) (hi : i ≠ 2) :
    ∃ b : Hy (ℝ → ℝ), Ev (Degree n b ∧ Function.Even b) ∧
      ∀ (s : K) (t : Hy ℝ), Reads s t → Reads (F (meridian s) i)
        (Real.sin t * b (Real.cos t)) := by
  obtain ⟨a, b, _, d, r⟩ := pair wn h i
  refine ⟨b, d, fun s t ht => ?_⟩
  have e : -F (meridian (-s)) i = F (meridian s) i := by
    rw [mirror, h.spin, KS3.az_mulVec]
    fin_cases i
    · simp [arr3]
    · simp [arr3]
    · exact (hi rfl).elim
  have rr := (r _ _ ht.neg).neg
  rw [e] at rr
  exact half (r _ _ ht) rr (.of_forall (by intro; simp; ring))

private lemma vertical (wn : Wide n p) (h : Azimuthal p F) :
    ∃ a : Hy (ℝ → ℝ), Ev (Degree n a ∧ Function.Odd a) ∧
      ∀ (s : K) (t : Hy ℝ), Reads s t → Reads (F (meridian s) 2)
        (a (Real.cos t)) := by
  obtain ⟨a, b, d, _, r⟩ := pair wn h 2
  refine ⟨a, d, fun s t ht => ?_⟩
  have e : F (meridian (-s)) 2 = F (meridian s) 2 := by
    rw [mirror, h.spin, KS3.az_mulVec]
    rfl
  have rr := r _ _ ht.neg
  rw [e] at rr
  exact half (r _ _ ht) rr (.of_forall (by intro; simp; ring))

end

structure PolynomialCurrent (n : ℕ) (f : Current) : Prop where
  r : Degree n f.r
  u : Degree n f.u
  spin : Degree n f.spin
  v : Degree n f.v
  even_r : Function.Even f.r
  odd_u : Function.Odd f.u
  even_spin : Function.Even f.spin

private def current (a b c : ℝ → ℝ) : Current where
  u z := a z - b z * z
  r z := b z + (a z - b z * z)*z
  spin := c

private lemma current_poly {n : ℕ} {a b c : ℝ → ℝ}
    (ha : Degree n a ∧ Function.Odd a)
    (hb : Degree n b ∧ Function.Even b)
    (hc : Degree n c ∧ Function.Even c) :
    PolynomialCurrent (n+3) (current a b c) := by
  have u := (ha.1.mono (Nat.le_succ n)).sub (hb.1.mul Degree.id)
  have d : Degree 2 (fun z => 1-z^2) := by
    simp only [pow_two]; exact .sub (.const _) (Degree.id.mul Degree.id)
  exact ⟨((hb.1.mono (Nat.le_add_right n 2)).add (u.mul Degree.id)).mono (Nat.le_succ _),
    u.mono (Nat.le_add_right _ 2), hc.1.mono (Nat.le_add_right ..),
    (d.mul u).mono (by omega), fun z => by simp [current, ha.2 _, hb.2 _]; ring,
    fun z => by simp [current, ha.2 _, hb.2 _]; ring,
    hc.2⟩

private lemma angles (x : V 3) (hx : rad x = 1) :
    ∃ t s : ℝ, |t| ≤ π ∧ |s| ≤ π ∧
      x = arr3 (Real.sin t * Real.cos s) (Real.sin t * Real.sin s) (Real.cos t) := by
  let z : ℂ := ⟨x 0, x 1⟩
  rw [rad_eq_one, dotProduct, Fin.sum_univ_three] at hx
  have nn : 0 ≤ 1 - x 2 ^ 2 := by nlinarith only [hx, sq_nonneg (x 0), sq_nonneg (x 1)]
  refine ⟨Real.arccos (x 2), z.arg,
    (abs_of_nonneg (Real.arccos_nonneg _)).trans_le (Real.arccos_le_pi _),
    Complex.abs_arg_le_pi _, ?_⟩
  have nz : ‖z‖ = √(1-x 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith only [hx]
  rw [Real.cos_arccos (by nlinarith only [nn]) (by nlinarith only [nn]),
    Real.sin_arccos, ← nz, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  exact ext3 rfl rfl rfl

private lemma rotated (a b c : ℝ → ℝ) (t s : ℝ) :
    S3.rotate (S3.az s) *ᵥ
      arr3 (Real.sin t * b (Real.cos t)) (Real.sin t * c (Real.cos t)) (a (Real.cos t)) =
    (current a b c).vec
      (arr3 (Real.sin t * Real.cos s) (Real.sin t * Real.sin s) (Real.cos t)) := by
  rw [S3.az_mulVec]
  apply ext3 <;> simp [Current.vec, current, cross3, arr3] <;> ring

section
variable [Zoom]

lemma bounded_value {x : Hy ℝ} {B : ℝ} (h : Ev (|x| ≤ B)) : ∃ a : K, Reads a x :=
  Moderate.exists_value (by unfold Moderate; kgrow [h])

structure Scalarizes (n : Hy ℕ) (F : KS2 → Fin 3 → K) (f : Hy Current) : Prop where
  poly : Ev (PolynomialCurrent n f)
  read (x : Hy (V 3)) : Ev (rad x = 1) → ∀ k : KS2, Reads k.val x →
    Reads (F k) (f.vec x)

lemma Azimuthal.scalarizes [FourierTheory] [IntegrationTheory] [ElemTheory]
    {n : Hy ℕ} {p : ℝ} {F : KS2 → Fin 3 → K} (h : Azimuthal p F) (wn : Wide n p) :
    ∃ f, Scalarizes (n+3) F f := by
  obtain ⟨a, pa, ra⟩ := vertical wn h
  obtain ⟨b, pb, rb⟩ := horizontal wn h 0 (by decide)
  obtain ⟨c, pc, rc⟩ := horizontal wn h 1 (by decide)
  refine ⟨current a b c, ?_, ?_⟩
  · filter_upwards [pa, pb, pc] using fun _ => current_poly
  intro x hx k hk
  obtain ⟨t, w⟩ := ev_exists.mp (hx.mono (angles x))
  obtain ⟨s, w⟩ := ev_exists.mp w
  obtain ⟨ht, w⟩ := ev_and.mp w
  obtain ⟨hs, e⟩ := ev_and.mp w
  obtain ⟨u, ru⟩ := bounded_value ht
  obtain ⟨v, rv⟩ := bounded_value hs
  have kd : k = KS2.rotate (KS3.az v) (meridian u) := by
    apply Subtype.ext
    have rd := rv.ks3_az.rotate_mulVec (ru.sin.arr3 Reads.zero ru.cos)
    refine hk.eq rd (e.mono fun w => w.trans ?_)
    rw [S3.az_mulVec]
    simp [arr3, mul_comm]
  rw [kd, h.spin]
  have ry : Reads (F (meridian u))
      (arr3 (Real.sin t * b (Real.cos t)) (Real.sin t * c (Real.cos t)) (a (Real.cos t))) := by
    intro i
    fin_cases i
    · exact rb u t ru
    · exact rc u t ru
    · exact ra u t ru
  refine (rv.ks3_az.rotate_mulVec ry).congr (e.mono fun w => ?_)
  rw [w, rotated]

def north (z : K) := KS2.longitude 0 z

lemma north_val {z : K} (hz : |z| ≤ 1) :
    (north z).val = arr3 (1-z^2).sqrt 0 z := by
  let φ : K := 0
  have e : (north z).val = arr3 ((1-z^2).sqrt * φ.cos) ((1-z^2).sqrt * φ.sin)
      (min 1 (max (-1) z)) := by
    have a := (KSph.reads_of (S2.longitude (rep φ) (rep z))).ksph_val
    let r := (Reads.one.sub ((Reads.rep z).pow 2)).sqrt
    exact a.eq (Reads.arr3 (r.mul (Reads.rep φ).cos) (r.mul (Reads.rep φ).sin)
      (Reads.one.min (Reads.one.neg.max (Reads.rep z)))) (.of_forall (by intro; rfl))
  rw [e, max_eq_right (abs_le.mp hz).1, min_eq_right (abs_le.mp hz).2]
  simp [φ]

lemma north_z {z : K} (hz : |z| ≤ 1) : (north z).val 2 = z := by rw [north_val hz]; rfl

variable {n : Hy ℕ} {F : KS2 → Fin 3 → K} {f : Hy Current}

/-- Reading three scalar observables of the angular field.
Second component (z-velocity) doesn't need to know the longitude spin.
Third is spin times (1-z²). -/
lemma Scalarizes.fields (h : Scalarizes n F f) {z : K} {t : Hy ℝ}
    (rz : Reads z t) (ht : Ev (|t| ≤ 1)) :
    let x := north z
    Reads (F x ⬝ᵥ x.val) (f.r t) ∧
    Reads (F x 2 - (F x ⬝ᵥ x.val) * z) (f.v t) ∧
    Reads (F x 1 * x.val 0) ((1-t^2)*f.spin t) := by
  intro x
  have hs : Ev ((√(1-t^2))^2 = 1-t^2) :=
    ht.mono fun p => Real.sq_sqrt (sub_nonneg.mpr (by
      simpa using sq_le_sq.mpr (p.trans (le_abs_self _))))
  let y : Hy (V 3) := arr3 (√(1-t^2)) 0 t
  have r : Reads x.val y := by
    rw [north_val (rz.abs.le .one ht)]
    exact Reads.arr3 (Reads.one.sub (rz.pow 2)).sqrt .zero rz
  have v := h.read y (hs.mono fun a => rad_eq_one.mpr (by
    simp [y, dotProduct, Fin.sum_univ_three, ← sq, a])) x r
  have d : Reads (F x ⬝ᵥ x.val) (f.r t) := by
    refine (v.kdot r).congr (hs.mono fun a => ?_)
    simp [y, dotProduct, Fin.sum_univ_three, Current.vec, cross3]
    linear_combination (f.r t - f.u t * t)*a
  refine ⟨d, ((v 2).sub (d.mul rz)).congr (.of_forall ?_),
    ((v 1).mul (r 0)).congr (hs.mono fun a => ?_)⟩
  · intro; simp [y, Current.v, Current.vec, cross3]; ring
  · simp [y, Current.vec, cross3]; linear_combination f.spin t * a

end

namespace Degree

open Polynomial
variable {n : ℕ} {f g : ℝ → ℝ}

lemma smooth (h : Degree n f) : ContDiff ℝ ∞ f := by
  obtain ⟨p, _, rfl⟩ := h
  simpa using p.contDiff_aeval (𝕜:=ℝ) ∞

lemma diff (h : Degree n f) : Degree n (deriv f) := by
  obtain ⟨p, d, rfl⟩ := h
  exact ⟨derivative p, (natDegree_derivative_le _).trans ((Nat.sub_le ..).trans d),
    funext fun _ => Polynomial.deriv p⟩

lemma iter (h : Degree n f) (j : ℕ) : Degree n (iteratedDeriv j f) := by
  induction j with
  | zero => simpa
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.diff

lemma peak (h : Degree n f) :
    ∃ x : ℝ, |x| ≤ 1 ∧ ∀ t ∈ Icc (-1) 1, |f t| ≤ |f x| := by
  obtain ⟨x, hx, m⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) h.smooth.continuous.abs.continuousOn
  exact ⟨x, abs_le.mpr hx, fun _ ht => m ht⟩

lemma peel (h : Degree n f) (hg : Continuous g)
    (e : ∀ x, f x = (1-x^2)*g x) {z : ℝ} (hz : |z| ≤ 1) :
    ∃ x : ℝ, |x| ≤ 1 ∧ |g z| ≤ |deriv f x| := by
  obtain ⟨x, hx, m⟩ := h.diff.peak
  refine ⟨x, hx, ?_⟩
  have dz : z ∈ closure (Ioo (-1) 1) := by rw [closure_Ioo (by norm_num)]; exact abs_le.mp hz
  refine closure_minimal (t := {t | |g t| ≤ |deriv f x|}) ?_
    (isClosed_le hg.abs continuous_const) dz
  rintro t ⟨l, r⟩
  have mv := fun {a b : ℝ} (h₀ : a < b) => exists_deriv_eq_slope f h₀
    h.smooth.continuous.continuousOn h.differentiable.differentiableOn
  obtain ⟨u, ⟨a, b⟩, du⟩ := mv l
  obtain ⟨v, ⟨c, d⟩, dv⟩ := mv r
  have su : deriv f u = (1-t)*g t := by
    rw [du, e, e, div_eq_iff (sub_ne_zero.mpr l.ne')]; ring
  have sv : deriv f v = -(1+t)*g t := by
    rw [dv, e, e, div_eq_iff (sub_ne_zero.mpr r.ne')]; ring
  obtain ⟨_, _⟩ := abs_le.mp (m u ⟨a.le, (b.trans r).le⟩)
  obtain ⟨_, _⟩ := abs_le.mp (m v ⟨(l.trans c).le, d.le⟩)
  rw [mem_ofPred]
  apply abs_le.mpr
  constructor <;> linarith

end Degree

section
variable [Zoom]

/-! Convenient class of hyper-real functions: polynomial at each
index with degree priced at -q, values priced at p on [-1, 1]. Then
each differentiation costs 2q in price (Markov). Also, division by
1-z² for functions vanishing at both endpoints costs at most 2q
(the value of the quotient is controlled by first derivatives). -/
structure Tariff (q p : ℝ) (f : Hy (ℝ → ℝ)) : Prop where
  deg : ∃ n : Hy ℕ, (fun [UIdx] => (n:ℝ)) ≲[thin] stepR (-q) ∧ Ev (Degree n f)
  val (z : Hy ℝ) : Ev (|z| ≤ 1) → f z ≲[thin] stepR p

namespace Tariff

variable {q p : ℝ} {f : Hy (ℝ → ℝ)}

lemma smooth (h : Tariff q p f) : Ev (ContDiff ℝ ∞ f) :=
  let ⟨_, _, a⟩ := h.deg; a.mono Degree.smooth

lemma diff (h : Tariff q p f) : Tariff q (p - 2*q) (deriv f) := by
  obtain ⟨n, d, a⟩ := h.deg
  refine ⟨⟨_, d, a.mono Degree.diff⟩, fun z hz => ?_⟩
  obtain ⟨y, r⟩ := ev_exists.mp (a.mono Degree.peak)
  obtain ⟨hy, m⟩ := ev_and.mp r
  have b : Ev (|deriv f z| ≤ 4*(n:ℝ)^2*(|f y| + stepR p)) := by
    filter_upwards [a, m, hz] with i a m hz
    refine a.markov (a:=-1) (b:=1) (by norm_num)
      (add_pos_of_nonneg_of_pos (abs_nonneg _) (stepR_pos p))
      (fun t ht => (m t ht).trans (le_add_of_nonneg_right (stepR_pos p).le)) (abs_le.mp hz)
  kgrow [b, d, h.val y hy]

lemma iter (h : Tariff q p f) (j : ℕ) :
    Tariff q (p - j*(2*q)) (iteratedDeriv j f) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    simp_rw [iteratedDeriv_succ]
    exact ih.diff

lemma mono (h : Tariff q p f) {r : ℝ} (le : r ≤ p) : Tariff q r f :=
  ⟨h.deg, fun z hz => by kgrow [h.val z hz, le]⟩

lemma peel {g : Hy (ℝ → ℝ)} (h : Tariff q p f) (d : ∃ n : Hy ℕ,
    (fun [UIdx] => (n:ℝ)) ≲[thin] stepR (-q) ∧ Ev (Degree n g))
    (e : Ev (∀ z, f z = (1-z^2)*g z)) : Tariff q (p-2*q) g := by
  refine ⟨d, fun z hz => ?_⟩
  obtain ⟨_, _, df⟩ := h.deg
  obtain ⟨_, _, dg⟩ := d
  have t : Ev (∃ x : ℝ, |x| ≤ 1 ∧ |g z| ≤ |deriv f x|) := by
    filter_upwards [df, dg, e, hz] with i df dg e hz
    exact df.peel dg.smooth.continuous e hz
  obtain ⟨x, w⟩ := ev_exists.mp t
  obtain ⟨hx, b⟩ := ev_and.mp w
  kgrow [b, h.diff.val x hx]

end Tariff

structure Rates (q p : ℝ) (f : Hy Current) : Prop where
  r : Tariff q p f.r
  v : Tariff q p f.v
  u : Tariff q (p-2*q) f.u
  spin : Tariff q (p-2*q) f.spin

variable {n : Hy ℕ} {F G : KS2 → Fin 3 → K} {f g : Hy Current}

lemma Scalarizes.rates (h : Scalarizes n F f) {q p : ℝ}
    (pos : 0 ≤ q) (d : (fun [UIdx] => (n:ℝ)) ≲[thin] stepR (-q))
    (hp : Price p F) : Rates q p f := by
  have pv (t : Hy ℝ) (ht : Ev (|t| ≤ 1)) :
      f.r t ≲[thin] stepR p ∧ f.v t ≲[thin] stepR p ∧
      (1-t^2)*f.spin t ≲[thin] stepR p := by
    obtain ⟨z, rz⟩ := bounded_value ht
    obtain ⟨r, v, s⟩ := h.fields rz ht
    rw [← r.price_iff, ← v.price_iff, ← s.price_iff]
    let x := north z
    have a : Price p (F x) := hp x
    have b : Price 0 x.val := KSph.price_zero x
    have c : Price 0 z := north_z (rz.abs.le .one ht) ▸ b.apply 2
    exact ⟨by simpa using a.kdot b,
      (a.apply 2).sub (by simpa using (a.kdot b).mul c), by simpa using (a.apply 1).mul (b.apply 0)⟩
  have v : Tariff q p f.v :=
    ⟨⟨_, d, h.poly.mono fun a => a.v⟩, fun z hz => (pv z hz).2.1⟩
  have s : Tariff q p (fun z => (1-z^2)*f.spin z) := by
    refine ⟨⟨2+n, ?_, h.poly.mono fun a => ?_⟩, fun z hz => (pv z hz).2.2⟩
    · push_cast; kgrow [pos, d]
    · simp only [pow_two]
      exact ((Degree.const _).sub (Degree.id.mul Degree.id)).mul a.spin
  exact ⟨⟨⟨_, d, h.poly.mono fun a => a.r⟩, fun z hz => (pv z hz).1⟩, v,
    v.peel ⟨_, d, h.poly.mono fun a => a.u⟩ (.of_forall fun _ => rfl),
    s.peel ⟨_, d, h.poly.mono fun a => a.spin⟩ (.of_forall fun _ => rfl)⟩

def minus (f g : Current) : Current where
  r z := f.r z - g.r z
  u z := f.u z - g.u z
  spin z := f.spin z - g.spin z

omit [Zoom] in
lemma minus_v (f g : Current) : (minus f g).v = fun z => f.v z - g.v z := by
  ext z; simp [Current.v, minus, mul_sub]

lemma Scalarizes.sub (h : Scalarizes n F f) (k : Scalarizes n G g) :
    Scalarizes n (F-G) (minus f g) where
  poly := by
    filter_upwards [h.poly, k.poly] with i a b
    exact ⟨a.r.sub b.r, a.u.sub b.u, a.spin.sub b.spin, by rw [minus_v]; exact a.v.sub b.v,
      fun z => by simp [minus, a.even_r _, b.even_r _],
      fun z => by simp [minus, a.odd_u _, b.odd_u _]; ring,
      fun z => by simp [minus, a.even_spin _, b.even_spin _]⟩
  read x hx y ry := ((h.read x hx y ry).sub (k.read x hx y ry)).congr (.of_forall (by
    intro; simp only [Current.vec, minus, sub_smul]; abel))

/-- Common degree for every field of sufficient width. -/
lemma degree_choice {p q : ℝ} (pos : 0 ≤ p) (lt : p < q) :
    ∃ n : Hy ℕ, Wide n p ∧ (fun [UIdx] => ((n+3:ℕ):ℝ)) ≲[thin] stepR (-q) := by
  let n : Hy ℕ := ⌈stepR (-q)⌉₊
  have lo : Ev (stepR (-q) ≤ (n:ℝ)) := .of_forall (Nat.le_ceil _)
  have hi : Ev ((n:ℝ) < stepR (-q) + 1) :=
    .of_forall (Nat.ceil_lt_add_one (stepR_pos _).le)
  obtain ⟨N, r⟩ := Moderate.exists_value (x:=fun [UIdx] => (n:ℝ)) (by
    unfold Moderate
    kgrow [lo, hi])
  refine ⟨n, ⟨N, by push_cast; exact r, fun k hk => ?_⟩, ?_⟩
  · refine (Reads.rep k).abs.le r ?_
    kgrow [(Reads.rep k).price_iff.mp hk, lo, lt]
  · push_cast; kgrow [lo, hi, pos, lt]

end
end Astro
end

/-!
## Current estimates before taking diagonals

Astroid steering (ADS chapter I) also uses the behavior of the radial
dynamics in the equatorial belt (chapter H). This section handles the
interface: from belt asymptotics in the primary cell we get the
estimates needed for controlled flows and steering. We also derive the
local belt estimates needed for the stability argument.
-/

namespace Astro

open Ultra ZoomCalc Wave Wave.Mem Wave.WStable Set Filter
open scoped ContDiff Real Topology

attribute [local price_def] WStable.belt Mem.plume

lemma toInf (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (j:ℕ∞) ≤ ⊤)

lemma sep {x : Hy ℝ} {r : ℝ} : Near (𝓝 r) x ↔ x-r ≺ 1 := by
  rw [← near_zero_iff]
  exact ⟨fun h => by simpa [Near] using h.tendsto.sub_const r,
    fun h => by simpa [Near] using h.tendsto.add_const r⟩

theorem target_pos : 0 < target := by norm_num [target]

variable [Request] [Design]

theorem factor_pos [Book] : 0 < book.factor := by
  have a : 0 < book.total := Finset.sum_pos (fun i _ => book_good.m_pos i) Finset.univ_nonempty
  exact div_pos (by unfold p₀; zprice []) a

def normalizer [Book] : ℝ := book.factor * target

theorem normalizer_pos [Book] : 0 < normalizer := mul_pos factor_pos target_pos

section
variable [Book] [Block]

def energy0 (z : ℝ) : ℝ :=
  (book.equator + (book.pole - book.equator)*|z|)/target

def exterior (z : ℝ) : ℝ :=
  (book.pole + book.equator + (book.pole - book.equator)*z)/(1+z)/target

-- z-speed on the belt scale

def central [UIdx] (f : Current) (y : ℝ) := f.v (belt*y)

/-! Behavior we need of our currents in ordinary slow-time units.
`Known` applies to both ideal and actual velocities. The energy rate has a
continuous standard part. The meridional coefficient does also,
outside the belt; in the belt we resolve instead the vertical component
of velocity, and know standard parts even for several derivatives.
`slope` is a much more precise tuning estimate at zero.

`Center` is extra behavior for the ideal current. It has through
all derivatives the expected belt profile of vertical speeds.
Also, belt-scale damping (fade) is negligible in the smooth belt
limit.
-/
structure Known (f : Hy Current) : Prop where
  rates : Rates (c 86) 0 f
  even_r : Ev (Function.Even f.r)
  odd_u : Ev (Function.Odd f.u)
  even_spin : Ev (Function.Even f.spin)
  rate (t : Hy ℝ) (z : ℝ) : Ev (t ∈ strip) → Near (𝓝 z) t →
    Near (𝓝 (energy0 z)) (f.r t)
  outside (t : Hy ℝ) (z : ℝ) : Ev (t ∈ Icc (0:ℝ) 1) → belt ≺ t → Near (𝓝 z) t →
    Near (𝓝 (exterior z)) (f.u t)
  core (j : ℕ) (y : Hy ℝ) (z : ℝ) : j ≤ 3 → Near (𝓝 z) y →
    Near (𝓝 (iteratedDeriv j beltProfile z)) (iteratedDeriv j (central f) y)
  slope : deriv f.v 0 - √belt ≺ √belt

structure Center (f : Hy Current) : Prop extends Known f where
  core_all (j : ℕ) (y : Hy ℝ) (z : ℝ) : Near (𝓝 z) y →
    Near (𝓝 (iteratedDeriv j beltProfile z)) (iteratedDeriv j (central f) y)
  damp (j : ℕ) (y : Hy ℝ) (z : ℝ) : Near (𝓝 z) y →
    Near (𝓝 0) (iteratedDeriv j (Detect.fade f) y)

end

section
variable [Block]

/-! Transfer package for the belt. The Markov estimates already
give crude bounds on all derivatives: thus we may read symbolic
derivatives on the belt as real-model derivatives by transfer,
without re-regularizing the model. We will also use analytic width
on the belt to improve a derivative cost bound. -/
theorem plume_read : Reads plume belt :=
  by
    change Reads (mon (1-a₀)) (d ^ (1-a₀))
    exact (Reads.mon _).congr (.of_forall (stepR_eq _))

private theorem lim_value {x : Hy ℝ} {r : ℝ} (hx : Near (𝓝 r) x) :
    ∃ z : K, Reads z x ∧ Price 0 z := by
  have p : x ≲[thin] stepR 0 := by kgrow [sep.mp hx]
  obtain ⟨z, h⟩ := (Moderate.of_thin p).exists_value
  exact ⟨z, h, h.price_iff.mpr p⟩

lemma belt_small : belt ≺ 1 := by unfold belt; kgrow []

lemma core_mem {x : Hy ℝ} (hx : x ≲[thin] stepR 0) : Ev (|belt*x| ≤ 1) := by
  unfold belt
  kgrow [hx]

end

section
variable {g : Hy (ℝ → ℝ)}

omit [Request] [Design] in
lemma turnD_iterZ [Zoom] (j : ℕ) (G : K → K) (y : K) :
    turnD j G y = iterZ j G y (fun _ => 1) := by
  induction j generalizing y with
  | zero => simp [turnD]
  | succ j ih => simp [turnD, funext ih, iterZ_succ]

omit [Request] [Design] in
private lemma read_turnD [Zoom] [TransferTheory] {G : K → K} {y : K} {t : Hy ℝ}
    (m : ModelsOn G g (disc 0 y)) (h : TameZ g (disc 0 y)) (r : Reads y t) (j : ℕ) :
    Reads (turnD j G y) (iteratedDeriv j g t) := by
  rw [turnD_iterZ]
  simp_rw [iteratedDeriv_eq_iteratedFDeriv]
  exact m.reads_iterZ h (.disc ..) r (fun _ => .one)

variable [Block] {q p : ℝ}

private lemma Tariff.zoom_bound (h : Tariff q p g) (j : ℕ) (x : Hy ℝ)
    (hx : x ≲[thin] stepR 0) :
    iteratedDeriv j (fun y => g (belt*y)) x ≲[thin] stepR (p - j*(2*q)) := by
  have e := h.smooth.mono fun a =>
    congrFun (iteratedDeriv_comp_const_mul (n:=j) (a.of_le (toInf _)) belt) x
  kgrow [e, (h.iter j).val (belt*x) (core_mem hx)]

private lemma on_disc {y a : K} (hy : Price 0 y) (ha : a ∈ disc 0 y)
    {x : Hy ℝ} (r : Reads a x) : x ≲[thin] stepR 0 :=
  r.price_iff.mp (by zprice [hy, ha])

private lemma Tariff.tame (h : Tariff q p g) {y : K} (hy : Price 0 y) :
    TameZ (fun t => g (belt*t)) (disc 0 y) := by
  intro a ha x r j
  constructor
  · exact h.smooth.mono fun s => ((s.comp (contDiff_const.mul contDiff_id)).of_le
      (toInf _)).contDiffAt
  · simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    unfold Moderate
    kgrow [h.zoom_bound j x (on_disc hy ha r)]

private lemma on_zero {a : K} (ha : a ∈ disc 0 0) {x : Hy ℝ} (r : Reads a x) :
    Ev (|x| ≤ 1) := by kgrow [ha, r]

private lemma Tariff.turn [TransferTheory] (h : Tariff q p g) {G : K → K}
    (r : ModelsOn G g (disc 0 0)) :
    Reads (difZ G 0 1) (deriv g 0) := by
  have t : TameZ g (disc 0 (0:K)) := by
    intro a ha x hx j
    constructor
    · exact h.smooth.mono fun s => (s.of_le (toInf _)).contDiffAt
    · simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      unfold Moderate
      kgrow [(h.iter j).val x (on_zero ha hx)]
  simpa only [turnD, iteratedDeriv_one] using read_turnD r t Reads.zero 1

private lemma plume_enter {y : K} (hy : Price 0 y) : |plume*y| ≤ 1 := by
  kgrow [hy]

private lemma north_high {y : K} (hy : Price 0 y) :
    High (1 - a₀) ((1-(plume*y)^2).sqrt - 1) := by
  have l := plume_enter hy
  have r : 0 ≤ 1-(plume*y)^2 :=
    sub_nonneg.mpr (by simpa using sq_le_sq.mpr (l.trans (le_abs_self _)))
  have e : ((1-(plume*y)^2).sqrt - 1) * ((1-(plume*y)^2).sqrt + 1) =
      -(plume*y)^2 := by
    rw [mul_comm, ← sq_sub_sq, K.sq_sqrt r]; ring
  kgrow [e, hy]

private lemma belt_hol [ElemTheory] {F : KS2 → Fin 3 → K}
    (h : RegularZ (1-a₀) F univ) {y : K} (hy : Price 0 y) :
    Hol (fun t => F (north (plume*t)) ⬝ᵥ (north (plume*t)).val) (disc 0 y) := by
  intro x hx m
  let z := fun t => north (plume*x t)
  have pt {t} (ht : t ∈ delta) : Price 0 (x t) := by zprice [hy, m ht]
  have a : Arc (fun t => (z t).val) := by
    have p := (Arc.const plume).mul hx
    have s := (hol_sqrt (show Low 0 (1:K) by zprice [])).arc
      ((Arc.const 1).sub (p.pow 2)) (fun t ht => by
        change High 0 (1-(plume*x t)^2 - 1)
        rw [sub_sub_cancel_left]
        kgrow [pt ht])
    have w : Arc (fun t => arr3 (1-(plume*x t)^2).sqrt 0 (plume*x t)) := by
      intro i; fin_cases i
      · exact s
      · exact Arc.const (0:K)
      · exact p
    exact w.congr fun _ ht => (north_val (plume_enter (pt ht))).symm
  refine ((h.hol (north (plume*y)) trivial).arc (show Arc z from a) ?_).kdot a
  intro t ht
  change High (1-a₀) ((north (plume*x t)).val - (north (plume*y)).val)
  rw [north_val (plume_enter (pt ht)), north_val (plume_enter hy)]
  refine high_pi_iff.mpr fun i => ?_
  fin_cases i
  · have b := (north_high (pt ht)).sub (north_high hy)
    rw [sub_sub_sub_cancel_right] at b
    exact b
  · change High _ ((0:K)-0)
    zprice []
  · change High _ (plume*x t - plume*y)
    rw [← mul_sub]
    kgrow [m ht]

end

section
variable [Block]

omit [Request] [Design] [Block] in
private lemma chord {f : ℝ → ℝ} (h : Differentiable ℝ f)
    {x y : ℝ} (hx : x ∈ strip) (hy : y ∈ strip) :
    ∃ t ∈ strip, f x - f y = (x-y)*deriv f t := by
  wlog he : y ≤ x generalizing x y
  · obtain ⟨t, a, b⟩ := this hy hx (le_of_not_ge he)
    exact ⟨t, a, by linarith only [b]⟩
  rcases he.eq_or_lt with rfl|lt
  · exact ⟨y, hx, by simp⟩
  obtain ⟨t, ⟨a, b⟩, d⟩ := exists_deriv_eq_slope _ lt h.continuous.continuousOn h.differentiableOn
  exact ⟨t, ⟨hy.1.trans a.le, b.le.trans hx.2⟩, by rw [d, mul_div_cancel₀ _ (sub_ne_zero.mpr lt.ne')]⟩

lemma Tariff.chord_bound {f : Hy (ℝ → ℝ)} {q p : ℝ} (h : Tariff q p f)
    {x y : Hy ℝ} (hx : Ev (x ∈ strip)) (hy : Ev (y ∈ strip)) :
    f x - f y ≲[thin] (x-y) * stepR (p-2*q) := by
  have e : Ev (∃ t ∈ strip, f x - f y = (x-y)*deriv f t) := by
    filter_upwards [hx, hy, h.smooth] with i a b s
    exact chord (s.differentiable (by simp)) a b
  obtain ⟨t, e⟩ := ev_exists.mp e
  obtain ⟨ht, a⟩ := ev_and.mp e
  kgrow [a, h.diff.val t (ht.mono fun v => abs_le.mpr v)]

end

variable [Book]

section
variable [Block]

def normalized (F : KS2 → Fin 3 → K) (x : KS2) : Fin 3 → K :=
  (K.real normalizer)⁻¹ • F x

lemma Azimuthal.normalized {p : ℝ} {F : KS2 → Fin 3 → K} (h : Azimuthal p F) :
    Azimuthal p (normalized F) where
  nonneg := h.nonneg
  reg := (RegularZ.const _).smul h.reg
  odd x := by unfold Astro.normalized; rw [h.odd, smul_neg]
  spin a x := by unfold Astro.normalized; rw [h.spin, Matrix.mulVec_smul]

lemma normalized_price {p : ℝ} {F : KS2 → Fin 3 → K} (h : Price p F) :
    Price p (normalized F) := by
  intro x
  unfold normalized
  zprice [normalizer_pos, h x]

variable [Loom] [Prime]

/-! Ideal velocities. Here and in actual velocities we need
conversion from the momentum equation in K: `normalized` is the
scalar normalization giving speeds per unit slow time. -/
def ideal := normalized (afWind Prime.stem.X)

lemma ideal_azimuthal [BeltTheory] : Azimuthal (1-a₀) ideal :=
  (show Azimuthal (1-a₀) _ from ⟨by zprice [], BeltTheory.width, BeltTheory.odd, BeltTheory.spin⟩).normalized

lemma ideal_price [BeltTheory] : Price 0 ideal := normalized_price BeltTheory.price

variable {n : Hy ℕ} {f : Hy Current} (h : Scalarizes n ideal f) (cost : Rates (c 86) 0 f)
include h

private lemma ideal_tilt {z : K} {t : Hy ℝ} (r : Reads z t) (ht : Ev (|t| ≤ 1)) :
    Reads (aftilt Prime.stem.X (north z)) (f.v t) := by
  unfold aftilt
  dsimp only
  rw [north_z (r.abs.le .one ht)]
  exact (h.fields r ht).2.1

include cost in
private lemma ideal_slope [TransferTheory] (tuned : slopeAt Prime.stem.X = K.sqrt plume) :
    deriv f.v 0 - √belt ≺ √belt := by
  have r : Reads (slopeAt Prime.stem.X) (deriv f.v 0) :=
    cost.v.turn fun _ ha _ rx => ideal_tilt h rx (on_zero ha rx)
  rw [tuned] at r
  kgrow [r, plume_read.sqrt]

variable [BeltTheory]

private lemma ideal_rate (t : Hy ℝ) (z : ℝ) (ht : Ev (t ∈ strip)) (l : Near (𝓝 z) t) :
    Near (𝓝 (energy0 z)) (f.r t) := by
  obtain ⟨x, r, _⟩ := lim_value l
  have b := ht.mono fun e => abs_le.mpr e
  apply (h.fields r b).1.shadows_iff.mp
  rw [ideal, normalized, smul_dotProduct, smul_eq_mul]
  rw [show energy0 z = normalizer⁻¹ * (book.factor * (book.equator +
    (book.pole-book.equator)*|z|)) by
      unfold energy0 normalizer; field_simp [target_pos.ne', factor_pos.ne']]
  exact ((Shadows.real _).inv normalizer_pos.ne').mul (BeltTheory.rate _ _ (by
    rw [north_z (r.abs.le .one b)]; exact r.shadows_iff.mpr l))

omit [Request] [Design] [Book] [Block] [Loom] [Prime] [BeltTheory] h in
lemma near_small {x y : Hy ℝ} {r : ℝ} (a : x-y ≺ 1) (l : Near (𝓝 r) y) :
    Near (𝓝 r) x := by
  have w := (near_zero_iff.mpr a).tendsto.add l.tendsto
  simpa [Near] using w

include cost

/-! Exterior behavior even arbitrarily near the pole: move a
distance d^(c 90) (in z) away from the pole, so we can use the known
exterior calculation with a nonzero denominator 1-z² in K. -/
private lemma ideal_outside (t : Hy ℝ) (z : ℝ) (ht : Ev (t ∈ Icc (0:ℝ) 1))
    (out : belt ≺ t) (l : Near (𝓝 z) t) :
    Near (𝓝 (exterior z)) (f.u t) := by
  let y : Hy ℝ := t - d^(c 90 : ℝ)
  have t0 := ht.mono And.left
  have t1 := ht.mono And.right
  have y0 : Ev (0 ≤ y) := by unfold y; kgrow [out, t0]
  have y1 : Ev (y < 1) := by unfold y; kgrow [t1]
  have yy : Ev (y ∈ strip) := (y0.and y1).mono fun e => ⟨(by norm_num : (-1:ℝ) ≤ 0).trans e.1, e.2.le⟩
  have dty : Ev (t-y = d^(c 90 : ℝ)) := .of_forall (sub_sub_cancel ..)
  have yl : Near (𝓝 z) y := near_small (by
    have b : Ev (y-t = -(d^(c 90 : ℝ))) := dty.mono fun e => by rw [← e, neg_sub]
    kgrow [b]) l
  obtain ⟨x, r, _⟩ := lim_value yl
  have b0 : 0 ≤ x := Reads.zero.le r y0
  have b1 : x < 1 := by
    have mr : Reads (mon (c 90 : ℝ)) (d^(c 90 : ℝ)) := (Reads.mon _).congr
      (.of_forall (stepR_eq _))
    have w := mr.le (Reads.one.sub r) ((dty.and t1).mono fun e => by rw [← e.1]; gcongr; exact e.2)
    exact sub_pos.mp ((mon_pos _).trans_le w)
  have b : |x| ≤ 1 := (abs_of_nonneg b0).trans_le b1.le
  have e := north_z b
  have o : ¬ Limited (x / plume) := by
    intro lim
    obtain ⟨s, a⟩ := lim.bound
    kgrow [a, out, dty, r]
  have w := BeltTheory.outside (north x) (by rw [e]; exact b0) (by rw [e]; exact b1)
    (by rw [e]; exact o) z (by rw [e]; exact r.shadows_iff.mpr yl)
  rw [e] at w
  have read : Reads (aftilt Prime.stem.X (north x) / (1-x^2)) (f.u y) := by
    have nn : 1 - x^2 ≠ 0 := sub_ne_zero.mpr (by nlinarith only [b0, b1])
    have rd := Reads.one.sub (r.pow 2)
    have iy := ideal_tilt h r (yy.mono fun v => abs_le.mpr v)
    exact (iy.div rd nn).congr ((show Ev (1-y^2 ≠ 0) by kgrow [rd, nn]).mono fun u => mul_div_cancel_left₀ _ u)
  have tx : Ev (t ∈ strip) := ht.mono fun e => ⟨(by norm_num : (-1:ℝ) ≤ 0).trans e.1, e.2⟩
  exact near_small (by kgrow [cost.u.chord_bound tx yy, dty]) (read.shadows_iff.mp w)

variable [TransferTheory]

private lemma ideal_core (j : ℕ) (x : Hy ℝ) (z : ℝ) (l : Near (𝓝 z) x) :
    Near (𝓝 (iteratedDeriv j beltProfile z)) (iteratedDeriv j (central f) x) := by
  obtain ⟨y, r, p⟩ := lim_value l
  have md : ModelsOn (fun t => aftilt Prime.stem.X (north (plume*t))) (central f)
      (disc 0 y) := fun _ ha _ rx =>
    ideal_tilt h (plume_read.mul rx) (core_mem (on_disc p ha rx))
  exact (read_turnD md (cost.v.tame p) r j).shadows_iff.mp
    (BeltTheory.inside j y z (r.shadows_iff.mpr l))

variable [ElemTheory]

private lemma ideal_damp (j : ℕ) (x : Hy ℝ) (z : ℝ) (l : Near (𝓝 z) x) :
    Near (𝓝 0) (iteratedDeriv j (Detect.fade f) x) := by
  obtain ⟨y, r, p⟩ := lim_value l
  have md : ModelsOn (fun t => ideal (north (plume*t)) ⬝ᵥ (north (plume*t)).val)
      (fun t => f.r (belt*t)) (disc 0 y) := fun _ ha _ rx =>
    (h.fields (plume_read.mul rx) (core_mem (on_disc p ha rx))).1
  have w := (md.rate_of_hol (p:=0) (cost.r.tame p)
    (belt_hol ideal_azimuthal.reg p) (fun t _ => by
      have e : Price 0 (north (plume*t)).val := KSph.price_zero _
      simpa using (ideal_price _).kdot e) (by zprice []) r j).2
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at w
  have e : Ev (iteratedDeriv j (Detect.fade f) x =
      -belt * iteratedDeriv j (fun t => f.r (belt*t)) x) := cost.r.smooth.mono fun s =>
    iteratedDeriv_const_mul _ (((s.of_le (toInf _)).comp
      (contDiff_const.mul contDiff_id)).contDiffAt)
  exact near_zero_iff.mpr (by kgrow [w, e])

omit cost in
lemma center (tuned : slopeAt Prime.stem.X = K.sqrt plume)
    (d : (fun [UIdx] => (n:ℝ)) ≲[thin] stepR (-(c 86 : ℝ))) : Center f :=
  let b := h.rates (by zprice []) d ideal_price
  ⟨⟨b, h.poly.mono PolynomialCurrent.even_r, h.poly.mono PolynomialCurrent.odd_u,
    h.poly.mono PolynomialCurrent.even_spin, ideal_rate h, ideal_outside h b,
    fun j y z _ => ideal_core h b j y z, ideal_slope h b tuned⟩,
    ideal_core h b, ideal_damp h b⟩

end

section
variable [Block]

/-! Transfer coarse estimates to the actual velocity. `cost`
here is for the difference of the two fields. Precision d^(c 101)
is much coarser than required for the actual steering, but plenty for
`Known`. -/
structure Pairing (f g : Hy Current) : Prop where
  ideal : Center f
  rates : Rates (c 86) 0 g
  even_r : Ev (Function.Even g.r)
  odd_u : Ev (Function.Odd g.u)
  even_spin : Ev (Function.Even g.spin)
  cost : Rates (c 86) (c 101) (minus g f)

variable {f g : Hy Current}

lemma pairing {n : Hy ℕ} {F G : KS2 → Fin 3 → K}
    (a : Scalarizes n F f) (b : Scalarizes n G g)
    (d : (fun [UIdx] => (n:ℝ)) ≲[thin] stepR (-(c 86 : ℝ)))
    (h : Center f) (p : Price 0 G) (e : Price (c 101) (G-F)) : Pairing f g :=
  ⟨h, b.rates (by zprice []) d p, b.poly.mono PolynomialCurrent.even_r,
    b.poly.mono PolynomialCurrent.odd_u, b.poly.mono PolynomialCurrent.even_spin,
    (b.sub a).rates (by zprice []) d e⟩

namespace Pairing
variable (h : Pairing f g)
include h

lemma close_r {t : Hy ℝ} (ht : Ev (|t| ≤ 1)) : g.r t - f.r t ≺ d^(c 100 : ℝ) := by
  have p : g.r t - f.r t ≲[thin] stepR (c 101) := h.cost.r.val t ht
  kgrow [p]

omit [Request] [Design] [Book] [Block] h in
lemma smooth_scaled {k : ℝ → ℝ} (s : ContDiff ℝ ∞ k) (b : ℝ) :
    ContDiff ℝ ∞ (fun t => k (b*t)) :=
  s.comp (contDiff_const.mul contDiff_id)

lemma close_core {y : Hy ℝ} (hy : y ≲[thin] stepR 0) (j : ℕ) (hj : j ≤ 3) :
    iteratedDeriv j (central g) y - iteratedDeriv j (central f) y ≺ d^(c 100 : ℝ) := by
  have e : Ev (iteratedDeriv j (central g) y - iteratedDeriv j (central f) y =
      iteratedDeriv j (fun t => (minus g f).v (belt*t)) y) := by
    filter_upwards [h.rates.v.smooth, h.ideal.rates.v.smooth] with i a b
    rw [minus_v]
    exact (iteratedDeriv_sub ((smooth_scaled a _).of_le (toInf _)).contDiffAt
      ((smooth_scaled b _).of_le (toInf _)).contDiffAt).symm
  kgrow [h.cost.v.zoom_bound j y hy, e, hj]

lemma actual : Known g where
  rates := h.rates
  even_r := h.even_r
  odd_u := h.odd_u
  even_spin := h.even_spin
  rate t z ht l := near_small (by
      kgrow [h.close_r (ht.mono fun a => abs_le.mpr a)]) (h.ideal.rate t z ht l)
  outside t z ht o l := near_small (by
      have p : g.u t - f.u t ≲[thin] stepR (c 101-2*(c 86 : ℝ)) :=
        h.cost.u.val t (ht.mono fun a => abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans a.1, a.2⟩)
      kgrow [p]) (h.ideal.outside t z ht o l)
  core j y z hj l := near_small (by
      kgrow [h.close_core (y:=y) (by kgrow [sep.mp l]) j hj]) (h.ideal.core j y z hj l)
  slope := by
    have e : Ev (deriv g.v 0 - √belt =
        deriv (minus g f).v 0 + (deriv f.v 0 - √belt)) := by
      filter_upwards [h.rates.v.smooth, h.ideal.rates.v.smooth] with i a b
      rw [minus_v, deriv_fun_sub (a.differentiable (by simp) _)
        (b.differentiable (by simp) _)]
      ring
    kgrow [e, h.ideal.slope, h.cost.v.diff.val 0 (.of_forall (by intro; norm_num))]

end Pairing

end

/-! Analysis of the ideal belt profile. By design, in the derivative
of this velocity profile (a sum of Gaussians), the only negative term
is the narrowest one. Also we have cancellation at zero. So this
derivative is strictly positive away from zero, and has a positive
second derivative there (at zero).

Thus the velocity points away from the equator. We need this sign
even arbitrarily close, beyond the limiting-profile result; there,
use slope tuning and convexity of the derivative.
-/
private lemma blend_pos (g : ℝ → ℝ) (hg : StrictMonoOn g (Ioi 0)) :
    0 < ∑ i, (book.kick i / book.width i) * g (book.width i) := by
  obtain ⟨j, t, h⟩ := book_good.single
  let b := g (book.width j)
  have p (i : Chamber) (ne : i ≠ j) :
      0 < (book.kick i / book.width i) * (g (book.width i) - b) := by
    have ti : book.T i < 0 :=
      lt_of_le_of_ne (le_of_not_gt (fun l => ne (h i l))) (book_good.T_ne i)
    have k : 0 < book.kick i := by
      have a := book_good.m_pos i
      have b := book_good.R_pos i
      have c := neg_pos.mpr ti
      unfold Pattern.kick
      positivity
    exact mul_pos (div_pos k (book_good.width_pos i))
      (sub_pos.mpr (hg (book_good.width_pos j) (book_good.width_pos i)
        (book_good.width_min _ _ t ne.symm)))
  have : Nontrivial Chamber := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    exact lt_of_lt_of_le (by decide) book_good.many)
  obtain ⟨i, ne⟩ := exists_ne j
  have pos : 0 < ∑ i, (book.kick i / book.width i) * (g (book.width i) - b) :=
    Finset.sum_pos' (fun i _ => by
      by_cases e : i = j
      · simp [e, b]
      · exact (p i e).le) ⟨i, Finset.mem_univ _, p i ne⟩
  have z : ∑ i, (book.kick i / book.width i) = 0 := book_good.cancel
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z,
    zero_mul, sub_zero] using pos

lemma coeff_pos : 0 < ∑ i, book.kick i / target := by
  have e (i : Chamber) : book.kick i / book.width i * book.width i = book.kick i :=
    div_mul_cancel₀ _ (book_good.width_pos _).ne'
  rw [← Finset.sum_div]
  exact div_pos (by simpa only [e] using blend_pos (fun x => x) (fun _ _ _ _ => id)) target_pos

private def kern (z : ℝ) :=
  (2 / √π / target) * ∑ i, (book.kick i / book.width i) * Real.exp (-z / book.width i ^ 2)

private lemma kern_der (z) :
    HasDerivAt kern ((2 / √π / target) * ∑ i, (book.kick i / book.width i) *
      (Real.exp (-z / book.width i ^ 2) * (-1 / book.width i ^ 2))) z :=
  (HasDerivAt.fun_sum (fun _ _ =>
    (((hasDerivAt_id' z).neg.div_const _).exp).const_mul _)).const_mul _

private lemma kern_smooth : ContDiff ℝ ∞ kern :=
  contDiff_const.mul (ContDiff.sum (fun _ _ => contDiff_const.mul
    ((contDiff_id.neg.div_const _).exp)))

private lemma profile_der (z) : HasDerivAt beltProfile (kern (z^2)) z := by
  unfold beltProfile kern
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert! ((hasDerivAt_erf _).comp z ((hasDerivAt_id' z).div_const
    (book.width i))).const_mul (book.kick i / target) using 1
  rw [div_pow, neg_div]; ring

omit [Request] [Design] [Book] in
private lemma mono_neg {z : ℝ} (hz : 0 < z) : StrictMonoOn (fun x => -z / x^2) (Ioi 0) := by
  intro x hx y hy h
  dsimp only
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hz (pow_pos hx _) (pow_lt_pow_left₀ h (le_of_lt hx) (by decide))

lemma profile_slope {z} (hz : z ≠ 0) : 0 < deriv beltProfile z := by
  rw [(profile_der z).deriv]
  exact mul_pos (div_pos (by positivity) target_pos)
    (blend_pos _ (fun _ hx _ hy h => Real.exp_lt_exp.mpr
      (mono_neg (sq_pos_of_ne_zero hz) hx hy h)))

lemma profile_third : 0 < iteratedDeriv 3 beltProfile 0 := by
  have k : 0 < deriv kern 0 := by
    rw [(kern_der _).deriv]
    simp only [neg_zero, zero_div, Real.exp_zero, one_mul]
    exact mul_pos (div_pos (by positivity) target_pos) (blend_pos _ (mono_neg zero_lt_one))
  have he : iteratedDeriv 2 beltProfile = fun z => deriv kern (z^2) * (2*z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv beltProfile = fun z => kern (z^2) from funext fun z => (profile_der z).deriv]
    ext z
    simpa [Function.comp_def] using (((kern_der (z^2)).differentiableAt.hasDerivAt).comp z
      ((hasDerivAt_id' z).pow 2)).deriv
  have dm : Differentiable ℝ (fun z => deriv kern (z^2)) :=
    ((contDiff_infty_iff_deriv.mp kern_smooth).2.differentiable (by simp)).comp (differentiable_id.pow _)
  rw [iteratedDeriv_succ, he,
    ((dm _).hasDerivAt.fun_mul ((hasDerivAt_id' _).const_mul 2)).deriv]
  simp only [mul_zero, zero_add, mul_one, zero_pow (by decide : 2 ≠ 0)]
  positivity

omit [Request] [Design] [Book] in
lemma even_deriv {g : ℝ → ℝ} (o : Function.Odd g) : Function.Even (deriv g) := by
  intro x
  apply neg_injective
  rw [← deriv_comp_neg, funext o, deriv.fun_neg]

omit [Request] [Design] [Book] in
private lemma slope_min {g : ℝ → ℝ} {y : ℝ} (s : ContDiff ℝ ∞ g) (o : Function.Odd g)
    (p : ∀ t, |t| ≤ |y| → 0 ≤ iteratedDeriv 3 g t) : deriv g 0 ≤ deriv g y := by
  have a := (contDiff_infty_iff_deriv.mp s).2
  have b := (contDiff_infty_iff_deriv.mp a).2
  have c : ConvexOn ℝ (Icc (-|y|) |y|) (deriv g) := by
    apply convexOn_of_deriv2_nonneg (convex_Icc ..) a.continuous.continuousOn
      (a.differentiable (by simp)).differentiableOn
      (b.differentiable (by simp)).differentiableOn
    intro t ht
    have q := p t (abs_le.mpr (show t ∈ Icc _ _ from interior_subset ht))
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at q
    exact q
  have e := c.2 (show y ∈ Icc _ _ from abs_le.mp le_rfl)
    (show -y ∈ Icc _ _ from abs_le.mp (abs_neg _).le)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [smul_neg, add_neg_cancel, even_deriv o y, ← add_smul] at e
  simpa only [add_halves, one_smul] using e

omit [Request] [Design] [Book] in
lemma bounded_near {y : Hy ℝ} (hy : y ≲ 1) : ∃ z, Near (𝓝 z) y :=
  let ⟨b, _, e⟩ := hy
  exists_near_of_norm_le (C:=b) (by simpa using e)

namespace Known
variable [Block] {f : Hy Current} (h : Known f)
include h

lemma odd_v : Ev (Function.Odd f.v) :=
  h.odd_u.mono fun o z => by simp [Current.v, o _]

lemma central_slope {y : Hy ℝ} (hy : y ≲ 1) :
    Ev (belt * (√belt / 2) ≤ deriv (central f) y) := by
  obtain ⟨z, l⟩ := bounded_near hy
  by_cases e : z = 0
  · subst z
    have p : Ev (∀ t, |t| ≤ |y| → 0 ≤ iteratedDeriv 3 (central f) t) := by
      rw [ev_forall]; intro t; rw [ev_imp]; intro ht
      have lt : Near (𝓝 0) t := near_zero_iff.mpr (by kgrow [ht, near_zero_iff.mp l])
      exact (h.core _ t _ le_rfl lt).mem (le_mem_nhds profile_third)
    have a : Ev (√belt / 2 ≤ deriv f.v 0) := by kgrow [h.slope]
    filter_upwards [p, a, h.odd_v, h.rates.v.smooth] with i p a o s
    have q : deriv (central f) 0 = belt * deriv f.v 0 := by
      unfold central
      simpa using congrFun (iteratedDeriv_comp_const_mul (s.of_le (toInf 1)) belt) 0
    apply le_trans ((mul_le_mul_of_nonneg_left a belt_pos.le).trans q.ge)
    exact slope_min (Pairing.smooth_scaled s _) (fun z => by simp [central, o _]) p
  · have a := h.core 1 y z (by decide) l
    simp only [iteratedDeriv_one] at a
    kgrow [sep.mp a, profile_slope e]

end Known

def allowance : ℝ := 20 + 4 * book.pole / target +
  ∑ i, |book.kick i / target|

lemma allowance_gt : 10 < allowance := by
  have b := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => abs_nonneg (book.kick i / target))
  unfold allowance
  have p : 0 < book.pole := ((by norm_num : (0:ℝ)<516/1000).trans book_good.equator).trans
    book_good.pole
  linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<4) p) target_pos]

lemma energy_limit (z : ℝ) (hz : |z| ≤ 1) :
    1.002 < energy0 z ∧ energy0 z < allowance := by
  unfold energy0 allowance target
  have b := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => abs_nonneg (book.kick i / (509/1000)))
  constructor <;> nlinarith only [book_good.equator, book_good.pole, hz, b, abs_nonneg z]

lemma exterior_limit (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    1 < exterior z ∧ exterior z < allowance := by
  have l := hz.1
  have r := hz.2
  have b₂ : 2 * book.pole / target < allowance := by
    unfold allowance target
    have w := Finset.sum_nonneg (s:=Finset.univ)
      (fun i _ => abs_nonneg (book.kick i / (509/1000)))
    linarith [book_good.equator, book_good.pole]
  unfold exterior
  constructor
  · rw [lt_div_iff₀ target_pos, lt_div_iff₀ (by linarith : 0 < 1+z), target]
    nlinarith [book_good.equator, book_good.pole]
  · apply lt_trans _ b₂
    gcongr
    · exact target_pos
    rw [div_lt_iff₀ (by linarith : 0 < 1+z)]
    nlinarith [book_good.equator, book_good.pole]

lemma profile_bound (z : ℝ) : beltProfile z < allowance := by
  have p : 0 < book.pole := ((by norm_num : (0:ℝ)<516/1000).trans book_good.equator).trans
    book_good.pole
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun i => |book.kick i / target|)
    fun i _ => (le_abs_self _).trans ?_) ?_
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_erf_lt_one _).le
  · unfold allowance
    linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<4) p) target_pos]

omit [Request] [Design] [Book] in
private lemma rise {g : ℝ → ℝ} {a y : ℝ} (s : ContDiff ℝ ∞ g) (z : g 0 = 0)
    (hy : 0 ≤ y) (p : ∀ t ∈ Ioo 0 y, a ≤ deriv g t) : a*y ≤ g y := by
  rcases hy.eq_or_lt with e | l
  · rw [← e, z, mul_zero]
  obtain ⟨t, ht, h⟩ := exists_deriv_eq_slope g l s.continuous.continuousOn
    (s.differentiable (by simp)).differentiableOn
  apply (le_div_iff₀ l).mp
  simpa [h, z] using p t ht

namespace Known
open Ultra.Extensions
variable [Block] {f : Hy Current} (h : Known f)
include h

lemma energy : Ev (∀ z ∈ strip, 1.002 ≤ f.r z ∧ f.r z ≤ allowance) := by
  rw [ev_forall]; intro t; rw [ev_imp]; intro ht
  obtain ⟨z, hz, l⟩ := isCompact_Icc.exists_near ht
  obtain ⟨a, b⟩ := energy_limit z (abs_le.mpr hz)
  exact (h.rate t z ht l).mem (Icc_mem_nhds a b)

private lemma core_u {t : Hy ℝ} (t0 : Ev (0 ≤ t)) (ht : t ≲ belt) :
    Ev (d*t ≤ f.u t ∧ f.u t ≤ allowance) := by
  let y : Hy ℝ := t/belt
  have y0 : Ev (0 ≤ y) := by unfold y; kgrow [t0]
  have hy : y ≲ 1 := by unfold y; kgrow [ht]
  have e : Ev (belt*y = t) := .of_forall (mul_div_cancel₀ _ belt_pos.ne')
  obtain ⟨z, l⟩ := bounded_near hy
  have w := h.core 0 y z (by decide) l
  simp only [iteratedDeriv_zero] at w
  have lt : Near (𝓝 0) t := near_zero_iff.mpr (by kgrow [ht])
  have tp : Ev (0 < 1-t^2) := by kgrow [ht]
  have lu : Near (𝓝 (beltProfile z)) (f.u t) := by
    have b : Near (𝓝 (beltProfile z)) (central f y / (1-t^2)) := by
      simpa [Near] using! w.tendsto.div (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (lt.tendsto.pow 2))
        (by norm_num)
    exact b.congr ((e.and tp).mono fun a => by
      unfold central Current.v; rw [a.1, mul_div_cancel_left₀ _ a.2.ne'])
  refine Ev.and ?_ (lu.mem (ge_mem_nhds (profile_bound z)))
  have v : Ev (∀ x ∈ Ioo 0 y, belt*(√belt/2) ≤ deriv (central f) x) := by
    rw [ev_forall]; intro x; rw [ev_imp]; intro hx
    exact h.central_slope (by kgrow [hy, hx.mono And.left, hx.mono And.right])
  filter_upwards [y0, t0, e, tp, v, h.odd_v, h.rates.v.smooth,
    show Ev (d ≤ √belt/2) by kgrow []] with i y0 t0 e tp v o s d0
  have z0 : central f 0 = 0 := by simp [central, o.map_zero]
  have q := rise (Pairing.smooth_scaled s _) z0 y0 v
  change _ ≤ central f y at q
  rw [mul_right_comm, e, central, e, Current.v] at q
  apply le_of_mul_le_mul_right _ tp
  rw [mul_comm (f.u t)]
  apply le_trans _ q
  exact (mul_le_of_le_one_right (mul_nonneg d_pos.le t0) (by nlinarith)).trans
    ((mul_le_mul_of_nonneg_right d0 t0).trans_eq (mul_comm _ _))

lemma north_u (t : Hy ℝ) (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    Ev (d*t ≤ f.u t ∧ f.u t ≤ allowance) := by
  by_cases o : belt ≺ t
  · obtain ⟨z, hz, l⟩ := isCompact_Icc.exists_near ht
    obtain ⟨a, b⟩ := exterior_limit z hz
    have e : Ev (f.u t ∈ Icc 1 allowance) :=
      (h.outside t z ht o l).mem (Icc_mem_nhds a b)
    have t1 := ht.mono And.right
    exact Ev.and (by kgrow [e.mono And.left, t1]) (e.mono And.right)
  · exact h.core_u (ht.mono And.left) (by kgrow [o])

end Known

section
variable [Moment]

/-! The safety parameter δ, used to saturate an angular stretching
factor at low meridional speed (`satRate`). Detectable v makes the
factor δ²/(v²+δ²) tiny, so the rate estimate is automatic. Very small
v means we're near an equilibrium, where we have appropriate estimates
on v': small at equator (tuned), negative and bounded at pole.
-/
def dotSize : ℝ := d^(c 92 : ℝ)
def horizon : ℝ := d^(-1/10 : ℝ)

end

section
variable [Block] {f : Hy Current} (h : Known f)
include h

private lemma pole_d : Ev (deriv f.v 1 = -2*f.u 1) := by
  filter_upwards [h.rates.u.smooth] with i s
  unfold Current.v
  rw [((((hasDerivAt_id' (1:ℝ)).fun_pow 2).const_sub 1).fun_mul
    (s.differentiable (by simp) 1).hasDerivAt).deriv]
  simp

attribute [local price_def] dotSize horizon

private lemma north_sat {t : Hy ℝ} (ht : Ev (t ∈ Icc (0:ℝ) 1)) :
    Ev (-(3*allowance) ≤ satRate f.v dotSize t ∧
      satRate f.v dotSize t ≤ d^(1/5:ℝ)) := by
  have t0 := ht.mono And.left
  have t1 := ht.mono And.right
  have tx : Ev (t ∈ strip) := ht.mono fun a =>
    ⟨(by norm_num : (-1:ℝ) ≤ 0).trans a.1, a.2⟩
  have shrink : Ev (-(3*allowance) ≤ deriv f.v t ∧ deriv f.v t ≤ d^(1/5:ℝ)) → _ :=
    fun e => show Ev (-(3*allowance) ≤ satRate f.v dotSize t ∧
        satRate f.v dotSize t ≤ d^(1/5:ℝ)) from by
      unfold satRate
      kgrow [e, allowance_gt]
  by_cases a : t ≲ d^(c 90 : ℝ)
  · apply shrink
    have p := h.rates.v.diff.chord_bound (y:=0) tx (.of_forall (by
      intro; norm_num [strip]))
    kgrow [a, p, h.slope, allowance_gt]
  by_cases b : (1-t) ≲ d^(c 90 : ℝ)
  · apply shrink
    have p := h.rates.v.diff.chord_bound (x:=1) (.of_forall (by intro; norm_num [strip])) tx
    have u := h.north_u 1 (.of_forall (by intro; norm_num))
    have diff : Ev (|deriv f.v 1 - deriv f.v t| ≤ d^(1/5:ℝ)) := by kgrow [b, p]
    filter_upwards [diff, pole_d h, u, show Ev (d^(1/5:ℝ) ≤ allowance) by kgrow [allowance_gt]]
      with i diff eq u le
    obtain ⟨lo, hi⟩ := abs_le.mp diff
    constructor <;> linarith only [eq, lo, hi, u.1, u.2, d_pos, le]
  have low : Ev (d^(c 91 : ℝ) ≤ f.v t) := by
    have e : Ev (1-t ≤ 1-t^2) := by
      filter_upwards [t0, t1]; intros; nlinarith
    unfold Current.v
    kgrow [a, b, t0, t1, h.north_u t ht, e]
  unfold satRate
  kgrow [low, h.rates.v.diff.val t (tx.mono fun a => abs_le.mpr a), allowance_gt]

end

section
variable [Moment]

def cost (n : ℕ) : ℝ := d ^ (-((n:ℝ)+1) * c 94)

/-- Estimates we transfer through the diagonal, besides clearance
itself. Also used for the hypotheses of the threshold lemma. -/
structure Guard (n : ℕ) (f : Current) : Prop
    extends Control n (cost n) horizon dotSize f.v f.r where
  energy (t) : t ∈ strip → 1.002 ≤ f.r t ∧ f.r t ≤ allowance
  size (t) : t ∈ strip → |f.u t| ≤ allowance
  dir (t) : t ∈ strip → 0 ≤ t * f.u t
  damping (t) : t ∈ strip → -(3*allowance) ≤ satRate f.v dotSize t ∧
    satRate f.v dotSize t ≤ d^(1/5:ℝ)
  bu (t) : t ∈ strip → jnorm n f.u t ≤ cost n
  bs (t) : t ∈ strip → jnorm n f.spin t ≤ cost n

end

section
variable [Block] {f : Hy Current}

omit [Book] in
private lemma tariff_budget {g : Hy (ℝ → ℝ)} (h : Tariff (c 86) (-(c 87 : ℝ)) g)
    (n : ℕ) :
    Ev (∀ t ∈ strip, jnorm n g t ≤ cost n) := by
  rw [ev_forall]; intro t; rw [ev_imp]; intro ht
  have a (i : Fin (n+1)) : Ev (‖iteratedFDeriv ℝ i.val g t‖ ≤ cost n) := by
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, cost]
    kgrow [Nat.le_of_lt_succ i.isLt, (h.iter i.val).val t (ht.mono fun e => abs_le.mpr e)]
  exact (Filter.eventually_all.mpr a).mono (fun _ w => jnorm_le_iff.mpr
    (fun i hi => w ⟨i, Nat.lt_succ_of_le hi⟩))

attribute [local price_def] cost horizon dotSize

lemma Known.guard (h : Known f) (n : ℕ) : Ev (Guard n f) := by
  have a : Ev (∀ t ∈ Icc (0:ℝ) 1, d*t ≤ f.u t ∧ f.u t ≤ allowance) := by
    rw [ev_forall]; intro t; rw [ev_imp]; exact h.north_u t
  have b : Ev (∀ t ∈ Icc (0:ℝ) 1, -(3*allowance) ≤ satRate f.v dotSize t ∧
      satRate f.v dotSize t ≤ d^(1/5:ℝ)) := by
    rw [ev_forall]; intro t; rw [ev_imp]; exact north_sat h
  have c0 : Ev (1 ≤ horizon ∧ horizon ≤ cost n ∧ 0 < dotSize ∧ dotSize ≤ cost n ∧
      dotSize⁻¹ ≤ cost n ∧ d^(1/5:ℝ) ≤ 1/horizon) := by kgrow []
  filter_upwards [a, b, c0, h.odd_u, h.odd_v, h.energy, h.rates.v.smooth, h.rates.r.smooth, h.even_r,
    tariff_budget (h.rates.r.mono (by zprice [])) n,
    tariff_budget (h.rates.v.mono (by zprice [])) n,
    tariff_budget (h.rates.u.mono (by zprice [])) n,
    tariff_budget (h.rates.spin.mono (by zprice [])) n]
    with i a b c0 ou ov e sv sr er br bv bu bs
  obtain ⟨tau, tle, dp, dle, di, l⟩ := c0
  have dam (t : ℝ) (ht : t ∈ strip) : -(3*allowance) ≤ satRate f.v dotSize t ∧
      satRate f.v dotSize t ≤ d^(1/5:ℝ) := by
    rcases le_total 0 t with p|p
    · exact b _ ⟨p, ht.2⟩
    simpa only [satRate, even_deriv ov t, ov t, neg_sq] using
      b (-t) ⟨neg_nonneg.mpr p, neg_le.mpr ht.1⟩
  have u0 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ f.u t :=
    (mul_nonneg d_pos.le ht.1).trans (a t ht).1
  have ax : Axial f.v := by
    refine ⟨sv, ov, by simp [Current.v], fun t ht => mul_nonneg ?_ (u0 t ht)⟩
    nlinarith only [ht.1, ht.2]
  have both (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |f.u t| ≤ allowance ∧ 0 ≤ t * f.u t :=
    ⟨(abs_of_nonneg (u0 t ht)).trans_le (a t ht).2, mul_nonneg ht.1 (u0 t ht)⟩
  have all (t : ℝ) (ht : t ∈ strip) : |f.u t| ≤ allowance ∧ 0 ≤ t * f.u t := by
    rcases le_total 0 t with p|p
    · exact both t ⟨p, ht.2⟩
    simpa [ou t] using both (-t) ⟨neg_nonneg.mpr p, neg_le.mpr ht.1⟩
  exact ⟨⟨⟨ax, tau, dp, fun t ht => (dam t ht).2.trans l⟩, tle, dle, di, sr, er, bv, br⟩,
    e, fun t ht => (all t ht).1, fun t ht => (all t ht).2, dam, bu, bs⟩

lemma Known.base (h : Known f) : Ev (f.Base) := by
  let L : Hy ℝ := d ^ (-(c 145 : ℝ))
  have size : Ev (∀ t, |t| ≤ 1 → |f.r t| + |f.u t| + |f.spin t| ≤ L) := by
    rw [ev_forall]; intro t; rw [ev_imp]; intro ht; unfold L
    kgrow [h.rates.r.val t ht, h.rates.u.val t ht, h.rates.spin.val t ht]
  have slope : Ev (∀ t, |t| ≤ 1 →
      |deriv f.r t| + |deriv f.u t| + |deriv f.spin t| ≤ L) := by
    rw [ev_forall]; intro t; rw [ev_imp]; intro ht; unfold L
    kgrow [h.rates.r.diff.val t ht, h.rates.u.diff.val t ht, h.rates.spin.diff.val t ht]
  filter_upwards [h.rates.r.smooth, h.rates.u.smooth, h.rates.spin.smooth, h.even_r, h.odd_u,
    h.even_spin, h.energy, size, slope] with i a b c p q r e s t
    using ⟨a, b, c, p, q, r, fun z hz => (e z (abs_le.mp hz)).1, s, t⟩

omit [Book] in
private lemma drift_iter [UIdx] (k : Current) (j : ℕ) (y : ℝ) :
    iteratedDeriv j (Detect.drift k) y = -iteratedDeriv j (central k) y :=
  iteratedDeriv_neg ..

lemma Pairing.beltLaw [Rudder] (h : Pairing f Rudder.now) : BeltLaw where
  slope y z l := by
    have hy : y ≲ 1 := by kgrow [sep.mp l]
    filter_upwards [h.actual.central_slope hy] with i a
    have p := drift_iter Rudder.now 1 y
    simp only [iteratedDeriv_one] at p
    exact p.trans_le (neg_nonpos.mpr
      ((mul_nonneg belt_pos.le (by positivity)).trans a))
  ideal := by
    refine ⟨fun i => -(book.kick i / target), Detect.drift f, Detect.fade f, ?_, ?_⟩
    · simpa using coeff_pos.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_, h.ideal.damp, ?_⟩
    · exact h.ideal.rates.v.smooth.mono fun s => (Pairing.smooth_scaled s _).neg
    · exact h.ideal.rates.r.smooth.mono fun s =>
        contDiff_const.mul (Pairing.smooth_scaled s _)
    · exact h.ideal.odd_v.mono fun o t => by simp [Detect.drift, o _]
    · exact h.ideal.even_r.mono fun e t => by simp [Detect.fade, e _]
    · have e : (fun y => ∑ i, -(book.kick i / target) * erf (y / book.width i)) =
          -beltProfile := by ext; simp [beltProfile]
      intro j y z l
      rw [e, iteratedDeriv_neg]
      simp_rw [drift_iter]
      exact (h.ideal.core_all j y z l).tendsto.neg
    · intro y z l
      have hy : y ≲[thin] stepR 0 := by kgrow [sep.mp l]
      have vel (j : ℕ) (hj : j ≤ 3) :
          Ev (|iteratedDeriv j (Detect.drift f) y -
            iteratedDeriv j (Detect.drift Rudder.now) y| ≤ d ^ (c 75 : ℝ)) := by
        simp_rw [drift_iter, neg_sub_neg]
        kgrow [h.close_core hy j hj]
      refine Ev.and (by simpa using vel 0 (by decide))
        (Ev.and (by simpa using vel 1 (by decide)) ?_)
      simp only [Detect.fade, neg_mul, neg_sub_neg, ← mul_sub]
      kgrow [h.close_r (core_mem hy)]

end

end Astro

end

/-! ## Putting it together -/

public section

open scoped DesignGate
open Ultra ZoomCalc Wave Wave.Mem Wave.WStable Set Filter Astro

variable [Request]

/-- Two design requests. One to ensure space in growth estimates
for ordinary numerical constants; the other to fix a threshold for
the steering argument.

Specifically, we will use `threshold` with x = d^(Vv/10000).
We need an integer m such that the steering amplitude T will be ≥ x^m.
Since the steering exponent is about Vv times slot 11, we can take m to
be a fixed multiple of slot 11. Then the threshold index n depends
just on that slot, too. Thus we can arrange n dwarfed by Vv, and
`x ≤ L^(-n)` where L dominates derivative costs even through order n.
-/
class AstroSize [Design] [Book] : Prop where
  large : 100 * allowance ≤ c 160
  avoid : ∃ n : ℕ, 1 ≤ n ∧ n ≤ c 80 ∧ Threshold (20000 * c 11) n

@[design_gate] theorem size_gate [Book] : DesignGate AstroSize := by
  let b (j : ℕ) : ℝ := let p := Book.plan j
    20 + 4*p.pole/target + ∑ i, |p.kick i / target|
  have g := DesignGate.gap (p:=9) (q:=160) (by decide) (by decide) (by decide)
    (fun j => ⌈100 * b j⌉₊)
  have h := DesignGate.gap (p:=11) (q:=80) (by decide) (by decide) (by decide)
    (fun j => (threshold (20000 * j)).choose)
  refine (g.and h).mono ?_
  rintro _ ⟨big, gap⟩
  let t := threshold (20000 * c 11)
  exact ⟨(Nat.le_ceil (100*b (c 9))).trans (Nat.cast_le.mpr big),
    t.choose, t.choose_spec.1, gap, t.choose_spec.2⟩

variable [Design] [Book]

class Clearance [Scene] [Rudder] : Prop where
  guard (j : ℕ) : Ev (Guard j Rudder.now)
  clear : Ev (Clear horizon (d ^ (c 145 : ℝ)) Rudder.now.v Rudder.now.r)

section
open scoped DiagGate
variable [Blocks] [∀ [Track], Rudder]

attribute [local instance] Rudder.diag

@[diag_gate] theorem clearance_diag [∀ [Track], Clearance] : DiagGate Clearance :=
  ((DiagGate.all (fun j => DiagGate.transfer (Clearance.guard j))).and
    (DiagGate.transfer Clearance.clear)).mono fun p => ⟨p.1, p.2⟩

omit [Book] in
@[diag_gate] theorem rudderOK_diag [∀ [Track], RudderOK] : DiagGate RudderOK :=
  (DiagGate.transfer RudderOK.base).mono fun p => ⟨p⟩

end

variable [Block] [Loom]

namespace Astro
@[expose] def signal : K := (K.real normalizer)⁻¹ * Stencil.amp
def T : Hy ℝ := rep signal
@[expose] def resolution : Hy ℝ := d^(Vv / 10000)
@[expose] def tolerance : Hy ℝ := T*resolution^32
end Astro

variable [Prime]

/-- Our stencil works: its coefficients in K are obtained by
reading raw coefficients which are themselves good in the sense of
the threshold lemma. Also record the degree and ideal velocity used.
-/
class StencilTheory [Stencil] : Prop where
  works : ∃ (n : Hy ℕ) (f : Hy Current) (b : Hy (Fin 7 → ℝ)) (k : ℕ),
    Wide n (c 85) ∧
    ((fun [UIdx] => ((n+3:ℕ):ℝ)) ≲[thin] stepR (-(c 86 : ℝ))) ∧
    Scalarizes (n+3) ideal f ∧ Center f ∧ Reads Stencil.b b ∧
    Ev (Robust k (Astro.cost k) horizon dotSize T tolerance f.v f.r b)

attribute [local price_def] resolution tolerance Astro.cost

omit [Prime] in
private lemma read_signal : Reads signal T := Reads.rep _

omit [Prime] in
private lemma value : ExactPrice (Bb + Ar + Jj) signal := by
  unfold signal Stencil.amp
  zprice [Loom.N_price, normalizer_pos]

omit [Prime] in
private lemma signal_pos : 0 < signal := by
  unfold signal Stencil.amp
  kgrow [normalizer_pos, Loom.N_pos]

omit [Prime] in
private lemma rangeT :
    Ev (resolution^(20000*c 11) ≤ T ∧ T ≤ resolution^32) := by
  kgrow [read_signal.exactPrice_iff.mp value, read_signal.ev_pos signal_pos]

omit [Prime] in
private lemma tolerance_big :
    stepR (Bb + 0.03*Vv) ≺[thin] tolerance ∧ Ev (d^(c 145 : ℝ) ≤ tolerance) := by
  kgrow [read_signal.exactPrice_iff.mp value, read_signal.ev_pos signal_pos]

section
variable [ElemTheory] [FourierTheory] [IntegrationTheory]

variable [TransferTheory] [Through] [Preset] [PrimeOK] [BeltTheory] [AstroSize]

private lemma build_shape : ∃ _s : Stencil, StencilTheory := by
  have az : Azimuthal (c 85) ideal :=
    { ideal_azimuthal with
      reg := ideal_azimuthal.reg.weaken (by zprice [])
      nonneg := by zprice [] }
  obtain ⟨n, wn, d⟩ := degree_choice (p:=c 85) (q:=c 86) (by zprice []) (by zprice [])
  obtain ⟨f, s⟩ := az.scalarizes wn
  have g := center s PrimeOK.tuned d
  obtain ⟨k, pos, le, w⟩ := AstroSize.avoid
  have pick : Ev (∃ c, ‖c‖ ≤ 1 ∧ Robust k (Astro.cost k) horizon dotSize T tolerance f.v f.r c) := by
    have ranges : Ev (k ≤ Astro.cost k ∧ 0 < resolution ∧ resolution ≤ (Astro.cost k ^ k)⁻¹) := by
      kgrow [le, pos]
    filter_upwards [ranges, rangeT, g.toKnown.guard k] with i a b h
    exact w _ _ _ _ _ _ _ a.1 a.2.1 a.2.2 b.1 b.2 h.toControl
  obtain ⟨c, t⟩ := ev_exists.mp pick
  obtain ⟨cb, r⟩ := ev_and.mp t
  have realize (i) : ∃ v : K, |v| ≤ 1 ∧ Reads v (c i) := by
    have lo : Ev (|c i| ≤ 1) := cb.mono fun h => (norm_le_pi_norm c i).trans h
    obtain ⟨v, u⟩ := bounded_value lo
    exact ⟨v, u.abs.le .one lo, u⟩
  choose b ub rb using realize
  let s₀ : Stencil := ⟨b, ub⟩
  exact ⟨s₀, ⟨⟨n, f, c, k, wn, d, s, g, rb, r⟩⟩⟩

@[instance_reducible] def makeStencil : Stencil := build_shape.choose

theorem stencil_OK : @StencilTheory _ _ _ _ _ _ makeStencil := build_shape.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.makeStencil SmoothBranching.ADS.WGeo.stencil_OK

end

omit [Prime] in
private lemma fits {x : Hy ℝ} {y : K} (r : Reads y x) (p : Price (Bb+0.03*Vv) y) :
    Ev (|x| ≤ tolerance) := by
  have a := r.price_iff.mp p
  have w := tolerance_big
  kgrow [a, w]

variable [Stencil] [Loft] [Vapor] [Cleared]

local notation "G" => breeze Cleared.x.boat
local notation "F" => afWind Prime.stem.X
local notation "fine" => Bb + 0.03*Vv

omit [Stencil] in
private lemma diff_norm : normalized G - ideal = normalized (G-F) := by
  ext
  simp [ideal, normalized, mul_sub]

open scoped Matrix
variable [MicroFine]

private lemma residual :
    ∃ k : K, ∀ x : KS2, let z := x.val 2; let v := (normalized G - ideal) x
      Price fine (v ⬝ᵥ x.val - signal * Stencil.poly z - k) ∧
      Price fine (v 2 - (v ⬝ᵥ x.val)*z) := by
  obtain ⟨k, _, m⟩ := MicroFine.micro
  refine ⟨signal*k, fun x => ?_⟩
  rw [diff_norm]
  simp only [normalized, Pi.sub_apply, smul_dotProduct, smul_eq_mul, signal]
  have p : Price 0 ((K.real normalizer)⁻¹) := by zprice [normalizer_pos]
  obtain ⟨a, b⟩ := m x
  have u := p.mul a
  have v := p.mul b
  rw [zero_add] at u v
  constructor
  · convert u using 1; ring
  · rw [Pi.smul_apply, smul_eq_mul]
    convert v using 1; ring

private lemma clear_of_robust {n : Hy ℕ} {f g : Hy Current} {b : Hy (Fin 7 → ℝ)} {j : ℕ}
    (sf : Scalarizes n ideal f) (sg : Scalarizes n (normalized G) g)
    (rb : Reads Stencil.b b) (known : Known g)
    (r : Ev (Robust j (Astro.cost j) horizon dotSize T tolerance f.v f.r b)) :
    Ev (Clear horizon (d^(c 145 : ℝ)) g.v g.r) := by
  obtain ⟨k, p⟩ := residual
  have e : Ev (∀ t ∈ strip,
      |g.r t - (f.r t + T * shape b t) - rep k| ≤ tolerance ∧
      |g.v t - f.v t| ≤ tolerance) := by
    rw [ev_forall]
    intro t; rw [ev_imp]; intro ht
    have ht' := ht.mono (fun a => abs_le.mpr a)
    obtain ⟨z, rz⟩ := bounded_value ht'
    have py : Reads (Stencil.poly z) (shape b t) :=
      Reads.sum (fun i _ => (rb i).mul (rz.pow _))
    obtain ⟨er, ev, _⟩ := (sg.sub sf).fields rz ht'
    simp only [minus_v] at ev
    obtain ⟨a, w⟩ := p (north z)
    rw [north_z (rz.abs.le .one ht')] at a w
    refine Ev.and (fits ?_ a) (fits ev w)
    simp_rw [← sub_sub]
    exact (er.sub (read_signal.mul py)).sub (.rep k)
  filter_upwards [r, e, known.guard j, tolerance_big.2] with i r e a l
  have c0 := r _ _ a.toControl (fun t ht => (e t ht).2) ⟨_, fun t ht => (e t ht).1⟩
  have mono : ∀ {F₀ m z}, Ahead tolerance F₀ m z → Ahead (d^(c 145 : ℝ)) F₀ m z := by
    rintro _ _ _ ⟨k, h, g⟩; exact ⟨k, h, l.trans_lt g⟩
  exact ⟨fun s hs z hz => mono (c0.strip s hs z hz),
    fun s hs z hz => mono (c0.pole s hs z hz)⟩

variable [StencilTheory] [BeltTheory]
variable [ElemTheory] [FourierTheory] [IntegrationTheory]

private lemma build_rudder :
    ∃ _s : Rudder, RudderOK ∧ Clearance ∧ NeedleRead ∧ BeltLaw := by
  obtain ⟨n, f, b, k, wn, dg, sf, cf, rb, r⟩ := StencilTheory.works
  have az : Azimuthal (c 85) (normalized G) :=
    Azimuthal.normalized ⟨by zprice [], MicroFine.width, MicroFine.odd, MicroFine.spin⟩
  obtain ⟨g, sg⟩ := az.scalarizes wn
  have p : Price (c 101) (normalized G - ideal) := by
    rw [diff_norm]
    exact (normalized_price MicroFine.rough).mono (by zprice [])
  have pair := pairing sf sg dg cf (by zprice [p, ideal_price]) p
  have h := pair.actual
  let s₀ : Rudder := ⟨g⟩
  refine ⟨s₀, ⟨h.base⟩, ⟨h.guard, clear_of_robust sf sg rb h r⟩, ⟨?_⟩, pair.beltLaw⟩
  intro x hx y yr
  have r := (Reads.real normalizer).smul (sg.read x hx y yr)
  rw [normalized, smul_smul, mul_inv_cancel₀, one_smul] at r
  · exact r
  · zprice [normalizer_pos]

@[instance_reducible] def makeRudder : Rudder := build_rudder.choose

theorem makeRudder_ok : @RudderOK _ _ _ makeRudder := build_rudder.choose_spec.1
theorem makeRudder_clear : @Clearance _ _ _ _ makeRudder := build_rudder.choose_spec.2.1
theorem makeRudder_read : @NeedleRead _ _ _ _ _ _ _ _ makeRudder := build_rudder.choose_spec.2.2.1
theorem makeRudder_belt : @BeltLaw _ _ _ _ makeRudder := build_rudder.choose_spec.2.2.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.WGeo.makeRudder
  SmoothBranching.ADS.WGeo.makeRudder_ok SmoothBranching.ADS.WGeo.makeRudder_clear
  SmoothBranching.ADS.WGeo.makeRudder_read SmoothBranching.ADS.WGeo.makeRudder_belt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
