module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon.ScalarGreen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoScalarAPI

/-!
# Smoothness through each hemisphere

We construct the output of the integrated propagator of
`Green`, smooth through each closed hemisphere. Nothing is
assumed regarding matching of the inputs at the equator. We get
matching values and first derivatives of the outputs.

The induction is on powers of a defining function z for the
equator. We subtract a formal solution to raise the power; for the
part thus solved a Green identity computes the kernel. The remaining
piece is solved after joining on the full sphere in high but finite
regularity. Uniqueness by tests makes this work in all orders.

We pay attention to estimates, via bounded families of functions.
Our constructions give a derivative cost linear with slope 3; no
optimization intended.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff Real ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Bounded families -/

variable {ι : Type} {n m k : ℕ} {a b v : Score} {A B V : ι → Score}

def NiceScore (n) (B : ι → Score) := ∀ i, Nice ESU n (fun j => B j i) univ

def Mist (n) (B : ι → Score) := ∀ i, NiceN ESU n (fun j => B j i) univ

namespace NiceScore

lemma tone (h : NiceScore n B) (j) : Tone (B j) := fun i x => (h i).cmAt j x trivial

lemma fixed (hb : Tone b) : NiceScore n (fun _ : ι => b) :=
  fun i => (hb i).jetBound nat_le_infty

lemma mono (h : NiceScore n B) (he : m ≤ n) : NiceScore m B :=
  fun i => (h i).of_le he

lemma mist (h : NiceScore n B) : Mist n B := fun i => (h i).niceN

lemma add (ha : NiceScore n A) (hb : NiceScore n B) : NiceScore n (fun j => A j + B j) :=
  fun i => (ha i).add (hb i)

lemma neg (hb : NiceScore n B) : NiceScore n (fun j => -B j) :=
  fun i => (hb i).neg

lemma sub (ha : NiceScore n A) (hb : NiceScore n B) : NiceScore n (fun j => A j - B j) :=
  fun i => (ha i).sub (hb i)

lemma mul (ha : NiceScore n A) (hb : NiceScore n B) : NiceScore n (fun j => A j * B j) :=
  fun i => (ha i).mul (hb i)

lemma smul (hb : NiceScore n B) (c : ℂ) : NiceScore n (fun j => c • B j) :=
  fun i => (JetBound.const nat_le_infty c).mul (hb i)

lemma deriv (hb : NiceScore (n+1) B) (μ) : NiceScore n (fun j => D μ (B j)) :=
  fun i => (hb i).Ederiv μ

lemma cov (hb : NiceScore (n+1) B) : NiceScore n (fun j => d (B j)) :=
  (hb.deriv _).add ((hb.mono (Nat.le_succ _)).smul _)

lemma delay (hb : NiceScore n B) (τ) : NiceScore n (fun j => delta τ (B j)) := by
  have ht : NiceScore n (fun j => tail (B j) τ) := by
    cases τ
    · exact fun i => (hb (!i)).neg
    · exact hb
  exact (hb.sub (fun i => (ht i).comp_cd (ESU.cd_shift _) (mapsTo_univ ..))).smul _

end NiceScore

lemma Mist.cm (h : Mist n B) (j i) : Cm ESU n (B j i) :=
  fun x => (h i).cmAt j x trivial

lemma Mist.add (ha : Mist n A) (hb : Mist n B) : Mist n (fun j => A j + B j) :=
  fun i => (ha i).add (hb i)

/-! ## Score calculus -/

def Once (b : Score) := ∀ i, Cm ESU 1 (b i)

lemma Tone.once (hb : Tone b) : Once b := fun i => (hb i).of_le (by simp)

lemma Mist.once (h : Mist n B) (hn : 1 ≤ n) (j) : Once (B j) :=
  fun i => (h.cm j i).of_le (by exact_mod_cast hn)

lemma Match.add (ha : Match a) (hb : Match b) : Match (a+b) :=
  fun x hx => congrArg₂ (· + ·) (ha x hx) (hb x hx)

lemma Sewing.add (hs : Sewing a) (ht : Sewing b) (ha : Once a) (hb : Once b) : Sewing (a+b) := by
  refine ⟨hs.val.add ht.val, fun μ => ?_⟩
  have e : D μ (a+b) = D μ a + D μ b :=
    funext (fun i => funext (fun x => frD_add _ (ha i x) (hb i x) μ))
  rw [e]; exact (hs.der μ).add (ht.der μ)

lemma Tone.delay (hb : Tone b) (τ) : Tone (delta τ b) :=
  ((NiceScore.fixed (n := 0) hb).delay τ).tone ()

lemma Tone.mul (ha : Tone a) (hb : Tone b) : Tone (a*b) :=
  fun i => (ha i).mul (hb i)

lemma D_mul (ha : Tone a) (hb : Tone b) (μ) : D μ (a*b) = D μ a * b + a * D μ b :=
  funext (fun i => funext (fun x => frD_mul _ (ha.once i x) (hb.once i x) μ))

/-! ## Raising the order of vanishing -/

def z : Score := fun _ x => ESU.z x

lemma tone_z : Tone z := fun _ => ESU.cm_z.postcomp Complex.ofRealCLM.contDiff

lemma tone_z_pow (k : ℕ) : Tone (z^k) := fun i => (tone_z i).pow _

lemma D_pow (k : ℕ) (μ) : D μ (z^(k+1)) = (k+1 : Score) * z^k * D μ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, D_mul (tone_z_pow _) tone_z, ih]
    push_cast
    ring

lemma delta_z_pow (k : ℕ) (τ b) : delta τ (z^k*b) = z^k * delta τ b := by
  have h : tail (z^k*b) τ = z^k * tail b τ := by
    cases τ
    · rw [tail, tail, mul_neg]; rfl
    · rfl
  rw [delta, delta, h, mul_smul_comm, mul_sub]
  rfl

lemma D_z (μ i x) : D μ z i x = (vecT 0 (-S3.xyz x.2) μ : ℝ) := by
  rw [← Ederiv_z]
  exact frD_clm _ (ESU.cm_z x) Complex.ofRealCLM μ

lemma grad_sq : ∑ i : Fin 3, D i.succ z ^ 2 = 1 - z^2 := by
  funext j x
  simp only [Finset.sum_apply, Pi.pow_apply, Pi.sub_apply, Pi.one_apply, D_z,
    vecT_succ, Pi.neg_apply, Complex.ofReal_neg, neg_sq]
  change _ = 1 - (S3.z x.2 : ℂ)^2
  norm_cast
  simp only [sq]
  rw [← dotProduct, ← rad_sq]
  exact eq_sub_of_add_eq (by simpa only [sq] using S3.sq_xyz_add_sq_z x.2)

lemma d_pow (hb : Tone b) (k : ℕ) : d (z^(k+1)*b) = z^(k+1)*d b := by
  have h : D 0 z = 0 := by funext; simp [D_z]
  rw [d, d, D_mul (tone_z_pow _) hb, D_pow, h, mul_zero, zero_mul, zero_add, mul_add,
    mul_smul_comm]

def p (k : ℕ) (b : Score) (μ) :=
  (k+1 : Score) * D μ z * b + z * D μ b

lemma D_pow_mul (hb : Tone b) (k : ℕ) (μ) :
    D μ (z^(k+1)*b) = z^k * p k b μ := by
  rw [D_mul (tone_z_pow _) hb, D_pow, p]
  ring

lemma match_high (k : ℕ) (b : Score) : Match (z^(k+1)*b) := by
  intro x hx
  simp [z, ESU.z_opposite, hx]

lemma sewing_high (hb : Tone b) (k) : Sewing (z^(k+2)*b) :=
  ⟨match_high _ _, fun μ => by rw [D_pow_mul hb]; exact match_high _ _⟩

lemma tone_coeff (k : ℕ) : Tone (k+1 : Score) :=
  fun i => by
    have e : (k+1 : Score) i = (fun _ => (k:ℂ)+1) := by funext; simp
    rw [e]; exact cm_const

lemma nice_p (hb : NiceScore (n+1) B) (k μ) : NiceScore n (fun j => p k (B j) μ) :=
  (((NiceScore.fixed (tone_coeff k)).mul (.fixed (tone_z.D μ))).mul
    (hb.mono (Nat.le_succ _))).add ((.fixed tone_z : NiceScore _ _).mul (hb.deriv _))

def fac (k : ℕ) := (k+1 : Score) * (↑(k+1 : ℕ)+1)

def q (k : ℕ) (b : Score) (μ) :=
  (k+1 : Score) * D μ z * D μ b + D μ (p (k+1) b μ)

lemma DD_pow (hb : Tone b) (k : ℕ) (μ) :
    D μ (D μ (z^(k+2)*b)) =
      z^k * fac k * b * (D μ z)^2 + z^(k+1) * q k b μ := by
  have hp : Tone (p (k+1) b μ) :=
    (nice_p (n := 0) (.fixed hb) _ _).tone ()
  rw [D_pow_mul hb, D_pow_mul hp]
  unfold q p fac
  ring

def residue (k : ℕ) (b : Score) :=
  z * (d (d b) + b + fac k * b) - ∑ i : Fin 3, q k b i.succ

lemma expansion (hb : Tone b) (k : ℕ) :
    box (z^(k+2)*b) = z^k * -(fac k * b) + z^(k+1) * residue k b := by
  rw [box, d_pow hb, d_pow hb.d]
  simp_rw [DD_pow hb]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, grad_sq, residue]
  ring

lemma nice_residue (hb : NiceScore (n+2) B) (k) :
    NiceScore n (fun j => residue k (B j)) := by
  have hq μ : NiceScore n (fun j => q k (B j) μ) :=
    (((NiceScore.fixed (tone_coeff k)).mul (.fixed (tone_z.D μ))).mul
      ((hb.deriv μ).mono (Nat.le_succ _))).add ((nice_p hb _ μ).deriv μ)
  have ha := hb.mono (Nat.le_add_right n 2)
  refine ((NiceScore.fixed tone_z).mul ((hb.cov.cov.add ha).add
    ((NiceScore.fixed ((tone_coeff k).mul (tone_coeff _))).mul ha))).sub ?_
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact (hq _).add ((hq _).add (hq _))

def Solved (τ : Tap) (n : ℕ) (B : ι → Score) :=
  ∃ V, Mist n V ∧ ∀ j, Weak τ (B j) (V j) ∧ Sewing (V j)

lemma Solved.add {τ} (ha : Solved τ n A) (hb : Solved τ n B) (hn : 1 ≤ n) :
    Solved τ n (fun j => A j + B j) := by
  obtain ⟨U,hu,ha⟩ := ha
  obtain ⟨V,hv,hb⟩ := hb
  exact ⟨_, hu.add hv, fun j => ⟨(ha j).1.add (hb j).1,
    (ha j).2.add (hb j).2 (hu.once hn _) (hv.once hn _)⟩⟩

lemma solved_box (hb : NiceScore n B) (k τ) :
    Solved τ n (fun j => box (z^(k+2)*B j)) := by
  have hu := (NiceScore.fixed (tone_z_pow (k+2))).mul hb
  refine ⟨_, (hu.delay τ).mist, fun j =>
    ⟨weak_box _ (hu.tone _) (sewing_high (hb.tone _) k), ?_⟩⟩
  rw [delta_z_pow]
  exact sewing_high ((hb.tone _).delay _) k

/-- Subtract a formal solution vanishing together with its first
derivatives. Its image is known by the Wronskian identity; to treat the
remainder, it suffices to be able to solve at one higher power of z and
two fewer control derivatives. -/
lemma solved_step {τ} (hn : 1 ≤ n) (hm : n ≤ m)
    (ih : ∀ A : ι → Score, NiceScore m A → Solved τ n (fun j => z^(k+1)*A j))
    (hb : NiceScore (m+2) B) : Solved τ n (fun j => z^k * B j) := by
  let r : ℂ := (k+1) * (↑(k+1 : ℕ)+1)
  have hr : r ≠ 0 := by unfold r; exact_mod_cast (by positivity : (k+1)*(k+1+1) ≠ 0)
  let A j := (-r⁻¹) • B j
  have ha : NiceScore (m+2) A := hb.smul _
  have he : (fun j => z^k * B j) = (fun j =>
      box (z^(k+2)*A j) + z^(k+1) * -residue k (A j)) := by
    funext j
    have hj : -(fac k * A j) = B j := by
      funext i x
      simp only [fac, A, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.natCast_apply,
        Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      change -(r * (-r⁻¹ * _)) = _
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hr, neg_one_mul, neg_neg]
    rw [expansion (ha.tone j), hj, mul_neg, add_neg_cancel_right]
  rw [he]
  exact (solved_box (ha.mono (hm.trans (Nat.le_add_right _ _))) k τ).add
    (ih _ (nice_residue ha k).neg) hn

/-! ## High-power remainder on the full sphere -/

lemma cut_power (n : ℕ) : ContDiff ℝ n (fun x : ℝ => (max x 0)^(n+1)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (continuous_id'.max continuous_const).pow _
  | succ n ih =>
    have h x : HasDerivAt (fun y : ℝ => (max y 0)^(n+2))
        (↑(n+2 : ℕ) * (max x 0)^(n+1)) x := by
      have hl (hx : x ≤ 0) : HasDerivWithinAt (fun y => (max y 0)^(n+2))
          (↑(n+2 : ℕ) * (max x 0)^(n+1)) (Iic 0) x := by
        rw [max_eq_right hx, zero_pow (by omega), mul_zero]
        exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_mem
          (fun y hy => by simp [max_eq_right (show y ≤ 0 from hy)]) hx
      have hr (hx : 0 ≤ x) : HasDerivWithinAt (fun y => (max y 0)^(n+2))
          (↑(n+2 : ℕ) * (max x 0)^(n+1)) (Ici 0) x := by
        rw [max_eq_left hx]
        exact (hasDerivAt_pow (n+2) x).hasDerivWithinAt.congr_of_mem
          (fun y hy => by rw [max_eq_left (show 0 ≤ y from hy)]) hx
      rcases lt_trichotomy x 0 with hx|hx|hx
      · exact (hl hx.le).hasDerivAt (ge_mem_nhds hx)
      · exact ((hl hx.le).union (hr hx.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
      · exact (hr hx.le).hasDerivAt (le_mem_nhds hx)
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, funext (fun x => (h x).deriv)]
    exact ⟨fun x => (h x).differentiableAt, by simp, contDiff_const.mul ih⟩

def surround (f : Voice) : Score
  | false => f
  | true => f ∘ ESU.opposite

lemma mist_surround {f : ι → Voice} (hf : NiceN ESU n f univ) :
    Mist n (fun j => surround (f j)) := by
  intro i
  cases i
  · exact hf
  · exact hf.comp_cd ESU.cd_opposite (mapsTo_univ ..)

lemma sewing_surround (f) : Sewing (surround f) where
  val x _ := by simp [surround, ESU.opposite_opposite]
  der μ x _ := by
    change _ = Ederiv μ (fun x => f (ESU.opposite x)) _
    rw [Ederiv_opposite, ESU.opposite_opposite]
    rfl

lemma hear_surround {f : Voice} (hf : Continuous f) {φ : Test} (hφ : Continuous φ) (t) :
    hear (surround f) t φ = ∫ q, f (t,q) * φ q ∂area3 :=
  (int_double ((hf.comp (continuous_const.prodMk continuous_id')).mul hφ)).symm

def edge (n : ℕ) (f : Voice) : Voice :=
  fun x => (max (ESU.z x) 0)^(n+1) • f x

def uncut (n : ℕ) (b : Score) : Voice :=
  edge n (b false) + edge n (b true) ∘ ESU.opposite

lemma nice_uncut (hb : Mist n B) : NiceN ESU n (fun j => uncut n (B j)) univ :=
  let h i : NiceN ESU n (fun j => edge n (B j i)) univ :=
    ((ESU.cm_z.postcomp (cut_power n)).jetBound le_rfl).smul (hb i)
  (h false).add ((h true).comp_cd ESU.cd_opposite (mapsTo_univ ..))

lemma surround_uncut (n b i) :
    EqOn (surround (uncut n b) i) ((z^(n+1)*b) i) ESU.half := by
  intro x hx
  change 0 ≤ ESU.z x at hx
  cases i <;> simp [surround, uncut, edge, ESU.z_opposite, ESU.opposite_opposite,
    max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), z]

/-! ## The explicit global propagator -/

def launched (f : Voice) (x : ESU) (s : ℝ) :=
  phase s * S3.sine s (fun q => f (x.1-s,q)) x.2

def full (τ : Tap) (f : Voice) : Voice :=
  fun x => weight * ∫ s in 0..τ.L, launched f x s

lemma full_hears {f} (hf : Continuous f) (hc : Continuous (Function.uncurry (launched f)))
    (τ) (hv : Continuous (full τ f)) (t) {φ} (hφ : Cm S3 ∞ φ) :
    hear (surround (full τ f)) t φ = kernel τ (surround f) t φ := by
  let j (s : Icc 0 τ.L) q := launched f (t,q) s * φ q
  have hj : Continuous (Function.uncurry j) :=
    (hc.comp ((continuous_const.prodMk continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))).mul (hφ.continuous.comp continuous_snd)
  have hv' q : full τ f (t,q) * φ q = weight * ∫ s, j s q ∂compactVol 0 τ.L := by
    rw [full, intervalIntegral.integral_of_le τ.pos.le,
      ← integral_Icc_eq_integral_Ioc, integral_compactVol]
    unfold j; rw [integral_mul_const, mul_assoc]
  rw [hear_surround hv hφ.continuous, kernel, intervalIntegral.integral_of_le τ.pos.le,
    ← integral_Icc_eq_integral_Ioc, integral_compactVol]
  simp_rw [hv', integral_const_mul]
  rw [← integral_integral_swap (S3.ci hj)]
  congr 1
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [integrand, hear_surround hf (S3.cm_sine_fixed le_rfl hφ s).continuous]
  simp only [j, launched, mul_assoc, integral_const_mul]
  exact congrArg _ (S3.sine_adjoint (hf.comp (continuous_const.prodMk continuous_id'))
    hφ.continuous s)

section
local notation "P" => (ESU ×ᵐ line)

-- Cut: jet bounds on compact parameter integrals.

class Gate : Prop where
  polar {ι : Type} {n : ℕ} {g : ι → P → S2 → ℂ} :
    NiceN (P ×ᵐ S2) n (fun j => Function.uncurry (g j)) univ →
      NiceN P n (fun j x => ∫ u, g j x u ∂prob2) univ
  time {ι : Type} {n : ℕ} {g : ι → ESU → ℝ → ℂ} (a : ℝ) :
    NiceN P n (fun j => Function.uncurry (g j)) univ →
      NiceN ESU n (fun j x => ∫ s in 0..a, g j x s) univ

variable [Gate]

lemma nice_launched {f : ι → Voice} (hf : NiceN ESU n f univ) :
    NiceN P n (fun j => Function.uncurry (launched (f j))) univ := by
  have hs : Cm P n Prod.snd := (cd_snd reg_line).cm
  have hp : Cm P n (fun y => phase y.2) :=
    (cm_const.mul (hs.postcomp Complex.ofRealCLM.contDiff)).postcomp Complex.contDiff_exp
  let g j (y : P) u := f j (y.1.1-y.2, S3.polar (-y.2) u * y.1.2)
  have e j y : Function.uncurry (launched (f j)) y =
      phase y.2 * (Real.sin y.2 • ∫ u, g j y u ∂prob2) := rfl
  simp_rw [fun j => funext (e j)]
  refine (hp.jetBound le_rfl).mul
    (((hs.postcomp Real.contDiff_sin).jetBound le_rfl).smul (Gate.polar (g := g) ?_))
  have h : Cd (P ×ᵐ S2) P n Prod.fst := cd_fst (ESU.reg.prod reg_line)
  have hr : Cd (P ×ᵐ S2) S3 n (fun x => S3.polar (-x.1.2) x.2) :=
    fun _ => S3.cdAt_polar (h.snd.cm.neg _) (cd_snd S2.reg _)
  exact hf.comp_cd (((h.fst.fst.cm.sub h.snd.cm).cd line).prodMk
    (S3.cd_mul' hr h.fst.snd)) (mapsTo_univ ..)

lemma nice_full {f : ι → Voice} (hf : NiceN ESU n f univ) (τ) :
    NiceN ESU n (fun j => full τ (f j)) univ :=
  (JetBound.const le_rfl weight).mul (Gate.time _ (nice_launched hf))

lemma solved_surround {f : ι → Voice} (hf : NiceN ESU n f univ) (τ) :
    Solved τ n (fun j => surround (f j)) := by
  have ha := mist_surround hf
  have hv := mist_surround (nice_full hf τ)
  refine ⟨_, hv, fun j => ⟨mkWeak (fun i => (ha.cm j i).continuous)
    (fun i => (hv.cm j i).continuous) ?_, sewing_surround _⟩⟩
  have h : Cm P n (Function.uncurry (launched (f j))) :=
    fun x => (nice_launched hf).cmAt j x trivial
  exact fun t _ => full_hears (ha.cm j false).continuous h.continuous τ
    (hv.cm j false).continuous t

lemma solved_high (hb : NiceScore n B) (τ) :
    Solved τ n (fun j => z^(n+1)*B j) := by
  obtain ⟨V,hv,h⟩ := solved_surround (nice_uncut hb.mist) τ
  exact ⟨V,hv, fun j => ⟨(h j).1.congr_src
    ((tone_z_pow _).mul (hb.tone _)).aud (surround_uncut n _), (h j).2⟩⟩

lemma solved (hn : 1 ≤ n) (hb : NiceScore (3*n+2) B) (τ) : Solved τ n B := by
  have aux (l k : ℕ) (h : k+l = n+1) (A : ι → Score) (ha : NiceScore (n+2*l) A) :
      Solved τ n (fun j => z^k*A j) := by
    induction l generalizing k A with
    | zero =>
      rw [Nat.add_zero] at h
      subst k
      exact solved_high ha _
    | succ l ih => exact solved_step hn (Nat.le_add_right ..) (ih _ (by omega)) (ha.mono (by omega))
  simpa only [pow_zero, one_mul] using aux (n+1) 0 (by omega) B (hb.mono (by omega))

end

/-! ## Canonical solution -/

def trim (b : Score) : Score := fun i => halfExt (b i)

/-- The retarded scalar Green operator, followed by canonical
extension from each hemisphere. -/
def ringOut (τ : Tap) (b : Score) : Score :=
  trim (Classical.epsilon fun v => Weak τ b v)

variable {τ : Tap}

lemma Weak.accept (h : Weak τ b v) : ringOut τ b = trim v :=
  let h' := Classical.epsilon_spec (show ∃ v, Weak τ b v from ⟨_,h⟩)
  funext fun i => halfExt_congr (Weak.unique h' h i)

lemma Weak.agree (h : Weak τ b v) (i) :
    EqOn (ringOut τ b i) (v i) ESU.half := by
  rw [h.accept]
  exact fun _ hx => halfExt_half hx

lemma Ederiv_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ESU → E} (hf : Cm ESU 1 f) (hg : Cm ESU 1 g) (h : EqOn f g ESU.half) (μ) :
    EqOn (Ederiv μ f) (Ederiv μ g) ESU.half := by
  rw [← SlabLaw.closure_phys]
  refine EqOn.closure (fun x hx => ?_)
    (hf.frD (r := 0) ESU.isDFrame μ (by simp)).continuous
    (hg.frD (r := 0) ESU.isDFrame μ (by simp)).continuous
  exact frD_congr _ _ (h.eventuallyEq_of_mem
    ((ESU.cm_z (k := 0)).continuous.continuousAt (le_mem_nhds hx)))

lemma Match.congr (ha : Match a) (he : ∀ i, EqOn (b i) (a i) ESU.half) : Match b := by
  intro x hx
  have h : ESU.opposite x ∈ ESU.half := by
    change 0 ≤ ESU.z _
    rw [ESU.z_opposite, hx, neg_zero]
  rw [he _ h, ← ha _ hx]
  exact he _ hx.ge

lemma trim_smul (c : ℂ) (v) : trim (c • v) = c • trim v := by
  funext i x
  exact halfExt_map_slice (f := v i) (fun _ => LinearMap.mulLeft ℝ c)

section
variable [Gate] [HalfTheory]

lemma mist_ring (hb : NiceScore (3*n+5) B) (τ) :
    Mist n (fun j => ringOut τ (B j)) := by
  obtain ⟨V,hv,h⟩ := solved (Nat.succ_pos n) (hb.mono (by omega)) τ
  simp only [fun j => (h j).1.accept]
  exact fun i => ((((hv i).mono (subset_univ ESU.half)).halfExt nat_le_infty).of_le
    (Nat.le_succ n)).niceN

lemma tone_ring (hb : Tone b) (τ) : Tone (ringOut τ b) :=
  fun i => cm_infty.mpr fun _ => (mist_ring (.fixed hb) τ).cm () i

lemma nice_ring (hb : NiceScore (3*n+5) B) (τ) :
    NiceScore n (fun j => ringOut τ (B j)) :=
  fun i => ⟨nat_le_infty, fun j _ _ => .of_forall (tone_ring (hb.tone j) τ i),
    (mist_ring hb τ i).bdd⟩

lemma weak_ring (hb : Tone b) (τ) : Weak τ b (ringOut τ b) := by
  obtain ⟨_,_,h⟩ := solved le_rfl (NiceScore.fixed (ι := Unit) hb) τ
  exact (h ()).1.congr_recv (tone_ring hb τ).aud (h ()).1.agree

lemma sewing_ring (hb : Tone b) (τ) : Sewing (ringOut τ b) := by
  obtain ⟨V,hv,h⟩ := solved le_rfl (NiceScore.fixed (ι := Unit) hb) τ
  obtain ⟨hw,hs⟩ := h ()
  exact ⟨hs.val.congr hw.agree, fun μ => (hs.der μ).congr
    (fun i => Ederiv_congr ((tone_ring hb τ).once _) (hv.once le_rfl () i) (hw.agree i) μ)⟩

lemma equation_ring (hb : Tone b) (τ i) :
    EqOn (box (ringOut τ b) i) (delta τ b i) ESU.half :=
  (weak_ring hb τ).equation hb (tone_ring hb τ) (sewing_ring hb τ) i

lemma jet_ring (hb : Tone b) (τ μ) :
    Rel τ (D μ b) (D μ (ringOut τ b)) (jump b μ) :=
  (weak_ring hb τ).jet hb (tone_ring hb τ) (sewing_ring hb τ).val μ

lemma congr_ring (ha : Tone a) (hb : Audible b) (he : ∀ i, EqOn (a i) (b i) ESU.half) (τ) :
    ringOut τ a = ringOut τ b :=
  (weak_ring ha τ).accept.trans
    (Weak.accept ((weak_ring ha τ).congr_src hb he)).symm

lemma ring_add (ha : Tone a) (hb : Tone b) (τ) :
    ringOut τ (a+b) = ringOut τ a + ringOut τ b :=
  ((weak_ring ha τ).add (weak_ring hb τ)).accept.trans (by
    have e (u v) : trim (u + v) = trim u + trim v :=
      funext (fun _ => halfExt_linear.map_add ..)
    rw [e, ← (weak_ring ha τ).accept, ← (weak_ring hb τ).accept])

lemma ring_smul (hb : Tone b) (τ) (c : ℂ) :
    ringOut τ (c • b) = c • ringOut τ b := by
  rw [((weak_ring hb τ).smul c).accept, trim_smul, ← (weak_ring hb τ).accept]

lemma ring_shift (hb : Tone b) (τ s) :
    ringOut τ (shift s b) = shift s (ringOut τ b) := by
  have e (u) : trim (shift s u) = shift s (trim u) := rfl
  rw [((weak_ring hb τ).time_shift s).accept, e, ← (weak_ring hb τ).accept]

/-! ## Centered boundedness

By contradiction, assemble a family from counterexamples on
increasing slabs. Use boundedness on half-inputs (via canonical
extension).
-/

lemma nice_ring_half (ht : ∀ j, Tone (B j))
    (hb : ∀ i, Nice ESU (3*n+5) (fun j => B j i) ESU.half) (τ) :
    NiceScore n (fun j => ringOut τ (B j)) := by
  have hv : NiceScore (3*n+5) (fun j => trim (B j)) := fun i => (hb i).halfExt le_rfl
  have he (j) : ringOut τ (B j) = ringOut τ (trim (B j)) :=
    congr_ring (ht j) ((hv.tone j).aud) (fun _ _ hx => (halfExt_half hx).symm) _
  simp only [he]; exact nice_ring hv τ

end

private lemma nice_diagonal {f : ℕ → Voice} (hf : ∀ j, Cm ESU ∞ (f j))
    (h : ∀ (j : ℕ) x, x ∈ ESU.half → |x.1| ≤ j+1 → eNorm n (f j) x ≤ 1) :
    Nice ESU n f ESU.half := by
  refine JetBound.of_frNorm nat_le_infty ESU.isDFrame
    (fun j _ _ => .of_forall (hf j)) (fun x hx => ?_)
  obtain ⟨j,hj⟩ := exists_nat_gt |x.1|
  have hsingle (i : Fin j) : LocBound (𝓝[ESU.half] x)
      (fun (_ : Unit) => eNorm n (f i)) :=
    ((hf i).jetBound nat_le_infty).bdd_frNorm ESU.isDFrame hx
  obtain ⟨C,_,hc⟩ := LocBound.uniform hsingle
  refine ⟨max C 1, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_fst.abs.continuousAt (ge_mem_nhds hj))] with y hcy hy hyj i
  by_cases hi : i < j
  · exact le_max_of_le_left (hcy () ⟨i,hi⟩)
  · exact le_max_of_le_right (h i y hy (le_trans hyj
      (le_trans (Nat.cast_le.mpr (not_lt.mp hi)) (le_add_of_nonneg_right zero_le_one))))

lemma Tone.scale (hb : Tone b) (c : ℝ) : Tone (c • b) :=
  fun i => (cm_const (y := c)).smul (hb i)

lemma scale_norm (hb : Tone b) (c : ℝ) (n i x) :
    eNorm n ((c • b) i) x = ‖c‖ * eNorm n (b i) x :=
  ESU.isDFrame.frNorm_const_smul ((hb i).of_le nat_le_infty x) _

lemma Tone.time_shift (hb : Tone b) (s) : Tone (shift s b) :=
  fun i => (hb i).comp (ESU.cd_shift _)

lemma shift_norm (s b n i x) : eNorm n (shift s b i) x = eNorm n (b i) (ESU.shift s x) :=
  eNorm_shift ..

variable [Gate] [HalfTheory]

lemma ring_scale (hb : Tone b) (τ) (c : ℝ) :
    ringOut τ (c • b) = c • ringOut τ b :=
  ring_smul hb τ (c : ℂ)

private lemma centered (τ : Tap) (i : Bool) (n : ℕ) :
    ∃ C : ℝ, ∀ b, Tone b → ∀ q, ∃ x ∈ ESU.half, |x.1| ≤ C ∧
      eNorm n (ringOut τ b i) (0,q) ≤ C *
      (eNorm (3*n+5) (b false) x + eNorm (3*n+5) (b true) x) := by
  by_contra! bad
  have counter (j : ℕ) :
      ∃ b q, Tone b ∧ eNorm n (ringOut τ b i) (0,q) = j+1 ∧
        ∀ l x, x ∈ ESU.half → |x.1| ≤ j+1 → eNorm (3*n+5) (b l) x ≤ 1 := by
    obtain ⟨b,hb,q,h⟩ := bad (j+1)
    let w := eNorm n (ringOut τ b i) (0,q)
    have hj : (0 : ℝ) ≤ j+1 := by positivity
    have hw : 0 < w := lt_of_le_of_lt
      (mul_nonneg hj (add_nonneg frNorm_nonneg frNorm_nonneg))
      (h (0,1) (show (0:ℝ) ≤ 1 from zero_le_one) (by simpa))
    refine ⟨_, q, hb.scale ((j+1)/w), ?_, fun l x hx hx' => ?_⟩
    · rw [ring_scale hb, scale_norm (tone_ring hb τ), Real.norm_of_nonneg (div_nonneg hj hw.le)]
      exact div_mul_cancel₀ _ hw.ne'
    · rw [scale_norm hb, Real.norm_of_nonneg (div_nonneg hj hw.le), div_mul_eq_mul_div,
        div_le_one hw]
      refine le_trans ?_ (h _ hx hx').le
      apply mul_le_mul_of_nonneg_left _ hj
      cases l
      · exact le_add_of_nonneg_right frNorm_nonneg
      · exact le_add_of_nonneg_left frNorm_nonneg
  choose B q hB e h using counter
  have hn := nice_ring_half hB (fun l =>
    nice_diagonal (fun j => hB j l) (fun j => h j l)) τ i
  have hk : IsCompact (range (Prod.mk 0 : S3 → ESU)) :=
    isCompact_range (continuous_const.prodMk continuous_id')
  obtain ⟨C,hC⟩ := (hn.mono (subset_univ _)).compact_frNorm ESU.isDFrame hk
  obtain ⟨j,hj⟩ := exists_nat_gt C
  exact (hj.trans (lt_add_one _)).not_ge
    ((e j).symm.trans_le (hC _ (mem_range_self _) j))

/-- Boundedness on translated slabs. The one-point formulation is
convenient for zoom transfer. -/
lemma estimate (τ : Tap) (i : Bool) (n : ℕ) :
    ∃ C : ℝ, ∀ b, Tone b → ∀ x : ESU, ∃ y ∈ ESU.half, |y.1 - x.1| ≤ C ∧
      eNorm n (ringOut τ b i) x ≤ C *
      (eNorm (3*n+5) (b false) y + eNorm (3*n+5) (b true) y) := by
  obtain ⟨C,hC⟩ := centered τ i n
  refine ⟨C, fun b hb x => ?_⟩
  obtain ⟨y,hy,hy',e⟩ := hC _ (hb.time_shift x.1) x.2
  have he : ESU.shift x.1 (0,x.2) = x := Prod.ext (zero_add _) rfl
  rw [ring_shift hb, shift_norm, shift_norm, shift_norm, he] at e
  refine ⟨ESU.shift x.1 y, hy, ?_, e⟩
  change |y.1 + x.1 - x.1| ≤ C
  rwa [add_sub_cancel_right]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Carillon
