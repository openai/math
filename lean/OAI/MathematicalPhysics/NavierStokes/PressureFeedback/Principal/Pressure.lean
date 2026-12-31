module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Principal.Tube
import OAI.Analysis.NormEstimates.Absorption
import OAI.Analysis.AsymptoticField.Signature.Sig.Panel
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.MultiPCF
import Mathlib.Analysis.Calculus.Deriv.Mul


open OAI.Analysis.AsymptoticField.Signature OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Principal

open Analysis.AsymptoticField Set
open scoped Matrix Matrix.Norms.Elementwise FastCol Fast

set_option autoImplicit false

variable [Scale] {X ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realm X ι}

/-- Each axis restriction has exact bandwidth. Indeed if evaluating that Fourier
coefficient were a nonzero functional, the norm estimate for `R.d` would apply
also to this dual eigenvector. -/
public theorem Realm.band (i x θ a) {k} (hk : k ∈ cInt) (large : R.rate (R.lev i) < ‖k‖) :
    pcf 1 (fun t : 𝓡 => R.eval x (θ + t • axis i) a) k = 0 := by
  let F b := pcf 1 (fun t : 𝓡 => R.eval x (θ + t • axis i) b) k
  have n b := (R.regular_axis i x θ b).ni.mono (subset_univ (uIcc 0 1))
  have test : AbsorptionTest (fun r => ∀ b : R.A, ‖F b‖ ≤ r * ‖b‖) :=
    .all fun _ => (AbsorptionTest.bound _).scaleRight (norm_nonneg _)
  suffices ∀ b : R.A, ‖F b‖ ≤ 0 * ‖b‖ by simpa using this a
  have hp := R.rate_pos (R.lev i)
  refine test.absorb_zero ((div_lt_one (hp.trans large)).mpr large) ⟨1, ?_⟩ ?_
  · simp only [one_mul]
    exact fun b => norm_pcf_le one_ne_zero (n b) (fun _ _ => eval_norm_le ..) _
  intro r hr h b
  have e : F (R.d i b) = cfreq 1 k * F b :=
    pcf_deriv (n b) (n _) (fun _ _ => (R.deriv_axis ..).hasDerivWithinAt)
      (by simpa using R.periodic_axis i x θ b 0) hk
  have le := h (R.d i b)
  rw [e, norm_mul, norm_cfreq, norm_one, div_one] at le
  trop [hr, hp, large, le, R.norm_d b i]

/-! ## Pressure solve on a slot

With coefficients `M` frozen (independent of the slot angles) and an ellipticity
constant `μ` tested on the actual lattice. Handles both the div/curl homotopy
(`M = 1`) and the Gram solver.
-/

namespace Packet

variable (p : Packet R)

def lap (q : ℕ) (M : Mat R.A) : R.Op :=
  (div (p.D q)).comp ((M.mulVecLin.restrictScalars 𝓒).comp (grad (p.D q)))

theorem lap_apply (q : ℕ) (M : Mat R.A) (φ) :
    p.lap q M φ = div (p.D q) (M *ᵥ grad (p.D q) φ) := rfl

structure Elliptic (q : ℕ) (M : Mat R.A) (μ : ℝ) : Prop where
  free : R.freeM q M
  pos : 0 < μ
  test {m} (hm : p.Mode q m) :
    let d := p.freqVec q m
    let a := d ⬝ᵥ (M *ᵥ d)
    Reciprocal a ∧ ∀ x θ, ‖R.ve x θ d‖ ^ 2 ≤ μ * ‖R.eval x θ a‖

end Packet

namespace Pressure

open Realm

/-!
## Multipliers (and summing multipliers)

A class of operators that commute with detail projection, the slot derivative
and the frozen Laplacian. It contains the Fourier filters. Closed under
hyperfinite summation, for multipliers returning bounded, jointly
near-internal families of symbols.
-/

structure Multiplier (q : ℕ) (T : R.Op) : Prop where
  d (j) (hj : q ≤ R.lev j) (a) : T (R.d j a) = R.d j (T a)
  mul {c} (hc : R.free q c) (a) : T (c * a) = c * T a

namespace Multiplier

variable {p : Packet R} {q : ℕ} {T : R.Op} (g : Multiplier q T)
include g

theorem proj (a) : T (p.proj q a) = p.proj q (T a) :=
  (R.part_comm _ _ _ g.d a).symm

theorem D (h : p.Here q) (i a) : T (p.D q i a) = p.D q i (T a) :=
  h.map_D _ (fun j hj => g.d j (R.mem_slot.mp hj).ge)
    (fun hv i => g.mul ((hv.free i).mono (Nat.zero_le _))) i a

theorem lap (h : p.Here q) {M} (hM : R.freeM q M) (a) :
    T (p.lap q M a) = p.lap q M (T a) := by
  rw [p.lap_apply, map_divergence T (g.D h), vec_mulVec T (fun i j => g.mul (hM i j)),
    vec_grad T (g.D h), p.lap_apply]

theorem scale {c} (hc : R.free q c) :
    Multiplier q ((LinearMap.mulLeft 𝓒 c).comp T) where
  d j hj a := by simp [g.d j hj, R.d_mul, hc.d_eq_zero hj]
  mul hb a := by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, g.mul hb]
    exact mul_left_comm ..

end Multiplier

abbrev keys (r : 𝓡) := irange 0 (r - 1)

structure Family (r : 𝓡) (F : 𝓡 → R.A) : Prop where
  bound : ∃ B, 0 ≤ B ∧ ∀ k ∈ keys r, ∀ x θ, ‖R.eval x θ (F k)‖ ≤ B
  joint : Joint R.alg (fun k x θ => R.eval x θ (F k)) (keys r)

variable {r : 𝓡} {F : 𝓡 → R.A}

theorem Family.ni_eval (h : Family r F) (x θ) :
    NearlyInternalOn (fun k => R.eval x θ (F k)) (keys r) :=
  (h.joint (tests_const R x univ)).comp
    (NearlyInternalOn.id.prod (.const (0, θ))) (fun _ hk => ⟨hk, trivial, trivial⟩)

/-- Closure under sums: reduce to the realm's integral closure by spreading
the sum on `[0,r]` and rescaling that interval to `[0,1]`. -/
theorem Family.sums (h : Family r F) :
    ∃ a, ∀ x θ, R.eval x θ a = isum 0 (r - 1) fun k => R.eval x θ (F k) := by
  obtain ⟨B, hB, hb⟩ := h.bound
  let f t x θ := Sig.spreadISum r t (fun k => R.eval x θ (F k))
  -- At most one term is active at each instant.
  have hf t : f t ∈ R.alg ∧ ∀ x θ, ‖f t x θ‖ ≤ B := by
    rcases Sig.spreadISum_cases (Y := 𝓒) r t with he | ⟨k, hk, c, hc, he⟩
    · rw [show f t = 0 from funext fun _ => funext fun _ => he _]
      exact ⟨R.alg.zero_mem, fun _ _ => norm_zero.trans_le hB⟩
    · rw [show f t = fun x θ => c • R.eval x θ (F k) from
          funext fun _ => funext fun _ => he _]
      constructor
      · simp only [Algebra.smul_def]
        exact R.alg.smul_mem (Realm.eval_mem _) _
      · intro x θ
        exact um_smul_left hc (hb _ hk x θ)
  have hj : Joint R.alg f univ := by
    intro Y _ _ p S hp
    exact Sig.ni_spreadISum (v := fun k (v : Y × Θ ι) => R.eval (p v.1) v.2 (F k)) (h.joint hp)
  have scaled : Joint R.alg (fun t => f (t * r)) (Icc (0 : 𝓡) 1) :=
    fun hp => (hj hp).comp ((NearlyInternalOn.id.fst.mul (.const r)).prod NearlyInternalOn.id.snd)
      (fun _ hv => ⟨trivial, hv.2⟩)
  obtain ⟨a, ha⟩ := pack_intervalIntegral (fun t => f (t * r))
    (fun _ _ => (hf _).1) ⟨B, fun _ _ => (hf _).2⟩ scaled
  refine ⟨(algebraMap 𝓡 𝓒 r) • a, fun x θ => ?_⟩
  have ni : NearlyInternalOn (fun t => f t x θ) (uIcc 0 r) :=
    (hj (tests_const R x univ)).comp
      (NearlyInternalOn.id.prod ((NearlyInternalOn.const 0).prod (.const θ)))
      (fun _ _ => ⟨trivial, trivial, trivial⟩)
  rw [map_smul, ha, smul_eq_mul, ← Algebra.smul_def,
    ← Sig.intervalIntegral_spreadISum (h.ni_eval x θ)]
  simpa using (intervalIntegral_unit ni).symm

/-- Multipliers closed under sums. -/
theorem operator_sum {q : ℕ} {S : 𝓡 → R.Op} (good : ∀ k ∈ keys r, Multiplier q (S k))
    (family : ∀ a, Family r (fun k => S k a)) :
    ∃ T : R.Op, Multiplier q T ∧
      ∀ a x θ, R.eval x θ (T a) = isum 0 (r - 1) fun k => R.eval x θ (S k a) := by
  choose v e using fun a => (family a).sums
  let T : R.Op := {
    toFun := v
    map_add' a b := by
      ext x θ
      simp only [map_add, e]
      exact isum_add ((family a).ni_eval ..) ((family b).ni_eval ..)
    map_smul' z a := by
      ext x θ
      simp only [RingHom.id_apply, map_smul, e]
      exact isum_linear ((family a).ni_eval ..) (LinearMap.mulLeft 𝓡 z)
  }
  have e : ∀ a x θ, R.eval x θ (T a) = _ := e
  refine ⟨T, ⟨?_, ?_⟩, e⟩
  · intro i hi a
    ext x θ
    -- Differentiate on a longitude. The derivative family is the
    -- family for `R.d i a`; joint near-internality is already paid.
    let f a (t k : 𝓡) := R.eval x (θ + t • axis i) (S k a)
    have n a : NearlyInternalOn (fun p => f a p.1 p.2) (univ ×ˢ keys r) :=
      ((family a).joint (tests_const R x univ)).comp
        (NearlyInternalOn.id.snd.prod ((NearlyInternalOn.const 0).prod
          ((NearlyInternalOn.const θ).add (NearlyInternalOn.id.fst.smul (.const _)))))
        (fun _ h => ⟨h.2, trivial, trivial⟩)
    have d t k (hk : k ∈ keys r) : HasDerivAt (f a · k) (f (R.d i a) t k) t := by
      unfold f
      rw [(good k hk).d i hi]
      exact R.deriv_axis ..
    have hd := R.deriv_axis i x θ (T a) 0
    simp only [e a] at hd
    rw [e]
    have h := deriv_param ordConnected_univ (isNIFunctional_isum ..) (n _) (n _)
      (fun t _ k hk => (d t k hk).hasDerivWithinAt) (mem_univ (0 : 𝓡))
    simpa [f] using (hasDerivWithinAt_univ.mp h).unique hd
  · intro c hc a
    ext x θ
    rw [map_mul (R.eval x θ), e, e]
    refine Eq.trans ?_ (isum_linear ((family a).ni_eval x θ) (LinearMap.mulLeft 𝓡 _))
    exact isum_congr fun k hk => by rw [(good k hk).mul hc, map_mul]; rfl

/-! ## Slot spectrum

Analyze at any fixed slot of a realm. The filter at a mode is defined
on the whole algebra by cutting through the slot first, then projecting
in that slot. We record properties of a filter in `Projects`.

Finally we package an exact resolution of symbols through the slot by
a hyperfinite family of filters.
-/

/-- A cut followed by one-coordinate Fourier filters. -/
structure Projects (q : ℕ) (l : List ι) (m : Θ ι) (T : R.Op) : Prop extends Multiplier q T where
  through (a) : R.free (q + 1) (T a)
  bound {x a B} (ha : R.At x a B) : R.At x (T a) B
  formula (a x θ) :
    R.eval x θ (T a) = MultiPCF.project l m (fun η => R.eval x η (R.cut (q + 1) a)) θ

namespace Projects

variable {q : ℕ} {l : List ι} {m : Θ ι} {T : R.Op}

theorem cut : Projects q [] m (R.cut (q + 1)) where
  through := R.free_cut _
  bound ha := R.at_cut ha _
  d j _ := R.cut_d _ j
  mul hc := R.cut_mul (hc.mono (Nat.le_succ _))
  formula _ _ _ := by rw [MultiPCF.project_empty]

def fourier (k : 𝓡) : Kernel :=
  ⟨cchar 1 (-k), (regular_cchar _ _).ni, by simp⟩

theorem extend (h : Projects q l m T) {i} (hi : R.lev i = q) :
    ∃ S : R.Op, Projects q (i :: l) m S := by
  subst q
  obtain ⟨S, hs⟩ := send_op (fourier (m i)) h.through
  refine ⟨S, ⟨?_, ?_⟩, fun a => (hs a).free (h.through a),
    (fun ha => (hs _).bound (h.bound ha)), ?_⟩
  · intro j hj a
    apply (hs _).unique
    rw [h.d j hj]
    exact (hs a).d _
  · intro c hc a
    apply (hs _).unique
    rw [h.mul hc]
    exact (hs a).mul hc
  · intro a x θ
    rw [hs a x θ, MultiPCF.project_cons, MultiPCF.axis_apply]
    simp only [pcf, inv_one, one_smul, h.formula, smul_axis, fourier]

theorem exists_filter (m : Θ ι) (hl : ∀ i ∈ l, R.lev i = q) :
    ∃ T : R.Op, Projects q l m T := by
  induction l with
  | nil => exact ⟨_, cut⟩
  | cons _ _ ih =>
    obtain ⟨T, h⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    exact h.extend (hl _ List.mem_cons_self)

/-- The angular derivative on filtered symbols. -/
theorem eigen (h : Projects q l m T) {i} (hi : i ∈ l) (hm : m i ∈ cInt) (a) :
    R.d i (T a) = cfreq 1 (m i) • T a := by
  ext x θ
  have hrot (t : 𝓡) :
      R.eval x (θ + t • axis i) (T a) = cchar 1 (m i) t * R.eval x θ (T a) := by
    rw [smul_axis, h.formula, h.formula]
    exact MultiPCF.project_single (R.regular_eval _ _).ni
      (R.periodic _ (Realm.eval_mem _) x i) hm t hi θ
  -- Differentiate this rotation law at zero.
  have hd := R.deriv_axis i x θ (T a) 0
  simp only [hrot, zero_smul, add_zero] at hd
  simpa only [map_smul, smul_eq_mul, cchar_zero, mul_one] using
    hd.unique ((hasDerivAt_cchar ..).mul_const _)

end Projects

/-- A resolution through a slot. In the construction, the index `k` enumerates
a box in the slot's integer lattice; `m k` is the corresponding Fourier index,
embedded by zero on angles outside the slot; `T k` the filter.
`cases` distinguishes active (`p.Mode`) and inactive (zero index at a fast slot).
`price` bounds the cost of summing over the box. -/
structure Spectrum (p : Packet R) (q : ℕ) where
  here : p.Here q
  size : 𝓡
  price : ‖isize 0 (size - 1)‖ ≤ p.C ^ 10000
  m : 𝓡 → Θ ι
  ni : NearlyInternalOn m (keys size)
  cases : ∀ k ∈ keys size, p.Mode q (m k) ∨ (p.b < q ∧ m k = 0)
  T : 𝓡 → R.Op
  projects : ∀ k, Projects q (R.slot q).toList (m k) (T k)
  split : ∀ {a}, R.free (q + 1) a →
    ∀ x θ, isum 0 (size - 1) (fun k => R.eval x θ (T k a)) = R.eval x θ a

variable {p : Packet R} {q : ℕ} {N : 𝓡}

theorem box_price (hq : p.Here q) (hn : N ∈ cInt) (hn0 : 0 ≤ N)
    (hw : ‖N‖ = p.width q) (d : ℕ) (hd : d ≤ 10000) :
    ‖isize 0 ((2 * N + 1) ^ d - 1)‖ ≤ p.C ^ 10000 := by
  rw [isize_zero (cInt.pow_mem (MultiPCF.base_mem hn) d)
    (pow_nonneg (MultiPCF.base_pos hn0).le d)]
  exact MultiPCF.norm_size_le hq.valid.price.le (hw.le.trans (hq.valid.width_le hq.mem)) hd

/-- Exact decomposition into slot filters. -/
theorem spectrum (hq : p.Here q) : Nonempty (Spectrum p q) := by
  -- Box radius N: its norm covers the angular spectrum, but is within
  -- packet assumptions such as the lower bound on active-mode wave vectors.
  have hrate := hq.valid.width_gt hq.mem
  obtain ⟨N, hn, hn0, hw⟩ := exists_int_norm _ ((R.one_le_rate q).trans hrate.le)
  let l := (R.slot q).toList
  let r := (2 * N + 1) ^ l.length
  let m := MultiPCF.digits N l
  have ni : NearlyInternalOn m (keys r) :=
    (MultiPCF.ni_digits hn hn0.le l).mono (fun _ hk => (mem_irange.mp hk).1)
  have hl (i) : i ∈ l ↔ R.lev i = q := by simp [l]
  choose T hT using fun k =>
    Projects.exists_filter (m k) (fun i => (hl i).mp)
  refine ⟨hq, r, box_price hq hn hn0.le hw _ ?_, m, ni, ?_, T, hT, ?_⟩
  · rw [Finset.length_toList]
    exact (Finset.card_le_univ _).trans (hq.valid.angle_cap.trans (by decide))
  · -- Classification of indices.
    intro k hk
    by_cases h : q = p.b ∨ m k ≠ 0
    · left
      have digits i := mem_irange.mp
        (MultiPCF.digits_mem hn hn0.le (mem_irange.mp hk).1 l i)
      exact {
        integer := fun i => (digits i).1
        bound := by
          rw [← hw, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          exact fun i =>
            norm_le_norm_of_abs_le_abs ((abs_le.mpr (digits i).2).trans (le_abs_self N))
        here := fun i hi => MultiPCF.digits_off k (fun h => hi ((hl i).mp h))
        active := h }
    · push Not at h
      exact .inr ⟨hq.mem.1.lt_of_ne h.1.symm, h.2⟩
  · -- Reconstruction: use slot bandwidth from `R.band`.
    intro a ha x θ
    simp only [(hT _).formula, R.cut_free ha]
    refine MultiPCF.recover (R.regular_eval x a).ni
      (fun i _ => R.periodic _ (Realm.eval_mem _) x i)
      hn hn0.le ?_ θ (Finset.nodup_toList _)
    intro i hi k hk hout
    funext η
    rw [MultiPCF.axis_apply]
    simp only [← smul_axis]
    apply R.band _ _ _ _ hk
    rw [(hl i).mp hi]
    have h : N ≤ |k| := le_of_not_gt fun h => hout (mem_irange.mpr ⟨hk, abs_le.mp h.le⟩)
    exact hrate.trans_le (hw.ge.trans
      ((norm_mono hn0.le h).trans_eq (norm_abs_eq_norm k)))

/-! ## Inversion of the principal scalar pressure symbol

1. The slot Laplacian acts diagonally on each filter of the spectrum.
2. Divide each filter by the (negative) denominator to get a multiplier
   family, including zero contribution of the inactive mode (fast slots).
   At each parameter point the denominator, if nonzero, is uniformly
   separated from zero; use this for joint near-internality including in
   the summation parameter.
3. Summing gives a multiplier. Composed with the Laplacian, it gives the
   sum of original filters on symbols in the detail (inactive mode absent),
   i.e., the identity. Thus also a right inverse, since it commutes.
4. Gradient estimate: apply gradient to the *input*, so each filtered
   component costs just a factor of the frequency, absorbed by half of
   the denominator's quadratic lower bound.
-/

namespace Spectrum

variable (S : Spectrum p q) {k : 𝓡} {M : Mat R.A}

abbrev wave (k) := p.freqVec q (S.m k)

/-- Denominator for pressure inversion. -/
def den (M : Mat R.A) (k) := S.wave k ⬝ᵥ (M *ᵥ S.wave k)

theorem wave_free (k) : R.freeV q (S.wave k) :=
  (S.here.freq_free _).mono (Nat.zero_le _)

theorem integer (hk : k ∈ keys S.size) (j) : S.m k j ∈ cInt := by
  rcases S.cases k hk with mode | h
  · exact mode.integer j
  · simp [h.2]

theorem d_T (hk : k ∈ keys S.size) {j} (hj : j ∈ R.slot q) (a) :
    R.d j (S.T k a) = cfreq 1 (S.m k j) • S.T k a :=
  (S.projects k).eigen (Finset.mem_toList.mpr hj) (S.integer hk j) a

theorem D_T (hk : k ∈ keys S.size) (i a) :
    p.D q i (S.T k a) = cI • (S.wave k i * S.T k a) := by
  simp only [p.D_apply, wave, Packet.freqVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    add_mul, Finset.sum_mul, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [S.d_T hk hj, mul_smul_comm, smul_mul_assoc, smul_smul, cfreq, div_one]
  congr 1
  exact (Algebra.smul_def ..).trans (mul_comm ..)

theorem T_lap (hM : R.freeM q M) (hk : k ∈ keys S.size) (a) :
    S.T k (p.lap q M a) = - S.den M k * S.T k a := by
  rw [(S.projects k).lap S.here hM]
  let v := M *ᵥ S.wave k
  have row (i) : (M *ᵥ grad (p.D q) (S.T k a)) i = cI • (v i * S.T k a) := by
    simp only [Matrix.mulVec, dotProduct, grad_apply, S.D_T hk, v, Finset.sum_mul,
      Finset.smul_sum, mul_smul_comm, mul_assoc]
  have hv := hM.mulVec (S.wave_free k)
  rw [p.lap_apply, div_apply, den, dotProduct, neg_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row, map_smul, p.D_free_mul (hv i), S.D_T hk, mul_smul_comm,
    smul_smul, cI_mul_cI, neg_one_smul, ← mul_assoc, mul_comm (v i)]

theorem wave_zero (h : p.b < q ∧ S.m k = 0) : S.wave k = 0 := by
  simp [wave, Packet.freqVec, h.2, S.here.valid.fast S.here.mem h.1]

theorem den_zero (h : p.b < q ∧ S.m k = 0) (M) : S.den M k = 0 := by
  simp [den, S.wave_zero h]

theorem T_const (hk : k ∈ keys S.size) (hm : S.m k = 0) (a) :
    R.free q (S.T k a) := by
  apply (R.free_iff ..).mpr
  intro j hj
  rcases hj.eq_or_lt with he | hl
  · rw [S.d_T hk (R.mem_slot.mpr he.symm), hm]
    simp [cfreq]
  · exact ((S.projects k).through a).d_eq_zero hl

variable {μ : ℝ}

theorem lower (he : p.Elliptic q M μ) (mode : p.Mode q (S.m k)) (x θ) :
    p.freq q ^ 2 / μ ≤ ‖R.eval x θ (S.den M k)‖ := by
  rw [div_le_iff₀' he.pos]
  apply le_trans _ ((he.test mode).2 x θ)
  exact pow_le_pow_left₀ (S.here.valid.freq_pos S.here.mem).le
    (S.here.valid.lower S.here.mem mode x θ) _

theorem reciprocal (he : p.Elliptic q M μ) (hk : k ∈ keys S.size) :
    Packet.Reciprocal (S.den M k) := by
  rcases S.cases k hk with mode | h
  · exact (he.test mode).1
  · simp only [Packet.Reciprocal, S.den_zero h, map_zero, inv_zero]
    exact R.alg.zero_mem

theorem den_joint (M) :
    Joint R.alg (fun k x θ => R.eval x θ (S.den M k)) (keys S.size) := by
  intro Y _ _ f U hf
  let D := keys S.size ×ˢ U ×ˢ (univ : Set (Θ ι))
  have m : NearlyInternalOn (fun v => S.m v.1) D := S.ni.liftLeft
  have ev (a : R.A) : NearlyInternalOn (fun v => R.eval (f v.2.1) v.2.2 a) D :=
    (hf _ (Realm.eval_mem a)).liftRight
  have freq i : NearlyInternalOn (fun v => R.eval (f v.2.1) v.2.2 (S.wave v.1 i)) D := by
    simp only [wave, Packet.freqVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      map_add, map_sum, map_smul]
    refine (ev _).add (NearlyInternalOn.sum fun j _ => ?_)
    exact ((NearlyInternalOn.const _).mul (m.apply j)).ofReal.mul (ev _)
  simp only [den, Matrix.mulVec, dotProduct, map_sum, map_mul]
  exact NearlyInternalOn.sum fun i _ =>
    (freq i).mul (NearlyInternalOn.sum fun j _ => (ev _).mul (freq j))

/-! ### Multiplier family -/

theorem T_joint (a) :
    Joint R.alg (fun k x θ => R.eval x θ (S.T k a)) (keys S.size) := by
  intro Y _ _ f U hf
  simp only [(S.projects _).formula]
  have h := MultiPCF.ni_project
    (S := keys S.size ×ˢ U)
    (f := fun v θ => R.eval (f v.2) θ (R.cut (q + 1) a))
    ((hf _ (Realm.eval_mem _)).comp (NearlyInternalOn.id.fst.snd.prod NearlyInternalOn.id.snd)
      (fun _ h => ⟨h.1.2, h.2⟩)) S.ni.liftLeft (R.slot q).toList
  exact h.comp
    ((NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst).prod NearlyInternalOn.id.snd.snd)
    (fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)

theorem ni_inv {r : ℝ} (hr : 0 < r) :
    NearlyInternalOn (fun z : 𝓒 => z⁻¹) ((Metric.ball 0 r)ᶜ ∪ {0}) := by
  refine NearlyInternalOn.union_closed (NearlyInternalOn.id.inv ?_) ?_
    (by rw [compl_compl]; exact OpenRep.ball ..)
    (OpenRep.compl_singleton _)
  · exact fun _ hz e => hz (e.symm ▸ Metric.mem_ball_self hr)
  · exact (NearlyInternalOn.const 0).congr (by simp)

/-- One inverse term. In inactive mode the denominator is zero, so
`0⁻¹ = 0` is a convenient convention. -/
def Formula (M : Mat R.A) (k : 𝓡) (U : R.Op) : Prop :=
  ∀ a x θ, R.eval x θ (U a) =
    - (R.eval x θ (S.den M k))⁻¹ * R.eval x θ (S.T k a)

set_option backward.isDefEq.respectTransparency false in
theorem term (he : p.Elliptic q M μ) (hk : k ∈ keys S.size) :
    ∃ U, Multiplier q U ∧ S.Formula M k U := by
  let c := - Realm.pack _ (S.reciprocal he hk)
  have hd : R.free q (S.den M k) := (S.wave_free k).dot (he.free.mulVec (S.wave_free k))
  have hc : R.free q c :=
    fun x θ η e => by simp only [c, map_neg, Realm.eval_pack, hd x θ η e]
  refine ⟨_, (S.projects k).scale hc, ?_⟩
  intro a x θ
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, map_mul]
  simp only [c, map_neg, Realm.eval_pack]

theorem family (he : p.Elliptic q M μ) {U : 𝓡 → R.Op}
    (term : ∀ k ∈ keys S.size, S.Formula M k (U k)) (a) :
    Family S.size (fun k => U k a) := by
  let r := p.freq q ^ 2 / μ
  have hr : 0 < r := div_pos (pow_pos S.here.freq_pos _) he.pos
  constructor
  · refine ⟨r⁻¹ * ‖a‖, by positivity, fun k hk x θ => ?_⟩
    rw [term k hk]
    refine norm_mul_le_of_le ?_ ((S.projects k).bound (eval_norm_le a x) θ)
    rw [norm_neg, norm_inv]
    rcases S.cases k hk with mode | h
    · exact inv_anti₀ hr (S.lower he mode x θ)
    · simpa [S.den_zero h] using hr.le
  · intro Y _ _ f A hf
    refine (((ni_inv hr).comp (S.den_joint M hf) ?_).neg.mul (S.T_joint a hf)).congr
      (fun v hv => term _ hv.1 _ _ _)
    intro v hv
    rcases S.cases _ hv.1 with mode | h
    · left
      simpa [Metric.mem_ball] using S.lower he mode (f v.2.1) v.2.2
    · right
      simp [S.den_zero h]

/-! ### Identities and estimate at a mode -/

theorem left (he : p.Elliptic q M μ) {U} (term : S.Formula M k U)
    (hk : k ∈ keys S.size) {a} (hp : p.proj q a = a) :
    U (p.lap q M a) = S.T k a := by
  ext x θ
  rw [term, S.T_lap he.free hk, map_mul, map_neg, ← mul_assoc, neg_mul_neg]
  rcases S.cases k hk with mode | h
  · have nz := norm_pos_iff.mp ((div_pos (pow_pos S.here.freq_pos 2) he.pos).trans_le
        (S.lower he mode x θ))
    rw [inv_mul_cancel₀ nz, one_mul]
  · have vanish : S.T k a = 0 := by
      rw [← hp, (S.projects k).proj, Packet.proj_zero h.1 (S.T_const hk h.2 a)]
    rw [vanish, map_zero, mul_zero]

theorem bound (he : p.Elliptic q M μ) {U} (term : S.Formula M k U)
    (hk : k ∈ keys S.size) {x a B} (ha : R.At x a B) (i) :
    R.At x (U (p.D q i a)) (μ * B / p.freq q) := by
  intro θ
  rw [term, (S.projects k).D S.here, S.D_T hk, map_smul, map_mul]
  rcases S.cases k hk with mode | h
  · have hi := norm_le_pi_norm (R.ve x θ (S.wave k)) i
    rw [ve_apply] at hi
    have scale : ‖R.ve x θ (S.wave k)‖ ^ 2 ≤ μ * ‖R.eval x θ (S.den M k)‖ :=
      (he.test mode).2 x θ
    have low : p.freq q ≤ ‖R.ve x θ (S.wave k)‖ :=
      S.here.valid.lower S.here.mem mode x θ
    trop [scale, low, hi, S.here.freq_pos, (S.projects k).bound ha θ]
  · rw [S.den_zero h, map_zero, inv_zero, neg_zero, zero_mul, norm_zero]
    trop [ha θ, he.pos, S.here.freq_pos]

end Spectrum

/-- A multiplier inverting the slot Laplacian on the detail.
In particular it commutes with the Laplacian (so also a right inverse there).
Cost shown for its gradient. -/
theorem inverse (h : p.Here q) {M μ} (he : p.Elliptic q M μ) :
    ∃ L : R.Op, Multiplier q L ∧
      (∀ a, p.proj q a = a → L (p.lap q M a) = a) ∧
      ∀ {x a B}, R.At x a B → ∀ i,
        R.At x (L (p.D q i a)) (p.C ^ 10000 * (μ * B) / p.freq q) := by
  obtain ⟨S⟩ := spectrum h
  choose! U hg hU using fun k hk => S.term (k := k) he hk
  have f := S.family he hU
  obtain ⟨L, g, e⟩ := operator_sum hg f
  refine ⟨L, g, ?_, ?_⟩
  · intro a hp
    ext x θ
    have fr : R.free (q + 1) a := hp ▸ R.free_part _ _ a
    rw [e, ← S.split fr]
    exact isum_congr fun k hk => by rw [S.left he (hU k hk) hk hp]
  · intro x a B ha i θ
    rw [e]
    refine (norm_isum_bound ((f _).ni_eval x θ)
      (fun k hk => S.bound he (hU k hk) hk ha i θ)).trans ?_
    trop [S.price, ha θ, he.pos, h.freq_pos]

end Pressure

/-! ## Potentials -/

open Realm

namespace Packet
variable {p : Packet R} {q : ℕ}

theorem Here.elliptic_one (h : p.Here q) : p.Elliptic q 1 1 := by
  refine ⟨freeM_one, zero_lt_one, fun {m} hm => ?_⟩
  simp only [Matrix.one_mulVec, one_mul]
  refine ⟨h.valid.recip h.mem hm, fun x θ => ?_⟩
  rw [eval_dotProduct, ← star_dot_norm, h.freq_real]
  exact norm_cre_le _

/-- Commuting homotopy including detail projection. -/
public theorem Here.homotopy (h : p.Here q) : ∃ g, p.Homotopy q g := by
  obtain ⟨L, g, left, bound⟩ := Pressure.inverse h h.elliptic_one
  let Q := L.comp (p.proj q)
  have after a : p.proj q (Q a) = Q a := by rw [LinearMap.comp_apply, ← g.proj, h.proj_proj]
  have right a : p.lap q 1 (Q a) = p.proj q a := by
    rw [LinearMap.comp_apply, ← g.lap h freeM_one, left _ (h.proj_proj _)]
  refine ⟨fun i => (p.D q i).comp Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a
    simp only [LinearMap.comp_apply, Q, h.proj_proj]
  · intro i a
    rw [LinearMap.comp_apply, h.proj_D, after]
  · intro i j a
    simp only [LinearMap.comp_apply, Q, h.proj_D, g.D h]
    rw [h.commute]
  · intro B hB hc i a
    -- Any operator commuting with detail projection and D also
    -- commutes with L on the detail (as L inverts the Laplacian).
    have commute b : p.lap q 1 (B b) = B (p.lap q 1 b) := by
      simp only [lap_apply, Matrix.one_mulVec, div_apply, grad_apply, hc, map_sum]
    simp only [LinearMap.comp_apply, ← hc]
    congr 1
    rw [← left (B (Q a)) (by rw [hB, after]), commute, right, ← hB]
    rfl
  · intro a
    have e := right a
    rw [lap_apply, Matrix.one_mulVec] at e
    exact e
  · intro i x a B ha
    simp only [Q, LinearMap.comp_apply]
    rw [← g.D h]
    simpa only [one_mul] using bound (R.at_part ha p.b q) i

/-- Potential for a closed form in a detail. -/
public theorem Here.closed_potential (h : p.Here q) {b}
    (hp : vec (p.proj q) b = b) (hc : ClosedFor (p.D q) b) :
    ∃ a, R.free (q + 1) a ∧ grad (p.D q) a = b := by
  obtain ⟨g, hg⟩ := h.homotopy
  refine ⟨∑ j, g j (b j), free_sum (fun j _ => ?_), ?_⟩
  · rw [← hg.after]
    exact R.free_part _ _ _
  funext i
  rw [grad_apply, map_sum]
  simp_rw [← hg.comm, hc i, hg.comm]
  rw [hg.contraction]
  exact congrFun hp i

public theorem Here.leaf_potential (h : p.Here p.b) {b}
    (hb : R.freeV (p.b + 1) b) (hc : ClosedFor (p.D p.b) b) :
    ∃ a, R.free (p.b + 1) a ∧ grad (p.D p.b) a = b :=
  h.closed_potential (proj_leafV hb) hc

public theorem Z.potential {x} (hx : p.Z q x) (h : p.Here q) :
    ∃ H : Fin 3 → Fin 3 → R.A, (∀ i j, R.free (q + 1) (H i j)) ∧
      ∀ i, ∑ j, p.D q j (H i j - H j i) = x i := by
  obtain ⟨g, hg⟩ := h.homotopy
  refine ⟨fun i j => g j (x i), fun i j => ?_, fun i => ?_⟩
  · dsimp only
    rw [← hg.after]
    exact R.free_part _ _ _
  · have hs := hx.sol
    rw [div_apply] at hs
    simp only [map_sub, Finset.sum_sub_distrib, hg.contraction]
    simp only [← hg.comm, ← map_sum, hs, map_zero, sub_zero]
    exact congrFun hx.proj i

end Packet

/-! ## Frozen Gram solve -/

@[expose] public section

abbrev VOp (R : Realm X ι) := Module.End 𝓒 (Vec R.A)

/-- Forward Gram as an operator; no assumption that the matrix
is independent of the angles. -/
def Frame.gram (n : Frame R) : VOp R :=
  n.G.mulVecLin.restrictScalars 𝓒

theorem Frame.gram_apply (n : Frame R) (x) : n.gram x = n.G *ᵥ x := rfl

/-- Availability of a solver modulo closed forms at slot q. -/
def Packet.SlotSolver (p : Packet R) (q : ℕ) (A : VOp R) :=
  ∀ r, R.freeV (q + 1) r → ∃ x, p.Z q x ∧ ClosedFor (p.D q) (r - A x)

end

namespace Packet
variable {p : Packet R} {q : ℕ}

theorem Here.gramSolver_of_elliptic (h : p.Here q) {n} (hn : p.Framed q n)
    {μ} (he : p.Elliptic q (n.Cᵀ * n.C) μ) : p.SlotSolver q n.gram := by
  intro r hr
  let M := n.Cᵀ * n.C
  have eq (a) : vec (p.proj q) (M *ᵥ a) = M *ᵥ vec (p.proj q) a :=
    vec_mulVec _ (fun i j => proj_mul (he.free i j)) a
  obtain ⟨L, g, left, -⟩ := Pressure.inverse h he
  let w := div (p.D q) (M *ᵥ r)
  let φ := L (p.proj q w)
  have hp : p.proj q φ = φ := by rw [← g.proj, h.proj_proj]
  have hl : p.lap q M φ = p.proj q (div (p.D q) (M *ᵥ r)) := by
    rw [← g.lap h he.free, left _ (h.proj_proj _)]
  refine ⟨M *ᵥ (vec (p.proj q) r - grad (p.D q) φ), ⟨?_, ?_⟩, ?_⟩
  · rw [eq, map_sub, vec_grad _ h.proj_D, hp, h.proj_projV]
  · rw [Matrix.mulVec_sub, map_sub, ← eq, ← map_divergence _ h.proj_D, ← hl]
    exact sub_self _
  · rw [Frame.gram_apply, Matrix.mulVec_mulVec, hn.triad.gram_inv, Matrix.one_mulVec,
      sub_sub_eq_add_sub, add_sub_right_comm]
    exact (h.closed_remainder hr).add (h.grad_closed φ)

variable {s : Stack R}

/-- Solve the parent Gram problem at any slot. -/
public theorem RX.gramSolver (rx : p.RX s) (hs : p.Stage s) (hq : q ∈ p.slots) :
    p.SlotSolver q (s.N q).gram := by
  have h : p.Here q := ⟨hs.valid, hq⟩
  have hn := hs.nodes q ⟨hq.1, hq.2.le⟩
  have hp := hs.valid.price
  apply h.gramSolver_of_elliptic hn (μ := p.C ^ 2)
  refine ⟨hn.freeC.transpose.mul hn.freeC, by trop [hp], fun {m} hm => ?_⟩
  dsimp only
  rw [← Matrix.mulVec_mulVec, dot_transpose]
  refine ⟨rx.recip q hq m hm, fun x θ => ?_⟩
  rw [eval_dotProduct, ve_mulVec, hn.elliptic _ _ _ (h.freq_real ..)]
  trop [hp, hn.lower_dual x θ (R.ve x θ (p.freqVec q m))]

end Packet

end PressureFeedback.Principal

end

end OAI.MathematicalPhysics.NavierStokes
