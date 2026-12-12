module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Realization
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.LowSpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.BandOps
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowBudget
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Charge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Momentum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Extract

/-!
# Completing the digits

Combine the pulse price estimates with low propagation or extraction
of seed geometry. We get the low and high halves, the latter before
further splitting.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

variable {K : Type} [Field K] [NumberField K]

/-!
## Low signals and low digits

In a low digit circuit, before or after extensions, we take one low
signal per lane: the full input value. Its residue is exactly `A`.
We check the size conditions and that the total charge is the toll
for copying the label vector `A`. With the low propagation theorem
and the required price estimates, we get a full circuit.
-/

section

variable (Q : DigitPrime K) (p : Params Q.q)
variable {sa : ScaleParams} (s : Scale Q.q sa) {n : ℕ}

namespace Initial

/-- One low signal per lane. -/
def lows (l : Fin n) : Low Q (Labels Q.q n) where
  x := full (input Q) l
  h := height Q
  cell := p.Kin
  S := s.L.div (by exact_mod_cast p.k_pos : (0 : ℝ) < p.k)
  s := 1 / s.b / p.k
  v := 10 * p.k
  h_nonneg := (height_pos Q).le
  width := width_snd Q l
  fundamental := s.regL.fundamental.div _
  s_pos := by have := s.b_pos; have := p.k_pos; positivity
  s_le := by
    intro f hf
    rw [Band.mem_carrier_div] at hf
    exact (div_le_iff₀' (by exact_mod_cast p.k_pos)).mpr (s.regL.subset hf).1
  v_pos := by have := p.k_pos; positivity

lemma lows_res (l : Fin n) (e : Labels Q.q n) :
    (lows Q p s l).res e = e.2 l :=
  res_snd Q l e

/-- Destination of copies in the low case. -/
def destinations {q : ℕ} (p : Params q) : Finset Plane :=
  {(10 * p.k : ℝ) • axis}

lemma lows_view {E : Type} (V : View Plane E) (f : E → Labels Q.q n) :
    V.withLows (fun l ↦ (lows Q p s l).comap f) = V ⊔ (extra (destinations p)).comap f := by
  ext r e e'
  simp only [View.rel_withLows, Low.dest_comap, Low.res_comap, Function.comp_apply, lows_res,
    View.rel_sup, View.rel_comap, extra, destinations, View.rel_copies, Finset.mem_singleton]
  exact and_congr_right fun _ ↦
    ⟨fun h hr ↦ funext fun l ↦ h l hr, fun h l hr ↦ congrFun (h hr) l⟩

variable {Q p s} {d : Digit s}

/-- Budget term after bounding the angular integral over the whole circle. -/
private lemma budget_bound (h : Tuned Q p d) (hl : d.low) (l : Fin n) :
    (lows Q p s l).budget ≤ s.m * (s.b : ℝ) ^ 10 := by
  have hb : (2 : ℝ) ≤ s.b := by exact_mod_cast s.b_ge
  have h₁ : 1 + height Q ≤ (s.b : ℝ) ^ 2 := by nlinarith [h.input_le]
  refine (lows Q p s l).budget_le.trans ?_
  change (1 + height Q) / (1 / s.b / p.k) * 2 ≤ _
  rw [h.k_low hl, div_div_eq_mul_div, div_div_eq_mul_div, div_one]
  calc
    _ ≤ (s.b : ℝ) ^ 2 * s.m * s.b * s.b := by gcongr
    _ = s.m * (s.b : ℝ) ^ 4 := by ring
    _ ≤ _ := by gcongr <;> linarith

variable (n)

lemma lowsOK (h : Tuned Q p d) (hl : d.low) :
    LowOK (start p n).view n (lows Q p s)
      (s.m * (s.b : ℝ) ^ 10) ((s.m : ℝ) ^ exponent) := by
  have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
  have bound (i : ℕ) (hi : i ≤ exponent) : (s.m : ℝ) ^ i ≤ (s.m : ℝ) ^ exponent :=
    pow_le_pow_right₀ (by linarith) hi
  constructor
  · exact fun l ↦ (held_input n Q p l).map Prod.snd
  · simpa [nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ budget_bound h hl l
  · rw [Fintype.card_fin]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
  · intro _
    change 10 * (p.k : ℝ) ≤ _
    rw [h.k_low hl]
    refine le_trans ?_ (bound 5 (by decide))
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hm _)
  · intro _
    change (1 / s.b / (p.k : ℝ))⁻¹ ≤ _
    rw [h.k_low hl, div_div, one_div, inv_inv]
    refine le_trans ?_ (bound 2 (by decide))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.b_le_m) (Nat.cast_nonneg _)
  · intro l
    refine le_trans ?_ (bound 100 (by decide))
    simp only [lows, Band.card_div]
    exact_mod_cast s.regL.card_le

end Initial

namespace Realization

open NumberField

variable {Q p} (r : Realization Q p n)

/-- Low signals in the extended state. -/
def lows (l : Fin n) : Low Q r.T.E :=
  (Initial.lows Q p s l).comap r.f

lemma lows_view :
    r.T.view.withLows (r.lows s) = r.star (Initial.destinations p) :=
  Initial.lows_view Q p s r.T.view r.f

lemma lows_charge :
    charge (r.lows s) = n * Initial.toll p (Initial.destinations p) := by
  have per (l : Fin n) : (r.lows s l).charge = Initial.toll p (Initial.destinations p) :=
    (r.lows s l).charge_eq
  simp only [charge, per, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma lows_copy (l : Fin n) :
    (r.lows s l).x = full r.setup.Y l := by
  rw [r.input]
  rfl

lemma lows_residual (l : Fin n) (e : r.T.E) :
    Q.repOne ((r.lows s l).res e) = full r.setup.Y l e - Q.α * lead r.setup.Y l e := by
  rw [r.input]
  exact (Initial.residual Q l _).symm

variable {s}

/-- Low activation output signal built from full values. -/
def z (d : Digit s) : Sig n r.T.E (𝓞 K) :=
  fun l e ↦ Q.quotPow d.j 1 p.k * full r.out l e

variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {d : Digit s} {F : Profile}

/-- A successful realization gives a full circuit at a low digit. -/
theorem fullDigit (lowProp : LowPropagation) (h : Tuned Q p d)
    (hl : d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    FullDigit Q H J exponent d F r.T.view (r.lows s) r.o (r.z d) where
  low := by
    refine (Initial.lowsOK n h hl).pull (f := r.f) ?_
    exact fun _ _ _ hx ↦ (r.f.map hx).1
  height l e := by
    rw [ite_eq_left hl]
    exact h.low_width hl (r.narrow l e).2
  tag t ht l P _ hs := by
    refine lowProp.tag r.pulse (h.k_low hl) (h.B_low hl).ge (r.lows_copy s)
      (fun _ ↦ rfl) ?_ t ht _ l (Momentum.of P) ?_
    · intro _ f hf'
      exact (Band.mem_carrier_div _ (by exact_mod_cast p.k_pos)).mpr (by rw [mul_comm]; exact hf')
    · simp [hs]
  birth := by rw [r.lows_charge, r.lows_view]; exact hp.birth _
  peel l := by
    have hq : Q.quotPow d.j 1 p.k * Q.α ^ p.k = Q.β d.j :=
      Q.quotPow_mul (by rw [one_mul, h.k_low hl]; exact d.ge)
    exact (lowProp.peel r.pulse (lows := r.lows s)
      (fun _ ↦ rfl) (fun i ↦ ⟨_, r.lows_residual s i⟩) hq s.N l).weaken hf.le
  standalone := by rw [r.lows_view]; exact hp.saturation _ hf

end Realization

end

/-! ## High seeds -/

namespace Realization

variable {Q : DigitPrime K} {n : ℕ} {p : Params Q.q}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

/-- A successful realization gives a raw seed at a high digit. -/
theorem rawSeed (r : Realization Q p n) (h : Tuned Q p d)
    (hl : ¬ d.low) (hf : ApertureProfile F) (hp : r.Priced H J d) :
    IsRawSeed Q H J exponent d F r.T.view r.o where
  birth := by
    simpa only [star_empty, Initial.toll_empty, mul_zero, add_zero] using hp.birth ∅
  standalone := by simpa only [star_empty] using hp.saturation ∅ hf
  height l e := (r.narrow l e).1.mono (h.raw_width hl)
  bank :=
    r.final.seed r.narrow_fst r.narrow_snd (h.raw_bank_width hl) (h.k_high hl) h.raw_size

end Realization

/-! ## Result -/

open Reflection.Mirror

/-- Both halves (high seeds before further splitting). -/
theorem digits (hm : MirrorBound) (hc : Construction)
    (lowProp : LowPropagation) (hs : PulseSaturation)
    (Q : DigitPrime K) (hq : 10 ^ 6 ≤ Q.q) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    CanLowDigit Q sa H J ∧ CanRawSeed Q sa H J := by
  constructor
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d F hl hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, Fin n, inferInstance, _, _, _, _,
      r.fullDigit lowProp h hl hf (hn r)⟩
  · refine ⟨exponent, ?_⟩
    filter_upwards [realize Q hc hq sa] with s h₀ d hl F hf
    obtain ⟨p, h, hp⟩ := h₀ d
    filter_upwards [Realization.priced H J hm hs h] with n hn
    obtain ⟨r⟩ := hp n
    exact ⟨r.T.E, inferInstance, inferInstance, _, _, r.rawSeed h hl hf (hn r)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
