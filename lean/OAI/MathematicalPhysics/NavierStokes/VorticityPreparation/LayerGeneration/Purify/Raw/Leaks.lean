module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Raw.Projection
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.SpectralReadings
import OAI.Analysis.NormEstimates.Triangle


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Metric _root_.MeasureTheory
open scoped Topology ContDiff

namespace VorticityPreparation.LayerGeneration.Purify.Raw

open Amp Brush
open scoped FastVector

variable {p : TierBudgets}

/-! ## Exact multipliers on plane sums -/

section Chords

open LP
open scoped RealInnerProductSpace

/-- Symbol of the x-filter centered on `k`, evaluated at frequency `l`. -/
def σ (p : TierBudgets) (k l : ℝ) := p.band1 k (wave l)

def σ₂ (p : TierBudgets) (k : ℝ) (q : R2) := σ p k (q 0) * σ p 0 (q 1)

def tone (X : R3) (q : R2) (v : C3) (x : R3) : C3 :=
  (wave (q 0) ((x - X) 0) * wave (q 1) ((x - X) 1)) • v

section
variable (X : R3) (q r : R2) (v w : C3)

lemma tone_self : tone X q v X = v := by simp [tone]

lemma tone_cont : Continuous (tone X q v) := by unfold tone; fun_prop

def seat (s t : ℝ) : R3 := X + t • unitVec 1 + s • unitVec 0
lemma tone_seat (s t : ℝ) :
    tone X q v (seat X s t) = plane2 q !₂[s, t] • v := by
  simp [tone, seat, plane2, wave, PiLp.inner_apply, Fin.sum_univ_two]
  rw [← Complex.exp_add, ← mul_add, mul_comm _ (s : ℂ), mul_comm _ (t : ℂ)]

lemma cross_tone (x : R3) :
    cross (tone X q v x) (tone X r w x) = tone X (q + r) (cross v w) x := by
  simp only [tone, cross_smul_left, cross_smul_right, ← mul_smul]
  congr 1
  simp only [PiLp.add_apply, wave_add']
  ring

lemma tone_smul (a : ℂ) (x : R3) :
    a • tone X q v x = tone X q (a • v) x := smul_comm ..

variable (p)

lemma band1_wave (k l : ℝ) :
    p.band1 k (fun t => wave l t • v) = σ p k l • v := by
  simp only [TierBudgets.band1, ← mul_smul]
  exact integral_smul_const _ v

lemma px_tone (k : ℝ) (x : R3) :
    p.px k (tone X q v) x = σ p k (q 0) • tone X q v x := by
  rw [← band1_wave]
  refine p.band1_congr k fun t _ => ?_
  simp [tone, add_sub_right_comm, wave_add, ← mul_smul]
  rw [mul_comm _ (wave _ t), mul_assoc]

lemma pin_tone (k : ℝ) :
    pin p k (tone X q v) X = σ₂ p k q • v := by
  unfold pin
  rw [funext (px_tone p X q v k)]
  rw [TierBudgets.py, p.band_smul, σ₂, mul_smul, ← band1_wave (l := q 1)]
  congr 1
  refine p.band1_congr 0 fun t _ => ?_
  simp [tone]

end

/-- Data for a local finite wave sum, with allowed frequencies and
budget for total coefficient mass. -/
structure Chord (p : TierBudgets) (X : R3) (keep : R2 → Prop) where
  keys : Finset R2
  coeff : R2 → C3
  covers : ∀ q ∈ keys, keep q
  mass : ∑ q ∈ keys, ‖coeff q‖ ≤ p.E ^ 50

variable {X : R3} {keep : R2 → Prop}

namespace Chord

variable (c : Chord p X keep)

def song : Packet := fun x => ∑ q ∈ c.keys, tone X q (c.coeff q) x

lemma cont : Continuous c.song :=
  continuous_finsetSum _ (fun _ _ => tone_cont ..)

def weight (m : R2 → ℂ) := ∑ q ∈ c.keys, m q • c.coeff q

lemma weight_le {m : R2 → ℂ} {R : ℝ} (hR : 0 ≤ R) (hm : ∀ q, keep q → ‖m q‖ ≤ R) :
    ‖c.weight m‖ ≤ R * p.E ^ 50 := calc
  _ ≤ ∑ q ∈ c.keys, R * ‖c.coeff q‖ := norm_sum_le_of_le _ (fun q hq =>
    (norm_smul ..).trans_le (mul_le_mul_of_nonneg_right (hm q (c.covers q hq)) (norm_nonneg _)))
  _ ≤ _ := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left c.mass hR

lemma weight_sub (m n : R2 → ℂ) :
    c.weight m - c.weight n = c.weight (fun q => m q - n q) := by
  simp [weight, sub_smul, Finset.sum_sub_distrib]

lemma center : c.song X = c.weight (fun _ => 1) := by simp [song, tone_self, weight]

lemma sum_weight {ι : Type*} (s : Finset ι) (m : ι → R2 → ℂ) :
    ∑ i ∈ s, c.weight (m i) = c.weight (fun q => ∑ i ∈ s, m i q) := by
  simp only [weight, Finset.sum_smul]
  exact Finset.sum_comm

variable [LPBase p] (k : ℝ)

lemma px_song (x : R3) :
    p.px k c.song x = ∑ q ∈ c.keys, σ p k (q 0) • tone X q (c.coeff q) x := by
  unfold TierBudgets.px song
  rw [p.band_sum _ _ _ (fun _ _ => tone_cont ..)]
  exact Finset.sum_congr rfl (fun _ _ => px_tone ..)

lemma px_center : p.px k c.song X = c.weight (fun q => σ p k (q 0)) := by
  simp only [c.px_song, tone_self, weight]

lemma pin_center : pin p k c.song X = c.weight (σ₂ p k) := by
  unfold song
  rw [pin_sum _ _ _ (fun _ _ => tone_cont ..)]
  exact Finset.sum_congr rfl (fun _ _ => pin_tone ..)

end Chord

variable {f : R3 → R3} {err : ℝ}

def NearX (X : R3) (f g : Packet) (d : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ 2 → ‖f (X + t • unitVec 0) - g (X + t • unitVec 0)‖ ≤ d

def NearXY (X : R3) (f g : Packet) (d : ℝ) : Prop :=
  ∀ s t : ℝ, |s| ≤ 2 → |t| ≤ 2 → ‖f (seat X s t) - g (seat X s t)‖ ≤ d

lemma mem_cube {s t : ℝ} (hs : |s| ≤ 2) (ht : |t| ≤ 2) :
    !₂[s, t] ∈ cube2 2 := ⟨hs, ht⟩

lemma seat_zero (X : R3) (s : ℝ) : seat X s 0 = X + s • unitVec 0 := by simp [seat]

lemma plot_seat (f : R3 → R3) (s t : ℝ) :
    plot .xy X f !₂[s, t] = f (seat X s t) := by
  change f (X + (s • unitVec 0 + t • unitVec 1)) = _
  rw [seat, add_assoc, add_comm (s • _)]

lemma sieve_x (h : Sieve p .x X f keep err) :
    ∃ c : Chord p X keep, NearX X (ofRealVec ℂ ∘ f) c.song err := by
  obtain ⟨keys, coeff, hk, hm, h⟩ := h
  refine ⟨⟨keys, coeff, fun q hq => (hk q hq).2, hm⟩, fun s hs => ?_⟩
  rw [Chord.song, ← seat_zero]
  simp only [tone_seat]
  rw [seat_zero]
  exact h !₂[s, 0] (mem_cube hs (by norm_num))

lemma sieve_xy (h : Sieve p .xy X f keep err) :
    ∃ c : Chord p X keep, NearXY X (ofRealVec ℂ ∘ f) c.song err := by
  obtain ⟨keys, coeff, hk, hm, h⟩ := h
  refine ⟨⟨keys, coeff, fun q hq => (hk q hq).2, hm⟩, fun s t hs ht => ?_⟩
  simp only [Chord.song, tone_seat, Function.comp_apply]
  rw [← plot_seat f]
  exact h !₂[s, t] (mem_cube hs ht)

variable {f g : Packet}

lemma NearXY.x (h : NearXY X f g err) : NearX X f g err := by
  intro s hs
  rw [← seat_zero]
  exact h _ _ hs (by norm_num)

lemma NearX.center (h : NearX X f g err) : ‖f X - g X‖ ≤ err := by
  simpa using h 0 (by norm_num)

variable (p) [LPBase p] (k : ℝ)

lemma NearX.px (hf : Continuous f) (hg : Continuous g) (h : NearX X f g err) :
    ‖p.px k f X - p.px k g X‖ ≤ p.hard * err := by
  unfold TierBudgets.px
  rw [← p.band_sub _ _ hf hg]
  exact p.norm_band1_le _ (fun _ ht => h _ (ht.trans (by norm_num)))

lemma NearXY.pin (hf : Continuous f) (hg : Continuous g) (h : NearXY X f g err) :
    ‖pin p k f X - pin p k g X‖ ≤ p.hard ^ 2 * err :=
  norm_pin_sub_le p k hf hg (fun _ _ hs ht => h _ _ (hs.trans (by norm_num)) (ht.trans (by norm_num)))

end Chords

/-! ## Symbol estimates -/

section Symbol

open LP

def far (p : TierBudgets) := p.κ ^ (0.991 : ℝ)
attribute [trop_rule] far.eq_1

section
variable (p) [LPGood p]

lemma norm_sigma (k l : ℝ) : ‖σ p k l‖ ≤ p.hard := by
  simpa only [mul_one, σ] using p.norm_band1_le k (f := wave l) (fun _ _ => (norm_wave ..).le)

private lemma test (k l : ℝ) :
    (|l - k| ≤ p.κ ^ (0.989 : ℝ) → ‖σ p k l - 1‖ ≤ p.V ^ (-10 : ℝ)) ∧
    (far p ≤ |l - k| → ‖σ p k l‖ ≤ p.V ^ (-10 : ℝ)) := by
  rw [← wave_zero l]
  refine LPGood.test k l ?_
  intro j
  simp only [smul_eq_mul, wave_neg_mul]
  exact (JetBoundOn.const _).weaken (by rw [norm_one]; payfund [])

variable {p} {k l : ℝ}

lemma good_sigma (h : |l - k| ≤ narrow p) :
    ‖σ p k l - 1‖ ≤ p.V ^ (-10 : ℝ) :=
  (test p k l).1 (h.trans (by payfund []))

lemma bad_sigma (h : far p ≤ |l - k|) :
    ‖σ p k l‖ ≤ p.V ^ (-10 : ℝ) :=
  (test p k l).2 h

end

/-- Stop band: symbol small here. -/
def Bad (p : TierBudgets) (k : ℝ) (q : R2) : Prop :=
  far p ≤ |q 0 - k| ∨ far p ≤ |q 1|

variable {Λ : Finset ℝ} {j : ℕ} {k l : ℝ} {q : R2}

lemma far_gap (h : ListOK p Λ) (hk : k ∈ Λ) (hl : l ∈ Λ) (hne : k ≠ l) :
    10 * far p ≤ |carrier p j k - carrier p j l| :=
  le_trans (by payfund []) (Tuned.gap h j hk hl hne)

lemma high_gap (h : ListOK p Λ) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0) :
    10 * far p ≤ |carrier p j k| := by
  simpa using far_gap (j := j) h hk h.zero (fun e => hne (by rw [e, carrier_zero]))

lemma bad_off (hq : OffDouble p Λ j q) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0) :
    Bad p (2 * carrier p j k) q := by
  rw [← carrier_step]
  have hf : far p ≤ p.κ ^ (0.995 : ℝ) := by payfund []
  exact (hq k hk (fun e => hne (by rw [e, carrier_zero]))).imp hf.trans hf.trans

variable [LPGood p]

lemma bad₂ (h : Bad p k q) : ‖σ₂ p k q‖ ≤ p.V ^ (-9 : ℝ) := by
  rw [σ₂, norm_mul]
  rcases h with h | h
  · payfund [bad_sigma h, norm_sigma p 0 (q 1)]
  · rw [← sub_zero (q 1)] at h
    payfund [bad_sigma h, norm_sigma p k (q 0)]

lemma σ₂_single (h : |q 1| ≤ narrow p) :
    ‖σ₂ p k q - σ p k (q 0)‖ ≤ p.V ^ (-9 : ℝ) := by
  rw [σ₂, ← mul_sub_one, norm_mul]
  rw [← sub_zero (q 1)] at h
  payfund [norm_sigma p k (q 0), good_sigma h]

lemma bad_single {m : ℝ} (hl : |l - m| ≤ narrow p) (hk : 10 * far p ≤ |m - k|) :
    ‖σ p k l‖ ≤ p.V ^ (-10 : ℝ) := by
  apply bad_sigma
  have he := abs_sub_le m l k
  rw [abs_sub_comm m l] at he
  have hf : narrow p ≤ 9 * far p := by payfund []
  linarith

lemma sum_sigma (h : ListOK p Λ) (hq : OnCarrier p Λ j q) :
    ‖1 - ∑ k ∈ Λ, σ p (carrier p j k) (q 0)‖ ≤ p.V ^ (-9 : ℝ) := by
  obtain ⟨m, hm, hq⟩ := hq
  have e : (1 : ℂ) = ∑ k ∈ Λ, if k = m then (1 : ℂ) else 0 := by simp [hm]
  rw [e, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le_of_le _ (n := fun _ => p.V ^ (-10 : ℝ)) ?_) ?_
  · intro k hk
    by_cases kne : k = m
    · subst k; rw [ite_eq_left rfl, norm_sub_rev]; exact good_sigma hq
    · rw [ite_eq_right kne, zero_sub, norm_neg]
      exact bad_single hq (far_gap h hm hk (Ne.symm kne))
  · rw [Finset.sum_const, nsmul_eq_mul]
    payfund [Tuned.few h]

variable {r : R2} {b c : Bool}

/-- If `L + M ≈ 2K` and the signed sum is near zero, then `K` is
either near zero (equal signs) or near `L` (opposite signs). -/
lemma sign_arithmetic {L M K R : ℝ} (hx : |L + M - 2 * K| < R)
    (hy : |face b * L + face c * M| < R) : |(if b = c then 0 else L) - K| < R := by
  rw [abs_lt] at *
  cases b <;> cases c <;> simp only
    [face, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at * <;>
    constructor <;> linarith

omit [LPGood p] in
/-- The resonance test for producing frequency `(2*K, 0)`. -/
lemma resonance (h : ListOK p Λ) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0)
    (hq : OnDiag p Λ j b q) (hr : OnDiag p Λ j c r)
    (he : ¬Bad p (2 * carrier p j k) (q + r)) :
    b ≠ c ∧ |q 0 - carrier p j k| ≤ narrow p := by
  obtain ⟨l, hl, lx, ly⟩ := hq
  obtain ⟨m, _, mx, my⟩ := hr
  simp only [Bad, PiLp.add_apply, not_or, not_le, abs_lt] at he
  have ek : (if b = c then 0 else l) = k := by
    by_contra hk'
    apply (far_gap (j := j) h (by split; exact h.zero; exact hl) hk hk').not_gt
    rw [apply_ite (carrier p j), carrier_zero]
    have hf : 2 * narrow p ≤ 9 * far p := by payfund []
    refine sign_arithmetic (M := carrier p j m) ?_ ?_
    · rw [abs_lt]
      constructor <;> linarith only [he.1, hf, abs_le.mp lx, abs_le.mp mx]
    · rw [abs_lt]
      constructor <;> linarith only [he.2, hf, abs_le.mp ly, abs_le.mp my]
  split at ek
  · exact (hne (by rw [← ek, carrier_zero])).elim
  · rw [← ek]; exact ⟨by assumption, lx⟩

lemma match_symbol (h : ListOK p Λ) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0)
    (hq : OnEither p Λ j q) (hr : OnEither p Λ j r) :
    let K := carrier p j k
    ‖σ₂ p (2 * K) (q + r) * (1 - σ p K (q 0) * σ p K (r 0))‖ ≤ p.V ^ (-8 : ℝ) := by
  intro K
  rw [norm_mul]
  have h₁ := norm_sigma p K (q 0)
  by_cases hb : Bad p (2 * K) (q + r)
  · refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _)) ?_
    rw [norm_one, norm_mul]
    payfund [bad₂ hb, h₁, norm_sigma p K (r 0)]
  · obtain ⟨b, hq⟩ := hq
    obtain ⟨c, hr⟩ := hr
    have hq' := good_sigma (resonance h hk hne hq hr hb).2
    rw [add_comm q r] at hb
    have hr' := good_sigma (resonance h hk hne hr hq hb).2
    rw [σ₂, norm_mul, norm_sub_rev]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (σ p K (q 0)) _)
      (by positivity)) ?_
    rw [← mul_sub_one, norm_mul]
    payfund [h₁, hq', hr', norm_sigma p (2 * K) ((q + r) 0), norm_sigma p 0 ((q + r) 1)]

end Symbol

/-! ## Linear sieve tests -/

section Single

lemma rev {E : Type*} [SeminormedAddCommGroup E] {x y : E} {a : ℝ}
    (h : ‖x - y‖ ≤ a) : ‖y - x‖ ≤ a :=
  (norm_sub_rev ..).trans_le h

abbrev Paid (p : TierBudgets) (a : ℝ) := p.E ^ (-30 : ℝ) ≤ a

variable {s : Setting p}

lemma Paid.pos {a} (ha : Paid p a) : 0 < a := lt_of_lt_of_le (by payfund []) ha

lemma paid_mu (hs : LegalPath s) : Paid p s.μ := by
  unfold Paid
  payfund [hs.hmin, hs.μmin]

lemma paid_level (hs : LegalPath s) (i : ℕ) : Paid p (s.level i) := by
  have h : 1 ≤ s.A := by payfund [(Tuned.gain hs).1]
  have hμ := paid_mu hs
  exact le_trans hμ (le_mul_of_one_le_right hμ.pos.le (one_le_pow₀ h))

lemma Chord.tiny {X : R3} {keep : R2 → Prop} (c : Chord p X keep) {m : R2 → ℂ}
    (h : ∀ q, keep q → ‖m q‖ ≤ p.V ^ (-9 : ℝ)) : ‖c.weight m‖ ≤ p.V⁻¹ :=
  (c.weight_le (by payfund []) h).trans (by payfund [])

variable [LPGood p] {Λ : Finset ℝ} {j : ℕ} {k : ℝ} {f : R3 → R3} {X : R3}

lemma recover (h : ListOK p Λ) (hf : Continuous f)
    (hs : Sieve p .x X f (OnCarrier p Λ j) (p.b ^ 10)) :
    ‖ofRealVec ℂ (f X) - ∑ k ∈ Λ, p.px (carrier p j k) (ofRealVec ℂ ∘ f) X‖ ≤ p.b ^ 3 := by
  obtain ⟨c, hc⟩ := sieve_x hs
  have h₁ : ‖c.song X - ∑ k ∈ Λ, p.px (carrier p j k) c.song X‖ ≤ p.V⁻¹ := by
    simp_rw [c.center, c.px_center]
    rw [c.sum_weight, c.weight_sub]
    exact c.tiny (fun _ => sum_sigma h)
  have h₂ : ‖(∑ k ∈ Λ, p.px (carrier p j k) (ofRealVec ℂ ∘ f) X)
      - ∑ k ∈ Λ, p.px (carrier p j k) c.song X‖ ≤ Λ.card * (p.hard * p.b ^ 10) := by
    rw [← Finset.sum_sub_distrib]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact norm_sum_le_of_le _ (fun _ _ => hc.px p _ ((ofRealVec ℂ).continuous.comp hf) c.cont)
  exact err_chain hc.center (err_link h₁ (rev h₂)) (by payfund [Tuned.few h])

lemma small_proj {a : ℝ} (ha : Paid p a) (hk : 10 * far p ≤ |k|) (hf : Continuous f)
    (hs : Sieve p .x X f (fun q => |q 0| ≤ narrow p) (a * p.b ^ 10)) :
    ‖proj p k a f X‖ ≤ p.b := by
  obtain ⟨c, hc⟩ := sieve_x hs
  have h₁ : ‖p.px k c.song X‖ ≤ p.V⁻¹ := by
    rw [c.px_center]
    refine c.tiny (fun _ h => (bad_single (m := 0) (by simpa) (by simpa using hk)).trans ?_)
    payfund []
  have h₂ := norm_link (hc.px p k ((ofRealVec ℂ).continuous.comp hf) c.cont) h₁
  rw [proj_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha.pos)]
  unfold Paid at ha
  payfund [ha, h₂]

lemma off (hp : Paid p s.μ) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0) (hf : Continuous f)
    (hs : Sieve p .xy X f (OffDouble p Λ j) (s.μ * p.b ^ 10)) :
    ‖read s (carrier p j k) f X‖ ≤ p.D ^ 10 := by
  obtain ⟨c, hc⟩ := sieve_xy hs
  have h₁ : ‖pin p (2 * carrier p j k) c.song X‖ ≤ p.V⁻¹ := by
    rw [c.pin_center]
    exact c.tiny (fun _ h => bad₂ (bad_off h hk hne))
  have h₂ := norm_link (hc.pin p _ ((ofRealVec ℂ).continuous.comp hf) c.cont) h₁
  rw [read_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp.pos)]
  unfold Paid at hp
  payfund [hp, h₂]

lemma read_close (hp : Paid p s.μ) (k : ℝ) (hf : Continuous f)
    (hs : Sieve p .xy X f (fun q => |q 1| ≤ narrow p) (s.μ * p.b ^ 10)) :
    ‖read s k f X - proj p (2 * k) s.μ f X‖ ≤ p.D ^ 10 := by
  obtain ⟨c, hc⟩ := sieve_xy hs
  have h₁ : ‖pin p (2 * k) c.song X - p.px (2 * k) c.song X‖ ≤ p.V⁻¹ := by
    rw [c.pin_center, c.px_center, c.weight_sub]
    exact c.tiny (fun _ h => σ₂_single h)
  have hf' := (ofRealVec ℂ).continuous.comp hf
  have h₂ := err_link (hc.pin p _ hf' c.cont) (err_link h₁ (rev (hc.x.px p _ hf' c.cont)))
  rw [read_apply, proj_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp.pos)]
  unfold Paid at hp
  payfund [hp, h₂]

end Single

/-! ## Double sums for bilinear tests -/

section Pair

/-- Joint reading of a cross product. -/
def pair (p : TierBudgets) (k : ℝ) (f g : Packet) : Packet :=
  pin p (2 * k) (fun x => cross (f x) (g x))

lemma cross_sum {ι : Type*} (s t : Finset ι) (f g : ι → C3) :
    cross (∑ i ∈ s, f i) (∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, cross (f i) (g j) := by
  refine (map_sum ((crossCLM ℂ).flip (∑ j ∈ t, g j)) f s).trans ?_
  exact Finset.sum_congr rfl (fun i _ => map_sum (crossCLM ℂ (f i)) g t)

variable {X : R3} {keep : R2 → Prop}

namespace Chord

variable (c d : Chord p X keep)

def weight₂ (a : R2 → R2 → ℂ) :=
  ∑ q ∈ c.keys, ∑ r ∈ d.keys, a q r • cross (c.coeff q) (d.coeff r)

lemma weight₂_sub (a b : R2 → R2 → ℂ) :
    c.weight₂ d a - c.weight₂ d b = c.weight₂ d (fun q r => a q r - b q r) := by
  simp [weight₂, sub_smul, Finset.sum_sub_distrib]

lemma weight₂_tiny {a : R2 → R2 → ℂ}
    (h : ∀ q, keep q → ∀ r, keep r → ‖a q r‖ ≤ p.V ^ (-8 : ℝ)) :
    ‖c.weight₂ d a‖ ≤ p.V⁻¹ := by
  calc
    _ ≤ p.V ^ (-8 : ℝ) * ((∑ q ∈ c.keys, ‖c.coeff q‖) * ∑ r ∈ d.keys, ‖d.coeff r‖) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine norm_sum_le_of_le _ (fun q hq => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine norm_sum_le_of_le _ (fun r hr => ?_)
      rw [norm_smul]
      exact mul_le_mul (h q (c.covers q hq) r (d.covers r hr)) (norm_cross_le ..)
        (norm_nonneg _) (by payfund [])
    _ ≤ _ := by
      have h' : 0 ≤ ∑ r ∈ d.keys, ‖d.coeff r‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      have h'' : 0 ≤ ∑ q ∈ c.keys, ‖c.coeff q‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
      payfund [c.mass, d.mass, h', h'']

variable [LPBase p] (k : ℝ)

lemma pair_aux (m : R2 → ℂ) {f g : Packet}
    (hf : f = fun x => ∑ q ∈ c.keys, m q • tone X q (c.coeff q) x)
    (hg : g = fun x => ∑ q ∈ d.keys, m q • tone X q (d.coeff q) x) :
    pair p k f g X = c.weight₂ d (fun q r => σ₂ p (2 * k) (q + r) * (m q * m r)) := by
  simp only [pair, hf, hg, cross_sum, cross_smul_left, cross_smul_right, cross_tone]
  simp only [tone_smul]
  rw [pin_sum]
  · refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [pin_sum]
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [pin_tone]
      simp only [← mul_smul]
      congr 1
      ring
    · exact fun _ _ => tone_cont ..
  · exact fun _ _ => continuous_finsetSum _ (fun _ _ => tone_cont ..)

lemma pair_song :
    pair p k c.song d.song X = c.weight₂ d (fun q r => σ₂ p (2 * k) (q + r)) := by
  simpa only [mul_one] using c.pair_aux d k (fun _ => 1) (f := c.song) (g := d.song)
    (by funext; simp [song]) (by funext; simp [song])

lemma pair_px_song :
    pair p k (p.px k c.song) (p.px k d.song) X =
      c.weight₂ d (fun q r => σ₂ p (2 * k) (q + r) * (σ p k (q 0) * σ p k (r 0))) :=
  c.pair_aux d k (fun q => σ p k (q 0)) (funext (c.px_song k)) (funext (d.px_song k))

end Chord

variable [LPGood p] {Λ : Finset ℝ} {j : ℕ} {k : ℝ}

lemma pair_heat (h : ListOK p Λ) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0)
    {b : Bool} (c d : Chord p X (OnDiag p Λ j b)) :
    ‖pair p (carrier p j k) c.song d.song X‖ ≤ p.V⁻¹ := by
  rw [c.pair_song]
  refine c.weight₂_tiny d (fun _ hq _ hr => (bad₂ ?_).trans (by payfund []))
  by_contra hb
  exact (resonance h hk hne hq hr hb).1 rfl

lemma pair_talk (h : ListOK p Λ) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0)
    (c d : Chord p X (OnEither p Λ j)) :
    let K := carrier p j k
    ‖pair p K c.song d.song X - pair p K (p.px K c.song) (p.px K d.song) X‖ ≤ p.V⁻¹ := by
  dsimp only
  rw [c.pair_song, c.pair_px_song, c.weight₂_sub]
  refine c.weight₂_tiny d (fun q hq r hr => ?_)
  rw [← mul_one_sub]
  exact match_symbol h hk hne hq hr

end Pair

/-! ## Bilinear sieve tests -/

section Leaks

/-- Approximation on a horizontal plot of radius `r`. -/
structure Samples (X : R3) (r : ℝ) (f g : Packet) (M d : ℝ) : Prop where
  cont : Continuous f
  cont' : Continuous g
  small (t u : ℝ) : |t| ≤ r → |u| ≤ r → ‖f (seat X t u)‖ ≤ M
  error (t u : ℝ) : |t| ≤ r → |u| ≤ r → ‖f (seat X t u) - g (seat X t u)‖ ≤ d

variable {X : R3}

namespace Samples

variable {r M N a b : ℝ} {f g f' g' : Packet}
variable (p) [LPBase p] (k : ℝ)

lemma pair (hf : Samples X r f f' M a) (hg : Samples X r g g' N b) (hr : 1 / 8 ≤ r) :
    ‖pair p k f g X - pair p k f' g' X‖ ≤ p.hard ^ 2 * (a * N + (a + M) * b) := by
  have hc {f g : Packet} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun x => cross (f x) (g x)) :=
    ((crossCLM ℂ).continuous.comp hf).clm_apply hg
  refine norm_pin_sub_le p _ (hc hf.cont hg.cont) (hc hf.cont' hg.cont') (fun t u ht hu => ?_)
  have ht := ht.trans hr; have hu := hu.trans hr
  rw [← seat]
  let Y := seat X t u
  have he : ‖f' Y‖ ≤ a + M := norm_link (rev (hf.error t u ht hu)) (hf.small t u ht hu)
  have bound {u v : C3} {a b : ℝ} (ha : ‖u‖ ≤ a) (hb : ‖v‖ ≤ b) : ‖cross u v‖ ≤ a * b :=
    (norm_cross_le ..).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  refine err_link (y := cross (f' Y) (g Y)) ?_ ?_
  · rw [← cross_sub_left]
    exact bound (hf.error t u ht hu) (hg.small t u ht hu)
  · rw [← cross_sub_right]
    exact bound he (hg.error t u ht hu)

lemma px (hf : Samples X 2 f f' M a) :
    Samples X 1 (p.px k f) (p.px k f') (p.hard * M) (p.hard * a) := by
  have es (t u v : ℝ) : seat X t u + v • unitVec 0 = seat X (t + v) u := by
    simp [seat, add_smul, add_assoc]
  have add {t v : ℝ} (ht : |t| ≤ 1) (hv : |v| ≤ 1 / 8) : |t + v| ≤ 2 :=
    (abs_add_le ..).trans ((add_le_add ht hv).trans (by norm_num))
  refine ⟨continuous_px p k hf.cont, continuous_px p k hf.cont', ?_, ?_⟩
  · intro t u ht hu
    refine p.norm_band1_le _ (fun v hv => ?_)
    rw [es]
    exact hf.small _ _ (add ht hv) (hu.trans (by norm_num))
  · intro t u ht hu
    unfold TierBudgets.px
    rw [← p.band_sub _ _ hf.cont hf.cont']
    refine p.norm_band1_le _ (fun v hv => ?_)
    rw [es]
    exact hf.error _ _ (add ht hv) (hu.trans (by norm_num))

end Samples

structure Scanned (s : Setting p) (X : R3) (keep : R2 → Prop) (u W : R3 → R3) : Prop where
  w_sieve : Sieve p .xy X W keep (p.b ^ 10)
  u_sieve : Sieve p .xy X u keep (s.μ * p.b ^ 10)
  u_bound : ∀ z ∈ cube2 2, ‖plot .xy X u z‖ ≤ s.μ * p.b ^ (-3 : ℝ)
  w_bound : ∀ y ∈ closedBall X 4, ‖W y‖ ≤ p.b ^ (-3 : ℝ)
  u_cont : Continuous u
  w_cont : Continuous W

variable [LPGood p] {s : Setting p} {keep : R2 → Prop} {u W : R3 → R3}

lemma Scanned.pairs (h : Scanned s X keep u W) (hp : Paid p s.μ) (k : ℝ) :
    let f := ofRealVec ℂ ∘ u
    let g := ofRealVec ℂ ∘ W
    ∃ c d : Chord p X keep,
      ‖pair p k f g X - pair p k c.song d.song X‖ ≤ s.μ * p.b ^ 5 ∧
      ‖pair p k (p.px k f) (p.px k g) X -
        pair p k (p.px k c.song) (p.px k d.song) X‖ ≤ s.μ * p.b ^ 5 := by
  intro f g
  obtain ⟨c, hc⟩ := sieve_xy h.u_sieve
  obtain ⟨d, hd⟩ := sieve_xy h.w_sieve
  have hf : Samples X 2 f c.song (s.μ * p.b ^ (-3 : ℝ)) (s.μ * p.b ^ 10) := by
    refine ⟨(ofRealVec ℂ).continuous.comp h.u_cont, c.cont, fun t v ht hv => ?_, hc⟩
    simpa [plot_seat, f] using h.u_bound _ (mem_cube ht hv)
  have hg : Samples X 2 g d.song (p.b ^ (-3 : ℝ)) (p.b ^ 10) := by
    refine ⟨(ofRealVec ℂ).continuous.comp h.w_cont, d.cont, fun t v ht hv => ?_, hd⟩
    have hy : seat X t v ∈ closedBall X 4 :=
      cb_subset (mem_add_cb hv 1) (by norm_num) (mem_add_cb ht 0)
    simpa [g] using h.w_bound _ hy
  refine ⟨c, d, (hf.pair p k hg (by norm_num)).trans ?_,
    ((hf.px p k).pair p k (hg.px p k) (by norm_num)).trans ?_⟩ <;>
    payfund [hp.pos]

variable {Λ : Finset ℝ} {j : ℕ} {k : ℝ}

omit [LPGood p] in
lemma read_cross (s : Setting p) (k : ℝ) (u W : R3 → R3) (X : R3) :
    read s k (fun x => cross (u x) (W x)) X =
      s.μ⁻¹ • pair p k (ofRealVec ℂ ∘ u) (ofRealVec ℂ ∘ W) X := by
  simp only [read_apply, pair, Function.comp_def, cross_ofRealVec]

lemma leak_heat (hp : Paid p s.μ) (h : ListOK p Λ) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0)
    {b} (hs : Scanned s X (OnDiag p Λ j b) u W) :
    ‖read s (carrier p j k) (fun x => cross (u x) (W x)) X‖ ≤ p.b := by
  rw [read_cross, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp.pos)]
  obtain ⟨c, d, e, _⟩ := hs.pairs hp (carrier p j k)
  unfold Paid at hp
  payfund [hp, norm_link e (pair_heat h hk hne c d)]

/-- Matched pair test: may insert projection at the undoubled x-frequency
on *both* factors. -/
lemma leak_talk (hp : Paid p s.μ) (h : ListOK p Λ) (hk : k ∈ Λ) (hne : carrier p j k ≠ 0)
    (hs : Scanned s X (OnEither p Λ j) u W) :
    ‖read s (carrier p j k) (fun x => cross (u x) (W x)) X -
      matchSource s (carrier p j k) u W X‖ ≤ p.D ^ 10 := by
  simp only [read_cross, matchSource, proj_one, Pi.smul_apply, ← pair.eq_1, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp.pos)]
  obtain ⟨c, d, e, e'⟩ := hs.pairs hp (carrier p j k)
  unfold Paid at hp
  payfund [hp, err_link e (err_link (pair_talk h hk hne c d) (rev e'))]

end Leaks

end VorticityPreparation.LayerGeneration.Purify.Raw

end

end OAI.MathematicalPhysics.NavierStokes
