module

public import OAI.Analysis.AsymptoticField.FourierTransform.Multiplier
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.CIWidth
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Local band synthesis

Exact vertical Fourier synthesis used in Paper III in the RX and RR
arguments. In the Colombeau field the imprints of the two uncertainty
scales are sharp:

* The spatially windowed test at wave number ξ vanishes when
  data rate and window bandwidth are both < ‖ξ‖.
* Integrating such tests with a frequency cutoff of width H (strictly
  larger in norm than the bandwidth) acts by a spatial kernel supported at scale
  ‖H‖⁻¹, independent of the choice of bandwidth.

Low or high band? A smooth low pass and its successive differences
are both synthesized by single integrals over nonnegative frequencies,
but for the differences the integral need only cover a narrow band.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical.Shannon

open Analysis.AsymptoticField Set Filter
open scoped FastCol Topology

variable [Scale]

section

/-! ## Spatial and frequency kernels -/

/-- Spatial integration interval when
testing at bandwidth `L`. -/
def strip (L : 𝓡) := uIcc (-L⁻¹) L⁻¹

/-- Zone containing the strip. -/
def zone (L : 𝓡) := {x : 𝓡 | ‖x‖ ≤ ‖L‖⁻¹}

/-- Unit cutoff defining the spatial window. -/
def window := ccut (1 / 2)

/-- Windowed data in one channel; we'll take `cft` of this. -/
def masked (f : 𝓡 → AsymptoticVector3) (L : 𝓡) (i : Fin 3) (x : 𝓡) : 𝓒 :=
  (window (L * x) * f x i : 𝓡)

/-- Real packet test, in physical length normalization. -/
def signal (L ξ : 𝓡) (f : 𝓡 → AsymptoticVector3) :=
  intervalIntegral (-L⁻¹) L⁻¹ fun x => (cre (wave (-ξ * x)) * window (L * x)) • f x

def kappa : 𝓡 := (2 * cpi)⁻¹
def kernel (H x : 𝓡) := kappa * cre (cft (fun y => ccut H y) x)
def weight (H ξ : 𝓡) := 2 * kappa * ccut H ξ

/-- The vertical low pass (requires input only in a neighborhood). -/
def low (H : 𝓡) (f : 𝓡 → AsymptoticVector3) := whole fun x => kernel H x • f x

variable {H L a b x : 𝓡}

lemma norm_inside {D : ℝ} (h : x ∈ uIcc a b) (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) :
    ‖x‖ ≤ D := by
  rw [← sub_add_cancel x a]
  trop [col_step h, ha, hb]

lemma mem_zone (h : x ∈ strip L) : x ∈ zone L :=
  show ‖x‖ ≤ ‖L‖⁻¹ from norm_inside h (by simp) (by simp)

lemma window_regular : Regular window := regular_ccut _
lemma window_zero (h : 1 / 2 ≤ |x|) : window x = 0 := ccut_eq_zero (by norm_num) h
lemma window_one (h : ‖x‖ < 1) : window x = 1 :=
  ccut_eq_one_of_lt (by norm_num) (by trop [h])
lemma window_jet (x) : JetBound {v | ‖v‖ ≤ 1} window x 1 :=
  (cjet_ccut (by norm_num : (0 : 𝓡) < 1 / 2) x).mono_set fun v h => le_max_of_le_right (by
    change ‖v‖ ≤ 1 at h; change ‖v‖ ≤ ‖(1 / 2 : 𝓡)‖; trop [h])

lemma window_support (hL : 0 < L) (hx : L⁻¹ / 2 ≤ |x|) : window (L * x) = 0 := by
  apply window_zero
  rw [abs_mul, abs_of_pos hL]
  simpa [← mul_div_assoc, hL.ne'] using mul_le_mul_of_nonneg_left hx hL.le

lemma scaled_window_jet (L x) :
    JetBound {v | ‖v‖ * ‖L‖ ≤ 1} (fun z => window (L * z)) x 1 := by
  have g : MapsTo (L * ·) {v | ‖v‖ * ‖L‖ ≤ 1} {v | ‖v‖ ≤ 1} :=
    fun v h => show ‖L * v‖ ≤ 1 by rw [norm_mul, mul_comm]; exact h
  simpa using (window_jet _).comp_affine_one (x := x) 0 L g

lemma window_rim (hL : 0 < L)
    (hx : ‖x - -L⁻¹‖ < ‖L‖⁻¹ ∨ ‖x - L⁻¹‖ < ‖L‖⁻¹) :
    window (L * x) = 0 := by
  apply window_support hL
  suffices ∀ a : 𝓡, ‖x - a‖ < ‖L‖⁻¹ → |a| = L⁻¹ → L⁻¹ / 2 ≤ |x| by
    rcases hx with h | h <;> exact this _ h (by simp [abs_of_pos hL])
  intro a h ha
  have small : |x - a| < L⁻¹ / 2 := col_abs_lt (by positivity) (by simpa)
  rw [← sub_half L⁻¹, sub_le_comm]
  exact le_trans (by simpa only [abs_sub_comm a x, ha] using abs_sub_abs_le_abs_sub a x) small.le

private lemma norm_kappa : ‖kappa‖ = 1 := by
  simp [kappa]

private lemma cre_icft (g : 𝓡 → 𝓒) :
    cre (icft g 0) = kappa * cre (whole g) := by
  rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, kappa, map_inv₀]
  simp only [icft_eq, neg_zero, cft_apply_zero, FT.κ]

lemma weight_regular (H) : Regular (weight H) := .mul (.const _) (regular_ccut _)

lemma norm_weight (hH : 0 < H) (x) : ‖weight H x‖ ≤ 1 := by
  unfold weight; trop [norm_kappa, (cjet_ccut hH x).norm]

lemma kernel_regular (hH : 0 < H) : Regular (kernel H) :=
  .mul (.const _) (test_ccut hH).cft.reg.cre

private lemma short_cft (hH : 0 < H) : Short (cft fun y => ccut H y) ‖H‖⁻¹ :=
  (band_ccut hH).short_cft (test_ccut hH) (by positivity)

lemma short_kernel (hH : 0 < H) : Short (kernel H) ‖H‖⁻¹ :=
  fun _ h => by simp [kernel, short_cft hH h]

lemma kernel_jet (hH : 0 < H) (x) :
    JetBound {v | ‖v‖ * ‖H‖ ≤ 1} (kernel H) x ‖H‖ := by
  have s : Short (fun y => (ccut H y : 𝓒)) ‖H‖ :=
    fun _ h => by simp [short_ccut hH h]
  have j := s.jetBound_cft (test_ccut hH).reg.ni
    (s.weighted_bound fun y => by simpa using (cjet_ccut hH y).norm) x
  exact ((JetBound.const kappa).mul j.cre).mono (by trop [norm_kappa])

lemma low_ci (hH : 0 < H) (hL : 0 < L) (gap : ‖L‖ < ‖H‖)
    {f} (hf : NearlyInternalOn f (zone L)) :
    HasCI (-L⁻¹) L⁻¹ (fun x => kernel H x • f x) (low H f) := by
  have s : Short (fun x => kernel H x • f x) ‖H‖⁻¹ :=
    fun _ h => by simp only [short_kernel hH h, zero_smul]
  have g : ‖H‖⁻¹ < ‖L‖⁻¹ := by trop [gap, norm_pos_iff.mpr hL.ne']
  have w := s.whole_of_local g ((kernel_regular hH).ni.onSet.smul
    (hf.mono fun _ hx => (show _ < ‖L‖⁻¹ from hx).le))
  exact ⟨w.on, (w.eq_intervalIntegral s (inv_pos.mpr hL) (by rwa [norm_inv])).symm⟩

/-! ## Trimming integrals -/

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : 𝓡 → Y} {c : 𝓡}

lemma intervalIntegral_front (hf : NearlyInternalOn f (uIcc b c)) (h : ∀ x ∈ uIcc a b, f x = 0) :
    intervalIntegral a c f = intervalIntegral b c f := by
  have hz : NearlyInternalOn f (uIcc a b) := (.congr (.const 0) fun x hx => h x hx)
  rw [← intervalIntegral_add_adjacent hz hf, intervalIntegral_eq_zero_of_uIcc h, zero_add]

lemma intervalIntegral_back (hf : NearlyInternalOn f (uIcc a b)) (h : ∀ x ∈ uIcc b c, f x = 0) :
    intervalIntegral a c f = intervalIntegral a b f := by
  have hz : NearlyInternalOn f (uIcc b c) := (.congr (.const 0) fun x hx => h x hx)
  rw [← intervalIntegral_add_adjacent hf hz, intervalIntegral_eq_zero_of_uIcc h, add_zero]

/-- Small translations through a kernel don't require changing
the integration interval when there's a support margin. -/
lemma recenter {D : ℝ} (hf : NearlyInternalOn f {x | ‖x‖ ≤ D})
    (ha : ‖a‖ ≤ D) (hb : ‖b‖ ≤ D) (hz : ∀ x, ‖x - a‖ < D ∨ ‖x - b‖ < D → f x = 0)
    (hc : ‖c‖ < D) :
    intervalIntegral a b f = intervalIntegral a b (fun x => f (c + x)) := by
  rw [intervalIntegral_comp_add_left
    (hf.mono fun _ h => norm_inside h (by trop [ha, hc]) (by trop [hb, hc]))]
  have zeros d x (hx : x ∈ uIcc d (c + d)) : ‖x - d‖ < D :=
    (col_step hx).trans_lt (by simpa)
  symm
  exact (intervalIntegral_front (hf.mono fun _ h => norm_inside h ha (by trop [hb, hc]))
    (fun x h => hz x (.inl (zeros _ _ (by rwa [uIcc_comm]))))).trans
    (intervalIntegral_back (hf.mono fun _ h => norm_inside h ha hb) fun x h => hz x
      (.inr (zeros _ _ h)))

private lemma whole_has (hf : Whole f) (hz : ∀ x, a ≤ |x| → f x = 0) :
    HasCI (-a) a f (whole f) := by
  refine ⟨hf.on, Eq.symm ?_⟩
  exact hf.eq_intervalIntegral_of_support fun x hx => abs_le.mp (le_of_not_gt fun g => hx (hz x g.le))

lemma intervalIntegral_even (hf : NearlyInternal f) (he : ∀ x, f (-x) = f x) (a) :
    intervalIntegral (-a) a f = intervalIntegral 0 a (fun x => (2 : 𝓡) • f x) := by
  have u := intervalIntegral_comp_neg (a := 0) (b := a) hf.onSet
  simp only [neg_zero, he] at u
  rw [← intervalIntegral_add_adjacent (b := 0) hf.onSet hf.onSet, intervalIntegral_symm hf.onSet, ← u,
    intervalIntegral_smul hf.onSet, two_smul 𝓡]

end

/-! ## Analyzing a vertical line -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

lemma ni_signal {S : Set X} {f : X → 𝓡 → AsymptoticVector3} {ξ : X → 𝓡}
    (hf : NearlyInternalOn (Function.uncurry f) (S ×ˢ zone L)) (hξ : NearlyInternalOn ξ S) :
    NearlyInternalOn (fun p => signal L (ξ p) (f p)) S := by
  apply NearlyInternalOn.intervalIntegral_const
  have hs := hf.mono (prod_mono_right (s := S) (show strip L ⊆ zone L from fun _ => mem_zone))
  exact ((hξ.liftLeft.neg.mul (.snd .id)).wave.cre.mul
    (window_regular.ni.after (.mul (.const _) (.snd .id)))).smul hs

end

variable {f : 𝓡 → AsymptoticVector3}

lemma signal_even (f) (L ξ) : signal L (-ξ) f = signal L ξ f := by
  apply intervalIntegral_congr
  intro x _
  simp only [neg_neg, neg_mul]
  rw [← star_wave, cre_star]

/-- Behavior of a channel on a vertical segment. Parameters in valuation:
segment radius and rate. -/
structure Line (f : 𝓡 → AsymptoticVector3) (R r : ℝ) : Prop where
  reg : RegularOn f {x | ‖x‖ < R}
  bounds : ∃ A, ∀ x : 𝓡, ‖x‖ < R → JetBound {v | ‖v‖ * r ≤ 1} f x A

namespace Line

variable {R r : ℝ} (hf : Line f R r) (hL : 0 < L) (fit : ‖L‖⁻¹ < R)
include hf fit

lemma ni : NearlyInternalOn f (zone L) := hf.reg.ni.mono fun _ h => lt_of_le_of_lt h fit
lemma ni_freq : NearlyInternal (fun ξ => signal L ξ f) :=
  ni_signal (hf.ni fit).liftRight .id

include hL

private lemma transform (i) :
    Test (masked f L i) ∧ Short (cft (masked f L i)) (max ‖L‖ r) := by
  have s : Short (masked f L i) ‖L‖⁻¹ := by
    intro x hx
    have hz : Short (fun x => window (L * x)) ‖L‖⁻¹ := by
      simpa [window] using (short_ccut (by norm_num : (0 : 𝓡) < 1 / 2)).comp_scale hL.ne'
    simp [masked, hz hx]
  have reg := s.regular_of_local fit
    (((window_regular.after (.mul (.const L) .id)).mul (hf.reg.apply i)).ofReal)
  have b : FourierTransform.Band (masked f L i) (max ‖L‖ r) := by
    obtain ⟨A, h⟩ := hf.bounds
    refine ⟨max A 0, fun x => ?_⟩
    rcases lt_or_ge ‖L‖⁻¹ ‖x‖ with h' | h'
    · exact s.cjet_of_lt h' (le_max_right ..)
    let P := {v : 𝓡 | ‖v‖ * max ‖L‖ r ≤ 1}
    have j : JetBound P (fun y => f y i) x A :=
      ((h _ (h'.trans_lt fit)).apply i).mono_set fun v hv =>
        (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg v)).trans hv
    have w : JetBound P (fun y => window (L * y)) x 1 :=
      (scaled_window_jet _ _).mono_set fun v hv =>
        (mul_le_mul_of_nonneg_left (le_max_left ..) (norm_nonneg v)).trans hv
    exact (w.mul j).ofReal.mono (by simp)
  have t : Test (masked f L i) := ⟨reg, ⟨_, s⟩, _, b⟩
  exact ⟨t, b.short_cft t (le_max_of_le_left (norm_nonneg _))⟩

omit hf fit in
private lemma mask_zero {i x} (h : L⁻¹ ≤ |x|) : masked f L i x = 0 := by
  simp [masked, window_support hL ((half_le_self (by positivity)).trans h)]

lemma spectrum (i ξ) :
    HasCI (-L⁻¹) L⁻¹ (fun x => wave (-ξ * x) * masked f L i x)
      (cft (masked f L i) ξ) :=
  whole_has ((hf.transform hL fit i).1.whole.modulate _)
    (fun _ h => by rw [mask_zero hL h, mul_zero])

lemma signal_apply (ξ i) :
    signal L ξ f i = cre (cft (masked f L i) ξ) := by
  have hw : NearlyInternalOn (fun x => window (L * x)) (strip L) :=
    window_regular.ni.after (.mul (.const _) .id)
  have hp : NearlyInternalOn (fun x => wave (-ξ * x)) (strip L) := .wave (.mul (.const _) .id)
  have hn : NearlyInternalOn f (strip L) := (hf.ni fit).mono fun _ => mem_zone
  refine (((hp.cre.mul hw).smul hn).hasCI.get i).equal ((hf.spectrum hL fit i ξ).map cre) ?_
  intro x _
  simp [masked, cre_mul, cim_mul, mul_assoc]

/-- Neither signal nor window can see such frequencies. -/
lemma vanish {ξ} (large : max ‖L‖ r < ‖ξ‖) (i) :
    cft (masked f L i) ξ = 0 := (hf.transform hL fit i).2 large

variable (hH : 0 < H) (gap : ‖L‖ < ‖H‖)
include hH gap

/-- The master identity: vertical low pass via the frequency integral
against the windowed transform. The flexibility to choose `L` for
each band is crucial. -/
private lemma master (i) :
    low H f i =
      cre (icft (fun ξ => ccut H ξ * cft (masked f L i) ξ) 0) := by
  rw [cre_icft]
  have s := test_ccut hH
  have t := (hf.transform hL fit i).1.whole
  rw [← whole_cft_mul s.whole t]
  let g x := cft (fun y => ccut H y) x * masked f L i x
  have w : Whole g := t.mul_left s.cft.reg.ni
  have e := whole_has w (a := L⁻¹) fun x hx => by
    simp only [g, mask_zero hL hx, mul_zero]
  refine ((low_ci hH hL gap (hf.ni fit)).get i).equal ((e.map cre).smul kappa) (fun x _ => ?_)
  rcases lt_or_ge ‖H‖⁻¹ ‖x‖ with hx | hx
  · simp [short_kernel hH hx, g, short_cft hH hx]
  · have hz : window (L * x) = 1 := window_one (by trop [hx, gap])
    simp [kernel, g, masked, hz, cre_mul, mul_assoc]

-- By Fourier inversion. We don't see either cutoff: after eliminating
-- the frequency cutoff, the whole integral only sees the data at zero.
private lemma reproduce_gap (hr : r < ‖H‖) : low H f = f 0 := by
  funext i
  rw [hf.master hL fit hH gap]
  let g := masked f L i
  obtain ⟨t, s⟩ := hf.transform hL fit i
  have e (ξ) : (ccut H ξ : 𝓒) * cft g ξ = cft g ξ := by
    rcases lt_or_ge ‖ξ‖ ‖H‖ with h | h
    · rw [ccut_eq_one_of_lt hH h]; simp
    · have hx : cft g ξ = 0 := s ((max_lt gap hr).trans_le h)
      rw [hx, mul_zero]
  have t₀ : window 0 = 1 := window_one (by simp)
  rw [show _ = cft g from funext e, t.icft_cft]
  simp [masked, t₀]

omit hL fit gap in
/-- Low pass exactly reproduces signals of strictly lower rate. -/
lemma reproduce (fit' : ‖H‖⁻¹ < R) (hr : r < ‖H‖) : low H f = f 0 := by
  obtain ⟨a, ha, ha'⟩ := exists_between fit'
  have hp := norm_pos_iff.mpr hH.ne'
  have ap : 0 < a := (inv_pos.mpr hp).trans ha
  obtain ⟨L, pos, h⟩ := exists_col_pos (inv_pos.mpr ap)
  exact hf.reproduce_gap pos (by rwa [h, inv_inv]) hH (by rw [h]; trop [ha, hp, ap]) hr

lemma base :
    low H f = intervalIntegral 0 H fun ξ => weight H ξ • signal L ξ f := by
  let F ξ := (kappa * ccut H ξ) • signal L ξ f
  have ni : NearlyInternal F :=
    ((NearlyInternalOn.const kappa).mul (regular_ccut _).ni).smul (hf.ni_freq fit)
  have even ξ : F (-ξ) = F ξ := by simp [F, ccut_neg, signal_even]
  have e ξ : weight H ξ • signal L ξ f = (2 : 𝓡) • F ξ := by
    simp [F, weight, mul_smul]
  rw [funext e, ← intervalIntegral_even ni even]
  funext i
  rw [hf.master hL fit hH gap, cre_icft]
  let g ξ := (ccut H ξ : 𝓒) * cft (masked f L i) ξ
  have w : Whole g := (test_ccut hH).whole.mul_right (hf.transform hL fit i).1.cft.reg.ni
  have e := whole_has w (a := H) fun ξ hx => by simp [g, ccut_eq_zero hH hx]
  refine ((e.map cre).smul kappa).equal ((hasCI (-H) H ni).get i) (fun ξ _ => ?_)
  simp [F, g, cre_mul, hf.signal_apply hL fit, mul_assoc]

lemma band {U} (h : H ≤ U) :
    low U f - low H f =
      intervalIntegral (H / 2) U fun ξ => (weight U ξ - weight H ξ) • signal L ξ f := by
  have pu : 0 < U := hH.trans_le h
  have m := norm_mono hH.le h
  let g J ξ := weight J ξ • signal L ξ f
  have ni J (S) : NearlyInternalOn (g J) S :=
    ((weight_regular J).ni.smul (hf.ni_freq fit)).onSet
  have e : intervalIntegral 0 U (g H) = intervalIntegral 0 H (g H) := by
    apply intervalIntegral_back (ni H _)
    intro ξ hx
    rw [uIcc_of_le h] at hx
    simp [g, weight, ccut_eq_zero hH (hx.1.trans (le_abs_self _))]
  rw [hf.base hL fit hH gap, hf.base hL fit pu (gap.trans_le m)]
  change intervalIntegral 0 U (g U) - intervalIntegral 0 H (g H) = _
  rw [← e, ← intervalIntegral_sub (ni _ _) (ni _ _)]
  simp only [sub_smul]
  refine intervalIntegral_front ((ni U _).sub (ni H _)) (fun ξ hx => ?_)
  rw [uIcc_of_le (half_pos hH).le] at hx
  have ht : |ξ| ≤ H / 2 := by rw [abs_of_nonneg hx.1]; exact hx.2
  simp [g, weight, ccut_eq_one hH ht, ccut_eq_one pu (ht.trans (by gcongr))]

end Line

/-! ## Summing bands -/

open Real (exp)

/-- A bin of frequencies. -/
structure Bin where
  a : 𝓡
  b : 𝓡
  amp : 𝓡 → 𝓡

namespace Bin

def I (b : Bin) := uIcc b.a b.b

structure Ok (b : Bin) (h : ℝ) : Prop where
  weight : NearlyInternal b.amp
  cost (ξ) : ‖b.amp ξ‖ ≤ 1
  mass : ‖b.b - b.a‖ ≤ exp h
  cap : ∀ ξ ∈ b.I, ‖ξ‖ ≤ exp h

def High (b : Bin) (h : ℝ) : Prop := ∀ ξ ∈ b.I, exp h ≤ ‖ξ‖

def scan (b : Bin) (L : 𝓡) (f : 𝓡 → AsymptoticVector3) :=
  intervalIntegral b.a b.b fun ξ => b.amp ξ • signal L ξ f

def floor (h : ℝ) : Bin := ⟨0, cpowN h, weight (cpowN h)⟩

lemma floor_ok (h) : (floor h).Ok h :=
  ⟨(weight_regular _).ni, norm_weight (cpowN_pos h), by simp [floor, norm_cpowN],
    fun _ hξ => norm_inside hξ (by simp [floor]; positivity) (by simp [floor, norm_cpowN])⟩

variable {h u : ℝ}

private def band (h u : ℝ) : Bin :=
  ⟨cpowN h / 2, cpowN u, weight (cpowN u) - weight (cpowN h)⟩

private lemma band_ok (hu : h < u) : (band h u).Ok u := by
  have ha : ‖(band h u).a‖ ≤ exp u := by simpa [band, norm_cpowN] using hu.le
  have hb : ‖(band h u).b‖ ≤ exp u := (norm_cpowN _).le
  refine ⟨(weight_regular _).ni.sub (weight_regular _).ni, fun ξ => ?_, by trop [ha, hb],
    fun _ h => norm_inside h ha hb⟩
  dsimp [band]
  trop [norm_weight (cpowN_pos h) ξ, norm_weight (cpowN_pos u) ξ]

private lemma band_high (hu : h < u) : (band h u).High h := by
  intro ξ (hξ : ξ ∈ uIcc (cpowN h / 2) (cpowN u))
  rw [uIcc_of_le ((half_le_self (cpowN_pos h).le).trans (cpowN_le.mpr hu.le))] at hξ
  simpa [norm_cpowN] using norm_mono (half_pos (cpowN_pos h)).le hξ.1

end Bin

lemma Line.floor {R r : ℝ} (hf : Line f R r)
    (h : ℝ) (hL : 0 < L) (fit : ‖L‖⁻¹ < R) (gap : ‖L‖ < exp h) :
    low (cpowN h) f = (Bin.floor h).scan L f :=
  hf.base hL fit (cpowN_pos _) (by rwa [norm_cpowN])

/-- To recover a high tail under an additive estimate, suffices to recover
single bins, with multiplicative step in frequency of norm as close to
one as desired.
`margin` is the log-frequency gap to the bandwidth. -/
theorem tail {X : Type} {S : Set X} {R r floor margin step : ℝ}
    {src : X → 𝓡 → AsymptoticVector3} {P : (X → AsymptoticVector3) → Prop} {g : X → AsymptoticVector3}
    (line : ∀ p ∈ S, Line (src p) R r)
    (fit : (exp (floor - margin))⁻¹ < R)
    (hm : 0 < margin) (hs : 0 < step)
    (bin : ∀ h, floor ≤ h → ∀ b : Bin, b.Ok (h + step) → b.High h →
      ∀ F, (∀ p ∈ S, F p = b.scan (cpowN (h - margin)) (src p)) → P F)
    (sum : ∀ F G, P F → P G → P (F + G))
    (hg : ∀ p ∈ S, g p = src p 0 - low (cpowN floor) (src p)) : P g := by
  let pass (h : ℝ) p := low (cpowN h) (src p)
  have diff h (hh : floor ≤ h) F (e : ∀ p ∈ S, F p = pass (h + step) p - pass h p) : P F := by
    have lt : h < h + step := lt_add_of_pos_right _ hs
    refine bin h hh _ (Bin.band_ok lt) (Bin.band_high lt) F (fun p hp => ?_)
    rw [e p hp]
    refine (line p hp).band (cpowN_pos _) ?_ (cpowN_pos _) ?_ (cpowN_le.mpr lt.le)
    · rw [norm_cpowN]; exact lt_of_le_of_lt (by gcongr) fit
    · simpa [norm_cpowN]
  -- Backward induction: already at top if r ≤ h (since r < exp h).
  obtain ⟨n, hn⟩ := Archimedean.arch (r - floor) hs
  suffices ∀ h, floor ≤ h → r - h ≤ n • step →
      ∀ F, (∀ p ∈ S, F p = src p 0 - pass h p) → P F from
    this _ le_rfl hn _ hg
  clear hn
  induction n with
  | zero =>
    intro h hh hn F e
    refine diff h hh F (fun p hp => ?_)
    rw [e p hp]
    dsimp [pass]
    rw [(line p hp).reproduce (cpowN_pos (h + step))]
    · rw [norm_cpowN]
      have : floor - margin ≤ h + step := by linarith only [hs, hm, hh]
      exact lt_of_le_of_lt (by gcongr) fit
    · rw [norm_cpowN]
      rw [zero_nsmul] at hn
      linarith only [hn, hs, Real.add_one_le_exp (h + step)]
  | succ n ih =>
    intro h hh hn F e
    let G := pass (h + step) - pass h
    rw [← sub_add_cancel F G]
    refine sum _ _ (ih (h + step) (hh.trans (by simp [hs.le])) ?_ _ ?_)
      (diff h hh G (fun _ _ => rfl))
    · rwa [← sub_sub, sub_le_iff_le_add, ← succ_nsmul]
    · intro p hp; simp [G, e p hp]

end

/-! ## A convenience for affine pullbacks (jets) -/

section
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀] [Model Z Z₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Affine map, with linear part, unbundled. For jet substitution
(`along`) without having to set up specific linear maps. -/
def IsAffine (p L : X → Y) : Prop :=
  ∀ x (t : 𝓡) v, p (x + t • v) = p x + t • L v

namespace IsAffine
variable {p L : X → Y} (h : IsAffine p L)
include h

omit [Model X X₀] [Model Y Y₀]

lemma apply (x) : p x = p 0 + L x := by simpa using h 0 1 x

lemma linear : IsLinearMap 𝓡 L where
  map_add u v := by
    apply add_left_cancel (a := p 0)
    rw [← h.apply, ← add_assoc, ← h.apply]
    simpa using h u 1 v
  map_smul t v := by
    apply add_left_cancel (a := p 0)
    rw [← h.apply]
    simpa using h 0 t v

end IsAffine

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]

lemma IsAffine.reg {p L : X → Y} (h : IsAffine p L) : Regular p := by
  rw [funext h.apply]
  exact (RegularOn.const _).add (RegularOn.id.linear (h.linear.mk' L))

lemma along {P : Set X} {Q : Set Y} {x : X} {A : ℝ} {f : Y → Z}
    (p L : X → Y) (j : JetBound Q f (p x) A) (h : IsAffine p L) (hm : MapsTo L P Q) :
    JetBound P (fun y => f (p y)) x A := by
  rw [funext h.apply]
  rw [h.apply] at j
  exact j.comp_affine _ (h.linear.mk' L).toContinuousLinearMap hm

end
end PressureFeedback.Vertical.Shannon

end

end OAI.MathematicalPhysics.NavierStokes
