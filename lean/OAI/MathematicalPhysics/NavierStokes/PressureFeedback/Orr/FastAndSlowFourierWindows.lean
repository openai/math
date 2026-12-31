module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Saw.Exponential
public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Integral


open OAI.Analysis.AsymptoticField OAI.Analysis.AsymptoticField.FourierTransform
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

namespace Saw

variable {F : 𝓒 → 𝓒}
variable {a b w h u : 𝓡} {A : ℝ}

lemma slab_open (w h) : IsOpen (slab w h) := isOpen_Ioo.preimage cim.continuous

lemma floor_mem (hw : 0 < w) (hh : 0 < h) (x : 𝓡) : (x : 𝓒) ∈ slab w h :=
  ⟨by rw [cim_ofReal]; exact neg_lt_zero.mpr hw, by rw [cim_ofReal]; exact hh⟩

/-- Lamp plus a high-frequency threshold, `(h^3)⁻¹`. -/
structure Stream (w h a b : 𝓡) (F : 𝓒 → 𝓒) (A : ℝ) : Prop extends Lamp w a b F A where
  mirror : star (edge F) = edge F
  hpos : 0 < h
  hsmall : ‖h‖ < 1
  wsmall : ‖w‖ < ‖h‖ ^ 4

namespace Stream
variable (s : Stream w h a b F A)

def low (h : 𝓡) (F : 𝓒 → 𝓒) := win 0 (h ^ 3)⁻¹ (cft (edge F))
def high (w h : 𝓡) (F : 𝓒 → 𝓒) := win (h ^ 3)⁻¹ (w ^ 2)⁻¹ (cft (edge F))

include s

lemma reflect (ξ) : cft (edge F) (-ξ) = star (cft (edge F) ξ) := by
  simpa only [s.mirror, neg_neg] using cft_star s.whole (-ξ)

lemma support : Short (cft (edge F)) ‖w‖⁻¹ := by
  intro ξ hξ
  rcases lt_trichotomy 0 ξ with hp | rfl | hn
  · exact s.short_pos hp hξ
  · exact ((inv_nonneg.mpr (norm_nonneg w)).not_gt (by simpa using hξ)).elim
  · rw [← neg_neg ξ, s.reflect, s.short_pos (neg_pos.mpr hn) (by rwa [norm_neg]), star_zero]

lemma bottom : 0 < (h ^ 3)⁻¹ := inv_pos.mpr (pow_pos s.hpos _)
lemma top : (h ^ 3)⁻¹ ≤ (w ^ 2)⁻¹ :=
  (col_lt (inv_nonneg.mpr (sq_nonneg _))
    (by trop [s.wsmall, norm_pos_iff.mpr s.pos.ne', s.hsmall])).le

lemma bandlimit : ‖w‖⁻¹ < ‖(w ^ 2)⁻¹‖ := by trop [s.small, norm_pos_iff.mpr s.pos.ne']

omit s in
private lemma half {g : 𝓡 → 𝓒} (hg : NearlyInternal g) (he : ∀ x, g (-x) = star (g x)) (b : 𝓡) :
    cre (FT.κ * intervalIntegral (-b) b g) = cre (2 * FT.κ * intervalIntegral 0 b g) := by
  have hn x y : NearlyInternalOn g (uIcc x y) := hg.mono (subset_univ _)
  let f x := cre (FT.κ * g x)
  have eq x y : intervalIntegral x y f = cre (FT.κ * intervalIntegral x y g) :=
    (intervalIntegral_clm ((NearlyInternalOn.const FT.κ).mul (hn x y)) cre).trans
      (by rw [intervalIntegral_const_mul (hn x y)])
  have e x : f (-x) = f x := by
    unfold f
    rw [he, ← cre_star, star_mul', star_star, FT.star_κ]
  rw [← intervalIntegral_add_adjacent (hn _ 0) (hn _ _), mul_add, two_mul, add_mul, map_add, map_add,
    ← eq, ← eq]
  have hf x y : NearlyInternalOn f (uIcc x y) := ((NearlyInternalOn.const _).mul (hn x y)).cre
  have h : intervalIntegral 0 b f = -intervalIntegral 0 (-b) f := by
    simpa only [e, neg_zero] using intervalIntegral_comp_neg (a := 0) (b := b) (hf _ _)
  rw [intervalIntegral_symm (hf 0 _), ← h]

/-- Continuous Fourier inversion, rewritten on the two windows. -/
lemma recovered (x) :
    cre (edge F x) = cre (low h F x) + cre (high w h F x) := by
  let g (ξ) := wave (x * ξ) * cft (edge F) ξ
  have hf : Whole (cft (edge F)) := ⟨s.whole.regular_cft.ni, _, s.support⟩
  have hg : Whole g := hf.mul_left (((NearlyInternalOn.const x).mul NearlyInternalOn.id).wave)
  have he ξ : g (-ξ) = star (g ξ) := by
    unfold g
    rw [mul_neg, s.reflect, star_mul', star_wave]
  have inv := congrFun (s.whole.icft_cft hf) x
  rw [← inv, icft_eq]
  change cre (FT.κ * cft _ _) = _
  rw [cft, neg_neg]
  change cre (FT.κ * FourierTransform.whole g) = _
  rw [hg.eq_intervalIntegral (s.support.mul_left _) (s.bottom.trans_le s.top) s.bandlimit,
    half hg.ni he, ← hg.ni.intervalIntegral_adjacent
      (b := (h ^ 3)⁻¹) ordConnected_univ trivial trivial trivial,
    ← map_add]
  simp [g, high, low, win, phase_real, mul_add]

lemma low_small {z} (hz : z ∈ slab (h ^ 3) (h ^ 3)) :
    ∀ ξ ∈ uIcc (0 : 𝓡) (h ^ 3)⁻¹, -cim z * ξ ≤ 1 := by
  rw [uIcc_of_le s.bottom.le]
  rintro ξ ⟨hp, hξ⟩
  exact (mul_le_mul (neg_le.mp hz.1.le) hξ hp (pow_nonneg s.hpos.le _)).trans
    (mul_inv_cancel₀ (pow_ne_zero _ s.hpos.ne')).le

lemma low_hol : MovingDomain.Hol (low h F) (slab (h ^ 3) (h ^ 3)) :=
  hol_win (slab_open ..) (fun _ hz _ hξ => ExpOK.one.mono (s.low_small hz _ hξ))
    s.whole.regular_cft

lemma low_bound {z} (hz : z ∈ slab (h ^ 3) (h ^ 3)) : ‖low h F z‖ ≤ A :=
  s.bound_win (s.low_small hz)

lemma positive {ξ} (hξ : ξ ∈ uIcc (h ^ 3)⁻¹ (w ^ 2)⁻¹) : 0 < ξ := by
  rw [uIcc_of_le s.top] at hξ
  exact s.bottom.trans_le hξ.1

lemma high_bound {z} (hz : 0 ≤ cim z) : ‖high w h F z‖ ≤ A :=
  s.bound_win (fun _ hξ => (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hz) (s.positive hξ).le).trans zero_le_one)

/-- Exponential tail becomes zero. -/
lemma high_off {z} (hz : h ≤ cim z) : high w h F z = 0 := by
  have hp := s.hpos.trans_le hz
  have e ξ (hξ : ξ ∈ uIcc (h ^ 3)⁻¹ (w ^ 2)⁻¹) :
      phase z ξ * cft (edge F) ξ = 0 := by
    have hn := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (s.positive hξ)
    unfold phase
    rw [cexp_eq_zero hn, map_zero, mul_zero, zero_mul]
    rw [norm_mul, norm_neg]
    rw [uIcc_of_le s.top] at hξ
    trop [norm_mono s.hpos.le hz, norm_mono s.bottom.le hξ.1, s.hsmall, norm_pos_iff.mpr s.hpos.ne']
  rw [high, win, intervalIntegral_congr e]
  simp

/-- Continue high window upward and down through the critical height. -/
lemma continuation (hu : 0 < u) (he : brim w u) :
    ∃ G, MovingDomain.Hol G (slab u (2 * h)) ∧
      (∀ z, 0 ≤ cim z → G z = high w h F z) ∧
      ∀ z ∈ slab u (2 * h), ‖G z‖ ≤ A / ‖w‖ ^ 2 := by
  obtain ⟨g, hg, cg, eq⟩ := s.split_factor hu he
  let l := (h ^ 3)⁻¹
  let r := (w ^ 2)⁻¹
  -- Reach down by taking the weighted window (factor g) on a raised slab.
  let D := {z | 0 < cim z}
  have ho : IsOpen D := isOpen_Ioi.preimage cim.continuous
  have ok z (hz : z ∈ D) ξ (hξ : ξ ∈ uIcc l r) : -cim z * ξ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hz)) (s.positive hξ).le
  have hn := hg.ni.mono (subset_univ (uIcc l r))
  have hol : MovingDomain.Hol (win l r g) D :=
    hol_win ho (fun _ hz _ hξ => .of_nonpos (ok _ hz _ hξ)) hg
  have lift z (hz : z ∈ slab u (2 * h)) : z + MovingDomain.zz 0 u ∈ D := by
    simp only [D, mem_ofPred_eq, map_add, MovingDomain.cim_zz]
    linarith only [hz.1]
  refine ⟨fun z => win l r g (z + MovingDomain.zz 0 u), hol.comp
    ((Hol.id _).add (.const ..) (slab_open ..)) ho (slab_open ..) lift, ?_, ?_⟩
  · intro z hz
    unfold high win
    refine congrArg _ (intervalIntegral_congr (fun ξ hξ => ?_))
    have hp := (s.positive hξ).le
    rw [eq ξ hp]
    unfold phase
    have h1 : -cim z * ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hp
    have h2 : -u * ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hp
    rw [map_add, MovingDomain.cre_zz, add_zero, map_add, MovingDomain.cim_zz, neg_add, add_mul,
      cexp_add (.of_nonpos h1) (.of_nonpos h2), map_mul]
    ring
  · intro z hz
    have v := ok _ (lift z hz)
    rw [norm_win]
    refine (norm_intervalIntegral_le ((ni_phase (fun _ hξ => .of_nonpos (v _ hξ))).mul hn)
      (A := A) (fun ξ hξ => ?_)).trans ?_
    · rw [norm_mul, norm_phase]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_le (v ξ hξ))).trans (cg ξ)
    · suffices ‖r - l‖ ≤ ‖r‖ by
        refine (mul_le_mul_of_nonneg_right this s.fee).trans ?_
        unfold r
        rw [norm_inv, norm_pow, mul_comm, div_eq_mul_inv]
      exact norm_mono (sub_nonneg.mpr s.top) (sub_le_self _ s.bottom.le)

end Stream

end Saw

/-! ## Support and assembly -/

namespace Saw

variable {a b r w h : 𝓡} {f : 𝓡 → 𝓡} {A : ℝ}

/-- Build a crest, including the pulse estimate, from its continuations. -/
lemma crest (hw : 0 < w) (hh : 0 < h) (hf : MovingDomain.LineExtensionBound (band w) f A)
    (cont : ∀ u, w ≤ u → brim w u →
      ∃ F : 𝓒 → 𝓒, MovingDomain.Hol F (slab u (2 * h)) ∧
        (∀ x : 𝓡, cre (F x) = f x) ∧
        ∀ z ∈ slab u (2 * h),
          ‖F z‖ ≤ A / ‖w‖ ^ 2 ∧
          (0 ≤ cim z → ‖F z‖ ≤ A) ∧
          (cre z ∉ Icc a b ∨ h ≤ cim z → F z = 0)) :
    Crest w h a b f A := by
  obtain ⟨F, hol, eq, bd⟩ := cont w le_rfl (brim_self hw)
  have mem := floor_mem hw (mul_pos zero_lt_two hh)
  refine ⟨hf, fun t ht => ?_, fun x y => ?_, cont⟩
  · rw [← eq, (bd _ (mem t)).2.2 (.inl (by rwa [cre_ofReal])), map_zero]
  · -- Push the interval contour up to the top (short vertical sides).
    have ni : NearlyInternalOn (edge F) (uIcc x y) :=
      hol.reg.ni.comp NearlyInternalOn.id.ofReal (fun _ _ => mem _)
    have line (t s) (hs : s ∈ uIcc h 0) : MovingDomain.zz t s ∈ slab w (2 * h) := by
      rw [uIcc_of_ge hh.le] at hs
      constructor <;> rw [MovingDomain.cim_zz] <;> linarith only [hw, hh, hs.1, hs.2]
    have top (t) : F (MovingDomain.zz t h) = 0 :=
      (bd _ (line t h left_mem_uIcc)).2.2 (.inr (by simp))
    have side t : ‖intervalIntegral h 0 (fun s => F (MovingDomain.zz t s))‖ ≤ A * ‖h‖ := by
      have hn := hol.reg.ni.comp (by unfold MovingDomain.zz; fun_prop) (line t)
      rw [mul_comm]
      simpa using norm_intervalIntegral_le hn (fun s hs => (bd _ (line t s hs)).2.1 (by
        rw [uIcc_of_ge hh.le] at hs; rw [MovingDomain.cim_zz]; exact hs.1))
    have eq' : f = fun t => cre (edge F t) := (funext eq).symm
    rw [eq', intervalIntegral_clm ni]
    refine (norm_cre_le _).trans ?_
    have e := hol.rectangle (slab_open ..) (fun t (_ : t ∈ uIcc x y) => line t)
    simp only [top, intervalIntegral_const, smul_zero, sub_zero, MovingDomain.zz_zero] at e
    unfold edge
    rw [e, norm_mul, norm_cI, one_mul]
    exact um_sub (side y) (side x)

lemma reach_off {w d a b : 𝓡} (hw : 0 < w) (hd : w < d)
    (hf : MovingDomain.LineExtensionBound (band w) f A) (hc : ∀ x, x ∉ Icc a b → f x = 0)
    (z : 𝓒) (hz : z ∈ strip w univ) (hz' : cre z ∉ Ioo (a - d) (b + d)) :
    reach w f z = 0 := by
  refine (bandTall hw hf).reach_zero hz (fun t ht => hc _ (fun hx => hz' ?_))
  have hl : |t * w| < d := by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_lt_of_lt_one_left hw (MovingDomain.abs_lt_of_slit ht)).trans hd
  rw [abs_lt] at hl
  constructor <;> linarith only [hx.1, hx.2, hl.1, hl.2]

/-- Lifted cutoff. -/
lemma shade (hh : 0 < h) (hr : 0 < r) (hl : ‖h‖ < ‖r‖) (hs : ‖h‖ < 1) (a b) :
    ∃ c : 𝓡 → 𝓡, ∃ C,
      (∀ t ∈ Icc a b, c t = 1) ∧ MovingDomain.LineExtensionBound (band (h ^ 3)) c 1 ∧
      MovingDomain.Hol C (slab (2 * h) (2 * h)) ∧ (∀ t : 𝓡, C t = c t) ∧
      ∀ z ∈ slab (2 * h) (2 * h), ‖C z‖ ≤ 1 ∧ (cre z ∉ Icc (a - r) (b + r) → C z = 0) := by
  let d := 4 * h
  have hd : 0 < d := mul_pos (by norm_num) hh
  have hr' : 0 < r / 2 := half_pos hr
  have hd' : ‖d‖ < ‖r / 2‖ := by unfold d; trop [hl]
  have hd2 : h ^ 3 ≤ d := (col_lt hd.le (by unfold d; trop [hs, norm_pos_iff.mpr hh.ne'])).le
  have hc : MovingDomain.LineExtensionBound (band d) (visor a b (r / 2)) 1 :=
    loanBand hd hd' (visor_regular _ _ _) (visor_jet _)
  have ht := bandTall hd hc
  have hm : slab (2 * h) (2 * h) ⊆ strip d univ := by
    intro z hz
    refine ⟨trivial, 1 / 2, by norm_num, ?_⟩
    have two : fixed (2 : ℝ) = 2 := map_ofNat fixedHom 2
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, fixed_div, fixed_one, two]
    unfold d
    rw [show (1 : 𝓡) / 2 * (4 * h) = 2 * h by ring]
    exact (abs_lt.mpr hz).le
  refine ⟨_, _, fun _ => visor_one hr', hc.restrict (bandSub hd2),
    (ht.reach_hol hd.ne').mono hm, fun _ => ht.ground trivial,
    fun z hz => ⟨ht.bound (hm hz), fun hz' => ?_⟩⟩
  refine reach_off hd (col_lt hr'.le hd') hc
    (fun _ hx => visor_zero hr' (fun h => hx (Ioo_subset_Icc_self h)))
    z (hm hz) (fun he => hz' ?_)
  rw [sub_sub, add_assoc, add_halves] at he
  exact Ioo_subset_Icc_self he

lemma useStream {F : 𝓒 → 𝓒}
    (s : Stream w h (a - r) (b + r) F A) (hr : 0 < r) (hl : ‖h‖ < ‖r‖)
    (hf : MovingDomain.LineExtensionBound (band w) f A) (hc : ∀ t, t ∉ Icc a b → f t = 0)
    (he : ∀ t, cre (edge F t) = f t) :
    ∃ g, Crest w h (a - r) (b + r) g A ∧
      MovingDomain.LineExtensionBound (band w) (dirDerivWithin univ 1 (f - g)) (A / ‖h‖ ^ 3) := by
  obtain ⟨c, C, one, lc, hol, eq, bd⟩ := shade s.hpos hr hl s.hsmall a b
  let g (t : 𝓡) := c t * cre (Stream.high w h F t)
  have e t : (f - g) t = c t * cre (Stream.low h F t) := by
    dsimp only [g]
    rw [Pi.sub_apply, sub_eq_iff_eq_add, ← mul_add, ← s.recovered, he]
    by_cases ht : t ∈ Icc a b
    · rw [one _ ht, one_mul]
    · rw [hc _ ht, mul_zero]
  -- So f-g is cheap through the wide band; then g is cheap at the
  -- original width *by subtraction*, not by charging the extension.
  have low : MovingDomain.LineExtensionBound (band (h ^ 3)) (f - g) A := by
    simpa only [one_mul] using (lc.mul (loanSlab (pow_pos s.hpos _) s.low_hol
      (fun _ => s.low_bound))).congr (fun t _ => e t)
  have sub : (band w).Sub (band (h ^ 3)) :=
    bandSub (col_lt (pow_nonneg s.hpos.le _) (by trop [s.wsmall, s.hsmall])).le
  have lg : MovingDomain.LineExtensionBound (band w) g A :=
    (hf.sub_same (low.restrict sub)).congr (fun _ _ => by simp)
  refine ⟨g, crest s.pos s.hpos lg (fun u hu he' => ?_), ?_⟩
  · obtain ⟨G, hG, ground, bG⟩ := s.continuation (s.pos.trans_le hu) he'
    have hm : slab u (2 * h) ⊆ slab (2 * h) (2 * h) :=
      fun _ hz => ⟨(neg_lt_neg <| col_lt (by have := s.hpos; positivity)
        (by trop [brim_norm (s.pos.le.trans hu) he', s.wsmall, s.hsmall])).trans hz.1, hz.2⟩
    refine ⟨_, (hol.mono hm).mul hG (slab_open ..), fun t => ?_, fun z hz => ?_⟩
    · unfold g
      rw [ground (t : 𝓒) (by simp), eq, cre_mul]
      simp
    · have bc := bd _ (hm hz)
      rw [norm_mul]
      have hcheap := mul_le_of_le_one_left (norm_nonneg (G z)) bc.1
      refine ⟨hcheap.trans (bG _ hz), fun hp => hcheap.trans ?_, ?_⟩
      · rw [ground _ hp]; exact s.high_bound hp
      · rintro (hz' | hz')
        · rw [bc.2 hz', zero_mul]
        · rw [ground _ (s.hpos.le.trans hz'), s.high_off hz', mul_zero]
  · rw [← norm_pow]
    exact (loanDot (pow_pos s.hpos _) low).restrict sub

end Saw

open Saw in
/-- Fast/slow Fourier split. The input is through sharp width `w`.
The fast part can go up a taller height `h` with no expense.
Note: all support margins here are *old*, strictly larger than h. -/
theorem split_wave {a b r w h : 𝓡} {f : 𝓡 → 𝓡} {A : ℝ} :
    ‖b - a‖ ≤ 1 → 0 < r → ‖r‖ ≤ 1 →
    0 < w → 0 < h → ‖w‖ < ‖h‖ ^ 4 → ‖h‖ < ‖r‖ →
    MovingDomain.LineExtensionBound (band w) f A → (∀ t, t ∉ Icc a b → f t = 0) →
    ∃ g, Crest w h (a - r) (b + r) g A ∧
      MovingDomain.LineExtensionBound (band w) (dirDerivWithin univ 1 (f - g)) (A / ‖h‖ ^ 3) := by
  intro width hr nr hw hh wh hl hf hc
  have nh := hl.trans_le nr
  have tall := bandTall hw hf
  have eq t : edge (reach w f) t = f t := tall.ground trivial
  refine useStream (F := reach w f) ?_ hr hl hf hc (fun t => by rw [eq, cre_ofReal])
  refine ⟨⟨hw, by trop [wh, nh], ?_, hf.nonneg, tall.reach_hol hw.ne', fun _ => tall.bound,
    reach_off hw (col_lt hr.le (by trop [wh, nh, hl])) hf hc⟩, ?_, hh, nh, wh⟩
  · rw [show b + r - (a - r) = b - a + 2 * r by ring]
    exact um_add width (by trop [nr])
  · ext t
    change star (edge _ t) = _
    rw [eq, star_ofReal]

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
