module

public import OAI.NumberTheory.Langlands.BlochKato.Phi.Formula
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.CorrInput
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Air via monochrome hue
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Phi

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections Price
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

open Multiplicative TimeGroup

lemma integral_tracks {H : TimeGroup F.G → ℝ} (h : Integrable H (kappa F.G)) :
    (∫ z, H z ∂kappa F.G) =
      (Fintype.card F.G : ℝ)⁻¹ * ∑ g, ∫ x, H (ofAdd x, g) := by
  rw [kappa, integral_prod_symm H h, integral_fintype (Integrable.of_finite)]
  simp_rw [haarProb_real_singleton, smul_eq_mul, ← Finset.mul_sum, Nat.card_eq_fintype_card]
  rfl

lemma trackGood_age {f : Profile F.G} (ha : ∃ a : Age F.G, ∀ z, f z = a z) :
    TrackGood f := by
  let H := f.signal
  have h : Age.Regular H := by
    obtain ⟨a, ha⟩ := ha
    have he : (H : TimeGroup F.G → ℝ) = a.sig := by
      funext z
      rw [Profile.signal_apply, ha, Age.sig_apply, Age.rt]
    rw [he]
    exact a.regular
  let P : Age.Path F.G :=
    ⟨⟨⟨fun x => (x, 1), rfl⟩, fun _ _ => Prod.ext rfl (one_mul _).symm⟩,
      continuous_id.prodMk continuous_const⟩
  obtain ⟨B, _, hb⟩ := h.modulus P
  intro g
  suffices IsCorrInput (fun x => H (ofAdd x, g)) from
    this.lipschitz_comp Complex.isometry_ofReal.lipschitzWith Complex.ofReal_zero
  obtain ⟨C, hc⟩ := H.bdd
  refine .of_small (B := Fintype.card F.G * B) ?_ ?_ (fun _ => hc _) ?_
  · apply HasCompactSupport.of_support_subset_isCompact
      (H.hasCompactSupport.image (show Continuous (fun z => toAdd z.1) from continuous_fst))
    exact fun x hx => ⟨(ofAdd x, g), subset_closure hx, rfl⟩
  · exact (H.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · intro t ht
    have he := hb t 1 true (by rw [abs_of_nonneg ht.1]; exact ht.2)
    rw [abs_of_nonneg ht.1, integral_tracks (Age.int_delta h.integrable ..),
      inv_mul_le_iff₀ (by positivity), ← mul_assoc] at he
    refine le_trans ?_ he
    have p : P (ofAdd t) = (ofAdd t, 1) := rfl
    simp only [Age.shift, one_mul, inv_one, mul_one, ite_true, p,
      Prod.mk_mul_mk, ← ofAdd_add]
    exact Finset.single_le_sum (f := fun i => ∫ x, ‖H (ofAdd (x+t), i) - H (ofAdd x, i)‖)
      (fun i _ => integral_nonneg (fun _ => norm_nonneg _))
      (Finset.mem_univ g)

lemma chord_empty_left (y : ℝ → ℂ) : archChord (fun _ => 0) y = 0 := by
  simpa using chord_scale 0 1 y y

lemma chord_empty_right (x : ℝ → ℂ) : archChord x (fun _ => 0) = 0 := by
  simpa using chord_scale 1 0 x x

variable {f : F.G → Profile F.G}

lemma monochrome (hf : Air.Mono f) :
    ∃ c, Mirror c ∧ (∃ col, Flip c col) ∧ ∀ g σ, kernel f g (nbr c g σ) = 0 := by
  obtain ⟨c, hc⟩ := exists_sunset
  obtain ⟨K, hi, h, he⟩ := hf.hue
  refine ⟨_, hc.mirror F, hc.flip hi h, fun g σ => ?_⟩
  have zero (l : F.G) (hl : ∀ z, f l z = 0) : track (f l) l = fun _ => 0 := by
    funext x
    rw [track, Profile.signal_apply, hl, mul_zero, Complex.ofReal_zero]
  by_cases hg : ∀ z, f g z = 0
  · rw [kernel, zero g hg, chord_empty_left]
  push Not at hg
  obtain ⟨z, hz⟩ := hg
  have hg' (z') : f (nbr (F.proj c) g σ) z' = 0 :=
    not_ne_iff.mp (fun h' => hc.different hi h g σ (he _ _ _ _ hz h'))
  rw [kernel, zero _ hg', chord_empty_right]

lemma short_plan (hf : Air.Mono f) {w C : ℝ} (hs : Shape f w C)
    {bad : Finset Nat.Primes} (ram : ramPrimes F ⊆ bad) :
    Plan f bad (fun _ => whole f) where
  good _ := hs.whole_good
  narrow _ _ _ _ hx hy := (hf.short hx hy).trans_le (log_two_le_logPrime _)
  ram := ram
  width _ _ _ _ _ hx hy := (hf.short hx hy).trans_le (log_two_le_logPrime _)

namespace Wheel

variable [Kit] {B : Base} [B.Regular] [B.R.Full] [B.R.Ambient] [B.R.Excess]
  {W : Wheel B F} {C : ℝ}

lemma Good.air (hw : W.Good) (hf : Air.Mono f) (hs : Shape f W.w C)
    {T : F.G → Ticket W.Y} {t : Ticket W.Y}
    (hT : Tickets C T) (ht : t.Good C)
    (means : ∀ g, (T g).mean = t.mean) (m2 : ∀ g, (T g).m2 = t.m2)
    {bad : Finset Nat.Primes} (ram : ramPrimes F ⊆ bad) :
    (W.Z.height (W.total f T)).toReal + ∑ p ∈ bad, W.loss p (whole f) T =
      (W.Z.height (W.total f (fun _ => t))).toReal + ∑ p ∈ bad, Air.cost B p f * t.m2 := by
  obtain ⟨c, hc, ⟨col, flip⟩, zero⟩ := monochrome hf
  have eq : predict f W.w c T = predict f W.w c (fun _ => t) := by
    simp only [predict, means, m2, zero, zero_mul]
  have hp := short_plan hf hs ram
  rw [← hw.formula hs hp hT hc flip, ← hw.formula hs hp (fun _ => ht) hc flip] at eq
  have cost (p) : W.loss p (whole f) (fun _ => t) = Air.cost B p f * t.m2 := by
    rw [hw.loss_one hs hs.whole_good p ht, Air.cost, integral_crossSum]
    rfl
  rw [← bad.sum_attach, ← bad.sum_attach (fun p => Air.cost B p f * t.m2)]
  simp_rw [phi, cost] at eq
  exact eq

end Wheel

theorem air [Kit] (ex : ∀ R : Arith, R.Excess) : Air.API where
  cost_nonneg B {F} p f := by
    unfold Air.cost
    apply integral_nonneg
    exact fun _ => crossSum_nonneg ..
  air {B} _ _ _ {F X Y w S} hs hy hr {m M} hm hM law {b C} mono fin bounds {f} hf fit bad ram := by
    let W : Wheel B F := ⟨X, Y, S, w⟩
    have hw : W.Good := ⟨hs, hy, hr⟩
    have hf' : Shape f W.w C := ⟨fun g => trackGood_age (hf.age g), hf.label,
      (bounds 0).1.trans (bounds 0).2, fit⟩
    let T : F.G → Ticket W.Y := fun g => ⟨m g, b⟩
    let t : Ticket W.Y := ⟨M, b⟩
    have hT : Tickets C T := fun g => ⟨hm g, mono, fin, bounds⟩
    have ht : t.Good C := ⟨hM, mono, fin, bounds⟩
    dsimp only
    have ex₁ : Air.rows X Y S f b m = fun g => W.leg (f g) (T g) := rfl
    have ex₂ : Air.rows X Y S f b (fun _ => M) = fun g => W.leg (f g) t := rfl
    rw [ex₁, ex₂]
    have cost (p) : (B.prime p).canSpec.loss (X.tensor Y) (fun g => W.leg (f g) (T g)) =
        W.loss p (whole f) T := rfl
    simp_rw [cost]
    refine ⟨hw.finite hf' hT, hw.finite hf' (fun _ => ht), (hw.air hf hf' hT ht ?_ ?_ ram).le⟩
    · simp [Ticket.mean, T, t, law]
    · simp [Ticket.m2, T, t, law]

end OAI.NumberTheory.Langlands.BlochKato.Phi
