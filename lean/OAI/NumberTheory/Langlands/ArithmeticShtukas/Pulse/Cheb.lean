module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Source
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.NumberTheory.Langlands.PNT.Rational
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Prime supply via Chebotarev
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open PNT Digit _root_.Filter Finset Real

variable (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]

private lemma frac (g : Gal(E/ℚ)) (v : FinPlace ℚ) :
    elementWeight g v = share E g v.p := by
  classical
  have : v.over (algebraMap ℚ E) =
      univ.map (Function.Embedding.subtype (fun u : FinPlace E => u.p = v.p)) := by
    ext u
    rw [FinPlace.mem_over, ← FinPlace.p_injective.eq_iff, FinPlace.p_restrict]
    simp
  unfold elementWeight share
  rw [this,sum_map,card_map,card_univ]
  rfl

lemma source [Chebotarev] : Source E := by
  constructor
  intro P hP ε he
  let d := (Fintype.card Gal(E/ℚ) : ℝ)
  have dp : 0 < d := by unfold d; positivity
  have h (g : Gal(E/ℚ)) :
      ∀ᶠ a in atTop, ∀ b : ℝ, (b-a-ε)/d ≤
        ∑ p ∈ primes.window (Set.Ioo a b), gold p * share E g p := by
    have l : HasPrimeLaw .std primes (share E g) d⁻¹ := by
      apply HasPrimeLaw.of_rat
      unfold d
      rw [← funext (frac E g),← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
      exact Chebotarev.standard.element g
    obtain ⟨c,hc,K,_,u⟩ := l.mass_bound
    have t := (Rate.std.tendsto hc).const_mul K
    rw [mul_zero] at t
    filter_upwards [t.eventually (ge_mem_nhds (div_pos he dp)), eventually_ge_atTop 0]
      with a ea ha b
    rcases le_total a b with r | r
    · have q := (u (Window.Ioo r) ha).trans ea
      rw [Real.norm_eq_abs,smul_eq_mul,← div_eq_mul_inv] at q
      rw [sub_div]
      have e (p) : gold p = primes.L p / primes.q p := by
        rw [gold,exp_neg,exp_logP,div_eq_mul_inv]
        rfl
      simp_rw [e]
      change _ ≤ primes.mass _ _
      linarith [(abs_le.mp q).1]
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) dp.le).trans
        (sum_nonneg (fun _ _ => mul_nonneg (gold_pos _).le (share_nonneg ..)))
  obtain ⟨c,hc⟩ := ((eventually_cofinite.mp hP).image primes.L).bddAbove
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventually_all.mpr h)
  refine ⟨max 1 (max c b), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro a t ha
  obtain ⟨hc',hb'⟩ := max_le_iff.mp (max_le_iff.mp ha).2
  refine ⟨_,?_,fun g => hb a hb' g t⟩
  intro p hp
  have q := (primes.mem_window bddAbove_Ioo).mp hp
  exact ⟨by_contra fun n => q.1.not_ge ((hc (Set.mem_image_of_mem _ n)).trans hc'),q⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
