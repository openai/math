module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Back
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Rational radix is a lamp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter _root_.Topology _root_.NumberField
open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open scoped Classical

private lemma p_inj : Function.Injective (fun v : FinPlace ℚ => v.p) := by
  intro v w h
  change v.p = w.p at h
  have c := FinPlace.card_placesOver_le ℚ w.p
  rw [Module.finrank_self] at c
  exact Finset.card_le_one.mp c v ((FinPlace.mem_placesOver ..).mpr h)
    w ((FinPlace.mem_placesOver ..).mpr rfl)

private lemma abv_other {v w : FinPlace ℚ} (h : v ≠ w) :
    v.toPlace.abv w.p.val = 1 := by
  have h' : ¬ v.p.val ∣ w.p.val := by
    rw [Nat.prime_dvd_prime_iff_eq v.p.prop w.p.prop]
    exact fun e => h (p_inj (Subtype.ext e))
  let p : 𝓞 ℚ := w.p.val
  have he : v.toPlace.abv (p:ℚ) = 1 :=
    (v.abv_int_le_one p).eq_of_not_lt (fun lt =>
      h' ((v.natCast_mem _).mp ((v.abv_int_lt_one_iff p).mp lt)))
  simpa [p] using he

lemma abv_nat (x : PinPoint) (n : ℕ) : x.abv n = x.rational.abv n := by
  rw [← x.abv_rat, map_natCast (algebraMap ℚ _)]

lemma log_abv_prime (w : FinPlace ℚ) (x : PinPoint) :
    Real.log (x.abv w.p.val) = (Pin.H - Pin.base w.toPlace) x * Real.log w.p.val := by
  rw [abv_nat, Voice.sub_apply, Pin.H, Pin.base_apply, Pin.base_apply]
  cases x.rational with
  | infinite v =>
    rw [Place.abv_infinite, v.map_natCast,
      ite_eq_left (congrArg _ (Subsingleton.elim ..)), ite_eq_right (by intro h; cases h),
      sub_zero, one_mul]
  | finite v =>
    rw [ite_eq_right (by intro h; cases h)]
    split
    · rename_i h
      have : v = w := Place.finite_inj.mp h
      subst v
      rw [w.abv_p, Real.log_inv]
      ring
    · rename_i h
      rw [abv_other (fun he => h (congrArg _ he)), Real.log_one]
      ring

lemma factor_log (w : FinPlace ℚ) (s : ℝ) (x : PinPoint) (n : ℕ) :
    Real.log (x.abv (factor (Finsupp.single w.p s) n)) =
    Real.log (factor (Finsupp.single w.p s) n) * (Pin.H - Pin.base w.toPlace) x := by
  rw [factor_single, Nat.cast_pow, map_pow, Real.log_pow, log_abv_prime,
    Nat.cast_pow, Real.log_pow]
  ring

lemma given_rad (F : GField) (w : FinPlace ℚ) {s : ℝ} (hs : 0 ≤ s) :
    Given (s • Pin.base w.toPlace)
      (fun n => (factor (Finsupp.single w.p s) n : 𝓞 F)) := by
  let p := Pin.H - Pin.base w.toPlace
  obtain ⟨C,hC,h⟩ := speck_bdd p
  let g := factor (Finsupp.single w.p s)
  have t : Tendsto (fun n => Real.log (g n) / n.factorial) U.f (𝓝 s) := by
    have h₁ := ((frame 0).ppow w.p s).tends
    rw [ppow_w w.p hs] at h₁
    unfold g
    simp only [factor_single]
    exact h₁
  intro ε hε
  have ht : ∀ᶠ n in U.f, |Real.log (g n) / n.factorial - s| < ε / C :=
    (Metric.tendsto_nhds.mp t) _ (div_pos hε hC)
  filter_upwards [ht] with n hn x
  have hb : 0 < x.abv (g n) := x.abv.pos (Nat.cast_ne_zero.mpr (factor_pos _ _).ne')
  have err : |Real.log (x.abv (g n)) / n.factorial - (s • p) x| ≤ ε * speck x := by
    rw [show Real.log (x.abv (g n)) = Real.log (g n) * p x from factor_log ..,
      Voice.smul_apply, mul_div_right_comm, ← sub_mul, abs_mul]
    apply (mul_le_mul hn.le (h x) (abs_nonneg _) (div_nonneg hε.le hC.le)).trans
    rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  have hval : F.emb ((↑(g n) : 𝓞 F) : F) = g n := by simp
  rw [map_smul, Pin.width_base, smul_eq_mul, mul_one, sky, ← smul_sub, hval]
  obtain ⟨hl,hu⟩ := abs_le.mp err
  constructor
  · apply (Real.le_log_iff_exp_le hb).mp
    rw [mul_comm, ← le_div_iff₀ (fac_pos n)]
    change (s • p) x + -ε * speck x ≤ _
    linarith
  · apply (Real.log_le_iff_le_exp hb).mp
    rw [mul_comm, ← div_le_iff₀ (fac_pos n)]
    change _ ≤ (s • p) x + _
    linarith

variable {g : ℕ} {μ : Type} [Finite μ]

lemma lamp_rad (F : GField) (m : (frame g).Axes) (W V : (frame g).Width) (i : Mixed.Ix) :
    First.row W V (lamp m fun n => (factor i n : 𝓞 F)) = rad F m W V i := by
  change arrow V W (matrix _) = _
  unfold rad
  congr 1
  funext n
  refine AddMonoidHom.ext fun v => ?_
  funext k
  simp [matrix_apply,lamp,scaleOp_apply,nsmul_eq_mul]

variable {T : PlaceTower} {M : Machine (frame g) T} {e : μ ≃ Fin g} {F : GField}
variable {a : Vec g} {W : (frame g).Width}

lemma Display.pin_rad (D : Display M e F a W) (w : FinPlace ℚ)
    {s : ℝ} (hs : 0 ≤ s) (V : (frame g).Width) (hV : W.w - V.w = s) :
    OrderDual.ofDual ((D.reel.pin (Pin.base w.toPlace)).ge s) =
    (M.gen.map (rad F (axes a) W V (Finsupp.single w.p s))).ker := by
  have hp : 0 < Pin.base w.toPlace :=
    (Pin.base_nonneg _).lt_of_ne (fun h => by simpa using congrArg Pin.width h)
  rw [D.pin hp (Pin.through_base _ _) hs V (by simpa using hV) _ (given_rad F w hs), lamp_rad]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
