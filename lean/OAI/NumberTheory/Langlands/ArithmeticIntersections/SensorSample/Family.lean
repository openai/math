module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Frame.Power

/-!
# A criterion for continuous samples with power comparison

Frame families, and construction of the non-separation part of `System`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField _root_.Filter Sensors Topology Real
open scoped nonZeroDivisors

variable {ι : Type} [Fintype ι] {F : Type} [Field F] [NumberField F]
local notation "D" => Module.finrank ℚ F

@[expose] public section

structure Family (F : Type) [Field F] [NumberField F] (ι : Type) where
  v : Z F → FinPlace F
  t (z) : Frame ι (v z)

open FractionalIdeal in
structure Normal (H : Family F ι) (Good : FinPlace F → Prop) : Prop where
  finite : (Set.range fun z => (H.t z).I).Finite
  nonzero z : (H.t z).I ≠ 0
  good : ∀ᶠ z in horizon F, Good (H.v z) ∧ z.1 ≤ log (H.v z).q
  gap : Tendsto (fun z => log (H.v z).q - z.1) (horizon F) (𝓝 0)
  height (N : ℝ) : ∃ C, ∀ᶠ z in horizon F, ∀ y, ‖(H.t z).x y‖ ≤ N →
    house (y : F) ≤ exp (z.1 / D + C)
  small (y : 𝓞 F) : Tendsto (fun z => (H.t z).x y) (horizon F) (𝓝 0)
  near (N : ℝ) : ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (0 : Z F),
    ∀ᶠ z in horizon F, ∀ p ∈ U, (H.t z).I = (H.t (z+p)).I ∧
      ∃ u : (𝓞 F)ˣ, ∀ y, ‖(H.t z).x y‖ ≤ N →
        ‖(H.t (z+p)).x (u * y) - (H.t z).x y‖ ≤ ε
  step (w : FinPlace F) (a : ℕ) (N : ℝ) : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in horizon F,
    ∃ α : F, spanSingleton (𝓞 F)⁰ α * (H.t z).I =
      ((w.asIdeal ^ a * (H.t (z + a • Δ w)).I : Ideal (𝓞 F)) :
        FractionalIdeal (𝓞 F)⁰ F) ∧
      ∀ (y y' : 𝓞 F), ‖(H.t z).x y‖ ≤ N → (y' : F) = α * y →
        ‖(H.t (z + a • Δ w)).x y' - (H.t z).x y‖ ≤ ε

lemma fst_high : Tendsto Prod.fst (horizon F) atTop :=
  tendsto_comap

lemma shift_high (p : Z F) : Tendsto (fun z => z+p) (horizon F) (horizon F) :=
  tendsto_comap_iff.mpr (tendsto_atTop_add_const_right _ _ fst_high)

lemma near_high {P : Z F → Prop} (h : ∀ᶠ z in horizon F, P z) :
    ∀ᶠ z in horizon F, ∀ p, -1 ≤ p.1 → P (z+p) := by
  obtain ⟨s,hs,h⟩ := h
  obtain ⟨b,hb⟩ := eventually_atTop.mp hs
  filter_upwards [fst_high.eventually (eventually_ge_atTop (b+1))] with z hz
  intro p hp
  exact h (hb _ (show b ≤ z.1 + p.1 by linarith))

end

namespace Normal

variable {Good : FinPlace F → Prop} {H : Family F ι} (h : Normal H Good)
  {N : ℕ} [NeZero N] (c : Code ι N false)

include h

private lemma two : ∀ᶠ z in horizon F, (2 : Q (H.v z)) ≠ 0 := by
  obtain ⟨j,hj⟩ := (coprime_high (Ideal.span {(2 : 𝓞 F)}) (by simp)).exists
  filter_upwards [fst_high.eventually (eventually_ge_atTop j), h.good] with z hz hg
  specialize hj (H.v z) (hz.trans hg.2)
  intro e
  rw [← map_ofNat (red (H.v z)), Ideal.Quotient.eq_zero_iff_mem] at e
  have hle := (Ideal.span_singleton_le_iff_mem _).mpr e
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_right.mpr hle] at hj
  exact (H.v z).isMaximal.ne_top hj

public lemma gap_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in horizon F, log (H.v z).q - z.1 ≤ δ :=
  h.gap.eventually (ge_mem_nhds hδ)

public lemma match_near {ε : ℝ} (hε : 0 < ε) : ∃ U ∈ 𝓝 (0 : Z F),
    ∀ᶠ z in horizon F, ∀ p ∈ U, ∃ u, (((H.t z).grid c).unit u).Match ((H.t (z+p)).grid c) ε := by
  obtain ⟨δ,hδ,_,hs⟩ := Frame.exists_stable c F hε
  obtain ⟨U,hU,hn⟩ := h.near N δ hδ
  have hl := half_pos (log_pos (show 1 < 1 + δ by linarith))
  have hl' : -1 < (0 : Z F).1 := by simp
  refine ⟨_, inter_mem hU (continuous_fst.continuousAt (Icc_mem_nhds hl' hl)), ?_⟩
  filter_upwards [h.good, h.two, hn, near_high (h.gap_le _ hl)] with z hz hw hn hg
  rintro p ⟨hp,hp1,hp2⟩
  obtain ⟨hi,u,hu⟩ := hn p hp
  refine ⟨u,hs.near hw hi ?_ hu⟩
  have pos (x) : (0 : ℝ) < (H.v x).q := by exact_mod_cast (H.v x).q_pos
  rw [← log_le_log_iff (pos _) (mul_pos (by positivity) (pos _)),
    log_mul (by positivity) (pos _).ne']
  specialize hg p hp1
  rw [Prod.fst_add] at hg
  linarith [hz.2]

private lemma lift_digit {w : FinPlace F} (hw : ∀ z, IsCoprime (H.t z).I w.asIdeal)
    (a : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in horizon F, ∀ b : Digit w a, ∃ y ∈ (H.t z).I,
      digit w a y = b ∧ ‖(H.t z).x y‖ ≤ r := by
  have := finite_digit w a
  rw [eventually_all]
  intro b
  have : ∀ᶠ z in horizon F, ∀ I ∈ Set.range (fun t => (H.t t).I), ∃ y ∈ I,
      digit w a y = b ∧ ‖(H.t z).x y‖ ≤ r := by
    rw [eventually_all_finite h.finite]
    rintro _ ⟨z',rfl⟩
    obtain ⟨y,hy,ey⟩ := exists_residue_lift (hw z').pow_right b
    filter_upwards [(h.small y).eventually (Metric.ball_mem_nhds _ hr)] with z hz
    rw [dist_zero_right] at hz
    exact ⟨y,hy,ey,hz.le⟩
  exact this.mono fun z hz => hz _ ⟨z,rfl⟩

private lemma power {w : FinPlace F} (hw : ∀ z, IsCoprime (H.t z).I w.asIdeal)
    (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in horizon F, ∀ (G : Lab finiteKit) (d : G → 𝓞 F) (m : ℕ),
      (∀ g, d g ∈ (H.t z).I) → z.1 ≤ m * log w.q → UniformMod d w m →
      ((H.t z).grid c).Power ((H.t (z + a • Δ w)).grid c) z.1 G d w a ε := by
  obtain ⟨δ,hδ,_,hs⟩ := Frame.exists_stable c F hε
  have ht := shift_high (a • Δ w)
  have hl := log_pos (show 1 < 1 + δ by linarith)
  filter_upwards [h.good, h.two, h.step w a N _ (half_pos hδ),
    ht.eventually (h.gap_le _ hl), ht.eventually (h.lift_digit hw a (half_pos hδ))]
    with z hz hv step hg lift
  obtain ⟨α,ha,hx⟩ := step
  intro G d m hd hm hun
  refine hs.power hv hd hm hun ha (hw _) (hw _) ?_ hx lift
  have pos (v : FinPlace F) : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
  have pp := mul_pos (pos (H.v z)) (pow_pos (pos w) a)
  rw [← log_le_log_iff (pos _) (mul_pos (by positivity) pp),
    log_mul (by positivity) pp.ne', log_mul (pos _).ne' (pow_pos (pos _) a).ne', log_pow]
  rw [Prod.fst_add, Prod.smul_fst, nsmul_eq_mul] at hg
  rw [show (Δ w).1 = log w.q from rfl] at hg
  linarith [hz.2]

omit h in
private lemma height_loss {C j : ℝ} (hc : 7 ≤ C) (hj : C ≤ j) (b : ℝ) :
    exp (b + C) + exp (b + 6*j) ≤ exp (b + C*j) := by
  calc _ ≤ 2 * exp (b + 6*j) := by rw [two_mul]; gcongr; linarith
       _ ≤ exp j * exp (b + 6*j) := by gcongr; linarith [add_one_le_exp j]
       _ ≤ _ := by
         rw [← exp_add, exp_le_exp]
         linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ j by linarith)]

public lemma translate {C : ℝ} (hc : 7 ≤ C)
    (hb : ∀ᶠ z in horizon F, ∀ i, house (((H.t z).grid c).y i : F) ≤ exp (z.1 / D + C)) :
    ∀ᶠ j : ℝ in atTop,
      ∀ (a : FinPlace F → ℕ) (ε : ℝ), 0 < ε → ∀ᶠ z in horizon F,
        ∃ (G : Lab finiteKit) (d : G → 𝓞 F),
          (∀ i g, house ((((H.t z).grid c).y i + d g : 𝓞 F) : F) ≤ exp (z.1 / D + C*j)) ∧
          ∀ w, Good w → log w.q ∈ Set.Icc j (2*j) →
            ((H.t z).grid c).Power ((H.t (z + a w • Δ w)).grid c) z.1 G d w (a w) ε := by
  have ha := (eventually_all_finite h.finite).mpr (fun I hi =>
    (coprime_high I (by obtain ⟨z,rfl⟩ := hi; exact h.nonzero z)).and
      (window_shifts I (by obtain ⟨z,rfl⟩ := hi; exact h.nonzero z)))
  filter_upwards [ha, eventually_ge_atTop C] with j hw hj
  intro a ε hε
  have ht := (eventually_all_finite (finite_window j)).mpr (fun w hw' =>
    h.power c (w := w) (fun z => (hw _ ⟨z,rfl⟩).1 w hw'.1) (a w) hε)
  filter_upwards [ht, hb, fst_high.eventually (eventually_ge_atTop 0)] with z pow hb hz
  obtain ⟨G,d,hd,hd',hun⟩ := (hw _ ⟨z,rfl⟩).2 z.1 hz
  refine ⟨G,d,fun i g => ?_, ?_⟩
  · exact (house_add_le (((H.t z).grid c).y i : F) (d g : F)).trans
      ((add_le_add (hb i) (hd' g)).trans (height_loss hc hj _))
  · intro w _ hr
    obtain ⟨m,hm,um⟩ := hun w hr
    exact pow w hr G d m hd hm um

end Normal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
