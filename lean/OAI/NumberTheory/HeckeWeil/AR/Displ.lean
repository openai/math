module

public import OAI.NumberTheory.HeckeWeil.AR.StrikeExist
public import OAI.NumberTheory.HeckeWeil.AR.Escape

/-!
# Discharge displacement law interface

Proof of `DisplAPI`.
The call properties, including tail decay as shown in `Escape`, give a `PricePair`
and thus a law, unique by strikes. Second moment conclusions by the area results
of `Strike` and `Escape`; the other formulas follow from call calculations
(e.g., for meet/join, the two gap formulas give strike transforms of min/max).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open scoped unitInterval

variable {X : Type*} [WBT X]

lemma call_convex (x y : X) : ConvexOn ℝ univ (call x y) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb he
  have h := call_chord_le x x y y ⟨b, hb, by linarith⟩ s t
  rw [chord_same, chord_same] at h
  rw [show a = 1 - b by linarith]
  exact h

lemma pricePair (x y : X) :
    PricePair (call x y) (call y x) (rate X) (len y - len x) where
  rate := rate_nonneg
  call_nonneg := call_nonneg x y
  put_nonneg := call_nonneg y x
  anti_call := antitone_call ..
  anti_put := antitone_call ..
  parity := call_sub_rev x y
  cont := call_cont ..
  convex := call_convex ..
  call_tail := tendsto_call_tail ..
  put_tail := tendsto_call_tail ..

lemma displ_eq_law (x y : X) : displ x y = PricePair.law (call x y) (rate X) := by
  have h := pricePair x y
  obtain ⟨_, hi, hs⟩ : IsFiniteMeasure (displ x y) ∧
      Integrable (fun t => t) (displ x y) ∧ ∀ s, call x y s = strike (displ x y) s :=
    Classical.epsilon_spec (p := fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call x y s = strike μ s)
      ⟨_, inferInstance, h.int, fun s => (h.call s).symm⟩
  exact Strike.ext hi h.int fun s => by rw [h.call, hs]

namespace Displ

variable (x y : X)

lemma finite : IsFiniteMeasure (displ x y) := by rw [displ_eq_law]; infer_instance

attribute [local instance] finite

lemma mass : (displ x y).real univ = rate X := by
  rw [displ_eq_law]; exact (pricePair x y).mass

lemma int : Integrable (fun t => t) (displ x y) := by
  rw [displ_eq_law]; exact (pricePair x y).int

lemma strike_call (s : ℝ) : strike (displ x y) s = call x y s := by
  rw [displ_eq_law]; exact (pricePair x y).call s

lemma put (s : ℝ) : strike (Strike.rev (displ x y)) s = call y x s := by
  rw [displ_eq_law]; exact (pricePair x y).put s

lemma both : Strike.both (displ x y) = fun s => 2 * (call x y s + call y x s) := by
  ext
  rw [Strike.both, strike_call, put]

lemma sq : Integrable (fun t => t ^ 2) (displ x y) := by
  rw [Strike.sq_integrable_iff (int x y), both]
  exact ((integrableCall x y 0).integrable.add (integrableCall y x 0)).const_mul _

lemma unique {ν : Measure ℝ} [IsFiniteMeasure ν] (hi : Integrable (fun t => t) ν)
    (hc : ∀ s, call x y s = strike ν s) :
    displ x y = ν := Strike.ext (int x y) hi fun s => by rw [strike_call, hc]

lemma of_map {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hi : Integrable f μ)
    (hc : ∀ s, call x y s = ∫ t, max (f t - s) 0 ∂μ) :
    displ x y = μ.map f :=
  unique x y (Strike.int_map hi) fun s => by
    rw [hc, strike, integral_map hi.aemeasurable (by fun_prop)]

lemma self : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0 := by
  have : IsFiniteMeasure (ENNReal.ofReal (rate X) • Measure.dirac (0 : ℝ)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply unique
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · intro s
    rw [call_self, strike, integral_smul_measure, integral_dirac, zero_sub,
      ENNReal.toReal_ofReal rate_nonneg, smul_eq_mul]

lemma shift_right (r : ℝ) : displ x (shift y r) = (displ x y).map (· + r) := by
  apply of_map
  · exact (int x y).add (integrable_const _)
  · intro s
    rw [call_shift_right, ← strike_call, strike]
    congr 1
    ext t
    rw [show t - (s - r) = t + r - s by ring]

lemma scale {x' y' : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, call x' y' (r * s) = r * call x y s)
    (h₀ : r = 0 → y' = x') :
    displ x' y' = (displ x y).map (r * ·) := by
  apply of_map
  · exact (int x y).const_mul _
  · intro t
    rcases hr.eq_or_lt with rfl | hp
    · rw [h₀ rfl, call_self]
      simp only [zero_mul, zero_sub, integral_const, mass, smul_eq_mul]
    rw [← mul_div_cancel₀ t hp.ne', h, ← strike_call, strike, ← integral_const_mul]
    congr 1
    ext s
    rw [mul_max_of_nonneg _ _ hr, mul_zero, mul_sub]

lemma max_map (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s) := by
  apply of_map
  · exact (integrable_const s).sup (int x y)
  · intro t
    have e : call x (y ⊔ shift x s) t =
        call x y (max s t) + rate X * (max s t - t) := by
      have he : shift x s ⊔ shift x t = shift x (max s t) :=
        ((monotone_shift x).map_sup s t).symm
      rw [call, gap_eq_sup, sup_assoc, he, call, gap_eq_sup, len_shift x t, len_shift x (max s t)]
      ring
    rw [e, ← strike_call, strike, ← mass x y, ← smul_eq_mul, ← integral_const,
      ← integral_add (Strike.payoff (int ..) _) (integrable_const _)]
    congr 1
    ext
    grind

lemma min_map (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s) := by
  apply of_map
  · exact (integrable_const s).inf (int x y)
  · intro t
    have e : call x (y ⊓ shift x s) t = call x y (min s t) - call x y s := by
      have he : shift x s ⊓ shift x t = shift x (min s t) :=
        ((monotone_shift x).map_inf s t).symm
      rw [call, gap_eq, inf_assoc, he, call, gap_eq, call, gap_eq]
      ring
    rw [e, ← strike_call, ← strike_call, Strike.strike_sub (int ..)]
    congr 1
    ext
    unfold Strike.spread
    grind

lemma theory : LawTheory X where
  displ_finite := finite
  displ_mass := mass
  displ_int := int
  displ_sq := sq
  displ_call := strike_call
  displ_mean x y := by rw [displ_eq_law]; exact (pricePair x y).mean
  displ_abs x y := by
    rw [Strike.abs_moment (int ..), put, strike_call, call_zero, call_zero, d1, add_comm]
  displ_area x y := by
    rw [Strike.sq_integral (sq ..), both, integral_const_mul, area]
  integrableOn_call := integrableCall
  area_le := area_bound
  area_eq_iff := area_exact_iff
  displ_self := self
  displ_rev x y := (unique y x (Strike.rev_int (int ..)) (fun s => (put ..).symm)).symm
  displ_shift_right := shift_right
  displ_chord x y t := scale x y t.2.1 (call_chord x y t) fun h => by
    rw [show t = 0 from Subtype.ext h]; simp
  displ_le h := (Strike.ae_le_iff (int ..) _).mp ((strike_call ..).trans (gap_of_le h))
  displ_inf := min_map
  displ_sup := max_map

end Displ

lemma displAPI : DisplAPI where
  laws _ _ := Displ.theory

lemma displ_scale_dil {C : Type*} [WBTCone C] (x y : C) {s : ℝ} (hs : 0 ≤ s) :
    displ (dil s x) (dil s y) = (displ x y).map (s * ·) :=
  Displ.scale x y hs (call_dil x y hs) fun h => by simp [h]

end OAI.NumberTheory.HeckeWeil.AR
