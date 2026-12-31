module

public import OAI.NumberTheory.Langlands.EBT.Cell.CellEBT
public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.Probability.Langlands.Call
import OAI.Probability.Langlands.CallExist

/-!
# Cutting a reference above

We compare `a ≤ b[h]` and replace `b` with `b ⊓ a[-r]`, where
`r ≤ h` is less than the thresholds needed for displacement losses.
Even if `b` is only in the d₁ component, we get a reference in the d₂
cell at `a`: simply cut the displacement below at `r`.

* `exists_cap`: this truncation whenever given a (finite)
  displacement law with full mass. We only use the defining
  call identities, don't require a first moment on the left.
* `exists_law`: includes the d₁ comparison, where such a law
  always exists and has finite first moment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EBT.Baffle

open Geometry.Langlands MeasureTheory.Langlands Probability.Langlands

open Filter _root_.MeasureTheory Set
open scoped Topology ENNReal

variable {X : Type*} [Lattice X] [EMetricSpace X] [EBT X]
variable {o : X} {a : Cell o} {b : X} {h r : ℝ}

/-- The calls characterizing the displacement law.
Finite gap automatic from the order bound. -/
def Calls (b a : X) (μ : Measure ℝ) : Prop :=
  μ.real univ = (mass X : ℝ) ∧
  (∀ t, Integrable (fun x => max (x - t) 0) μ) ∧
  ∀ t, callPayoff μ t = (egap a (eshift b t)).toReal

private theorem cap (ha : a.val ≤ eshift b h) (hr : r ≤ h) :
    ∃ c : Cell o, c.val = b ⊓ eshift a.val (-r) ∧
      a ≤ shift c h ∧ shift c r ≤ a ∧
      ∀ t, r ≤ t → callPayoff (displacement c a) t =
        (egap a.val (eshift b t)).toReal := by
  have hab : eshift a.val (-h) ≤ b := by
    rw [← eshift_le_eshift _ _ h]
    simpa using ha
  have hl := le_inf hab (eshift_mono le_rfl (neg_le_neg hr))
  have same (t) : Same (eshift a.val t) o := (same_eshift ..).trans a.same
  let c : Cell o := ⟨_, Same.between hl inf_le_right (same _) (same _)⟩
  refine ⟨c, rfl, ?_, ?_, fun t ht => ?_⟩
  · rw [← Cell.val_le, Cell.val_shift, ← eshift_le_eshift _ _ (-h), eshift_add,
      add_neg_cancel, eshift_zero]
    exact hl
  · rw [← Cell.val_le, Cell.val_shift, ← eshift_le_eshift _ _ (-r), eshift_add,
      add_neg_cancel, eshift_zero]
    exact inf_le_right
  · rw [callPayoff_displacement, Cell.gap_eq, Cell.val_shift]
    change (egap _ (eshift (_ ⊓ _) _)).toReal = _
    have e : a.val ≤ eshift a.val (-r + t) := by
      simpa using eshift_mono (le_refl a.val) (show 0 ≤ -r + t by linarith)
    rw [eshift_inf, eshift_add, ← egap_inf, inf_left_comm, inf_eq_left.2 e,
      inf_comm, egap_inf]

/-- Capping by calls (only need the high strikes). -/
theorem exists_cap_hi (ha : a.val ≤ eshift b h) (hr : r ≤ h)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (massEq : μ.real univ = (mass X : ℝ))
    (int : ∀ t, Integrable (fun x => max (x - t) 0) μ)
    (call : ∀ t, r ≤ t → callPayoff μ t = (egap a.val (eshift b t)).toReal) :
    ∃ c : Cell o, c.val = b ⊓ eshift a.val (-r) ∧
      a ≤ shift c h ∧ displacement c a = μ.map (max r) := by
  obtain ⟨c, val, hi, lo, eq⟩ := cap ha hr
  refine ⟨c, val, hi, measure_ext_of_real_Ioi fun t => ?_⟩
  have mp : (μ.map (max r)).real (Ioi t) = μ.real (max r ⁻¹' Ioi t) := by
    rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    rfl
  rw [mp]
  rcases lt_or_ge t r with tr | rt
  · rw [show max r ⁻¹' Ioi t = univ by ext; simp [tr],
        massEq, ← Cell.mass_cell (o := o), ← displacement_univ c a]
    apply measureReal_congr
    filter_upwards [(le_ae_displacement ..).2 lo] with x hx
    exact propext ⟨fun _ => trivial, fun _ => tr.trans_le hx⟩
  rw [show max r ⁻¹' Ioi t = Ioi t by ext; simp [not_lt.mpr rt]]
  have cs : CallSecants μ (callPayoff μ) := CallSecants.of_sub_eq fun u v => by
    rw [integral_sub (int u) (int v)]
    rfl
  have e (x) (hx : r ≤ x) := (call x hx).trans (eq x hx).symm
  apply neg_injective
  refine UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ioi t) ?_ (cs.right t)
  exact ((callSecants_callPayoff (integrable_displacement c a)).right t).congr
    (fun x hx => e _ (rt.trans (mem_Ioi.mp hx).le)) (e _ rt)

theorem exists_cap (ha : a.val ≤ eshift b h) (hr : r ≤ h)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (calls : Calls b a.val μ) :
    ∃ c : Cell o, c.val = b ⊓ eshift a.val (-r) ∧
      a ≤ shift c h ∧ displacement c a = μ.map (max r) :=
  exists_cap_hi ha hr calls.1 calls.2.1 fun t _ => calls.2.2 t

theorem finite (ha : a.val ≤ eshift b h) (t : ℝ) :
    egap a.val (eshift b t) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (egap_mono ha le_rfl)
  rw [egap_orbit₂]
  finiteness

private theorem convex_calls (ha : a.val ≤ eshift b h) :
    ConvexOn ℝ univ fun t => (egap a.val (eshift b t)).toReal := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy α β ha' hb' e
  let z := α • x + β • y
  obtain ⟨c, _, _, _, eq⟩ := cap ha (min_le_left h (min x (min y z)))
  dsimp only
  rw [← eq x (by simp), ← eq y (by simp), ← eq _ (by change _ ≤ z; simp)]
  exact (convexOn_callPayoff (integrable_displacement c a)).2 hx hy ha' hb' e

private theorem mono_calls (ha : a.val ≤ eshift b h) :
    Monotone (fun t => (egap a.val (eshift b t)).toReal + (mass X : ℝ) * t) := by
  intro s t hst
  have i := egap_triangle a.val (eshift b t) (eshift b s)
  rw [egap_orbit₂] at i
  have i' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨finite ha _, by finiteness⟩) i
  rw [ENNReal.toReal_add (finite ha _) (by finiteness),
      ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at i'
  linarith

private theorem bdd_calls (ha : a.val ≤ eshift b h) (hd : edist b a.val ≠ ∞) :
    BddBelow (range (fun t => (egap a.val (eshift b t)).toReal + (mass X : ℝ) * t)) := by
  refine ⟨-(egap b a.val).toReal, ?_⟩
  rintro _ ⟨t, rfl⟩
  have i := egap_triangle b a.val (eshift b t)
  have eq := egap_orbit₂ b 0 t
  rw [eshift_zero, zero_sub] at eq
  rw [eq] at i
  have nf := ne_top_of_le_ne_top hd (egap_le b a.val)
  have i' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨nf, finite ha _⟩) i
  rw [ENNReal.toReal_add nf (finite ha _),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal'] at i'
  have := mul_le_mul_of_nonneg_left (le_max_left (-t) 0) (mass X).coe_nonneg
  linarith

theorem exists_law (ha : a.val ≤ eshift b h) (hd : edist b a.val ≠ ∞) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Integrable id μ ∧ Calls b a.val μ := by
  have ht : Tendsto (fun t => (egap a.val (eshift b t)).toReal) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop h] with t ht
    simp [egap_zero.mpr (ha.trans (eshift_mono le_rfl ht))]
  obtain ⟨μ, hf, hm, hi, _, hc⟩ := exists_callPayoff (convex_calls ha) ht
    (tendsto_atBot_ciInf (mono_calls ha) (bdd_calls ha hd))
  exact ⟨μ, hf, hi, hm, integrable_hinge hi, congrFun hc⟩

end OAI.NumberTheory.Langlands.EBT.Baffle
