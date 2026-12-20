module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-!
# Relative upper semicontinuity

We often use degrees which, unlike the ones with closed hypograph, only
need be upper semicontinuous at cuts in their regular set.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR Filter
open scoped Topology

variable {L : Type*} [RankLat L] (D : Degree L)

/-- The degree is upper semicontinuous at all regular cuts. -/
def RegularUSC : Prop :=
  UpperSemicontinuousOn D.d {x | D.reg x}

variable {x : L}

theorem uscWithinAt_iff_extd (hx : D.reg x) :
    UpperSemicontinuousWithinAt D.d {x | D.reg x} x ↔ UpperSemicontinuousAt D.extd x := by
  constructor
  · intro h c hc
    induction c using WithBot.recBotCoe with
    | bot => exact (not_lt_bot hc).elim
    | coe c =>
      rw [D.extd_eq hx, WithBot.coe_lt_coe] at hc
      filter_upwards [eventually_nhdsWithin_iff.mp (h c hc)] with y hy
      by_cases hy' : D.reg y
      · rw [D.extd_eq hy', WithBot.coe_lt_coe]
        exact hy hy'
      · simp [D.extd_not hy']
  · intro h c hc
    apply eventually_nhdsWithin_iff.mpr
    have h' : D.extd x < c := by rwa [D.extd_eq hx, WithBot.coe_lt_coe]
    filter_upwards [h _ h'] with y hy hy'
    rwa [D.extd_eq hy', WithBot.coe_lt_coe] at hy

theorem regularUSC_iff_extd :
    D.RegularUSC ↔ ∀ x, D.reg x → UpperSemicontinuousAt D.extd x :=
  forall_congr' fun _ => forall_congr' D.uscWithinAt_iff_extd

variable {D}

theorem Closed.regularUSC (h : D.Closed) : D.RegularUSC :=
  D.regularUSC_iff_extd.mpr fun _ _ => h.usc _

namespace RegularUSC
variable (h : D.RegularUSC)
include h

theorem usc : UpperSemicontinuousOn D.d {x | D.reg x} := h

theorem extd (hx : D.reg x) : UpperSemicontinuousAt D.extd x :=
  D.regularUSC_iff_extd.mp h _ hx

omit h in
theorem of_eqOn {f : L → ℝ} (hf : UpperSemicontinuousOn f {x | D.reg x})
    (he : ∀ x, D.reg x → D.d x = f x) : D.RegularUSC :=
  fun x hx => UpperSemicontinuousWithinAt.congr_of_eventuallyEq (hf x hx) hx <|
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hy => (he _ hy).symm)

theorem addRegular {f : L → ℝ} (hf : Continuous f)
    {hb hs hc} : (D.addRegular f hb hs hc).RegularUSC :=
  of_eqOn (h.usc.add hf.continuousOn.upperSemicontinuousOn)
    fun _ hx => D.d_addRegular hx

theorem shift (t : ℝ) : (D.shift t).RegularUSC :=
  h.addRegular (continuous_const.mul continuous_len)

variable {L' : Type*} [RankLat L']

theorem restrict {f : L' → L} (hf : Continuous f)
    {rb rt fi fs} : (D.restrict f rb rt fi fs).RegularUSC := by
  have hcomp : UpperSemicontinuousOn (D.d ∘ f) {x | D.reg (f x)} :=
    h.usc.comp hf.continuousOn (fun _ hx => hx)
  refine of_eqOn (hcomp.add
    (continuousOn_const (c := -D.d (f ⊥))).upperSemicontinuousOn) ?_
  intro x hx
  rw [D.d_restrict hx, sub_eq_add_neg]
  rfl

theorem interval {a b : L} [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b) :
    (D.interval ha hb).RegularUSC :=
  h.restrict continuous_subtype_val

theorem scale (c : ℝ) : (D.scale c).RegularUSC := by
  intro x hx y hy
  change ∀ᶠ z in 𝓝[{z | D.reg z}] x, max c 0 * D.d z < y
  change max c 0 * D.d x < y at hy
  rcases (le_max_right c 0).eq_or_lt with h0|h0
  · simp only [← h0, zero_mul] at *
    exact Eventually.of_forall fun _ => hy
  · simpa only [← lt_div_iff₀' h0] using h x hx _ ((lt_div_iff₀' h0).mpr hy)

end RegularUSC
end OAI.NumberTheory.BSD.Degree
