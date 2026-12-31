module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixGrant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix.RemixToll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Fare.TollBelt

/-!
# A negligible surcharge
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements _root_.NumberField Module Story Epoch Drawer

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable [VerticalSystem]

namespace Remix

open Filter First CaseData
open scoped Topology

variable {K : Type} [Fintype K]
variable {o : OrdFrame} (d : Drum o) (c : Case o) (b : Basis K ℤ (𝓞 c.F)) (soft : Bool)

def surcharge (m t : ℝ) (n : ℕ) :=
  d.weight n * (Nat.card (c.m.ι n) * ((m+t)^2 * (cube c n).fee b))

omit [VerticalSystem] in
lemma fee_bounds : ∃ B, ∀ n, 0 ≤ (cube c n).fee b ∧ (cube c n).fee b ≤ B := by
  obtain ⟨C,hC⟩ := BasisRead.cardrange b
  refine ⟨Real.log C,fun n => ?_⟩
  have a : (1 : ℝ) ≤ (Nat.card (Set.range
      (fun i : (cube c n).letters => BasisRead.rep b i - i.rep)) : ℝ) := by
    exact_mod_cast Nat.card_pos
  exact ⟨Real.log_nonneg a, Real.log_le_log (by linarith) (by exact_mod_cast hC _)⟩

omit [VerticalSystem] in
lemma tiny (m t : ℝ) : Tendsto (surcharge d c b m t) o.U.f (𝓝 0) := by
  have q := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tall c)
  obtain ⟨B,hB⟩ := fee_bounds c b
  refine squeeze_zero' ?_ ?_ (((mass c d).mul_const ((m+t)^2 * B)).div_atTop q)
  · refine Eventually.of_forall fun n => ?_
    have := (hB n).1; have := d.nonneg n
    unfold surcharge Drum.weight; positivity
  · filter_upwards [q.eventually (eventually_gt_atTop 0)] with n hn
    apply (le_div_iff₀ hn).mpr
    have hw : 0 ≤ d.weight n := mul_nonneg (d.nonneg _) (Nat.cast_nonneg _)
    unfold surcharge
    rw [Function.comp_apply]
    calc
      _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB n).2
        (sq_nonneg _)) (by positivity)

variable [Pricing] [SaveAPI]

theorem charge {E} (h : Boxable E c) (n) (l : Listener) (hl : l.p ∈ E)
    {m t} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    Adder (original d c soft n l m t) (remix d c b soft n l m t) (surcharge d c b m t n) := by
  rw [surcharge, Drum.weight, mul_assoc, ← (d.ordinary_calibrated n).red_sum]
  refine Fare.belt _ _ fun i => ?_
  convert ((mod_fare l (cube c n) b (beat soft n) (valid c h n) hl hm ht i).echo (c.m.ι n)).echo (d.I n) using 1
  ring

end Remix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
