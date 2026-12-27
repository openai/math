module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.ElementCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost

/-!
# Cost games for Banach objects

Convenience API: see `ElementCost` for `Pay` (a condition can be imposed
at a given cost), `Vector` for elements `X.E`.

* `h_le_iff_payE`, `E.Mem.pay`: capacity games.
* `ocost_le_iff_pay`: to bound operator cost, take a unit element and
  pay to bound its output in the target.
* Conversely from `hx : x.Bd r`, `hx.pay f t` to impose such a bound
  (scaled by r) at operator cost.
* `ocost_zero_iff_act`, `E.Bd.act` for free bounds.

Example below.
-/

@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal
namespace BSD.P3.Vol.Ban
open Probe
variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {X Y Z : Ban 𝕜 P}
  {c : ℝ≥0∞} {A A' : X.obj.Part} {x : X.E} {r t : ℝ} {f : X ⟶ Y}

lemma h_le_iff_payE : h A A' ≤ c ↔
    ∀ x : X.E, x ∈ₑ A → Pay c (fun p : P.Operator => p • x ∈ₑ A') :=
  h_le_iff_pay

lemma E.Mem.pay (hx : x ∈ₑ A) (A' : X.obj.Part) :
    Pay (h A A') (fun p : P.Operator => p • x ∈ₑ A') := pay_h hx A'

lemma pay_zero_mem : Pay 0 (fun p : P.Operator => p • x ∈ₑ A) ↔ x ∈ₑ A := by
  change Pay 0 (fun p : P.Operator => p • (show Element.Elt X.obj from x) ∈ A) ↔ _
  rw [pay_mem, nonpos_iff_eq_zero, Element.ecost_eq_zero]; rfl

lemma pay_zero_bd (hr : 0 ≤ r) :
    Pay 0 (fun p : P.Operator => (p • x).Bd r) ↔ x.Bd r := by
  simp only [E.bd_iff hr, pay_zero_mem]

variable [P.Saturated]

lemma ocost_le_iff_pay_scaled (hr : 0 < r) :
    ocost f t ≤ c ↔ ∀ x : X.E, x.Bd r →
      Pay c (fun p : P.Operator => (f.act (p • x)).Bd (Real.exp t * r)) := by
  rw [ocost_scaled_preimage _ _ hr, h_le_iff_payE]
  simp only [E.bd_iff hr.le, E.bd_iff (mul_pos (Real.exp_pos _) hr).le, E.mem_preimage]

lemma ocost_le_iff_pay :
    ocost f t ≤ c ↔ ∀ x : X.E, x.Bd 1 →
      Pay c (fun p : P.Operator => (f.act (p • x)).Bd (Real.exp t)) := by
  rw [ocost_le_iff_pay_scaled zero_lt_one]
  simp only [mul_one]

lemma E.Bd.pay (hx : x.Bd r) (f : X ⟶ Y) (t : ℝ) :
    Pay (ocost f t) (fun p : P.Operator => (f.act (p • x)).Bd (Real.exp t * r)) := by
  rcases hx.nonneg.eq_or_lt with h|h
  · subst r; exact Pay.of_forall (by simp [hx.eq_zero])
  exact (ocost_le_iff_pay_scaled h).mp le_rfl x hx

lemma E.Bd.pay_one (hx : x.Bd 1) (f : X ⟶ Y) (t : ℝ) :
    Pay (ocost f t) (fun p : P.Operator => (f.act (p • x)).Bd (Real.exp t)) :=
  ocost_le_iff_pay.mp le_rfl x hx

lemma E.Bd.act (hx : x.Bd r) (h : ocost f t = 0) : (f.act x).Bd (Real.exp t * r) := by
  apply (pay_zero_bd (mul_nonneg (Real.exp_pos _).le hx.nonneg)).mp
  simpa only [h, op_act] using hx.pay f t

lemma E.Bd.contract (hx : x.Bd r) (h : ocost f 0 = 0) : (f.act x).Bd r := by
  simpa using hx.act h

lemma ocost_zero_iff_act :
    ocost f t = 0 ↔ ∀ x : X.E, x.Bd 1 → (f.act x).Bd (Real.exp t) := by
  rw [ocost_eq_zero_iff, Probe.RAb.Part.image_le_iff_le_preimage, le_iff_emem]
  simp only [E.bd_iff zero_le_one, E.bd_iff (Real.exp_pos _).le, E.mem_preimage]

lemma contract_iff_act :
    ocost f 0 = 0 ↔ ∀ x : X.E, x.Bd 1 → (f.act x).Bd 1 := by
  rw [ocost_zero_iff_act, Real.exp_zero]

example (f : X ⟶ Y) (g : Y ⟶ Z) (s t : ℝ) :
    ocost (f ≫ g) (t+s) ≤ ocost f s + ocost g t := by
  rw [ocost_le_iff_pay]
  intro x hx
  refine (hx.pay_one f s).bind fun p hp => (hp.pay g t).map fun q hq => ?_
  simpa [mul_smul, Real.exp_add] using hq

end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
