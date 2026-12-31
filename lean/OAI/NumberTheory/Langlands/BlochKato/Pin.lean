module

public import OAI.NumberTheory.Langlands.Concave
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Cost of fixing some registers

Variant of Paper 9 SR §23 (swap bound), also used for edits with private
leg reservoirs in §§26,34. Instead of moving each factor to a copy,
simply pin one factor at a time: projecting to split configuration and
fixing to the prescribed value decreases the squared distance to any
pinned state by at least half the squared movement. Thus the envelope
gap is bounded by time times the **sum of squares** of the loads. Here
the load for each factor need include only the Lipschitz terms of the
objective that use it. (The rest improves under pinning.)

This module is the abstract version, no entropy required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

/-- Statement comparing two objectives, one the restriction to a set
in the bigger space. `e` is the correction (cost divided by time).
No closedness/boundedness is needed in principle. -/
structure Restricts {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (add : Y → X) (f : Concave X) (g : Concave Y) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  isometry : Isometry add
  dom (y : Y) : add y ∈ f.dom ↔ y ∈ g.dom
  val : ∀ y ∈ g.dom, f (add y) = g y
  cost (y : Y) {κ : ℝ} (hκ : 0 < κ) {x : X} (_ : x ∈ f.dom) :
    ∃ z ∈ g.dom, κ * (f x - g z) ≤ (dist (add y) x ^ 2 - dist y z ^ 2)/2 + κ^2 * e

namespace Restricts

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {add : Y → X} {f : Concave X} {g : Concave Y}

theorem of_pins {ι : Type*} [Fintype ι] (p : ι → X → X) (fixed : ι → X → Prop)
    (load : ι → ℝ)
    (isom : Isometry add) (dom : ∀ y, add y ∈ f.dom ↔ y ∈ g.dom)
    (val : ∀ y ∈ g.dom, f (add y) = g y)
    (pin : ∀ i x, fixed i (p i x))
    (preserve : ∀ i j x, fixed i x → fixed i (p j x))
    (covers : ∀ x, (∀ i, fixed i x) → ∃ y, x = add y)
    (diss : ∀ i x y, dist (add y) (p i x) ^ 2 + dist x (p i x) ^ 2 / 2 ≤ dist (add y) x ^ 2)
    (loss : ∀ i x, x ∈ f.dom → p i x ∈ f.dom ∧ f x - f (p i x) ≤ load i * dist x (p i x)) :
    Restricts add f g (∑ i, load i ^ 2) := by
  classical
  refine ⟨by positivity, isom, dom, val, ?_⟩
  intro y κ hκ x hx
  have claim (s : Finset ι) :
      ∃ z ∈ f.dom, (∀ i ∈ s, fixed i z) ∧
        κ * (f x - f z) ≤ (dist (add y) x ^ 2 - dist (add y) z ^ 2) / 2
          + κ^2 * ∑ i ∈ s, load i ^ 2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨z,hz,hfix,hcost⟩ := ih
      refine ⟨p i z,(loss i z hz).1,?_,?_⟩
      · rintro j hj
        obtain rfl | he := Finset.mem_insert.mp hj
        · exact pin _ _
        · exact preserve _ _ _ (hfix j he)
      rw [Finset.sum_insert hi]
      linear_combination
        hcost + κ * (loss i z hz).2 + diss i z y / 2 +
          sq_nonneg (κ * load i - dist z (p i z)/2)
  obtain ⟨z,hz,hfix,hcost⟩ := claim Finset.univ
  obtain ⟨y', rfl⟩ := covers z (fun i => hfix i (Finset.mem_univ _))
  refine ⟨y',(dom y').mp hz,?_⟩
  simpa only [isom.dist_eq, val y' ((dom y').mp hz)] using hcost


private theorem sq_majorant {f r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : ∀ κ : ℝ, 0 < κ → κ * f ≤ r^2/2 + κ^2*c^2/2) : f ≤ c*r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  suffices hf : ∀ a > c, f ≤ a*r by
    have h1 := hf (c + ε/(r+1)) (by exact lt_add_of_pos_right _ (by positivity))
    calc f ≤ _ := h1
         _ ≤ c*r+ε := by field_simp; linarith
  intro a ha
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let κ := (r+δ/a)/a
  have ha0 : 0 < a := by linarith
  have hκ : 0 < κ := by unfold κ; positivity
  have h₁ : κ*a = r+δ/a := div_mul_cancel₀ _ ha0.ne'
  have h₂ : r^2 ≤ κ^2*a^2 := by rw [← mul_pow,h₁]; gcongr; exact le_add_of_nonneg_right (by positivity)
  have h₃ : κ^2*c^2 ≤ κ^2*a^2 := by gcongr
  have h₄ : f ≤ a*(κ*a) := (mul_le_mul_iff_right₀ hκ).mp (by linarith [h κ hκ])
  rwa [h₁,mul_add,mul_div_cancel₀ _ ha0.ne'] at h₄

variable {e : ℝ}


theorem slope_full (H : Restricts add f g e) {y : Y} {s : ℝ} (h : g.SlopeLe y s) :
    f.SlopeLe (add y) √(s^2+2*e) := by
  refine ⟨(H.dom y).mpr h.mem, by positivity, ?_⟩
  intro x hx
  apply sq_majorant dist_nonneg (by positivity)
  intro κ hκ
  obtain ⟨z,hz,hz'⟩ := H.cost y hκ hx
  have he := H.nonneg
  rw [H.val y h.mem, Real.sq_sqrt (by positivity)]
  linear_combination hz' + κ * h.le hz + sq_nonneg (dist y z - κ*s)/2

theorem trans {Z : Type*} [PseudoMetricSpace Z] {add₂ : Z → Y} {g₂ : Concave Z} {e₂ : ℝ}
    (H : Restricts add f g e) (K : Restricts add₂ g g₂ e₂) :
    Restricts (add ∘ add₂) f g₂ (e + e₂) where
  nonneg := add_nonneg H.nonneg K.nonneg
  isometry := H.isometry.comp K.isometry
  dom z := (H.dom (add₂ z)).trans (K.dom z)
  val z hz := (H.val _ ((K.dom z).mpr hz)).trans (K.val z hz)
  cost t κ hκ x hx := by
    obtain ⟨y,hy,hy'⟩ := H.cost (add₂ t) hκ hx
    obtain ⟨z,hz,hz'⟩ := K.cost t hκ hy
    refine ⟨z,hz,?_⟩
    simp only [Function.comp_apply]
    linear_combination hy' + hz'

end Restricts


/-- Compare the effect of a pulse on active slope by testing against
a *cold* marker motion. In §34 the hypothesis is high response, i.e.
along cooling motion the contribution to degree decreases essentially
at full rate b. Then at fixed temperature active directions cost
only about b·√(2·leakage), rather than b.

Here `F z t` is the pulse contribution evaluated at active state z,
with marker cooled by t relative to the given anchor. -/
theorem cooled_rate {X : Type*} [PseudoMetricSpace X]
    (F : X → ℝ → ℝ) (x : X) {b δ : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (lip : ∀ y t, F y 0 - F x t ≤ b * √(dist x y ^ 2 + t ^ 2))
    (cold : ∀ t, 0 ≤ t → F x t ≤ F x 0 - t * (b-δ))
    (y : X) : F y 0 - F x 0 ≤ √(2*b*δ) * dist x y := by
  apply Restricts.sq_majorant dist_nonneg (by positivity)
  intro κ hκ
  rw [Real.sq_sqrt (by positivity)]
  let t := κ*b
  have hn : 0 ≤ t := by unfold t; positivity
  let D := √(dist x y ^ 2 + t ^ 2)
  have hd2 : D^2 = _ := Real.sq_sqrt (show 0 ≤ dist x y ^ 2 + t ^ 2 by positivity)
  linear_combination κ * lip y t + κ * cold t hn + sq_nonneg (D - t)/2 + hd2 /2

end OAI.NumberTheory.Langlands.BlochKato

