module

public import OAI.NumberTheory.Langlands.DegreesPair
public import Mathlib.Topology.UniformSpace.Cauchy
public import OAI.NumberTheory.Langlands.FinLaw.Basic
import OAI.NumberTheory.Langlands.Surplus
import Mathlib.Tactic.LinearCombination

/-!
# Mean intercept upper estimate

For calibration pressure (`sr:th:11:pressure` in Paper 9). We simplify by
using a single threshold on a whole band instead of independent activation
on each cell. Thus the quadratic concentration argument no longer applies.
Instead we exploit the *surplus* of the degree pair; this allows averaging
over many large changes on just one side. The estimate in this file sees
only the degree pair, not the underlying section geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

section Single

variable {X : Type*} [PseudoMetricSpace X] [Zero X]

/-- Lipschitz increment of a score. -/
structure Increment (X : Type*) [PseudoMetricSpace X] where
  toFun : X → ℝ
  bound : ℝ
  nonneg : 0 ≤ bound
  lip : ∀ x y, toFun x - toFun y ≤ bound * dist x y

instance : CoeFun (Increment X) (fun _ => X → ℝ) := ⟨Increment.toFun⟩

/-- Controls for a single (input, output) draw.
`H` is mean horizontal objective with input modifications but no output;
`v` is the unmodified vertical objective.
On the horizontal side we allow a large input fluctuation `δ`, and leakage
of size `B` from the output. On the vertical side we allow fluctuation of
size `L+B`, but for fixed output draw the objective stays within `B` of a
common one `V`. -/
structure Bounds (D : DegreePair X) (χ : ℝ) (H v V : Concave X)
    (δ : Increment X) (B L : ℝ) : Prop where
  reserve : D.HasReserve χ
  zero_mem : (0:X) ∈ D.v.dom
  zero_v : D.v 0 = 0

  dh : D.h.dom = H.dom
  dv : D.v.dom = v.dom
  dv' : D.v.dom = V.dom
  hair : ∀ x ∈ D.h.dom, ∀ y ∈ D.h.dom,
    (D.h x - H x - δ x) - (D.h y - H y - δ y) ≤ B * dist y x
  sway : ∀ x ∈ D.v.dom, ∀ y ∈ D.v.dom,
    (D.v x - v x) - (D.v y - v y) ≤ (B + L) * dist x y
  leakage : ∀ x ∈ D.v.dom, ∀ y ∈ D.v.dom,
    (D.v x - V x) - (D.v y - V y) ≤ B * dist x y

/-- `u` approximately maximizes the joint penalized objective. -/
structure Settled (H v : Concave X) (u : X) (ε : ℝ) : Prop where
  hu : u ∈ H.dom
  vu : u ∈ v.dom
  max : ∀ y ∈ H.dom ∩ v.dom, H y + v y - dist 0 y ^ 2 / 2 ≤
    H u + v u - dist 0 u ^ 2 / 2 + ε

/- Keep a nearly optimal mixed point fixed. From z prox H,
take a vertical step of a time t matched to the budget ratio for
this output draw. Compare polarizations at the three points. -/

variable [CAT0 X] [CompleteSpace X] {H v V : Concave X} {u : X} {ε : ℝ}

private theorem Bounds.vertical {D : DegreePair X} {χ B L : ℝ}
    {δ : Increment X} (h : Bounds D χ H v V δ B L) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (settled : Settled H v u ε)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (htB : t * (B+L) = B) :

    let z := H.prox 1 0
    t * χ ≤ t * (D.v u + ε + (B + L) * (dist z u + 2*B)
      - dist z u ^ 2 * (1/2) + B * δ.bound) + δ (V.prox t z) - δ z := by
  intro z
  let y := D.v.prox t z
  have hz : z ∈ D.h.dom := h.dh ▸ H.prox_mem one_pos _
  obtain ⟨hy, gain⟩ := h.reserve.h_gain ht hz
  change y ∈ D.h.dom at hy
  have hy' : y ∈ H.dom := h.dh ▸ hy
  have hyv : y ∈ D.v.dom := D.v.prox_mem ht z
  have height :
      H y - H z ≤ (dist 0 y ^ 2 - dist 0 z ^ 2) / 2 +
        t * (ε + v u - v y - dist z u ^ 2 / 2) := by
    have ho : 0 ≤ 1 - t := sub_nonneg.mpr ht'
    linear_combination
      (1 - t) * (H.gap' one_pos 0 hy' + sq_nonneg (dist z y)) / 2 +
      t * settled.max y ⟨hy', h.dv ▸ hyv⟩ + t * H.gap' one_pos 0 settled.hu / 2
  have dpert := D.v.dist_prox_change V ht hB h.dv' h.leakage z z
  rw [dist_self, zero_add] at dpert
  have low := D.v.gap' ht z h.zero_mem
  rw [h.zero_v, dist_comm (D.v.prox t z), dist_comm z 0] at low
  have tri := dist_triangle y z u
  rw [dist_comm y z] at tri

  have hn := δ.nonneg
  linear_combination gain + h.hair y hy z hz +
    δ.lip y (V.prox t z) + δ.bound * dpert + height + low / 2 +
    t * h.sway y hyv u (h.dv ▸ settled.vu) +
    t * (B+L) * tri + sq_nonneg (dist z y - 2*B) / 2 + (dist z y - 2*B) * htB

end Single

open FinLaw in
/-- Mean reserve (hence mean intercept) upper bound. -/
theorem Settled.expect_upper {X : Type*} [PseudoMetricSpace X] [Zero X]
    [CAT0 X] [CompleteSpace X] {H v : Concave X} {u : X} {ε : ℝ}
    (settled : Settled H v u ε)
    {ι κ : Type*} (p : FinLaw ι) (q : FinLaw κ)
    (D : κ → ι → DegreePair X) (χ : κ → ι → ℝ) (δ : ι → Increment X)
    (V : κ → Concave X) (B : ℝ) (hB : 0 < B) (L : κ → ℝ) (hL : ∀ j, 0 ≤ L j)
    (cz : ∀ x, p.expect (fun i => δ i x) = 0)
    (draws : ∀ j i, Bounds (D j i) (χ j i) H v (V j) (δ i) B (L j)) :
    q.expect (fun j => p.expect (χ j)) ≤
      q.expect (fun j => p.expect fun i => (D j i).v u) + ε +
      (B + q.expect L) ^ 2 / 2 + (B + q.expect L) * (2*B) +
      B * p.expect (fun i => (δ i).bound) := by
  let z := H.prox 1 0
  have per (j) :
      p.expect (χ j) ≤
        p.expect (fun i => (D j i).v u) + ε + (B + L j) * (dist z u + 2*B)
        - dist z u ^ 2 * (1/2) + B * p.expect (fun i => (δ i).bound) := by
    let t := B / (B + L j)
    have hn : 0 < B + L j := add_pos_of_pos_of_nonneg hB (hL _)

    have ht : 0 < t := div_pos hB hn
    apply le_of_mul_le_mul_left _ ht
    simpa only [expect_const_mul, expect_add, expect_sub, expect_const, cz, sub_zero,
      add_zero] using
      p.expect_mono (fun i _ => (draws j i).vertical hB.le (hL _) settled ht
        ((div_le_one hn).mpr (le_add_of_nonneg_right (hL _)))
        (div_mul_cancel₀ _ hn.ne'))
  have h := q.expect_mono (fun j _ => per j)
  simp only [expect_add, expect_sub, expect_mul_const, expect_const] at h
  linear_combination h + sq_nonneg (dist z u - (B + q.expect L)) / 2

end OAI.NumberTheory.Langlands.BlochKato.Pump
