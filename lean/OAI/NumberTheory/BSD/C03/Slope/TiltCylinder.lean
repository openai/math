module
public import OAI.NumberTheory.BSD.C03.Slope.Tilt
import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C08.Sections.Conv
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Cylinder bounds from convolution with penalties

Tilted compatibility of closed degrees implies the cylinder lower
bound. It also allows reflection of regularity along cylinder maps
when the other factor has positive rank.

For a left cylinder, test pressure penalized at its base. Evaluation
at the base gives a supporting line for the call of the penalized
degree. Convolving gives the expected lower support in pressure at
the cylinder. This recovers a lower bound on extended degree by taking
arbitrarily large penalties. Conversely the upper estimate for
convolution at any split strikes suffices for reflection.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Topology

namespace OAI.NumberTheory.BSD

open Penalty

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
  {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}

private theorem test (d : D.Closed) (x : L) (t : ℝ)
    (h : ∀ r, t + r * len x ≤ D.pressure r (one (r + r) x)) :
    D.reg x ∧ t ≤ D.d x := by
  rw [← D.coe_le_extd]
  by_contra! hx
  obtain ⟨z,hz,lt⟩ := exists_between hx
  cases z
  · exact not_lt_bot hz
  rename_i z
  have m : ∀ᶠ y in 𝓝[{y | D.reg y}] x, -z ≤ -D.d y := by
    filter_upwards [(d.usc x _ hz).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y hy ry
    rw [D.extd_eq ry] at hy
    exact neg_le_neg (WithBot.coe_lt_coe.mp hy).le
  obtain ⟨r,hr⟩ := (D.capCost_diag_eventually_ge m).exists
  unfold capCost at hr
  cash only [hr, h r, WithBot.coe_lt_coe.mp lt]

/-- A lower affine bound for the first call gives one for the convolution. -/
theorem Law.affine_le_call_mul (m n : Law) {a b : ℝ}
    (h : ∀ t, a - t * b ≤ m.call t) (s : ℝ) :
    (a - s * b) * n.mass + b * n.mean ≤ (m * n).call s := by
  rw [mul_comm m, Law.call_mul]
  calc
    _ = ∫ x, (a - s * b + b * x) ∂n.μ := by
      rw [integral_add (integrable_const _) (n.int.const_mul _), integral_const,
        integral_const_mul, mul_comm _ n.mass]
      rfl
    _ ≤ _ := integral_mono ((integrable_const _).add (n.int.const_mul _))
      (n.call_mul_int m s) fun x => by cash only [h (s-x)]

namespace Rect

private theorem len_left_total (R : Rect L M P) (x : L) :
    len (R.left x) = len x * total M :=
  R.len_left x

theorem TiltedUpper.reg_of_left (h : R.TiltedUpper D E F)
    (d : D.Closed) (e : E.Closed) (hM : 0 < total M)
    {x : L} (hx : F.reg (R.left x)) :
    D.reg x := by
  refine (test d x ((F.d (R.left x) - total L * E.law.call 0) / total M) ?_).1
  intro r
  let p := one (r + r) x
  have a := F.le_pressure hx r (one (r + r) (R.left x))
  rw [one_cost, gap_self, mul_zero, sub_zero, len_left_total] at a
  have b := h (one (r + r) x) 0 (-r)
  rw [penalty_zero_right, one_push, E.penalize_zero] at b
  have c := (D.penalize p).law.call_mul_add_le E.law (-r) 0
  rw [add_zero, (d.penalize p).call_law, e.mass_law,
    (d.penalize p).mass_law] at c
  rw [← le_sub_iff_add_le, div_le_iff₀ hM]
  unfold Degree.pressure
  cash only [(a.trans b).trans c]

theorem TiltedUpper.reg_of_right (h : R.TiltedUpper D E F)
    (d : D.Closed) (e : E.Closed) (hL : 0 < total L)
    {y : M} (hy : F.reg (R.right y)) :
    E.reg y :=
  h.swap.reg_of_left e d hL hy

namespace Tilted
variable (h : R.Tilted D E F) (d : D.Closed) (e : E.Closed) (f : F.Closed)
include h d e f

private theorem left_lower {x : L} (hx : D.reg x) :
    F.reg (R.left x) ∧ D.d x * total M + len x * E.d ⊤ ≤ F.d (R.left x) := by
  apply test f
  intro r
  have k : ∀ t, D.d x - t * len x ≤ (D.penalize (one (r + r) x)).law.call t := by
    intro t
    rw [(d.penalize _).call_law]
    simpa [D.d_penalize hx] using (D.penalize (one (r + r) x)).le_call hx t
  have j := Law.affine_le_call_mul _ E.law k (-r)
  have c := h (one (r + r) x) 0
  rw [penalty_zero_right, one_push, E.penalize_zero] at c
  rw [← c, (f.penalize _).call_law, e.mass_law, e.mean_law] at j
  rw [Degree.pressure, len_left_total]
  cash only [j]

theorem cylLower : R.CylLower D E F where
  left hx := h.left_lower d e f hx
  right hy :=
    let ⟨r,g⟩ := h.swap.left_lower e d f hy
    ⟨r, le_trans (le_of_eq (by ring)) g⟩

theorem reg_left (hM : 0 < total M) {x : L} :
    F.reg (R.left x) ↔ D.reg x := by
  have u : R.TiltedUpper D E F := by
    intro p q
    rw [← h p q, (f.penalize _).call_law]
  exact ⟨u.reg_of_left d e hM, fun hx => (h.left_lower d e f hx).1⟩

theorem reg_right (hL : 0 < total L) {y : M} :
    F.reg (R.right y) ↔ E.reg y :=
  h.swap.reg_left e d f hL

end Tilted
end Rect
end OAI.NumberTheory.BSD
