module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Critical splits on one spectator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

/-- Effective spectator width: a reference unit plus a unary pin twist. -/
def span (v : Pin) : ℝ := 1 + Pin.width v

@[simp] theorem span_zero : span 0 = 1 := by simp [span]
@[simp] theorem span_add (v u : Pin) : span (v + u) = span v + Pin.width u := by
  simp [span, add_assoc]
@[simp] theorem span_sub (v u : Pin) : span (v - u) = span v - Pin.width u := by
  rw [sub_eq_add_neg, span_add, map_neg, sub_eq_add_neg]
theorem span_mono : Monotone span := fun _ _ h => by
  simp only [span]
  exact add_le_add_right (Pin.width_mono h) 1

/-- Critical restriction from `v` to the narrower rectangle `u`: agree at cut `p`.
The rise from `u` splits off the sections vanishing through `p`;
everywhere in this engine the width at the top is strictly positive.
When widths coincide (u=v), restriction is identity.
-/
structure Clip (v u p : Pin) : Prop where
  nn : 0 ≤ p
  eq : span u = Pin.width p
  pos : 0 < span u
  off : (v - u) ⊓ p = 0

namespace Clip
variable {v u p : Pin}

theorem le (c : Clip v u p) : u ≤ v :=
  sub_nonneg.mp ((le_of_eq c.off.symm).trans inf_le_left)

theorem pos' (c : Clip v u p) : 0 < span v :=
  c.pos.trans_le (span_mono c.le)

theorem sw_eq (c : Clip v u p) : span (v - p) = Pin.width (v - u) := by
  rw [span_sub, ← c.eq, map_sub]
  simp only [span]
  abel

theorem less (c : Clip v u p) (ne : v ≠ u) : 0 < span (v - p) := by
  rw [c.sw_eq]
  exact Pin.width_pos (sub_pos.mpr (c.le.lt_of_ne (Ne.symm ne)))

end Clip

/-- A finite auxiliary pin of unit mass for compensating width changes. -/
structure Purse where
  q : Pin
  nn : 0 ≤ q
  one : Pin.width q = 1
  off : q ⊓ Pin.H = 0

namespace Purse

/-- Use `q` to adjust width `v` to `d`, leaving infinity unchanged. -/
def pay (q : Purse) (v : Pin) (d : ℝ) : Pin := v + (d - span v) • q.q

variable (q : Purse)

@[simp] theorem span_pay (v : Pin) (d : ℝ) : span (q.pay v d) = d := by
  rw [pay, span_add, map_smul, q.one, smul_eq_mul, mul_one]
  abel

@[simp] theorem pay_span (v : Pin) : q.pay v (span v) = v := by simp [pay]

end Purse

theorem exists_clip {u v : Pin} (h : 0 < span u) (l : u ≤ v) :
    ∃ p, Clip v u p := by
  obtain ⟨q, hq⟩ := (Pin.finite (v - u)).exists
  let p := span u • Pin.base q
  have n := smul_nonneg h.le (Pin.base_nonneg q)
  refine ⟨p, n, by simp [p], h, ?_⟩
  refine le_antisymm ?_ (le_inf (sub_nonneg.mpr l) n)
  intro x
  by_cases e : x.rational = q
  · exact (min_le_left ..).trans (hq x e).le
  · exact (min_le_right ..).trans <| show p x ≤ 0 by simp [p, e]
