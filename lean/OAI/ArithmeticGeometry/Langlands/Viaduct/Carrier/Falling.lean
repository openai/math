module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Window

/-!
# Deflated quotes across limits
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


variable {ι : Type} {w : ι → Window} {l : Filter ι}

/-- One-sided little-oh of window mass. -/
def Falling (l : Filter ι) (w : ι → Window) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, a i ≤ ε * (w i).mass

namespace Falling
variable {a b : ι → ℝ}

lemma mono (ha : Falling l w a) (h : b ≤ᶠ[l] a) : Falling l w b :=
  fun ε he => (h.and (ha ε he)).mono (fun _ ⟨g,j⟩ => g.trans j)

lemma add (ha : Falling l w a) (hb : Falling l w b) : Falling l w (fun i => a i + b i) := by
  intro ε he
  filter_upwards [ha _ (half_pos he), hb _ (half_pos he)] with i ai bi
  linarith

lemma scale (ha : Falling l w a) {t : ℝ} (ht : 0 ≤ t) : Falling l w (fun i => t * a i) := by
  intro ε he
  rcases ht.eq_or_lt with rfl|ht
  · exact .of_forall fun i => by beta_reduce; rw [zero_mul]; exact mul_nonneg he.le (w i).mass_nn
  filter_upwards [ha _ (div_pos he ht)] with i hi
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans_eq
    (by rw [← mul_assoc, mul_div_cancel₀ _ ht.ne'])

lemma close (h : ∀ ε : ℝ, 0 < ε → Falling l w (fun i => a i - ε * (w i).mass)) :
    Falling l w a := by
  intro ε he
  filter_upwards [h _ (half_pos he) _ (half_pos he)] with i hi
  linarith

lemma lim {m r : ℝ} (hm : 0 < m) (hw : Tendsto (fun i => (w i).mass) l (𝓝 m))
    (ha : Tendsto a l (𝓝 r)) (hr : r ≤ 0) : Falling l w a :=
  fun ε he => (ha.eventually_lt (hw.const_mul ε) (hr.trans_lt (mul_pos he hm))).mono
    (fun _ h => h.le)

lemma normalized [l.NeBot] {vol : ι → ℝ} {r : ℝ}
    (hv : ∀ i, 0 < vol i) (hw : Tendsto (fun i => (w i).mass / vol i) l (𝓝 1))
    (ha : Tendsto (fun i => a i / vol i) l (𝓝 r)) :
    Falling l w a ↔ r ≤ 0 := by
  constructor
  · intro h
    apply le_of_forall_pos_le_add
    intro ε he
    rw [zero_add, ← mul_one ε]
    apply le_of_tendsto_of_tendsto ha (hw.const_mul ε)
    filter_upwards [h _ he] with i hi
    simpa [mul_div_assoc] using div_le_div_of_nonneg_right hi (hv i).le
  · intro h ε he
    have g : r < ε * 1 := h.trans_lt (by simpa)
    filter_upwards [ha.eventually_lt (hw.const_mul ε) g] with i hi
    rw [← mul_div_assoc] at hi
    exact (div_lt_div_iff_of_pos_right (hv i) |>.mp hi).le

end Falling

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
