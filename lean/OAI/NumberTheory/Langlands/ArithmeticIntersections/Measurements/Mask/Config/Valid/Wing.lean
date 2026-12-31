module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Bands
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stripe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCut

/-!
# Frequency strips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open Vertical Filter MeasureTheory

variable {I J W : Type} {r : Config I J W}

namespace Valid

variable (hr : r.Valid) {q : Plane}
include hr

lemma lo_ne (s) : r.lo s ≠ 0 := by cases s <;> simp [lo,hr.near_pos.ne',hr.far_pos.ne']

lemma hi_ne (s) : r.hi s ≠ 0 := by cases s <;> simp [hi,hr.near_pos.ne',hr.far_pos.ne']

/-- Side strip cell. -/
def wing (s) := stripe (hr.lo_ne s) (hr.hi_ne s)

/-- Open band to far cutoff on both sides. -/
def body := stripe (neg_ne_zero.mpr hr.far_pos.ne') hr.far_pos.ne'

@[simp] lemma mem_wing (s) : q ∈ hr.wing s ↔ q ∈ r.band s := mem_stripe

lemma coe_wing (s) : (hr.wing s : Set Plane) = r.band s := Set.ext fun _ => hr.mem_wing s

lemma not_wing (s) : ¬(hr.wing s).IsCentral :=
  fun h => hr.away s (subset_closure ((hr.mem_wing s).mp h))

lemma compact_wing (s) : (hr.wing s).CompactVert := compactVert_stripe ..

@[simp] lemma mem_body : q ∈ hr.body ↔ |q.im| < r.far := mem_stripe.trans abs_lt.symm

lemma ae_body : ∀ᵐ q ∂volume, q ∈ hr.body → |q.im| < r.near ∨ ∃ s, q ∈ r.band s := by
  have ne (b : ℝ) : ∀ᵐ q : Plane ∂volume, q.im ≠ b := by
    rw [ae_iff]
    simpa using (volume_inner_eq (b := b) (.inl Complex.I_ne_zero))
  filter_upwards [ne r.near, ne (-r.near)] with q h k hq
  rw [hr.mem_body, abs_lt] at hq
  rcases h.lt_or_gt with h|h
  · rcases k.lt_or_gt with k|k
    · exact .inr ⟨false,hq.1,k⟩
    · exact .inl (abs_lt.mpr ⟨k,h⟩)
  · exact .inr ⟨true,h,hq.2⟩

end Valid

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
