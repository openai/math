module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.VCut

/-!
Geometry of cut oscillators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open Vertical Oscillator Filter Topology

variable {I J W : Type} (r : Config I J W) (n : ℕ)

/-- Far cutoff with small correction. -/
def speed (i : I) := r.far - r.bonus i / r.span n

/-- Conditions on the long-span parameter. -/
structure Long : Prop where
  span : 0 < r.span n
  speed (i) : 0 < r.speed n i

def flight (i : I) (s : Bool) : VCut :=
  ⟨0, r.span n, r.cut i, if s then r.speed n i else -r.speed n i⟩

lemma tendsto_span {r : Config I J W} (h : r.Valid) : Tendsto r.span atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const h.reach_pos

variable {r n}

lemma Valid.tendsto_speed (h : r.Valid) (i) :
    Tendsto (fun n => r.speed n i) atTop (𝓝 r.far) := by
  simpa [speed] using tendsto_const_nhds (x := r.far) |>.sub
    ((tendsto_const_nhds (x := r.bonus i)).div_atTop (tendsto_span h))

lemma Valid.long [Finite I] (h : r.Valid) : ∀ᶠ n in atTop, r.Long n := by
  filter_upwards [(tendsto_span h).eventually (eventually_gt_atTop 0),
    eventually_all.mpr fun i =>
      (h.tendsto_speed i).eventually (lt_mem_nhds (h.near_pos.trans h.near_lt))] with n hn hi
  exact ⟨hn,hi⟩

namespace Long

variable (h : r.Long n) (i : I) (s : Bool)
include h

lemma abs_slope : |(r.flight n i s).slope| = r.speed n i := by
  cases s <;> simp [Config.flight,abs_of_pos (h.speed i)]

lemma sign : 0 < (r.flight n i s).slope ↔ s := by
  cases s <;> simp [Config.flight,h.speed,(h.speed i).le]

lemma good : (r.flight n i s).Good :=
  ⟨h.span, abs_pos.mp (by rw [h.abs_slope]; exact h.speed i)⟩

lemma speed_eq : (r.flight n i s).span * |(r.flight n i s).slope| =
    r.span n * r.far - r.bonus i := by
  rw [h.abs_slope]
  change r.span n * _ = _
  rw [Config.speed,mul_sub,mul_div_cancel₀ _ h.span.ne']

end Long

def fuel [Fintype I] (r : Config I J W) (n : ℕ) (m : ℝ) : ℝ :=
  ∑ i, ∑ s, (r.flight n i s).fee m

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
