module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Digit

public section

/-! ## Binary sector prices -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Test.Socket

open P3.Stars Depth

variable {p : Aster ℝ Unit → Prop} {a : Test p} (s : a.Socket)

@[expose] noncomputable def ticks (n : ℕ) : Time.Ticks :=
  ⟨s.frame.lo,s.frame.step (n+1),s.frame.step_pos _⟩

/-- The mesh for a socket stripe at bit number n
is at least 1/2^(n+1), regardless of the frame. -/
lemma ticks_cost (n : ℕ) : -Real.log (s.ticks n).h ≤ Real.log 2 * (n+1) := by
  simpa [ticks] using s.frame.neg_log_step_le (n+1)

lemma mem_ticks (n : ℕ) {t} (ht : t ∈ a.times) :
    t ∈ s.stripe n ↔ t s.j - t a.center ∈ (s.ticks n).stripe := by
  change (t s.j - t a.center ∈ s.frame.frame ∧ s.frame.digit n (t s.j - t a.center) = true) ↔ _
  rw [and_iff_right (s.fits _ ht),ClockFace.digit_eq_true]
  rfl

lemma digit {x : Ribbon} (root : x.star.root = a.center) (leaf : x.star.Leaf s.j)
    (sub : x.times ⊆ a.times) (n : ℕ) :
    x.Digit (Real.log 2 * (n+1 : ℝ)) (s.stripe n) :=
  ⟨s.j,x.mem_leaves.mpr leaf,s.ticks n,s.ticks_cost n,fun _ ht =>
    by rw [root]; exact s.mem_ticks n (sub ht)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Test.Socket
