module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighTest
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Value extrapolation for a projected stream
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith BLine Filter

namespace Stream

variable [LMS.RevalueAPI.{0}]
  {R : Arith} {v : R.Place} {X : R.Bundle}
  {p : Nat.Primes} (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank)
  {F : GField} {ι : F →+* Cp p} {r : Request F}

theorem display_rank (y t) :
    rk (s.display e hx y t) = X.rank * rk (s.act e hx y t) := rfl

theorem act_rank_span (y) {t} (ht : 0 ≤ t) :
    rk (s.act e hx y t) ∈ Set.Icc 0 t := by
  constructor
  · rw [← e.system.rk_zero (X.row hx), ← e.pt_zero]
    exact rk_mono (e.pt_mono (s.nonneg y ht))
  · calc
      _ ≤ rk (e.pt (A := X.row hx) (v.scalarLat X t)) := rk_mono (e.pt_mono (s.upper y t))
      _ = t := by
        erw [e.pt_scalarLat (A := X.row hx), rk_shift, e.system.rk_zero, e.system.mass, one_mul, zero_add]

/-- Exact agreements on a scope. -/
def Steady (ι : F →+* Cp p) (r : Request F) (a : Scope) : Prop :=
  ∀ ⦃y y' d t⦄, Thick a.δ y → Thick a.δ y' → r.Close ι y y' d →
    t ∈ a.J → t ≤ r.rate p * d → s.act e hx y t = s.act e hx y' t

variable {s e hx}

theorem tests_display [WithLine] {a} (hs : s.Steady e hx ι r a)
    (hr : ∀ {S U} {c : Cue p}, Study.Domain S U → c.Good S U a →
      WPSHOn U (fun z => rk (s.play e hx c z))) (m : ℝ) :
    Tests r ι a (fun y t => rk (s.display e hx y t) - t*m) := by
  simp_rw [display_rank]
  apply tests_of_cue
  · intro y _
    refine ⟨X.rank * a.H + a.H * |m|, fun t ht => ?_⟩
    obtain ⟨nonneg,le⟩ := s.act_rank_span e hx y ht.1
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg hx.le nonneg)]
      exact mul_le_mul_of_nonneg_left (le.trans ht.2) hx.le
    · rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg m)
  · intro y _
    suffices ContinuousWithinAt (fun t => rk (s.act e hx y t)) a.J 0 from
      (continuousWithinAt_const.mul this).sub
        (continuousWithinAt_id.mul continuousWithinAt_const)
    unfold ContinuousWithinAt
    dsimp only
    obtain ⟨l,u⟩ := s.act_rank_span e hx y le_rfl
    rw [le_antisymm u l]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      continuousWithinAt_id
      (eventually_mem_nhdsWithin.mono fun _ ht => (s.act_rank_span e hx y ht.1).1)
      (eventually_mem_nhdsWithin.mono fun _ ht => (s.act_rank_span e hx y ht.1).2)
  · intro y y' d t hy hy' _ close ht hv
    rw [hs hy hy' close ht hv.le]
  · intro S U c hU hc
    simp_rw [sub_eq_add_neg, mul_comm _ m, ← neg_mul]
    exact ((hr hU hc).const_mul hx.le).add (hc.harm.const_mul (-m)).wpshOn

end Stream

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
