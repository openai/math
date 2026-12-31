module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.HighTest
public import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Obtaining high tests on the unfilled crop
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Jensen BLine

namespace Gate

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {p : Nat.Primes} {F : GField}

structure Dike (r : Request F) (ι : F →+* Cp p) (b : Scope)
    (u : AinfC p → ℝ → S A) : Prop where
  cont {y} : Thick b.δ y → ContinuousOn (u y) b.J
  same {y z d t} : Thick b.δ y → Thick b.δ z → r.Close ι y z d →
    t ∈ b.J → t ≤ r.rate p * d → u y t = u z t
  cues {Z V} {c : Cue p} : Study.Domain Z V → c.Good Z V b →
    ∃ g, On S V g ∧ SignedOn S V g .neg (fun z => u (c.y z) (c.t z))

namespace Dike

variable [WithLine] {r : Request F} {ι : F →+* Cp p} {b : Scope}
  {u : AinfC p → ℝ → S A} (h : Dike r ι b u)

include h

theorem tests {f : ℝ → S A → ℝ}
    (hc : Continuous (fun z : ℝ × S A => f z.1 z.2))
    (hw : ∀ {Z V} {c : Cue p}, Study.Domain Z V → c.Good Z V b →
      WPSHOn V (fun z => f (c.t z) (u (c.y z) (c.t z)))) :
    Tests r ι b (fun y t => f t (u y t)) := by

  have d {y} (hy : Thick b.δ y) : ContinuousOn (fun t => f t (u y t)) b.J :=
    hc.comp_continuousOn (continuousOn_id.prodMk (h.cont hy))
  refine tests_of_cue _ ?_ (fun hy => d hy _ b.zero) ?_ hw
  · intro y hy
    obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn (d hy).abs).bddAbove
    exact ⟨M,fun t ht => hM (Set.mem_image_of_mem _ ht)⟩
  · exact fun hy hz _ cl ht le => congrArg _ (h.same hy hz cl ht le.le)

variable [Rack.NatTransferWorks.{0,0}]

theorem test_gap : Tests r ι b (fun y t => gap 0 (u y t)) := by
  refine h.tests (f := fun _ => gap 0)
    (BTMetric.continuous_gap.comp (continuous_const.prodMk continuous_snd)) ?_
  intro Z V c dom hc
  obtain ⟨_,hg,H⟩ := h.cues dom hc
  exact (SignedOn.const 0).gap H dom.isOpen hg

theorem test_rank (m : ℝ) : Tests r ι b (fun y t => t*m - rk (u y t)) := by
  refine h.tests (f := fun t x => t*m - rk x)
    ((continuous_fst.mul continuous_const).sub (BTMetric.continuous_rk.comp continuous_snd)) ?_
  intro Z V c dom hc
  obtain ⟨_,hg,H⟩ := h.cues dom hc
  simpa only [sub_eq_add_neg, mul_comm m] using
    (hc.harm.const_mul m).wpshOn.add (H.neg_rank dom.isOpen hg)

end Dike
end Gate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
