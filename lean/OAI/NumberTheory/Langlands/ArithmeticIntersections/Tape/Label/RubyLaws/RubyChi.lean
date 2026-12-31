module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RubyLaws.RubyEye
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.TapeKoszul
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.KoszulTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.LengthKoszul

/-!
# Euler characteristic lower bound for the eye
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

namespace RubyLaws

open scoped Topology

variable [R.NeutralTensor] {F : Filter (Profile G)} {r : ℝ}
    (hl : l.RubyLaws F r) (vis : l.source.Vision F)
    {X : R.C} {w : ℝ}

include hl vis

theorem convex_eye {u v z : ℝ} (hw : 0 < w) (hu : w ≤ u) (hv : w ≤ v)
    (e : u - w = z - v) (hx : NeutralObj X) (S : Sb X) :
    R.rk (l.source.eye F u S).obj + R.rk (l.source.eye F v S).obj ≤
      R.rk (l.source.eye F w S).obj + R.rk (l.source.eye F z S).obj := by
  obtain ⟨p,hp,_⟩ := hl.tape.exists_large 0
  obtain ⟨q,hq,h⟩ := hl.tape.exists_large (logPrime p)
  have ne : p ≠ q := fun he => h.ne (congrArg _ he)
  have eq := R.rkLength.sb_koszul
    (koszul_wr (hl.tape.radT_koszul hp hq ne hw.le hu hv e) X)
    (l.source.eye F u S) (l.source.eye F v S)
  rw [hl.pull_eye_pair vis hx hp hq ne hw hu hv] at eq
  refine eq.trans_le (add_le_add le_rfl (R.rk_mono (sup_le ?_ ?_)))
  · exact hl.push_eye_le vis hx hq (hw.trans_le hu) (by linarith) S
  · exact hl.push_eye_le vis hx hp (hw.trans_le hv) (by linarith) S

theorem chi_le_eye {S : Sb X} (hs : l.source.Sees F S) (hw : 0 < w) :
    l.source.mult * R.chi w S.obj ≤ R.rk (l.source.eye F w S).obj := by
  let d x := R.rk (l.source.eye F x S).obj - l.source.mult * R.chi x S.obj
  have hd : Tendsto d atTop (𝓝 0) := hs.tendsto
  let z x := x + (x-w)
  have hz : Tendsto z atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop w).mono fun x hx => le_add_of_nonneg_right (sub_nonneg.mpr hx))
      tendsto_id
  suffices 0 + 0 ≤ d w + 0 by simpa [d] using this
  refine le_of_tendsto_of_tendsto (hd.add hd) (tendsto_const_nhds.add (hd.comp hz)) ?_
  filter_upwards [eventually_ge_atTop w] with x hx
  have h := hl.convex_eye vis hw hx hx (z := z x) (by unfold z; ring) hs.ambient S
  change d x + d x ≤ d w + d (z x)
  unfold z at h
  dsimp only [d, chi, z]
  linarith only [h]

end RubyLaws
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
