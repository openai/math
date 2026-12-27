module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.VoicePerform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Rest.Finish


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open H SharedCat Film

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] {F : Level}

/-- At the matched pair of stripes, vanishing under slot evaluation in both,
on a sufficiently long interval, implies vanishing even at nearly combined
thickness in either, on the indicated shorter interval. Tested at a finite
sector refining that used for the matching rule. The thickness gain uses the
exact triangles. No limit in the width. -/
theorem interpolate_muted
    {E : Level} {v : FPlace F} (v' : FPlace E)
    (hp : v'.p = v.p)
    (hve : ∀ s, A.shiftAt E (.finite v') s ≤ A.shiftAt F (.finite v) s)
    (hu : F.Unram v.p) {i : ℤ} (hi : 0 < i)
    {I J L : Stripe F}
    (hJ : I.shift (F.jump v i) = J)
    (hL : L = I ∨ L = J)
    {a b c D d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hc' : c ≤ a+b)
    (hD : Real.exp I.y * logPeriod v.p * (a+b) ≤ D)
    (hd : d ≤ Real.exp I.x * logPeriod v.p * (a+b-c))
    (hle : A.shiftAt E (.finite v') d ≤ A.shiftAt E (.finite v') D)
    (w : ℝ) :
    let s := A.shiftAt E (.finite v')
    (T.muted (s D) w (I.packet a) ⊓ T.muted (s D) w (J.packet b)).push (Depth.proj hle _) ≤
      T.muted (s d) w (L.packet c) := by
  exact Rest.interpolate_muted T v' hp hve hu hi hJ hL ha hb hc hc' hD hd hle w

/-- Overlap from matching many stripes at once: the deficit of joint colength
of specialized kernels is bounded below by a sum of local area terms over
pairs at distinct shifts, with scale set by the lower stripe of each pair. -/
theorem packet_deficit (v : FPlace F)
    (hu : F.Unram v.p) (U : Stripe F)
    {ι : Type} (s : Finset ι) (k : ι → ℤ) (hk : ∀ i ∈ s, k i ≤ 0)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (w) (hw : (∑ i ∈ s, a i) * logPeriod v.p ≤ w) (D) :
    let η i := Real.exp U.x * (F.jump v (k i)).R * logPeriod v.p
    let d := A.shiftAt F (.finite v) D
    let X i := d.spec (T.K w (U.shift (F.jump v (k i))) (a i))
    ∑ i ∈ s, η i * a i ≤ D →
      F.mass (.finite v) * U.κ *
        (∑ i ∈ s, ∑ j ∈ s, if k i < k j then η i * a i * a j else 0) ≤
        (∑ i ∈ s, colen (X i)) - colen (s.inf X) := by
  exact Rest.packet_deficit T v hu U s k hk a ha w hw D

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
