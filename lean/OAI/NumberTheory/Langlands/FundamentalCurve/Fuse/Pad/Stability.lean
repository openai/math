module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Test
import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pair.Bisect

/-!
# Fixed cuts are tight
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D

local notation:max "S" => A.S
local notation:max "T" => B.T
local notation:max "am" => A.amplify (B.T v)
local notation:max "cyl" X:arg U:arg => Sb.tensor (⊤ : Bundle.Cut (B.T v)) (U : Bundle.Cut (A.S X u))
local notation:max "hs" X:arg U:arg => wall A B D X u v ⊔
  Sb.tensor (⊤ : Bundle.Cut (B.T v)) (U : Bundle.Cut (A.S X u))
variable [TapeMap.TapeAPI] [SplitAPI]
variable (hv : D.mass < v) {U} (hU : A.Fixed X u U)
include hv hU
variable [Excess R] [IsDense R]
variable {ε : ℝ}
local notation:max "balance" => (gap ⊤ (hs X U) + m B D * rk U)


lemma balanced :
    r₀ * (S X u).rank ≤ balance := by
  have l : Continuous (fun δ => (r₀ - δ) * (S X u).rank) := by fun_prop
  have r : Continuous (fun δ => Real.exp δ * balance) := by fun_prop
  have h := le_of_tendsto_of_tendsto (l.continuousWithinAt (x := 0) (s := Set.Ioi 0))
    r.continuousWithinAt ?_
  · simpa using h
  filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
  obtain ⟨c,hc,draft⟩ := ha.young hb hv hd
  refine bisect (p := fun X => ∀ U, A.Fixed X u U →
    (r₀ - δ) * (S X u).rank ≤
      Real.exp δ * (gap ⊤ (hs X U) + r₀ * rk U))
    (lt_min hc hd) ?_ ?_ X U hU
  · intro Y hy V hV
    exact ha.sharp hb hv hV hc draft (lt_min_iff.mp hy).1 (lt_min_iff.mp hy).2.le
  · intro X Y Z g l r V hV
    have f := EfficiencyAPI.fixed ha.valid
    rw [g.rank ha.valid, mul_add]
    refine (add_le_add (l _ (f.res_push g.left hV)) (r _ (f.res_push g.right hV))).trans ?_
    have k := g.cogap (ha.am_valid hb hv) (ha.fixed_hs hb hv hV)
    rw [ha.res_hs hb hv V g.left, ha.res_hs hb hv V g.right] at k
    rw [k, g.fixed ha.valid hV]
    exact le_of_eq (by ring)


lemma upper :
    rk (F A B D X u v U) ≤ r₀ * rk U := by
  have b := ha.balanced hb hv hU
  rw [gap, top_inf_eq, Sb.rk_top, ← ha.rank hb X u hv, (ha.proj hb X u hv).rank] at b
  rw [F, rk_push, qG, (ha.proj hb X u hv).ker, gap_eq, sup_comm, ← Sb.top_tensor]
  have aux {x y z r : ℝ} (h : x - y ≤ x - z + r) : z - y ≤ r := by linarith only [h]
  exact aux b

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
