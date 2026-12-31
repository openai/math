module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Draft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.CrossFrame

/-!
# Sharp crossing test as p grows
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


variable {c : ℝ} (hc : 0 < c)
    (draft : ∀ Y : Box L, Y.band.len < c → Y.age ≤ c → ∀ u, Draft A B D v ε Y u)
    (hl : X.band.len < c)
include hc draft hl

lemma sharp {τ : ℝ} (ht : X.band.len ≤ τ) :
    (r₀ - ε) * (S X u).rank ≤ Real.exp τ * balance := by
  refine CrossFrame.sharp ?_ Set.infinite_univ hc (add_nonneg (gap_nonneg ..)
    (mul_nonneg (mul_pos hb.valid.mult_pos D.mass_pos).le
      ((Sb.rk_bot _).symm.trans_le (rk_mono bot_le)))) ht
  intro η pos
  obtain ⟨C,g⟩ := excessMap_wide (aid _) (A := Sh X u v) (B := Sh X u v)
    (isCompact_singleton (x := (J X u v,cyl X U))) pos
  refine ⟨C, ?_⟩
  intro p _ Y d z δ cr len small age big hz zb
  have := ha.good p
  have wd : width 0 d = d := by simp [width, cr.le]
  specialize g (P.spec p) 0 d (by rwa [ha.weight, one_mul, wd]) _ _ (Set.mem_singleton _)
  rw [Specialization.excessMap_aid, wd] at g
  have test := (ha.draft_test hb hv hU (draft Y (len.trans_lt hl) small u) cr hz zb).trans
    (add_le_add le_rfl g)
  refine le_trans ?_ test
  rw [wd, ha.valid.rankS, ha.valid.rankS, Box.mass, Box.mass, len, age]
  exact le_of_eq (by ring)

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
