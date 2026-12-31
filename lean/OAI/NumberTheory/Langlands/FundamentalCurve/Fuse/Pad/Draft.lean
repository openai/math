module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.Ward
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMixSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Model on short young box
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
variable {a b : ℝ}

local notation:max "s" => P.spec p
local notation:max "v₀" => P.place p
local notation:max "W" => P.reduce p a b
local notation:max "row" => Place.rgt (P.place p) a b
local notation:max "col" => Place.lft (P.place p) a b
local notation:max "loc" => Place.isLocal_reduce (P.place p) a b _

local notation:max "N" => A.crossed p X Y u a b U
local notation:max "M" => Place.rgt (P.place p) a b (B.T v) (A.S Y u)
local notation:max "Sw" => Specialization.sp (P.spec p) a b (sheet A B Y u v)


/-- Model e-cost in slot-rank units. -/
def Draft (A B : Tape P L) (D : Box L) (v ε : ℝ) (Y : Box L) (u : ℝ) :=
  ∃ K, (B.T v).Rational K ∧ (B.T v).rank - rk K = m B D ∧
    gap (K.tensor ⊤) (wall A B D Y u v) ≤ (A.S Y u).rank * ε

variable {ε : ℝ}

omit [TapeMap.TapeAPI] [SplitAPI] hU in
lemma young (hε : 0 < ε) :
    ∃ c > 0, ∀ (Y : Box L), Y.band.len < c → Y.age ≤ c → ∀ u, Draft A B D v ε Y u := by
  have vh := (D.mass_pos.trans hv).le
  obtain ⟨V,hV,k,hk,h⟩ := ha.slot.thin (hb.code vh D).1 ε hε
  let z (x : ℝ) : TimeGroup Unit := (Multiplicative.ofAdd x, ())
  have mem : z ⁻¹' V ∈ 𝓝 0 :=
    (show Continuous z from by unfold z; fun_prop).continuousAt.preimage_mem_nhds hV
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp mem
  refine ⟨min k d, lt_min hk hd, fun Y hl hy u => ?_⟩
  have thin : Y.profile.Thin V k (z Y.band.lo) := by
    constructor
    · rintro ⟨x,⟨⟩⟩ hx
      apply @hsub (x.toAdd - Y.band.lo)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hz := model_support (subset_tsupport _ hx)
      change Y.band.lo ≤ x.toAdd ∧ x.toAdd ≤ Y.band.hi at hz
      exact ⟨by linarith, (sub_le_sub hz.2 le_rfl).trans_lt (lt_min_iff.mp hl).2⟩

    · intro x
      rw [Box.profile_apply]
      split
      · exact (le_min_iff.mp hy).1
      · exact hk.le
  let E := D.shift Y.band.lo
  have pr := hb.ev_projection (show E.mass < v from (mass_shift D _).trans_lt hv)
  refine ⟨_, pr.rational, ?_, ?_⟩
  · rw [← pr.rank, hb.valid.rankS, show E.mass = D.mass from mass_shift ..]
  have g := h Y u (z Y.band.lo) (show 0 ≤ Y.profile by exact bot_le) le_rfl (by simpa)
  simp only [Slot.gr, Slot.den, ha.slot.top, ha.slot.bottom, AF.sub_bot, AF.sub_top,
    grCut, inf_top_eq, sup_bot_eq] at g
  rw [hb.act vh, tsub_zero, Box.mass_profile, ← ha.valid.rankS Y u, dist_eq_rdist, rdist] at g
  rw [Sb.tensor_top]
  exact (le_add_of_nonneg_left (gap_nonneg ..)).trans g


omit [TapeMap.TapeAPI] [SplitAPI] hU in
lemma model_cost (draft : Draft A B D v ε Y u)
    (G : Sb (W (S Y u).obj)) :
    width a b * (r₀ - ε) * (S Y u).rank ≤
      gap ⊤ (Sw (J Y u v) ⊔ M G) + r₀ * rk G := by
  have := ha.good p
  obtain ⟨K,hr,hk,hd⟩ := draft
  have g : gap (M G) (Sw (J Y u v)) ≤ r₀ * rk G + width a b * ((S Y u).rank * ε) := by
    refine (gap_triangle _ (Sw (K.tensor ⊤)) _).trans (add_le_add ?_ ?_)
    · unfold sheet
      rw [gap, Specialization.sp_lft, Place.rk_rgt,
        Specialization.rk_rgt_inf_sp _ _ _ _ _ hr, ← hk, sub_mul]
    · refine ((s).gap_sp_le ..).trans ?_
      rw [ha.weight, one_mul]
      exact mul_le_mul_of_nonneg_left hd (le_max_right ..)
  have j : gap ⊤ (Sw (J Y u v)) = width a b * (r₀ * (S Y u).rank) := by
    rw [← ha.rank hb Y u hv, (ha.proj hb Y u hv).rank,
      gap, top_inf_eq, ← (s).sp_top a b (Sh Y u v), Specialization.rk_sp,
      Specialization.rk_sp, ha.weight, one_mul, mul_sub, Sb.rk_top]
    rfl
  rw [gap, top_inf_eq] at j ⊢
  rw [gap_eq, sup_comm] at g
  linarith only [g,j]


lemma draft_test (draft : Draft A B D v ε Y u)
    {j : ℤ} {z : ℝ} (hc : Cross p j X Y a b)
    (hz : 0 ≤ z) (hl : b-a ≤ Y.lowerDepth p z) :
    width a b * (r₀ - ε) * (S Y u).rank ≤
      z * X.band.upper * (gap ⊤ (hs X U) + r₀ * rk U) +
      (s).excess a b (Sh X u v) (J X u v) (cyl X U) := by
  refine (ha.model_cost hb hv draft N).trans ?_
  have g := ha.ward_sheet hb hv hU hc hz hl
  have h := ha.ward_slot hU hc hz hl
  have nn : 0 ≤ r₀ := (mul_pos hb.valid.mult_pos D.mass_pos).le
  exact (add_le_add g (mul_le_mul_of_nonneg_left h nn)).trans_eq (by ring)

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
