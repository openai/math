module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Eff.SplitGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Automatic splitting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {t : Tape P L} (ht : t.Valid)
include ht

namespace Eff

variable (hp : p ∈ t.uses) (hy : Y ≤ X) (hz : Z ≤ X) {U} (hU : t.Fixed X w U)
include hp hy hz hU

local notation:max "I" => U ⊓ Mor.ker (t.resG X Z w)
local notation:max "V" => Mor.push (t.resG X Y w) (U ⊓ Mor.ker (t.resG X Z w))
local notation:max "g₀" => gap U (Mor.pull (t.resG X Y w) V)
local notation:max "s" => P.spec p
local notation:max "e₀" a:arg b:arg => Specialization.excessMap (P.spec p) a b
  (t.S X w) (t.S Z w) (t.res X Z w) U ⊥
local notation:max "e₁" a:arg b:arg => Specialization.excessMap (P.spec p) a b
  (t.S X w) (t.S Y w) (t.res X Y w) U V

omit ht hp hy hz hU in
private lemma large {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∀ᶠ r : ℝ in atTop, y ≤ r*x :=
  (eventually_ge_atTop (y/x)).mono fun _ hr => (div_le_iff₀ hx).mp hr

variable [Ambient R] [IsDense R] [Excess R] [HaveTapeDepth]

omit hp in
lemma split_lt (lt : Y.band.hi < Z.band.lo) :
    V = (t.resG X Y w).push U := by
  apply le_antisymm (Mor.push_mono _ inf_le_left)
  rw [Mor.push_le_iff, ← gap_nonpos]
  obtain ⟨p,hp⟩ := ht.uses_nonempty
  have := ht.places.spec hp
  obtain ⟨α,hα,h⟩ := exists_between (show Y.band.upper < Z.band.lower from Real.exp_lt_exp.mpr lt)
  obtain ⟨β,hβ,h⟩ := exists_between h
  have hb := (Y.band.upper_pos.trans hα).trans hβ
  have hba := sub_pos.mpr hβ
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := (β-α) * δ / (β + (β-α))
  have pe : 0 < ε := div_pos (by positivity) (by positivity)
  obtain ⟨D,e₁'⟩ := excessMap_wide (B := t.S Y w) (t.res X Y w)
    (K := {(U,V)}) isCompact_singleton pe
  obtain ⟨C,e₀'⟩ := excessMap_wide (B := t.S Z w) (t.res X Z w)
    (K := {(U,⊥)}) isCompact_singleton pe
  obtain ⟨r,hr,hD,hC,hY,hZ⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((large hba D).and ((large hb C).and
    ((large (sub_pos.mpr hα) (Y.age * logPrime p * Y.band.upper)).and
      (large (sub_pos.mpr h) (Z.age * logPrime p * Z.band.lower)))))).exists
  have le : 0+r*α ≤ r*β := by simpa using mul_le_mul_of_nonneg_left hβ.le hr.le
  have b₁ : Y.upperDepth p (w+r-w) ≤ r*α := by unfold Box.upperDepth; linarith only [hY]
  have b₂ : r*β-0 ≤ Z.lowerDepth p (w+r-w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) Z.band.lower_pos.le)
    linarith only [hZ]
  have k₁ : width (0+r*α) (r*β) = r*(β-α) := by
    rw [width, max_eq_left (sub_nonneg.mpr le)]; ring
  have k₂ : width 0 (r*β) = r*β := by rw [width, sub_zero, max_eq_left (by positivity)]
  rw [zero_add]
  apply le_of_mul_le_mul_left _ (mul_pos hr hba)
  rw [← k₁]
  refine (gap_bound ht hp hy hz hU (by linarith : w ≤ w+r) b₁ le b₂).trans ?_
  refine (add_le_add (e₀' (P.spec p) _ _ (by rwa [ht.places.weight hp,k₂,one_mul])
    U ⊥ rfl) (e₁' (P.spec p) _ _ (by rwa [ht.places.weight hp,k₁,one_mul]) U V rfl)).trans ?_
  rw [k₁,k₂, ← add_mul, ← mul_add, mul_assoc, mul_assoc]
  exact le_of_eq (by rw [show (β+(β-α))*ε = _ from mul_div_cancel₀ _ (by positivity)])

omit hp in
lemma split_band (hle : Y.band.hi ≤ Z.band.lo) : V = (t.resG X Y w).push U := by
  apply eq_of_le_of_rk_ge (Mor.push_mono _ inf_le_left)
  suffices rk ((t.resG X Y w).push U) ≤ rk V + t.mult * (Y.age * (Y.band.hi-Y.band.hi)) by
    simpa using this
  refine ge_of_tendsto (f := fun x => rk V + t.mult * (Y.age * (Y.band.hi-x)))
    (x := 𝓝[<] Y.band.hi) ?_ ?_
  · exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub nhdsWithin_le_nhds)))
  filter_upwards [Ioo_mem_nhdsLT Y.band.lt] with x hx
  let D := Y.withBand ⟨Y.band.lo, x, hx.1, (sub_le_sub hx.2.le le_rfl).trans Y.band.short⟩
  have dy : D ≤ Y := ⟨⟨le_rfl, hx.2.le⟩, le_rfl⟩
  let f := t.resG Y D w
  have cmp : f.push V = f.push ((t.resG X Y w).push U) := by
    unfold f
    rw [← Mor.seq_push, ← Mor.seq_push, ht.res_resG w hy dy]
    exact split_lt ht (dy.trans hy) hz hU (hx.2.trans_le hle)
  have h₁ := f.gap_push V ⊥
  have h₂ := f.gap_push ⊤ ((t.resG X Y w).push U)
  rw [cmp, Mor.push_bot, gap_eq, gap_eq, sup_bot_eq, sup_bot_eq, Sb.rk_bot, Sb.rk_bot] at h₁
  have top B : rk (⊤ : (t.S B w).Cut) = t.mult * B.mass :=
    (Sb.rk_top _).trans (ht.rankS B w)
  rw [Mor.push_top, (ht.resG_epic dy w).range, gap_eq, gap_eq, top_sup_eq, top_sup_eq,
    top, top, Box.mass, Box.mass, FBand.len, FBand.len] at h₂
  have cost : t.mult * (Y.age * (Y.band.hi - Y.band.lo)) -
      t.mult * (D.age * (D.band.hi - D.band.lo)) = t.mult * (Y.age * (Y.band.hi-x)) := by
    simp [D]
    ring
  rw [← cost]
  linarith only [h₁,h₂]

end Eff

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
