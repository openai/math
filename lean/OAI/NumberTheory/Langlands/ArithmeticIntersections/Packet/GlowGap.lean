module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Lamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Glow
public import OAI.NumberTheory.Langlands.CutWindow
public import OAI.NumberTheory.Langlands.CutMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutTable
import Mathlib.Tactic.LinearCombination

/-! # Bounded lattice pairing: gap, bonus, Lipschitz -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Cut

variable {S : RankPP Mat ℝ} {z : Cut S}

theorem inf_tensor_unit_left (hz : z ≤ Cut.unit) (X Y : Cut S) :
    (X ⊗ᵤ z) ⊓ (Y ⊗ᵤ z) = (X ⊗ᵤ z) ⊓ Y := by
  ext
  simp only [mem_inf, mem_tensor_of_le_unit hz]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,h.1.2⟩⟩

theorem inf_tensor_unit (hz : z ≤ Cut.unit) (X Y : Cut S) :
    (X ⊗ᵤ z) ⊓ (Y ⊗ᵤ z) = (X ⊓ Y) ⊗ᵤ z := by
  rw [inf_tensor_unit_left hz]
  ext
  simp only [mem_inf, mem_tensor_of_le_unit hz]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem gap_tensor_unit (hz : z ≤ Cut.unit) (X Y : Cut S) :
    (X ⊗ᵤ z).gap (Y ⊗ᵤ z) ≤ X.gap Y := by
  rw [gap_def, inf_tensor_unit_left hz, ← gap_def]
  exact gap_mono_left (tensor_le_of_le_unit hz _) _

end Cut

namespace Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : M.S.Place} (s : Specialization v) [s.Good]
    {L : v.Lat M.hub} {a b : ℝ}

theorem gap_glow (L : v.Lat M.hub) (X Y : Cut M.space) :
    (M.glow s a b L X).gap (M.glow s a b L Y) ≤ (M.window s a b).cutGap X Y :=
  Cut.gap_tensor_unit M.lamp_le_unit _ _

theorem glow_prod (L : v.Lat M.hub) (X Y : Cut M.space) :
    M.glow s a b L (X.prod Y) = (M.glow s a b L X).prod (M.glow s a b L Y) := by
  rw [glow, Obs.cut_prod]
  exact Cut.prod_tensor (Cut.bare_unit.of_le M.lamp_le_unit) _ _

theorem J_prod (L : v.Lat M.hub) (X Y : Cut M.space) :
    M.J s L (X.prod Y) = M.J s L X + M.J s L Y := by
  unfold J
  rw [glow_prod, Cut.rk_prod, Cut.rk_prod]
  ring

@[simp] theorem J_bot (L : v.Lat M.hub) : M.J s L ⊥ = 0 := by
  unfold J
  rw [glow, Obs.cut_bot, Cut.bot_tensor, Cut.rk_bot, Cut.rk_bot, mul_zero, add_zero]

theorem J_sub_le (h : L.Between a b) (X Y : Cut M.space) :
    M.J s L X - M.J s L Y ≤ b * X.gap Y - a * Y.gap X := by
  rw [M.J_glow s h, M.J_glow s h]
  have k : (M.glow s a b L X).rk - (M.glow s a b L Y).rk ≤ (b - a) * X.gap Y := by
    rw [← max_eq_left (sub_nonneg.mpr h.le)]
    exact (Cut.sub_le_gap ..).trans ((M.gap_glow s L ..).trans
      ((M.window s a b).cutGap_le ..))
  rw [Cut.gap_def] at k
  rw [Cut.gap_def, Cut.gap_def, inf_comm Y X]
  linear_combination k

theorem abs_J_sub_le {C : ℝ} (h : L.Between (-C) C) (X Y : Cut M.space) :
    |M.J s L X - M.J s L Y| ≤ C * dist X Y := by
  rw [abs_sub_le_iff]
  change _ ≤ C * (X.gap Y + Y.gap X) ∧ _ ≤ C * (X.gap Y + Y.gap X)
  constructor
  · linear_combination M.J_sub_le s h X Y
  · linear_combination M.J_sub_le s h Y X

theorem J_mono {L' : v.Lat M.hub} (h : L ≤ L') (X : Cut M.space) :
    M.J s L X ≤ M.J s L' X := by
  obtain ⟨a,b,hL,hL'⟩ := L.exists_between_pair L'
  rw [M.J_glow s hL, M.J_glow s hL']
  exact add_le_add (Cut.rk_mono (M.glow_mono s h le_rfl)) le_rfl

/-- Window bonus pays for any supermodularity deficit. -/
theorem J_bonus (h : L.Between a b) (X Y : Cut M.space) :
    M.J s L X + M.J s L Y ≤
      M.J s L (X ⊔ Y) + M.J s L (X ⊓ Y) + (M.window s a b).cutBonus X Y := by
  let g := M.glow s a b L
  have hg : Monotone g := fun _ _ h => M.glow_mono s le_rfl h
  have k : (g X ⊓ g Y).rk - (g (X ⊓ Y)).rk ≤ (M.window s a b).cutBonus X Y := by
    rw [← Cut.gap_of_ge (le_inf (hg inf_le_left) (hg inf_le_right)),
      Obs.cutBonus, ← Cut.gap_of_ge ((M.window s a b).cut_inf_le X Y)]
    dsimp only [g, glow]
    rw [Cut.inf_tensor_unit M.lamp_le_unit]
    exact Cut.gap_tensor_unit M.lamp_le_unit _ _
  have j : (g X ⊔ g Y).rk ≤ (g (X ⊔ Y)).rk :=
    Cut.rk_mono (sup_le (hg le_sup_left) (hg le_sup_right))
  rw [Cut.rk_sup] at j
  rw [M.J_glow s h, M.J_glow s h, M.J_glow s h, M.J_glow s h,
    Cut.rk_sup X Y]
  unfold g at j k
  linear_combination j + k

theorem J_place_top (L : v.Lat M.hub) {d : Mat} (e : Frame d) :
    M.J s L (Cut.place e ⊤) =
      Ranked.rk L * (Cut.place e ⊤ : Cut M.space).rk := by
  obtain ⟨a,b,h⟩ := L.exists_between
  erw [M.J_glow s h, glow_place, SpMap.sp_top, top_inf_eq,
    Cut.rk_place, Cut.rk_place, UnitPP.len_top]
  let P := v.pane a b M.hub
  let t : P.pred Mat.one := L.peek a b
  have k : P.len t = Ranked.rk L - a := (Cut.rk_place (.single 0) (S := P) t).symm.trans
    (M.rk_lamp h)
  change P.len (P.block (Mat.byCoord d) (fun _ => t)) + _ = _
  rw [P.len.block_sum, Finset.sum_const, k, Finset.card_univ, nsmul_eq_mul]
  ring

theorem J_axis (L : v.Lat M.hub) (K : Finset Key) :
    M.J s L (Cut.axis K) = Ranked.rk L * (Cut.axis K : Cut M.space).rk :=
  M.J_place_top s L _

end Mega
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
