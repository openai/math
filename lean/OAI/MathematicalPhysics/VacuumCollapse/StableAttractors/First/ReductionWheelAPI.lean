module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Banked
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Circuit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Wheel meets the banking condition

Run outputs: `bank_wheel` for reduction estimates (`BankAPI`); `feel_wheel` and
`bound_wheel` for more specific requirements (smaller constants, etc.).

Cyclic families satisfy the conditions at their fixed level and constant cost.
Thus at any standard order and bank cost on a Run.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open scoped Price

attribute [local instance] Run.curr
open Red

-- begin internal

namespace Mint

open Filter
open scoped FastGear
open Gear hiding norm C
set_option synthInstance.maxSize 512

variable [cut : Cut]

structure Coin [Trial] (u : X 4) (n : ℕ) (K : ℝ) : Prop where
  bd : Level false per n (wheel u).frame K
  room : Room n per (wheel u).g K
  dock : Dock n per (anchor u) K

def Full [Trial] (u : X 4) := Coin u (depth^4) (bank ^ (0.01 : ℝ))

theorem usually : UsuallyT (∀ u ∈ cube, Full u) := by
  apply lastly
  unfold UsuallyT
  filter_upwards [wheel_bundle (c := cut), le_depth 20] with t h hd
  intro b p hb hp
  replace h := h b p hb hp
  refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
  have hi : Tendsto (fun [Cur] => @bank (last b p)) curU atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hb)
  have big (M : ℝ) : Ev (M ≤ @bank (last b p) ^ (0.01 : ℝ)) :=
    ((tendsto_rpow_atTop (by norm_num)).comp hi).eventually (eventually_ge_atTop M)
  have hd' := hd.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  obtain ⟨⟨K, _, bd⟩, ⟨M, r⟩, N, d⟩ :=
    h.cyclic.stable (e := well) (d := (well + lip)/2)
      (Ev.all (Nat.zero_lt_succ _)) hu hd' (Nat.le_add_right _ _)
      (by price only [h.well.1]) (by price only [h.well.2])
      (by price only [h.well.2, Solve.lip_range.2])
  evt [bd, r, d, big (K*1), big M, big N] with bd r d hk hm hn
  refine @Coin.mk cut (last b p) u _ _ (bd.mono hk) (r.weaken hm) ?_
  unfold anchor
  rw [well_last]
  exact d.weaken hn

omit cut in
theorem small_bank [Trial] : bank ^ (0.01 : ℝ) ≤ bank :=
  Real.rpow_le_self_of_one_le one_le_bank (by norm_num)

variable [Run] {u : ℋ (X 4)}

theorem good (hu : Ev (u ∈ cube)) : Ev (Full u) :=
  ((Run.ap (P := ∀ u ∈ cube, Full u) usually).and hu).mono fun a => a.1 _ a.2

theorem spend (hu : Ev (u ∈ cube)) (n : ℕ) : Ev (Coin u n bank) := by
  evt [good hu, depth_large n] with h hd
  have l : n ≤ depth^4 := hd.trans (Nat.le_self_pow (by decide) _)
  exact ⟨(h.bd.lower (Nat.cast_le.mpr l)).mono small_bank,
    (h.room.lower l).weaken small_bank, (h.dock.lower l).weaken small_bank⟩

end Mint

open Mint

-- end internal

variable [Cut] [Run] {u : ℋ (X 4)}

public theorem bank_wheel (hu : Ev (u ∈ cube)) :
    Banked (anchor u) (wheel u) := /-impl-/ {
  eq := Ev.all rfl
  dock n := (spend hu n).mono Coin.dock
  room n := (spend hu n).mono Coin.room
  launch n := (spend hu n).mono fun h => h.bd.fst.snd.fst
  gas n := (spend hu n).mono fun h => h.bd.snd }

public theorem feel_wheel (hu : Ev (u ∈ cube)) :
    Ev (∀ x, x ≠ 0 → temporalSize ((wheel u).g x) ≤ bank ^ (0.01 : ℝ)) ∧
    Ev (GentleBound (wheel u).g (((depth : ℝ)^2)⁻¹) bank) := /-impl-/ by
  refine ⟨(good hu).mono fun h => h.room.bound,
    (good hu).mono fun h => h.room.gentle.weaken ?_ small_bank⟩
  unfold rate
  price [depth_pos]

public theorem bound_wheel (hu : Ev (u ∈ cube)) (n : ℕ) :
    Ev (Gear.Has per n (wheel u) ∧ Gear.Ub n (wheel u) bank) := /-impl-/
  (spend hu n).mono fun h => h.bd.fst

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
