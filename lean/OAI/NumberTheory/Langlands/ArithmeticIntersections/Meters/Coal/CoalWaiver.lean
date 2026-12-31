module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.CoalCross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Waiver

/-!
# The crossing is waived
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Measurements Epoch Filter Cuts Lineup Real
open scoped SG
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

open scoped Topology
variable {S T : Floor}

variable (e)

def pan (S T : Floor) (x y : ℝ) : e.Clip (S ⋄₉ T).flat :=
  bothClip (e.heat x) (e.heat y)

private def d (S T : Floor) (s : ℕ) :=
  log 4 + (log (Nat.card (S.flat s)) - log (Nat.card (T.flat s)))

private lemma diff (hm : mass S = mass T) :
    Tendsto (fun s => d S T s / norming s) haze.f (𝓝 0) := by
  have hw : Tendsto norming haze.f atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (scale_top.mono_left haze_free)
      |>.const_mul_atTop (by norm_num)
  simp only [d,add_div,sub_div]
  have k := ((tendsto_const_nhds (x := log 4)).div_atTop hw).add
    (Tendsto.sub (size S) (size T))
  rw [hm,sub_self,zero_add] at k
  exact k

variable [LocalScene.RecordIncrement] [Nontrivial N]

lemma waive (hm : mass S = mass T)
    (f : ∀ s, S.flat s × T.flat s ≃ S.flat s × T.flat s)
    (h : ∀ᶠ s in haze.f, Rescue (f s))
    {x} (hx : 0 ≤ x) :
    Waived (pull f (pan e S T x 0)) (pan e S T 0 x) := by
  intro J hJ
  refine ⟨fun s => (x/2 * log 4) + x^2/height J s * d S T s,?_,?_⟩
  · have c := ((tendsto_const_nhds (x := x/2 * log 4)).div_atTop (scale_top.mono_left haze_free))
      |>.add ((diff hm).const_mul (2*x^2/J))
    rw [mul_zero,zero_add] at c
    refine c.congr (fun s => ?_)
    unfold norming height
    have := scale_pos s
    field_simp
  filter_upwards [h] with s hs
  refine (cross _ e.ap hs hx (height_pos hJ s)).trans ?_
  have b : Stand.rebate (pull f (pan e S T x 0)) s =
      -(x * log (Nat.card (S.flat s))) / 2 := by
    rw [Stand.rebate,pull,price_pull]
    erw [west_fee (e.c s) e.ap (X := S.flat s) (Y := T.flat s) hx]
  have c : Stand.rebate (pan e S T 0 x) s =
      -(x * log (Nat.card (T.flat s))) / 2 := by
    rw [Stand.rebate]
    erw [east_fee (e.c s) e.ap (X := S.flat s) (Y := T.flat s) hx]
  rw [b,c]
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (le_of_eq ?_))
  unfold tip d
  ring
end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
