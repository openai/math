module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Chart
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

class SwitchKit (M : World) : Prop extends ChartKit M where
  diff (A : Wire) : ∃ e : Chart A (A.prod A) A,
    e.Honest ((Hom.id A).prod (-Hom.id A)) ((Hom.id A).coprod (Hom.id A)) ∧
    ∀ {a : ★ Arena} (x y : A.Register a), e.left (x.pack y) = x.low y ∧ e.right (x.pack y) = x.high y
  high_temp {a : ★ Arena} {A : Wire} (t : Temp) (x y : A.Register a) :
    temp t (x.high y) = temp t y + D x y

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Arena DigitWindows.PairedData in
theorem SwitchKit.event : ∀ᵂ M, SwitchKit M := by
  eventually M =>
  refine' { toChartKit := ‡ChartKit.event, .. }
  all_goals transfer

  · intro A
    refine ⟨diffChart _, ⟨GoodChart.diff, (tr_eq_iff ..).mpr ?_,(tr_eq_iff ..).mpr ?_⟩,
      fun _ _ => ⟨rfl,rfl⟩⟩
    · intro x w
      rw [char_prod,GoodChart.proj_apply,diffChart_apply]
      simp [sub_eq_add_neg]
    · intro x w
      rw [char_prod,GoodChart.incl_apply,diffChart_symm_apply]
      simp
  · intros
    rw [length_highOut]
    ring

open ValuedLattice

namespace RegisterModel.Rep

variable [M : World] [Arith M] [SwitchKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : A.Register a}
variable {b : RegisterModel ρ a t} {X Y : b.Obj A}

lemma low (h : b.Rep x X) (k : b.Rep y Y) : b.Rep (x.low y) (X ⊓ Y) := by
  obtain ⟨e,r,p⟩ := SwitchKit.diff A
  rw [← (p x y).1]
  simpa [pull_pair] using (h.pack k).left r

lemma high (h : b.Rep x X) (k : b.Rep y Y) : b.Rep (x.high y) (X ⊔ Y) := by
  obtain ⟨e,r,p⟩ := SwitchKit.diff A
  rw [← (p x y).2]
  simpa [push_coprod] using (h.pack k).right r

lemma gap (h : b.Rep x X) (k : b.Rep y Y) :
    gap X Y = zoom (t.unit ρ) (D x y) := by
  rw [gap_eq,(h.high k).size,k.size,SwitchKit.high_temp,map_add]
  abel

lemma le (h : b.Rep x X) (k : b.Rep y Y) :
    X ≤ Y ↔ Tiny (D x y / ρ) := by
  rw [← arr_id,h.arr k,Free,FeeKit.fee_id]

end RegisterModel.Rep

end OAI.AlgebraicGeometry.ZilberPink.Grid
