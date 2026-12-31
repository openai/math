module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.CoalCrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.CoalTip

/-!
# Single-index crossing inequality
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Measurements Tensor Real
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {N : Type}
variable (c : LocalScene p N) (a : Apt N) {H x : ℝ}

open Cuts
variable {X Y : Type} [Finite X] [Finite Y]

def west (X Y : Type) [Finite X] [Finite Y] (x : ℝ) : State c.D.data (X × Y) :=
  twin (fire c a x) (fire c a 0)
def east (X Y : Type) [Finite X] [Finite Y] (x : ℝ) : State c.D.data (X × Y) :=
  twin (fire c a 0) (fire c a x)

lemma west_eq :
    west c a X Y x = c.D.record (0,0) id ⊔ c.D.record (a.atTime 0 x) Prod.fst := by
  rw [west, twin, zero_fire, fire,State.pull_sup,
    Scene.pull_record, Scene.pull_record, Scene.pull_record, sup_right_comm,
    ← Scene.record_prod]
  rfl

lemma east_eq :
    east c a X Y x = c.D.record (0,0) id ⊔ c.D.record (a.atTime 0 x) Prod.snd := by
  rw [east, twin, zero_fire, fire,State.pull_sup,
    Scene.pull_record, Scene.pull_record, Scene.pull_record, ← sup_assoc,
    ← Scene.record_prod]
  rfl

variable [Nonempty X] [Nonempty Y]

lemma west_fee (hx : 0 ≤ x) : (west c a X Y x).val.price.toReal = x * log (Nat.card X) := by
  rw [west,price_twin,price_fire _ _ hx,price_fire _ _ le_rfl,zero_mul,EReal.coe_zero,
    add_zero,EReal.toReal_coe]

lemma east_fee (hx : 0 ≤ x) : (east c a X Y x).val.price.toReal = x * log (Nat.card Y) := by
  rw [east,price_twin,price_fire _ _ le_rfl,price_fire _ _ hx,zero_mul,EReal.coe_zero,
    zero_add,EReal.toReal_coe]

variable [LocalScene.RecordIncrement] [Nontrivial N]

omit [Nonempty X] [Nonempty Y] in
lemma cross {e : X × Y ≃ X × Y} (he : Rescue e) (hx : 0 ≤ x) (h : 0 < H) :
    (both c H ((west c a X Y x).pull e) (east c a X Y x)).val.price ≤
      (both c H (east c a X Y x) (east c a X Y x)).val.price +
        ((tip H x * (log 4 + (log (Nat.card X) - log (Nat.card Y))) : ℝ) : EReal) := by
  obtain ⟨Z,_,_,f,hf,k⟩ := he
  have add : (west c a X Y x).pull e ≤
      east c a X Y x ⊔ c.D.record (a.atTime 0 x) f := by
    rw [west_eq, east_eq, State.pull_sup, Scene.pull_record, Scene.pull_record,
      sup_assoc, ← Scene.record_prod]
    refine sup_le_sup (c.D.record_id ..) (c.D.record_le _ (fun u v eq => ?_))
    exact k u v (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  have t := Probe.price_mono (tip_record c a f h hx
    (s := both c H (east c a X Y x) (east c a X Y x))
    (by rw [east_eq,both]; exact le_sup_left.trans le_sup_left)
    (by rw [east_eq,both,map_sup,Scene.vert_record]; simpa [higher] using le_sup_left.trans le_sup_right))
  rw [Probe.price_shift] at t
  refine le_trans ?_ (t.trans (add_le_add le_rfl
    (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hf (tip_nonneg h hx)))))
  apply Probe.price_mono
  rw [both,both,sup_right_comm (east ..)]
  exact sup_le_sup add le_rfl

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
