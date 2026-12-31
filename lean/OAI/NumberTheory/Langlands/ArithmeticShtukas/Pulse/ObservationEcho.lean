module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Listen
public import OAI.NumberTheory.Langlands.EN.CapDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.DispAlg

/-!
# Echoing a digit

An exact catalyst observation emits to the original digit if the digit
self-emits with upper cap. In a split register the observation is just the
digit with cold complement.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

variable {G : Geo finiteKit} {A K : Lab finiteKit} {D : ALab finiteKit}
    {x : State G D.lab} {y : State G A} {z : A → D} {s t : ℝ}

/-- Larger release temperature. -/
theorem Heard.reheat (h : Heard D z s x y) (hs : 0 ≤ s) (hst : s ≤ t) :
    Heard D z t x y := by
  rw [Heard, ← add_sub_cancel s t, ← heat_heat _ _ hs (sub_nonneg.mpr hst),
    h, heat_snd _ _ (sub_nonneg.mpr hst), warm_anchor]

theorem Heard.echo (h : Heard D z t x y) (self : Emits D x x) (high : High (.reg D) x t) :
    Emit D ⟨z, True.intro⟩ y x := by
  let m : Map (A.prod D.lab) D.lab := ⟨fun a => a.2 + z a.1, True.intro⟩
  have e : Emit D m (listen D z x) x := by
    rw [listen, emit_push_iff]
    convert (emit_snd_iff D (.id _) x x (0 : State G A)).mpr self using 1
    ext a
    change (a.2 + -z a.1) + z a.1 = a.2
    rw [neg_add_cancel_right]
  have hot := e.heat_left (.snd ..) t
  rw [h] at hot
  apply (emit_fst_iff _ _ _ _ (anchor G D.lab t)).mp
  convert ((emit_snd_iff D (.id _) _ _ y).mpr high.emit).neg.add hot using 1
  ext a
  change z a.1 = -(a.2 : D) + (a.2 + z a.1)
  rw [neg_add_cancel_left]

open Canvas

theorem heard_fst [Control G] (c : Caps D x 0 t) (K : Lab finiteKit) :
    Heard D (fun a : D.lab.prod K => a.1) t x (x ⊗ₑ 0) := by
  let z : (D.lab.prod K) → D := fun a => a.1
  let e := (Gate.swap ..).trans (((Shift.reg D).onFst K).gate.trans (.swap ..))
  let f : ((D.lab.prod K).prod D.lab) → D := fun i => i.2 + z i.1
  have fe : (fun i => (e i).1.1) = f := by
    funext i
    exact add_comm (z i.1) i.2
  have l : push e (listen D z x) = (x ⊗ₑ 0) ⊗ₑ 0 := by
    rw [push_eq_iff]
    refine Fills.ext (c := tile f x) ?_ ?_ (low_listen z c.lowAll)
    · rw [tile_listen]
      exact (fills_refl _).plus_left (fills_zero ..)
    · rw [tile_gate, tile_tens, tile_tens, fe]
      exact ((fills_refl _).plus_right (fills_zero ..)).plus_right (fills_zero ..)
  apply push_injective e
  rw [push_heat e _ (.snd ..) (fun _ _ => Iff.rfl), l, heat_snd _ _ c.le, zero_warm]
  unfold e
  rw [push_trans, push_swap, push_trans, c.high.onFst, push_swap]

theorem Heard.split_push [Control G] (h : Heard D z t x y) (c : Caps D x 0 t)
    (e : Gate A (D.lab.prod K)) (he : ∀ a, (e a).1 = z a) :
    push e y = x ⊗ₑ 0 :=
  (h.push e he).unique (heard_fst c _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
