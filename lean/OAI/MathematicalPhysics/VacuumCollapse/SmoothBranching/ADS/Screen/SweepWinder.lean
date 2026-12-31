module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepBrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarReel

/-!
# Fit correction in families

We add a family rule to the local fit correction interface. Like the
individual cost estimates, this can be used on short windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

public section

open ZoomCalc Kin Kiosk

class WinderTheory : Prop where
  wind [Zoom] {X Rx : Type} [Reps X Rx] {R : Reel X} {p : Pilot} {c : X → Pair} :
    p.Shape → R.w = p.width →
    R.PairF .base 0 c →
    (∀ x y, y ∈ R.set x → High 0 ((c x).1 y - p.g y)) →
      R.PairF .base (-braceFee p) (fun x => brace p (c x))

namespace Kin

/-! ## Local costs for short windows -/

variable [Zoom] {T : K} {u v : ℝ} {c d : Pair}

theorem Short.zero : Short T v 0 :=
  ⟨fun _ _ _ => .zero, fun _ _ _ => .zero⟩

theorem Short.mono (hc : Short T v c) (hu : u ≤ v) : Short T u c :=
  ⟨fun x hx ht => (hc.bulk x hx ht).mono hu, fun t ht n => (hc.screen t ht n).mono hu⟩

theorem Short.add (hc : Short T v c) (hd : Short T v d) : Short T v (c+d) :=
  ⟨fun x hx ht => (hc.bulk x hx ht).add (hd.bulk x hx ht),
   fun t ht n => (hc.screen t ht n).add (hd.screen t ht n)⟩

theorem Short.neg (hc : Short T v c) : Short T v (-c) :=
  ⟨fun x hx ht => (hc.bulk x hx ht).neg, fun t ht n => (hc.screen t ht n).neg⟩

theorem Short.sub (hc : Short T v c) (hd : Short T v d) : Short T v (c-d) := by
  rw [sub_eq_add_neg]; exact hc.add hd.neg

theorem Short.smul {a : K} (hc : Short T v c) (ha : Price u a) :
    Short T (u+v) (a • c) :=
  ⟨fun x hx ht => ha.smul (hc.bulk x hx ht), fun t ht n => ha.smul (hc.screen t ht n)⟩

theorem Short.congr (hc : Short T v c) (h : Same c d) : Short T v d :=
  ⟨fun x hx ht => h.1 hx ▸ hc.bulk x hx ht,
    fun t ht n => h.2 ▸ hc.screen t ht n⟩

theorem Short.sub_symm (hc : Short T v (c-d)) : Short T v (d-c) := by
  simpa only [neg_sub] using hc.neg

theorem Short.sub_trans {e} (hc : Short T v (c-d)) (hd : Short T v (d-e)) :
    Short T v (c-e) := by
  simpa only [sub_add_sub_cancel] using hc.add hd

theorem Short.here (hc : Short T v c) (n : KS2) :
    Price v (Knob.point n (c.2 T)) :=
  hc.screen _ (by rw [sub_self]; exact Price.zero) n

end Kin

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
