module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Story.Cube.RecodeToll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Remix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.TollRow

/-!
# The remix toll
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements _root_.NumberField Module Story Epoch Drawer

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]
variable [VerticalSystem]

namespace Remix

variable {K : Type} [Fintype K]
variable (l : Listener) (x : Cube) (b : Basis K ℤ (𝓞 x.F)) (c : Crest)

variable [Pricing] [SaveAPI] {E} (h : x.Valid E) (hp : l.p ∈ E)
include h hp

lemma pick_fare {m t} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    Fare (old l x c m t) (pick l x b c m t) ((m+t)^2 * x.fee b) :=
  fun _ => x.relay_toll b _ _ _ h.a_pos (limit _ h l.p) (h.dvd _ hp) _ hm ht

lemma mod_fare {m t} (hm : 0 ≤ m) (ht : 0 ≤ t) {J} (i : Drawer J) :
    Fare (classic l x c m t i) (modulate l x b c m t i) (i.red^2 * ((m+t)^2 * x.fee b)) := by
  rw [← mul_assoc,← mul_pow,mul_comm _ (m+t),add_mul]
  exact pick_fare l (x.dil i.width) b c (h.dil (positive i)) hp
    (mul_nonneg hm (red_pos i).le) (mul_nonneg ht (red_pos i).le)

end Remix
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
