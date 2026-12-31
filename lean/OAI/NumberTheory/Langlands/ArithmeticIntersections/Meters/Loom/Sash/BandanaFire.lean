module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Sash.Bandana

/-!
# Loom: heat sash
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes} {s : ℕ}

namespace Sash

variable (c p)
variable (X : ℕ → Type) [∀ s, Finite (X s)]

@[implicit_reducible] def kiln (x : ℝ) : Sash c p X :=
  fun _ => .pile (.mark _ _ (0,0)) (.mark _ _ (rail c x))

lemma kiln_wash (x s) : (kiln c p X x s).Wash :=
  (Fabric.wash_mark _).pile (Fabric.wash_mark _)

variable [VerticalSystem] [TestAPI]

lemma kiln_tight (x) : ∀ᶠ s in atTop, (kiln c p X x s).Tight (c.ceiling s) := by
  filter_upwards [reach_top.eventually (eventually_ge_atTop |x|)] with s hs
  have h₀ : Stitchable ((c.X s).localD p) (c.ceiling s) (rail c 0) :=
    rail_stitchable c p s (x := 0) (by simpa using (reach_pos s).le)
  rw [show rail c 0 = (0,0) by simp [rail,Apt.atTime]] at h₀
  exact (Fabric.mark_tight h₀).pile (Fabric.mark_tight (rail_stitchable c p s hs))

lemma kiln_covers [∀ s, Nonempty (X s)] {x} (hx : 0 ≤ x) :
    (kiln c p X x).Covers (Mist.ash c p X x) (fun s => x * Real.log (Nat.card (X s))) where
  wash _ := kiln_wash ..
  tight := kiln_tight ..
  raw _ _ := rfl
  price _ _ := Cuts.price_fire _ _ hx

end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
