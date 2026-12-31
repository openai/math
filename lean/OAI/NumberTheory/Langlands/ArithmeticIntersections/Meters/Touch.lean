module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Printed

/-!
# Replacement by a.e. equal clips
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {o : OrdFrame} {p : Nat.Primes}

open Epoch
variable {A B : Lab o.kit} {T : PlaceTower}

lemma Epoch.echo_congr {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
    {X : ℕ → Type} [∀ s, Finite (X s)] (I : Type) [Finite I]
    {x y : r.Clip X} {s} (e : x s = y s) :
    echo I x s = echo I y s := by
  rw [echo,family,echo,family,e]

namespace Photo

lemma touch (c : Crown U o.proto) {x y : Photo p A} (hx : x.Soft U) (hy : y.Soft U)
    {f : Filter (Lantern p)} (hf : f ≤ sky U p)
    (h : ∀ᶠ j in f, ∀ᶠ s in haze.f, ∀ d, x j d s = y j d s) :
    Spacing c f x y 0 := by
  intro t
  rw [mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h,hf hx,hf hy,hf (sky_shines _ p)] with j hj ix iy J
  have e : gleam c t x j = gleam c t y j := by
    refine J.agree _ (Tame.belt _ _ (ix.whirl _)) (Tame.belt _ _ (iy.whirl _)) ?_
    filter_upwards [hj] with s hs
    rw [belt_eq,belt_eq]
    refine iSup_congr (fun d => iSup_congr fun i => ?_)
    rw [Lantern.whirl,Lantern.whirl,Rollup,Wheel.mono_spin,Wheel.mono_spin,echo_congr _ (hs d)]
  simp [e]

end Photo
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
