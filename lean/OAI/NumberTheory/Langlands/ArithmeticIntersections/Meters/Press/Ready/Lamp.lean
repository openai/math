module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tour
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console

/-!
# Lit lanterns and eligibility
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

open Lantern

namespace Press.Ready

variable (hr : d.Ready) {p : E}
include hr

lemma often {P : Lantern p → Prop} (h : ∀ᶠ l in sky d.U p, P l) :
    (d.raw E).Often fun j : d.Step p => P (d.lamp j) :=
  ((sky_ev _ _ _).mp h).mono fun _ hm =>
    hm.mono fun _ hn _ => hn _ rfl rfl (hr.shines ..)

lemma ref (s : Stock d.U) (j : d.Step p) :
    j.ref ((d.L j.n).sensorRow (s j.n)) = (d.lamp j).base (s j.n) :=
  hr.base p s _ _ (Nat.cast_nonneg j.m)

lemma eligible [VerticalSystem] {s : Stock d.U} {x : Gleam p s} (hx : Affordable d.U x)
    {y : Gleam p s} (hxy : ∀ᶠ l in sky d.U p, y l = x l) :
    (d.raw E).Eligible (d.draft p y) := by
  obtain ⟨D,hD⟩ := hx.bound
  refine ⟨D, ?_⟩
  have z := hr.often (p := p) ((hD.and hx.snow).and hxy)
  refine z.mono fun m hm => hm.mono fun n hn i => ?_
  let j : d.Step p := ⟨m,n,i⟩
  have h : dist (j.ref _) (x (d.lamp j)) ^ 2 ≤ D ∧ Snow (j.ref _) (x (d.lamp j)) := by
    erw [hr.ref s j]; exact (hn i).1
  rw [← (hn i).2] at h
  exact h

end Press.Ready
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
