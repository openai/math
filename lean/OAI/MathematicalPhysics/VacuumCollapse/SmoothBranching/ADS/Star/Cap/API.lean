module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Row
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Actual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Bend

/-!
# The folded cap for an actual sample

Boundary for the ADk3 step. On the centered launches we keep both:

* a quiet cap on the actual fold, aligned in quiet marking (mass in
  station units), as input to the AF assembly;
* a way to read out a normalized AF seed/box after the final choice and
  widening of the cap, so that we can track **the same** cap to the last
  cut in that assembly. This is why `Ready` quantifies over kites.

Only the sample is involved; persistence of the star readout under local
changes for the reflecting insertion belongs to the other part of the
ADk step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Cap

set_option autoImplicit false

@[expose] public section

noncomputable section

open Attach Attach.Host Filter
open scoped ContDiff

/-- Aperture input, in quiet coordinates. The bottom marking goes from
station labels to these coordinates. -/
structure Pattern where
  m : ℝ
  R : ℝ
  d : Data
  x : V 3 ≃ₜ V 3
  α : V 3 → ℝ

def Pattern.kite (p : Pattern) (a : ℝ) (c : Cartan.Cap) (K : Set (V 4)) (h : V 4 → ℝ) : Kite :=
  wrapKite p.m p.R p.d p.x p.α a c K h

/-- The normalized-box readout for a widened cap `v`. Vacuum data in
station units are related to seed data by length factor `v.m`.
The maps have directions:

* `γ`: station to seed spatial labels;
* `Ψ`: seed box to quiet cap coordinates.

Through the horizon the cap regions correspond exactly (and the
wedge too); the seed box may use less on the *post* side. -/
structure Print (k : ℕ) (c : Core) (v : Kite) (l : Leg)
    (γ : V 3 ≃ₜ V 3) (Ψ : V 4 ≃ₜ V 4) : Prop where
  valid : l.Valid k
  matched : l.Match c v.m
  gamma : ContDiff ℝ ∞ γ
  gamma_symm : ContDiff ℝ ∞ γ.symm
  gamma_tail (x : V 3) (hx : l.seed.R ≤ rad x) : γ.symm x = v.m • x
  launch : (l.seed.d.scale v.m).pullback γ = c.d
  radius : l.box.R = v.R / v.m
  seed_radius : l.seed.R = l.box.R
  shelf : Shelf k 1 l.box.R l.box.c
  psi : ContDiff ℝ ∞ Ψ
  psi_symm : ContDiff ℝ ∞ Ψ.symm
  psi_tail (p : V 4) (hp : l.box.R ≤ rad (sp p)) : Ψ p = Static.dil v.m p
  time (p : V 4) : Ψ p 0 = p 0
  omega (p : V 4) : v.c.Ω (Ψ p) = l.box.c.Ω p
  cone (p : V 4) :
    (Cone.ofSlice (v.c.g (Ψ p))).pull (jacmat Ψ p) =
      (Cone.ofSlice (l.box.c.g p)).scale (v.m ^ 2)
  wedge_iff (p : V 4) :
    Ψ p ∈ wedge v.m v.R ↔ p ∈ wedge 1 l.box.R
  through (p : V 4) :
    Ψ p ∈ v.K ∧ v.a / 2 ≤ v.h (Ψ p) ↔ p ∈ l.box.K ∧ l.box.a ≤ l.box.w p
  sheet (p : V 4) :
    Ψ p ∈ v.K ∧ v.h (Ψ p) = v.a / 2 ↔ p ∈ l.box.K ∧ l.box.w p = l.box.a

/-- Wrapped fold with the option for any approved widening. -/
structure Ready (k : ℕ) (c : Core) (p : Pattern) : Prop where
  wrapped {r : ℕ} (hr : r ≤ k + 25000) :
    Wrapped r p.m p.R (fun θ => c.h.r (0, θ)) p.d p.x p.α
  fold : p.d.pullback p.x = c.fold
  readout {r : ℕ} (hr : k + 10 ≤ r)
      {a : ℝ} {c' : Cartan.Cap} {K : Set (V 4)} {h : V 4 → ℝ}
      (ok : (p.kite a c' K h).Ok r) :
    ∃ l γ Ψ, Print k c (p.kite a c' K h) l γ Ψ

/-- For the centered launches. -/
class Issue [ECore] [Run] [Chambers] [EmitterStart] [Closed.Passage] [Folds] : Prop where
  ev : ∀ᶠ n in atTop, ∃ p, Ready afOrder (actual n) p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Cap
