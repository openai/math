module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSeed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailTrench
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondFlight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondConicHarp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image

/-!
# Tail bounds on incoming phases and amplitudes

[V] H5/K2. Regularity and leading behavior on the incoming tubes.
The echo is explicit; ray-label coordinates are used for the estimates
(unit derivative cost). The phase must be bounded but only the derivative
along the ray must gain decay. This permits phase pinning without prescribing
the limit at the remote past.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Veil ER Wedge

variable {c : Source.Config} {j : Job c}

/-- Complex amplitude coefficient of the exterior scroll at a tone. -/
def Scroll.A (s : Scroll c) (a : Tone) : Pt → Ten ℂ :=
  fun x j => Rows.coef a (s.amp j) x

namespace Job

/-- Phase bounds on a field given in *reference event* coordinates.
Estimate after composing with `fly`. -/
structure Venue.RigPhase (v : Venue j) (G : Gauge) (I : Set ℝ) (i : j.Id) (n : ℋ ℤ)
    (w : ℝ) (f : ℋ ScalF) : Prop where
  all : v.RigBd G I i n w 0 (f ∘ v.fly i)
  time : v.RigBd G I i n w (Venue.bonus c) (pd 0 (f ∘ v.fly i))

/-- A Taylor coefficient of the root raise. -/
def column (j : Job c) (b : Logbook c) (z : Tick) (n : ℤ) (t : ℝ) :
    Fin 2 → Ten ℝ :=
  plotCoeff z fun p k =>
    Tail.raise ((b.under j z p).play j) (j.now n t) t (Pi.single k 1)

/-- Incidence in reference event coordinates at tone a:
apply the column coefficient at the complementary tick, to the
harp's corresponding harmonic. `e` is the emission tick. -/
def lead (j : Job c) (e : Tick) (u : Harp j) (b : Logbook c) (a : Tone)
    (i : j.Id) (n : ℤ) (x : Pt) : Ten ℂ :=
  if e ≤ a.tick ∧ Tone.Admits e.n a.k then
    let z : Tick := ⟨a.tick.n - e.n, a.δ && !e.δ⟩
    blend (j.column b z n (x 0)) (u i a.k ((j.beam i).dec x))
  else 0

namespace Venue

/-- Phase condition on an actual field. -/
def IncPhase (v : Venue j) (G : Gauge) (I : Set ℝ) (f : ℋ ScalF) : Prop :=
  ∀ (i : j.Id) (n : ℋ ℤ), v.RigPhase G I i n (4*j.w) (f ∘ j.echo n)

/-- Incoming amplitude condition on an actual field and given tone. -/
structure IncAmp (v : Venue j) (G : Gauge) (I : Set ℝ)
    (e : Tick) (u : ℋ (Harp j)) (b : ℋ (Logbook c)) (a : Tone)
    (f : ℋ (Pt → Ten ℂ)) : Prop where
  all (i : j.Id) (n : ℋ ℤ) :
    v.RigBd G I i n (4*j.w) j.m (f ∘ j.echo n ∘ v.fly i)
  error (i : j.Id) (n : ℋ ℤ) :
    v.RigBd G I i n (4*j.w) (j.m + bonus c)
      (((f ∘ j.echo n) - j.lead e u b a i n) ∘ v.fly i)

end Venue
end Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
