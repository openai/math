module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Image
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Approx
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Single-wave probes

Real periodic linear probes in lab and in fixed aligned coordinates.
These are approximate solutions (or exact for a negligible forcing).
They are used both for [V] J2 (two-probe argument for the rank condition)
and for Foundry (linearized jet control).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open Veil ER Aug Tail

structure Probe where
  /-- Lab components. -/
  g : TenF
  profile : Source.Profile
  force : TenF

namespace Probe

variable {c : Source.Config}

def feed (p : Probe) : Feed ℝ :=
  (0, p.profile, p.force)

def run (p : Probe) : Run c ℝ := (p.g, 0)

variable (j : Job c) (K : Scale)

/-- Aligned components. -/
def h (p : Probe) : TenF := pullTen j.base.phi p.g

local notation "k" => K.val

/-- Physical estimates. `b` is the limiting aperture. -/
structure Good (b : ℝ) (p : ℋ Probe) : Prop where
  lin : Ev (j.base.Lin Set.univ p.feed p.run)
  periodic : Ev (Cyl.Periodic p.g j.base.L ∧ Cyl.Periodic p.force j.base.L)
  profile : Ev (Source.Valid p.profile ∧ tsupport p.profile ⊆ j.box)
  msg (n : ℕ) : CMod K n p.profile
  force : CNeg K (c.r + 18000) p.force
  metric : CMod K (99 * c.r / 100) p.g
  tail : CMod K (c.r + 18000) (j.base.linTail p.feed p.run)
  below : Ev (∀ x ∈ j.D.cove j.D.tail, j.D.v x ≤ j.D.lo (j.D.θ x) → p.h j x = 0)
  cost (x : ℋ Pt) (_ : Ev (x ∈ j.arena)) :
    K.g.Sym ⊤ (p.h j) x (k • j.cost x) (k ^ 5 * j.ρ x ^ j.m)
  dark (e : ℝ) (_ : b < e) (x : ℋ Pt) (_ : Ev (x ∈ j.arena ∧ x ∉ j.tubes e))
      (_ : Job.Away (j.vertices b) x) (σ : ℝ) :
    K.g.Sym ⊤ (p.h j) x (j.cost x) (k ^ σ * j.ρ x ^ j.m)

/-- Extra primitive orders. -/
def Plus (n : ℕ) (p : ℋ Probe) : Prop :=
  ∃ q : ℋ Source.Profile, (∀ d : ℕ, CMod K d q) ∧
    Ev (Source.Valid q ∧ tsupport q ⊆ j.box ∧ pds (List.replicate n 0) q = p.profile)

def duo (p r : Probe) (x : Pt) : Ten ℂ :=
  fun m => ⟨p.h j x m, r.h j x m⟩

def unphase (freq : ℝ) (i : j.Id) (p r : Probe) : Pt → Ten ℂ :=
  fun x => Complex.exp (-Complex.I * freq * (j.beam i).phase x) • duo j p r x

/-- Leading profile in complex demodulation (carrier `K` times
a signed factor `w`). Reference echo, regular beam. -/
def Leading (w : ℝ) (i : j.Id) (p r : ℋ Probe) (A : ℋ (Pt → Ten ℂ)) : Prop :=
  ∀ x : ℋ Pt, j.Optic x → Ev (x ∈ (j.beam i).tube j.G j.w) →
    K.g.Sym ⊤ (unphase j (k * w) i p r - A) x (j.cost x) (a k * j.ρ x ^ j.m)

end Probe

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
