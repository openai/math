module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.SteadyAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Seam

/-!
# To the peeling stage

Reference cap pipeline (ADS seed through tube). Staging the final
peeling step. In slab coordinates:

* `Scout` is a perturbation of the real pattern, before exposure to
  the exterior solution.
* `Raft`: a field with some comparison properties. We will use the
  K-inserted solution, and prepare ray charts for its geometry.
* `Optics`: a pair of ray charts — including caustic-free margins, a
  phase discrepancy bound near peel, and separation of the sheets.

This describes ray preparation **through all of the slab remaining
after a peel launch time**, even though the actual solution with hard
waves hasn't been constructed there yet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix Ultra CEFE
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {P : Type}

/-- Smooth probe fields. -/
structure Scout [TopologicalSpace P] (D : Deck) (b : Pattern)
    (f : Hy (P → V 4 → Raw)) : Prop where
  solves : Ev (∀ᶠ x in 𝓝ˢ slab, ∀ p, TrueAt 0 (f p) x)
  runs : Ev (Runs f slab)
  before : Ev (∀ᶠ x in 𝓝ˢ (D.sector (4.85 * b.U)), ∀ p, f p x = b.W x)
  close (p : Hy P) (x : Hy (V 4)) (n : ℕ) : Ev (x ∈ slab) →
    jnorm n (f p - b.W) x ≺ 1

/-- Small exponent for the slit leading into peel. -/
def peelPower : ℝ := 1e-15

variable [Request] [Design]

section Real

variable [Moment]

/-- Time scale τ. -/
def nick : ℝ := h ^ peelPower

def Deck.first (D : Deck) : ℝ := D.star - 2 * nick

def Deck.slit (D : Deck) : Set ℝ :=
  Icc (D.star - 2.5 * nick) (D.star - 0.55 * nick)

/-- With `t` a time in slit: just before peeling off.
Within slit (hence near peel), `bead` is near the ring. -/
def Deck.bead (D : Deck) : Set (V 4) :=
  {x ∈ slab | x 0 ∈ D.slit ∧ Chamber.gap (D.native x) ≤ nick ^ (1.5 : ℝ)}

/-- Ray chart build-time domain, including a bit before peel launch. -/
def Deck.mast (D : Deck) (r : ℝ) : Set (V 4) :=
  {z ∈ Tube.disc r | z 0 ∈ Icc (D.star - 2.5 * nick) 0.25}

/-- Single slab ray chart (covering a sleeve of the ray sheet).
Geometry through peel launch and to slab top. -/
structure RayChart (D : Deck) (g : Chamber.Field) (r : ℝ) (F : V 4 → V 4) : Prop where
  time (z) : F z 0 = z 0
  turn (z k) : F (z + Tube.deck k) = F z
  bound {z} : z ∈ Tube.disc r → ‖sp (F z)‖ ≤ 0.4
  det {z} : z ∈ Tube.disc r → (jacmat F z).det ≠ 0
  inj {z z'} : z ∈ Tube.disc r → z' ∈ Tube.disc r →
    F z = F z' → ∃ k, z' = z + Tube.deck k
  small {z} : z ∈ D.mast r → F z ∈ slab ∧ R (F z) < 0.27
  side {z} : z ∈ D.mast r → 6 ≤ D.side (F z)
  optical {z} : z ∈ D.mast r → ∀ i : Fin 4, i ≠ 1 →
    bil (g (F z)) (pd 0 F z) (pd i F z) = 0
  covers {x} : x ∈ D.bead → ∃ z ∈ Tube.disc (r / 4), F z = x

structure RayPair (D : Deck) (g : Chamber.Field) (r : ℝ) (F : Bool → V 4 → V 4) : Prop where
  chart (s) : RayChart D g r (F s)
  separate {s s'} {z z'} : s ≠ s' → z ∈ D.mast r → z' ∈ Tube.disc r →
    D.star + h ^ (peelPower / 3) ≤ z 0 → F s z = F s' z' →
      h ^ (0.6 : ℝ) ≤ ‖Tube.transverse z‖ + ‖Tube.transverse z'‖

end Real

open Classical in
/-- Inverse coordinate choice of `Tube.back`. -/
def astern (r : ℝ) (F : V 4 → V 4) (x : V 4) : V 4 :=
  if g : ∃ z ∈ Tube.disc r, ∃ k, x = F z + Tube.lat k then g.choose else 0

variable [Scene]

/-- Properties wanted of a field before making the ray charts. In particular,
an early sector is close even to a `boost` rectangle, and there is agreement
with the K solution before peel. -/
structure Raft [TopologicalSpace P] (D : Deck) (b : Pattern) (k : Hy Chamber.KCore)
    (boost : Hy Chamber.Field) (f : Hy (P → V 4 → Raw)) : Prop where
  runs : Ev (Runs f slab)
  solves : Ev (∀ᶠ x in 𝓝ˢ slab, ∀ p, TrueAt 0 (f p) x)
  close (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ slab) →
    jnorm 100 (f p - b.W) x ≺ 1
  steady (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ slab) →
    SteadyAt 100 nick⁻¹ (f p) x
  boosted (p : Hy P) (x : Hy (V 4)) : Ev (x ∈ D.sector (1.5 * b.U)) →
    JetAt loss 10 (h ^ (0.99999999 : ℝ)) ((cap (f p)).g - D.fromEnd boost) x
  agrees : Ev (∀ x ∈ slab, D.phase x ≤ -0.00002 * nick → x 0 ≤ 0.05 →
    ∀ᶠ y in 𝓝 x, ∀ p, (f p y).metric = D.fromNative k.g y)

/-- Early chart agrees with the ring phase, up to an Eulerian phase slip.
The slip used is the same across the parameter family. -/
structure Slip (D : Deck) (r : ℝ) (spin : Hy ℝ)
    (F : Hy (V 4 → V 4)) (c : Hy (V 4 → ℝ)) : Prop where
  eqn : Ev (∀ z ∈ Tube.disc r, F z ∈ D.bead →
    ∀ q ∈ Ax.polarDom, Ax.polar q = D.native (F z) →
      ∃ n : ℤ, Chamber.psi spin q = z 1 + c (F z) + 2 * Real.pi * n)
  axis (z : Hy (V 4)) : Ev (z 0 ∈ D.slit ∧ Tube.transverse z = 0) →
    Chamber.gap (D.native (F z)) ≲[loss] h
  covers (z : Hy (V 4)) : Ev (z ∈ Tube.disc r ∧ F z ∈ D.bead) →
    ‖Tube.transverse z‖ ≲[loss] h + Chamber.gap (D.native (F z))
  smooth : Ev (∀ x ∈ D.bead, ContDiffAt ℝ ∞ c x)
  cheap (x : Hy (V 4)) : Ev (x ∈ D.bead) → AllJetAt .base 1 c x
  small (x : Hy (V 4)) : Ev (x ∈ D.bead) →
    c x ≲[loss] (h + Chamber.gap (D.native x)) ^ 2

/-- Transversality at intersections with the model's scri. -/
def Scrapes (D : Deck) (b : Pattern) (r : ℝ) (F : Hy (V 4 → V 4)) : Prop :=
  ∀ z : Hy (V 4), Ev (z ∈ D.mast r) → ‖Tube.transverse z‖ ≺ 1 →
    (cap b.W).Ω (F z) ≺ 1 →
    1 ≲ ‖Tube.transverse
      ((jacmat F z)⁻¹ *ᵥ Coord.gradUp (cap b.W).g (cap b.W).Ω (F z))‖

structure Rigging (D : Deck) (b : Pattern) (u : Hy (V 4 → Raw))
    (r : ℝ) (F : Hy (Bool → V 4 → V 4)) : Prop where
  steady (s) (z : Hy (V 4)) : Ev (z ∈ D.mast r) →
    SteadyAt 20 (h ^ (-Tube.q₀)) (F s) z
  det (s) (z : Hy (V 4)) : Ev (z ∈ D.mast r) → 1 ≲ (jacmat (F s) z).det
  margin {s s'} (z z' : Hy (V 4)) : s ≠ s' →
    Ev (z ∈ D.mast r ∧ z' ∈ Tube.disc r ∧ F s z = F s' z') →
    1 ≲ bil ((cap u).g (F s z)) (pd 0 (F s) z) (pd 0 (F s') z')
  transition {s s'} (z z' : Hy (V 4)) (l : Tube.Word) : s ≠ s' →
    Ev (z ∈ D.mast r ∧ z' ∈ Tube.disc r ∧ F s z = F s' z') →
    (∀ i ∈ l, i < 2) →
    ‖pds l (Tube.transverse ∘ astern r (F s') ∘ F s) z‖ ≲[loss]
      h ^ (-Tube.q₀ * l.length) * (h + ‖Tube.transverse z‖ + ‖Tube.transverse z'‖)
  scrape (s) : Scrapes D b r (F s)

/-- The required properties of the ray charts. -/
structure Optics [TopologicalSpace P] (D : Deck) (b : Pattern)
    (f : Hy (P → V 4 → Raw)) (spin : Hy (Bool → ℝ)) (r : ℝ)
    (F : Hy (P → Bool → V 4 → V 4)) : Prop where
  radius : r ∈ Ioc 0 1
  runs : Ev (∀ s, Runs (fun p => F p s) univ)
  pair : Ev (∀ p, RayPair D (cap (f p)).g r (F p))
  costs (p : Hy P) : Rigging D b (f p) r (F p)
  slip (s) : ∃ c, ∀ p : Hy P, Slip D r (spin s) (F p s) c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
