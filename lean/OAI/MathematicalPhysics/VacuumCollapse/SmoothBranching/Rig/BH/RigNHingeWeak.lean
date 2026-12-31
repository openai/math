module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNHingeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNVSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMPotentialProfile

/-!
# Weak hinge design and detuning

Ni–Nj. At a hinge we can program a family of lenses. After a weak
placement (here represented by its optical effect), we have:

* continuous detuning test crossing zero with the correct face signs;
* at zeros of the test, an actual bridge with pinched blocks;
* a uniform band for the recurrence based at the hinge;
* boosted estimates on the band, and exponent accuracy, in the limit
  of perturbations of the original background.

Two simplifications:

* The test is the critical value of a saddle function on the hinge seam.
* Instead of using coordinates adapted to a center curve, we rely on
  Hessian inequalities, including a strict upper bound on the pure
  axial second derivative which will survive the lens.

Definitions are in `BH` under `Rig`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Bichar Band Filter Set Ultra
open scoped ContDiff Matrix.Norms.Elementwise Topology

variable {X : Type}

/-- Background disk and problem data. The filter describes proximity
to the central parameter. -/
structure Disk (X : Type) where
  J : ℕ
  P : ℝ
  rate : ℝ
  gap : ℝ
  U : Set (V 4)
  v : Vertex
  orig : X
  l : Filter X
  g : X → Met
  c : X → Hb.Cell

variable (d : Disk X)

def Disk.e (x : X) : Phase := (d.c x).dir 0

def Disk.τ : ℝ := d.v.x 0

def Disk.seam : VSeam := ⟨d.v.cut, d.τ, d.P, d.U⟩

def Disk.detune (x : X) : ℝ := (d.c x).chart.d

/-- Put the site here. At the disk origin this is the hinge event. -/
def Disk.site (x : X) : V 4 := tx d.τ (ray (d.g x) 0 (d.e x) d.τ).1

structure Safe (G : Met) : Prop where
  per : Function.Periodic G (tx d.P 0)
  reg : ∀ z ∈ d.U, Regular G z
  cd : ∀ z ∈ d.U, ContDiffAt ℝ (max 60 (d.J + 2) : ℕ) G z

structure Base : Prop where
  depth : 2 ≤ d.J
  gap : 0 < d.gap
  op : IsOpen d.U
  echo : ∀ x, (x + tx d.P 0 ∈ d.U) ↔ x ∈ d.U
  countable : d.l.IsCountablyGenerated
  central : pure d.orig ≤ d.l
  safe : ∀ᶠ x in d.l, Safe d (d.g x)
  cells : ∀ᶠ x in d.l, (d.c x).Valid d.P (d.g x)
  zero : d.detune d.orig = 0
  through : Through (d.g d.orig) d.U 0 (d.e d.orig) d.P
  hinge : ∃ Λ > (0 : ℝ), d.rate ∈ Icc Λ (2 * Λ) ∧
    Hinge Λ d.P (d.g d.orig) (d.e d.orig) d.v
  tends : TendsCOn (d.J + 2 : ℕ) d.l d.g (d.g d.orig) d.U
  dir : TendsCAt 2 d.l (fun x => (d.c x).dir) (d.c d.orig).dir 0

/-! ## Lens effect hypotheses -/

/-- Eligible (disk parameter, rate dial, actual metric). -/
abbrev Allow (X : Type) := X → ℝ → Met → Prop

/-- Requirements on a weak placement, at wavelengths tending to zero.
The kick rule is required when the disk parameters tend to the origin
and the rate tends to a dial sufficiently close to the target rate.
Span is required in a **fixed** neighborhood. -/
structure Waves (lens : ℝ → Profile) (ε : Hy ℝ) (yes : Hy (Allow X)) : Prop where
  pos : Ev (0 < ε)
  small : Near (𝓝 0) ε
  safe : Ev (∀ x a G, yes x a G → Safe d G ∧ |d.detune x| ≤ ε)
  kick : ∃ H ∈ 𝓝 (d.v.cut.ofChart 0), ∀ᶠ b in 𝓝 d.rate,
    ∀ (x : Hy X) (a : Hy ℝ) (G : Hy Met), Ev (yes x a G) →
      Near d.l x → Near (𝓝 b) a →
      ∃ hot : Set (V 4), ∃ w : Hy Vertex,
        Ev (w.x = d.site x) ∧
        Weak.Kick d.J d.U hot ε (d.g d.orig) (d.g x) G d.v w (lens b).phi ∧
        ∀ h ∈ H, Weak.Span (d.g d.orig) d.U hot d.v.x .past d.P 0 h

/-! ## Test and conclusions -/

/-- The detuning test and band data are functions of just a metric pair.
This is useful for taking limits, including within the background disk. -/
structure Kit where
  test : Met → Met → ℝ
  roll : Met → Met → Roll
  guard : Met → Met → Prop
  ρ : ℝ

variable (k : Kit)

structure Works : Prop where
  bg : ∀ g G, (k.roll g G).g = g
  actual : ∀ g G, (k.roll g G).G = G
  tends {ι : Type} {l : Filter ι} {g G : ι → Met} {g₀ G₀ : Met}
    (guard : k.guard g₀ G₀) (guard' : ∀ᶠ i in l, k.guard (g i) (G i))
    (bg : Lite l g g₀ d.U) (lite : Lite l G G₀ d.U) :
    Tendsto (fun i => k.test (g i) (G i)) l (𝓝 (k.test g₀ G₀)) ∧
    Tends l k.ρ d.seam (fun i => k.roll (g i) (G i)) (k.roll g₀ G₀) ∧
    Tendsto (fun i => (k.roll (g i) (G i)).e) l (𝓝 (k.roll g₀ G₀).e)

variable (K δ : ℝ)

/-- For a metric on the disk itself, at zero background detuning,
we have the band conclusions for this exact bridge. -/
structure Quiet (x : X) : Prop where
  guard : k.guard (d.g x) (d.g x)
  zero : k.test (d.g x) (d.g x) = 0
  ok : OK K δ k.ρ d.seam (k.roll (d.g x) (d.g x))
  e : (k.roll (d.g x) (d.g x)).e = d.e x

/-- Internal conclusions at every eligible pair on a reduced window. -/
structure Plays (ε : ℝ) (x : X) (G : Met) : Prop where
  guard : k.guard (d.g x) G
  neg : d.detune x = -ε → k.test (d.g x) G < 0
  pos : d.detune x = ε → 0 < k.test (d.g x) G
  ok : k.test (d.g x) G = 0 → OK K δ k.ρ d.seam (k.roll (d.g x) G)
  pinch : k.test (d.g x) G = 0 →
    ∃ b, Hb.AtBridge d.P G (k.roll (d.g x) G).e b ∧ Hb.Pinched d.rate d.gap d.P b
  through : k.test (d.g x) G = 0 → Through G d.U 0 (k.roll (d.g x) G).e d.P

/-- External conclusions on approaching the disk origin. -/
structure Sharp (ε : Hy ℝ) (b : ℝ) (x : Hy X) (G : Hy Met) : Prop where
  boost : Boost d.J uf @ε k.ρ (fun i => k.roll (d.g (@x i)) (@G i))
    (k.roll (d.g d.orig) (d.g d.orig))
  exponent : Ev (k.test (d.g x) G = 0) → ∀ w : Hy (Hb.Block × Hb.Block),
    Ev (Hb.AtBridge d.P G (k.roll (d.g x) G).e w) →
    Near (𝓝 (b * d.P)) (Hb.exponent w)

/-- The working window shrinks after fixing the waves, then the angle
tolerance. `Sharp` applies whenever parameters tend to the disk origin
and dials tend to a point in the reduced open dial set. -/
def Prepares (lens : ℝ → Profile) : Prop :=
  ∀ (ε : Hy ℝ) (yes : Hy (Allow X)), Waves d lens ε yes →
    ∃ K > (1 : ℝ), ∀ δ : ℝ, 0 < δ → ∃ k : Kit, k.ρ ∈ Ioc 0 δ ∧ Works d k ∧
      ∃ U ∈ d.l, ∃ V ∈ 𝓝 d.rate, IsOpen V ∧
        (∀ x ∈ U, d.detune x = 0 → Quiet d k K δ x) ∧
        Ev (∀ x ∈ U, ∀ a ∈ V, ∀ G, yes x a G → Plays d k K δ ε x G) ∧
        ∀ b ∈ V, ∀ (x : Hy X) (a : Hy ℝ) (G : Hy Met),
          Ev (yes x a G) → Near d.l x → Near (𝓝 b) a → Sharp d k ε b x G

class API : Prop where
  design {X : Type} {d : Disk X} {s : Set (V 3)} {w : V 3}
    (base : Base d) (hu : rad w = 1) (hs : w ∈ interior s) (ha : w 0 < 0) :
    d.seam.Good ∧ d.site d.orig = d.v.x ∧ Tendsto d.site d.l (𝓝 d.v.x) ∧
    ∃ lens : ℝ → Profile, Prepares d lens ∧ ∃ I ∈ 𝓝 d.rate,
      Profile.Family lens I ∧ ∀ a ∈ I, (lens a).Support s

export API (design)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.BH
