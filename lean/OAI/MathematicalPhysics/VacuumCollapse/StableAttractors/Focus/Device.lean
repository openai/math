module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondConicVoice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Device
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel

/-!
# Controller certificate for use in the pinned problem

At one step of the variation recursion we have:

* A provisional macro force to add (the negative of a mean
  acceleration residual).
* An offset (incoming phase discrepancy).

The controller selects device inputs y. The focal inner construction
then determines **actual** emission profiles for y, pairs them as in
`Quartic.device`, and prepares a polar subtraction h for their sources.
The new provisional macro force differs exactly by the emission forces
less the result of applying the operator to h, in the sense of
`Emits`. The controller then supplies a true macro solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open Veil Aug ER Set MeasureTheory
variable {c : Source.Config}

namespace Control

variable {j : Job c}

/-- Label arrays. All single-node data in coordinates of echo zero. -/
abbrev Signal (j : Job c) := j.Id → ℤ → Pt → ℝ

/-- Input class: late in echo number; smooth in time and direction;
subpower estimates uniform through the future. -/
structure Fine (K : Scale) (y : ℋ (Signal j)) : Prop where
  late : Ev (∀ i, ∀ n < 0, y i n = 0)
  smooth : Ev (∀ i n, COn ⊤ (y i n) {x | Label x})
  sym (i : j.Id) (n : ℋ ℤ) (x : ℋ Pt) (_ : Ev (Label x)) :
    K.g.Sym ⊤ (y i n) x 1 1

def axis (j : Job c) (i : j.Id) : Set Pt :=
  (j.beam i).a.pos '' {t | |t - j.tv i| ≤ j.w}

/-- A polar subtraction, regular off the short vertex line. -/
structure Hollow (j : Job c) (i : j.Id) (h : TenF) : Prop where
  smooth : COn ⊤ h (axis j i)ᶜ
  support (x) (_ : h x ≠ 0) :
    |x 0 - j.tv i| ≤ j.w ∧ radius ((j.beam i).a.localize x) ≤ j.w
  singular (x : ℋ Pt) (_ : Ev (|x 0 - j.tv i| ≤ 2 * j.w))
      (_ : Ev (0 < radius ((j.beam i).a.localize x))) :
    ordinary.Sym ⊤ h x (fun _ => (radius ((j.beam i).a.localize x))⁻¹)
      (radius ((j.beam i).a.localize x) ^ (-1/2 : ℝ))

variable (v : j.Venue)

def scene (i : j.Id) := (j.beam i).scene j.G v.T (8 * j.w)

/-- Emission interaction and change `f' - f` in lab forcing.

`Z` is the outgoing emission profile. Its pairings against tests (at
nonnegative echoes, on a node interval) are determined by the quartic
interaction and phase inputs `y`, with incident amplitudes from `u`.
`local_eq`, in pulled coordinates on each scene (on the arena,
off the short vertex line): emission packet and subtraction. -/
structure Emits (u : Harp j) (y Z : Signal j) (h : j.Id → ℤ → TenF)
    (f f' : TenF) : Prop where
  late (i) : ∀ n < 0, Z i n = 0 ∧ h i n = 0
  profile (i n) : COn ⊤ (Z i n) {x | Label x}
  support (i n x) (_ : Label x) (_ : Z i n x ≠ 0) : dist x (j.beam i).o ≤ j.w
  tested (i n t) (_ : 0 ≤ n) (_ : |t - j.tv i| < v.T) (z : X 3 → ℝ) (_ : COn ⊤ z (shell 3)) :
    ∫ d, z d * Z i n (X.cons t d) ∂area 3 =
      Quartic.device (j.base.pull ((j.beam i).a.pos t))
        (v.tip u i 1 ∘ X.cons t) (y i n ∘ X.cons t) z
  hollow (i n) : Hollow j i (h i n)
  local_eq (i n x) (_ : x ∈ scene v i) (_ : x ∈ j.arena) (_ : x ∉ axis j i) :
    pullTen j.base.phi (f' - f) (j.echo n x) =
      accel (j.base.pull x) (Kernel.packet j.G (j.beam i) (8 * j.w) (Z i n) x) -
      j.base.ice.linF j.base.pull (h i n) x
  off (x) (_ : x ∈ j.arena) (_ : ∀ i n, j.echo n x ∉ scene v i) :
    pullTen j.base.phi (f' - f) x = 0

/-- Fixed point condition:

    y = incoming reading(metric response + polar term) + offset

where fields are in aligned coordinates, including variation of chart for
the metric response. `Kernel.reading`: integral into a node, from the
infinite past, for the incoming phase change. -/
def Tuned (b y : Signal j) (h : j.Id → ℤ → TenF) (r : Run c ℝ) : Prop :=
  ∀ i n, ∀ x ∈ Labels (j.beam i).o (2 * j.w),
    Kernel.reading j.G (j.base.linPull r ∘ j.echo n + h i n)
      (.onAxis (j.beam i).a x) + b i n x = y i n x

end Control

open Control

/-- Controller certificate. Circular focused inputs `u`. Ability to
select device inputs that close the reading equation. Crucially
these are chosen before knowing the actual change in forcing;
the `Emits` law and `MacroForce` class are sufficient to then
guarantee a tuned macro restoration. -/
structure Controller {j : Job c} (v : j.Venue) (K : Scale) (u : ℋ (Harp j)) : Prop where
  harp : Harp.OK j K 0 u
  circular : Ev (∀ i (x : Pt), Label x → |x 0 - j.tv i| < v.T →
    Quartic.Circular (j.base.pull ((j.beam i).a.pos (x 0))) (X.tail x) (v.tip u i 1 x))
  select (f : ℋ TenF) (_ : MacroForce j K true f)
      (b : ℋ (Signal j)) (_ : Fine K b) :
    ∃ y : ℋ (Signal j), Fine K y ∧
      ∀ (f' : ℋ TenF) (_ : MacroForce j K true f')
        (Z : ℋ (Signal j)) (h : ℋ (j.Id → ℤ → TenF)), Ev (Emits v u y Z h f f') →
          ∃ r : ℋ (Run c ℝ), Restoration j K true f' 0 r ∧ Ev (Tuned b y h r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
