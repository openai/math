module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.R
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCarvePayload
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondBoxes

/-!
# Seeds and the incoming rig

The seed condition at the remote past. Using the duration-normalized
propagator, store polarization data at the vertex and impose the
matching condition along the incoming ray to the past. (Here the
normalization of the amplitude is with *vertex time minus ray time*.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Veil Wedge
variable {c : Source.Config}

/-- Aligned tensor version of the leading lift (including depth
multiplication and rotation), applied to a comoving profile value.
Time τ actual, t relative. -/
def Tail.raise (p : Aug.Play c) (τ t : ℝ) (v : X 2) : Ten ℝ :=
  let b := p.rates
  let m := Source.m b
  let c₀ := Source.column (p.g (p.ray τ)) (p.slots τ) (Source.root c)
  let w := Source.rot (2 * b.ω * t) v
  let a := ∑ i, w i • c₀ i
  (depth b 0 t ^ m) • pack (Mat.pull (unpack a) (jac p.phi (X.cons τ Cyl.focus)))

namespace Focus
open Set

/-- Echo time. -/
def Job.now (j : Job c) (n : ℤ) (t : ℝ) := t + n * j.root.L

namespace Job.Venue

/-- Rate gain on incoming tails. -/
def bonus (c : Source.Config) : ℝ := 0.15 * c.α

variable {j : Job c} (v : Venue j)

/-- Incoming cut next to the vertex. -/
def cut (i : j.Id) : ℝ := j.tv i - v.half

/-- Incoming rig, in ray-label coordinates, through given time-lid.
`n`: echo, `w`: width. For event coordinates use `v.fly` and then echo. -/
def rig (I : Set ℝ) (i : j.Id) (n : ℤ) (w : ℝ) : Set Pt :=
  {z | z 0 ≤ v.cut i ∧ X.tail z ∈ v.patch i w ∧ j.now n (z 0) ∈ I}

def depthSize (j : Job c) (t b : ℝ) := depth j.D.b 0 t ^ b

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Family bound in label coordinates. Closed cut and width. -/
def RigBd (G : Gauge) (I : Set ℝ) (i : j.Id) (n : ℋ ℤ) (w : ℝ)
    (b : ℝ) (f : ℋ (Pt → E)) : Prop :=
  ∀ z : ℋ Pt, Ev (z ∈ v.rig I i n w) →
    G.Sym ⊤ f z 1 (depthSize j (z 0) b)

end

local notation "W" => (16*j.w)

/-- A vertex polarization basis which realizes prescribed incoming data. -/
structure Seeded (i : j.Id) (b : Pt → Fin 2 → Ten ℝ) : Prop where
  smooth : COn ⊤ b {x | Label x}
  stereo : ∀ x ∈ Labels (j.beam i).o W,
    let p := (j.beam i).a.pos (x 0)
    Carve.Stereo (j.base.pull p) ((j.G p).skyQ (X.tail x)) (b x)
  /-- Amplitude in rig coordinates, given by conic propagation.
  Exhibit good extensions; this controls any smooth extension
  up to the cut (at interior labels). -/
  arrives : ∃ a : Pt → Fin 2 → Ten ℝ,
    (∀ z ∈ v.rig univ i 0 W,
      let x := (v.sail i).load (X.tail z)
      let r := Conic.R (j.beam i).a j.base.ice j.base.pull x (z 0)
      ∀ k, a z k = (x 0 - z 0)⁻¹ • r.mulVec (b x k)) ∧
    v.RigBd ordinary univ i 0 W (Source.m j.root.v) a ∧
    v.RigBd ordinary univ i 0 W (Source.m j.root.v + bonus c)
      (fun z k => a z k - Tail.raise j.base (z 0) (z 0) (Pi.single k 1))

end Job.Venue
end Focus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
