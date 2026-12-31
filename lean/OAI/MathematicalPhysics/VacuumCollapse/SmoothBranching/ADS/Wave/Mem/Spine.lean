module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Preset

/-!
# Pose variables in cell coordinates

Reflecting proof (ADS hcell, hgeo). The primary pose gives all the base
variables except the detuning; we use the uniform-pair data for the transverse
states.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open WGeo Pack

variable [Request] [Design] [Book] [Block] [Loom]
variable [UniformPair]

def spine (p : Pose) (V : KS2 → K) (nu : Word) : Seat where
  ell := plume
  frm := 1
  flag := p.can.flag
  τ := p.can.τ
  β := Pose.color Pose.beta
  sign := 1
  w := primaryβ • axisZ
  W n := V n - integralZ kProb2 V
  χ := 0
  base := {
    m := fun i _ _ => p.ears i / 2
    f := fun i _ _ => Pose.color Pose.f i
    u := fun i _ _ =>
      ∑ e, if i = Pose.clr e then UniformPair.u e else 0
    nu := nu
    b := -integralZ kProb2 V
    geo := 0
    harm := 0 }

/-- Facts about pose variables independent of detuning. -/
structure Aligned (s : Seat) (p : Pose) : Prop where
  board : s.board = p.can
  energy : s.base.energy = p.ears
  m (e h ψ) : s.base.m (Pose.clr e) h ψ = p.energy e / 2
  f (e h ψ) : s.base.f (Pose.clr e) h ψ = Pose.f e
  u (e h ψ) : s.base.u (Pose.clr e) h ψ = UniformPair.u e
  bowl (e h) : s.bowl s.base (Pose.clr e) h = poseBowl p e
  line (e) : s.line (Pose.clr e) = poseLine p e
  g (e h) : s.g s.base (Pose.clr e) h = poseStamp e
  wind : s.wind s.base = Pose.wind
  rest : s.base.Rest

class SpineTheory : Prop where
  aligned {p : Pose} : p.Valid → ∀ V nu, Aligned (spine p V nu) p
  sound {p : Pose} {V nu} :
    p.Valid → RawSky V → Price 0 nu → (∀ i, p.can.flag i = 0 → nu i = 0) →
    let s := spine p V nu
    s.Sound true (1-a₀) (1-a₀) ∧
    Price 0 (s.base, s.w, s.W) ∧
    KS2.Axial s.W ∧ Price 0 (KS2.grad s.W)
  joint {P R : Type} [Reps P R] {U : Set P}
    {p : P → Pose} {V : P → KS2 → K} {nu : P → Word} :
    (∀ y ∈ U, RawSky (V y)) →
    LiftsOn p U →
    LiftsOn (fun y : P × KS2 => V y.1 y.2) {y | y.1 ∈ U} →
    LiftsOn nu U →
    Seat.Joint (fun y => spine (p y) (V y) (nu y)) U
  arc {p : K → Pose} {V : K → KS2 → K} {nu : K → Word} :
    (∀ z ∈ delta, RawSky (V z)) →
    Arc p → Arc V → Arc nu →
    Arc (fun z => spine (p z) (V z) (nu z))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
