module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot

/-!
# Exterior geometry of the iteration

Interfaces for both launch and continuation in the AdS construction.

* `Ticks`, `Booth`: persistent booth data; these do not drift in the
  continuation. Clock units and domains.
* `Pencil`, `ScoreP`: ray geometry through the pulse windows of a
  full period. Includes a formulation to *approximate* score, so
  working charts can themselves be cached from stage to stage.
* `TS`, `Booth.Band`: photon band. The residual
  `Booth.kl` encodes conjugacy of Hamiltonians. (Normal form modulo
  the square of the normal ideal; we keep the off-shell Q too.)

Conventions:

* Future-going time. For compact variables `t` in `TS`, multiply by
  `m` to get macro time.
* Macro spatial radius χ, wall χ=π/2. Compact radius r=χ/m, **round**
  near the screen r=3.
* Every longitude is in radians, right-handed. y is latitude.
* We will gather several domains using the same `e`; larger `e`
  indicates more retreat (−1 through 1 allowed here).
* Mirrored definitions over the zoom field and over ℝ (suffix R),
  the latter gathered at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable {α : Type}

/-- Clock primitives:
* One period = `period` = `lam` * (`beats` * π).
* Body wall coordinates are obtained from core ones by
  (time ↦ `lam` * time, angle ↦ angle + `yaw` * time).
* Wall marking (into standard display) has time rate `rate`
  and angular velocity `spin`, from body.
* Pulse centers `center j`, spacing `step`, `pitch` sets window width.
* `m` sets compact scale; `gap` is the retreat unit on that scale.
* `halo` is for extensions through the wall.
* `mass` is in compact units.
* `scale` sets the width of the photon band on the compact scale.
* `slack` a small parameter to quantify slack in non-resonance.
-/
structure Ticks (α : Type) where
  m : α
  mass : α
  period : α
  gap : α
  rate : α
  spin : α
  halo : α
  pitch : α
  beats : α
  yaw : α
  lam : α
  scale : α
  start : α
  slack : α

structure Booth (α : Type) extends Ticks α where
  /-- Wall label minus time. -/
  wall : (Fin 4 → α) → α
  T : (Fin 4 → α) → (Fin 4 → α)
  /-- Function of latitude. Radius + boost = BL radius near photon band. -/
  boost : α → α
  /-- Target invariant term, takes (compact time, inclination c). -/
  freq : (α × α) → α

/-- Pair of spacetime charts for ruling families. For each leg, P maps
from labels (q, χ y), with y a core wall direction, to spacetime;
Q is inverse. Both preserve χ. True leg outgoing, false ingoing. -/
structure Pencil (α : Type) where
  P : Bool → (Fin 4 → α) → (Fin 4 → α)
  Q : Bool → (Fin 4 → α) → (Fin 4 → α)

/-- Time, position, momentum. Compact polar (φ,r,y) positions;
momenta conjugate (pφ,pr,py). Used also in mixed representations. -/
abbrev TS (α : Type) := α × (Fin 3 → α) × (Fin 3 → α)

namespace TS

def foot [Field α] (z : TS α) : TS α :=
  (z.1, vec3 (z.2.1 0) 3 (z.2.1 2), vec3 (z.2.2 0) 0 (z.2.2 2))

end TS

namespace Ticks

def data (b : Ticks α) (i : Fin 14) : α :=
  bif i.val == 0 then b.m else
  bif i.val == 1 then b.mass else
  bif i.val == 2 then b.period else
  bif i.val == 3 then b.gap else
  bif i.val == 4 then b.rate else
  bif i.val == 5 then b.spin else
  bif i.val == 6 then b.halo else
  bif i.val == 7 then b.pitch else
  bif i.val == 8 then b.beats else
  bif i.val == 9 then b.yaw else
  bif i.val == 10 then b.lam else
  bif i.val == 11 then b.scale else
  bif i.val == 12 then b.start else
  b.slack

def ofData (x : Fin 14 → α) : Ticks α :=
  ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13⟩

theorem ofData_data (b : Ticks α) : ofData (data b) = b := rfl

theorem data_injective : Function.Injective (data (α := α)) :=
  Function.LeftInverse.injective ofData_data

theorem data_ofData (x : Fin 14 → α) : data (ofData x) = x := by
  funext i
  fin_cases i <;> rfl

def step [Field α] (b : Ticks α) : α :=
  b.period / b.beats

def center [Field α] (b : Ticks α) (j : α) : α :=
  b.start + j * b.step

end Ticks

/-! ## Zoom version -/

section
open AxK
variable [Zoom]

namespace Ticks
variable (b : Ticks K)

/-- Elementary spacing and closure conditions. -/
structure Good : Prop where
  m_pos : 0 < b.m
  m_le : b.m ≤ 0.001
  gap_pos : 0 < b.gap
  gap_le : b.gap ≤ 0.001
  pitch_pos : 0 < b.pitch
  pitch_le : b.pitch ≤ 0.001
  halo_pos : 0 < b.halo
  halo_le : b.halo ≤ 0.001
  scale_pos : 0 < b.scale
  scale_le : b.scale ≤ 0.001
  slack_pos : 0 < b.slack
  slack_le : b.slack ≤ 0.001
  mass_mem : b.mass ∈ Set.Icc 0.999 1.001
  rate_mem : b.rate ∈ Set.Icc 0.999 1.001
  lam_mem : b.lam ∈ Set.Icc 0.999 1.001
  beats_ge : 2 ≤ b.beats
  beats_int : IntK (b.beats / 2)
  period_eq : b.period = b.lam * (b.beats * K.pi)
  yaw_int : IntK ((b.yaw * b.period / b.lam) / (2 * K.pi))
  spin_int : IntK ((b.spin * b.period) / (2 * K.pi))

def Near (j d ξ : K) : Prop :=
  ∃ i, IntK i ∧ |ξ - b.center j - i * b.period| ≤ d * b.pitch

def Close (e ξ : K) : Prop :=
  ∃ j, IntK j ∧ |ξ - b.center j| ≤ (1.5 - e / 2) * b.pitch

def Dom (e : K) : Set (KV 4) :=
  {x | b.m * (3 + (8 + e / 2) * b.gap) ≤ srad x ∧
    srad x ≤ K.pi / 2 + (2 - e) * b.halo}

def Lane (e : K) : Set (KV 4) :=
  {x | b.m * (3 + (10 + e) * b.gap) ≤ srad x ∧ srad x ≤ K.pi / 2}

def yWall (x : KV 4) : KV 3 :=
  sdir (rot (-b.yaw * x 0 / b.lam) x)

end Ticks

def Booth.qWall (b : Booth K) (x : KV 4) : K :=
  x 0 + b.wall x

namespace Pencil
variable (p : Pencil K)

def q (s : Bool) (x : KV 4) : K :=
  p.Q s x 0

def y (s : Bool) (x : KV 4) : KV 3 :=
  sdir (p.Q s x)

def dq (s : Bool) (x : KV 4) : KV 4 :=
  fun i => difZ (p.q s) x (Pi.single i 1)

def ray (g : KV 4 → KMat 4 4) (s : Bool) (x : KV 4) : KV 4 :=
  (g x)⁻¹ *ᵥ p.dq s x

def speed (g : KV 4 → KMat 4 4) (s : Bool) (x : KV 4) : K :=
  dr x ⬝ᵥ p.ray g s x

def defect (g : KV 4 → KMat 4 4) (s : Bool) (x : KV 4) : KV 4 :=
  difZ (p.Q s) x (p.ray g s x) - p.speed g s x • dr (p.Q s x)

end Pencil

/-- Value residuals. At zero score, with regularity/invertibility,
the pulled-back ray `g⁻¹ dq` is radial near pulse labels.
(It runs opposite future direction.) -/
structure ScoreP (b : Booth K) (g : KV 4 → KMat 4 4) (p : Pencil K) (e : K)
    (small₁ : K → Prop) (small₄ : KV 4 → Prop) : Prop where
  p_rad (s : Bool) (x : KV 4) : x ∈ b.Dom e → small₁ (srad (p.P s x) - srad x)
  q_rad (s : Bool) (x : KV 4) : x ∈ b.Dom e → small₁ (srad (p.Q s x) - srad x)
  pq (s : Bool) (x : KV 4) : x ∈ b.Dom e → small₄ (p.P s (p.Q s x) - x)
  qp (s : Bool) (x : KV 4) : x ∈ b.Dom e → small₄ (p.Q s (p.P s x) - x)
  wall (s : Bool) (x : KV 4) : srad x = K.pi / 2 →
    small₄ (p.Q s x - ktx (b.qWall x) (srad x • b.yWall x))
  null (s : Bool) (x : KV 4) : x ∈ b.Dom e → b.Close e (p.q s x) →
    small₄ (p.defect g s x)

def gradTS (f : TS K → K) (z : TS K) : TS K :=
  (difZ f z (1, 0, 0),
    fun i => difZ f z (0, Pi.single i 1, 0),
    fun i => difZ f z (0, 0, Pi.single i 1))

/-- Homogeneous extension from pφ=-1. Used in pφ<0 only. -/
def rehom (f : TS K → K) (z : TS K) : K :=
  let s := -z.2.2 0
  s * f (z.1, z.2.1, s⁻¹ • z.2.2)

/-- Also subtract the normal jet at r=3, pr=0. -/
def clean (f : TS K → K) (z : TS K) : K :=
  let h := rehom f
  h z - h z.foot - difZ h z.foot (z - z.foot)

namespace TS

def loc (z : TS K) : KV 4 :=
  ktx z.1 z.2.1

/-- Unit-sphere Hamiltonian. -/
def I (z : TS K) : K :=
  K.sqrt ((z.2.2 0 / K.cos (z.2.1 2)) ^ 2 + z.2.2 2 ^ 2)

def c (z : TS K) : K :=
  -z.2.2 0 / z.I

end TS

def Ticks.seat (b : Ticks K) (z : TS K) : KV 4 :=
  b.m • polar z.loc

namespace Booth
variable (b : Booth K)

/-- Photon band in mixed variables. -/
def Band (e : K) : Set (TS K) :=
  {z | -z.2.2 0 ∈ Set.Icc (0.5 + 0.1 * e) (2 - 0.1 * e) ∧
    |z.2.1 2| ≤ 1.54 - 0.001 * e ∧
    0.062 + 0.001 * e ≤ z.c ∧
    |z.2.1 1 + b.boost (z.2.1 2) - 3 - b.scale * z.c| ≤ (0.003 - 0.001 * e) * b.scale ∧
    |z.2.2 1| ≤ (0.003 - 0.001 * e) * b.scale * z.I}

def target (Q : TS K → K) (z : TS K) : K :=
  z.I * b.freq (z.1, z.c) + Q z

def klAlg (gHere : KMat 4 4) (Q : TS K → K) (z dA : TS K) : K :=
  let D := polarJac z.loc
  OpticK.root (Dᵀ * gHere * D) (z.2.2 + dA.2.1) + dA.1 -
    b.target Q (z.1, z.2.1 + dA.2.2, z.2.2)

/-- Canonical-conjugacy residual `K(t,x,P+A_x) + A_t − L(t,x+A_P,P)`.
K uses the compactified metric at the seat, in polar compact spatial
variables, and time in compact units (null root ignores the conformal
factor); L is the target. -/
def kl (g : KV 4 → KMat 4 4) (A Q : TS K → K) (z : TS K) : K :=
  b.klAlg (g (b.seat z)) Q z (gradTS A z)

end Booth
end

/-! ## Real version -/

section
open Ax

def IsIntegralR (x : ℝ) : Prop := ∃ n : ℤ, x = n

namespace Ticks
variable (b : Ticks ℝ)

structure GoodR : Prop where
  m_pos : 0 < b.m
  m_le : b.m ≤ 0.001
  gap_pos : 0 < b.gap
  gap_le : b.gap ≤ 0.001
  pitch_pos : 0 < b.pitch
  pitch_le : b.pitch ≤ 0.001
  halo_pos : 0 < b.halo
  halo_le : b.halo ≤ 0.001
  scale_pos : 0 < b.scale
  scale_le : b.scale ≤ 0.001
  slack_pos : 0 < b.slack
  slack_le : b.slack ≤ 0.001
  mass_mem : b.mass ∈ Set.Icc 0.999 1.001
  rate_mem : b.rate ∈ Set.Icc 0.999 1.001
  lam_mem : b.lam ∈ Set.Icc 0.999 1.001
  beats_ge : 2 ≤ b.beats
  beats_int : IsIntegralR (b.beats / 2)
  period_eq : b.period = b.lam * (b.beats * Real.pi)
  yaw_int : IsIntegralR ((b.yaw * b.period / b.lam) / (2 * Real.pi))
  spin_int : IsIntegralR ((b.spin * b.period) / (2 * Real.pi))

def NearR (j d ξ : ℝ) : Prop :=
  ∃ i, IsIntegralR i ∧ |ξ - b.center j - i * b.period| ≤ d * b.pitch

def CloseR (e ξ : ℝ) : Prop :=
  ∃ j, IsIntegralR j ∧ |ξ - b.center j| ≤ (1.5 - e / 2) * b.pitch

def DomR (e : ℝ) : Set (V 4) :=
  {x | b.m * (3 + (8 + e / 2) * b.gap) ≤ srad x ∧
    srad x ≤ Real.pi / 2 + (2 - e) * b.halo}

def LaneR (e : ℝ) : Set (V 4) :=
  {x | b.m * (3 + (10 + e) * b.gap) ≤ srad x ∧ srad x ≤ Real.pi / 2}

def yWallR (x : V 4) : V 3 :=
  dir (sp (rot (-b.yaw * x 0 / b.lam) x))

end Ticks

def Booth.qWallR (b : Booth ℝ) (x : V 4) : ℝ :=
  x 0 + b.wall x

namespace Pencil
variable (p : Pencil ℝ)

def qR (s : Bool) (x : V 4) : ℝ :=
  p.Q s x 0

def yR (s : Bool) (x : V 4) : V 3 :=
  dir (sp (p.Q s x))

def dqR (s : Bool) (x : V 4) : V 4 :=
  fun i => fderiv ℝ (p.qR s) x (Pi.single i 1)

def rayR (g : V 4 → Mat 4 4) (s : Bool) (x : V 4) : V 4 :=
  (g x)⁻¹ *ᵥ p.dqR s x

def speedR (g : V 4 → Mat 4 4) (s : Bool) (x : V 4) : ℝ :=
  dr x ⬝ᵥ p.rayR g s x

def defectR (g : V 4 → Mat 4 4) (s : Bool) (x : V 4) : V 4 :=
  fderiv ℝ (p.Q s) x (p.rayR g s x) - p.speedR g s x • dr (p.Q s x)

end Pencil

structure ScorePR (b : Booth ℝ) (g : V 4 → Mat 4 4) (p : Pencil ℝ) (e : ℝ)
    (small₁ : ℝ → Prop) (small₄ : V 4 → Prop) : Prop where
  p_rad (s : Bool) (x : V 4) : x ∈ b.DomR e → small₁ (srad (p.P s x) - srad x)
  q_rad (s : Bool) (x : V 4) : x ∈ b.DomR e → small₁ (srad (p.Q s x) - srad x)
  pq (s : Bool) (x : V 4) : x ∈ b.DomR e → small₄ (p.P s (p.Q s x) - x)
  qp (s : Bool) (x : V 4) : x ∈ b.DomR e → small₄ (p.Q s (p.P s x) - x)
  wall (s : Bool) (x : V 4) : srad x = Real.pi / 2 →
    small₄ (p.Q s x - tx (b.qWallR x) (srad x • b.yWallR x))
  null (s : Bool) (x : V 4) : x ∈ b.DomR e → b.CloseR e (p.qR s x) →
    small₄ (p.defectR g s x)

def gradTSR (f : TS ℝ → ℝ) (z : TS ℝ) : TS ℝ :=
  (fderiv ℝ f z (1, 0, 0),
    fun i => fderiv ℝ f z (0, Pi.single i 1, 0),
    fun i => fderiv ℝ f z (0, 0, Pi.single i 1))

def rehomR (f : TS ℝ → ℝ) (z : TS ℝ) : ℝ :=
  let s := -z.2.2 0
  s * f (z.1, z.2.1, s⁻¹ • z.2.2)

def cleanR (f : TS ℝ → ℝ) (z : TS ℝ) : ℝ :=
  let h := rehomR f
  h z - h z.foot - fderiv ℝ h z.foot (z - z.foot)

namespace TS

def locR (z : TS ℝ) : V 4 :=
  tx z.1 z.2.1

def IR (z : TS ℝ) : ℝ :=
  Real.sqrt ((z.2.2 0 / Real.cos (z.2.1 2)) ^ 2 + z.2.2 2 ^ 2)

def cR (z : TS ℝ) : ℝ :=
  -z.2.2 0 / z.IR

end TS

def Ticks.seatR (b : Ticks ℝ) (z : TS ℝ) : V 4 :=
  b.m • polar z.locR

namespace Booth
variable (b : Booth ℝ)

def BandR (e : ℝ) : Set (TS ℝ) :=
  {z | -z.2.2 0 ∈ Set.Icc (0.5 + 0.1 * e) (2 - 0.1 * e) ∧
    |z.2.1 2| ≤ 1.54 - 0.001 * e ∧
    0.062 + 0.001 * e ≤ z.cR ∧
    |z.2.1 1 + b.boost (z.2.1 2) - 3 - b.scale * z.cR| ≤ (0.003 - 0.001 * e) * b.scale ∧
    |z.2.2 1| ≤ (0.003 - 0.001 * e) * b.scale * z.IR}

def targetR (Q : TS ℝ → ℝ) (z : TS ℝ) : ℝ :=
  z.IR * b.freq (z.1, z.cR) + Q z

def klAlgR (gHere : Mat 4 4) (Q : TS ℝ → ℝ) (z dA : TS ℝ) : ℝ :=
  let D := polarJac z.locR
  OpticK.rootR (Dᵀ * gHere * D) (z.2.2 + dA.2.1) + dA.1 -
    b.targetR Q (z.1, z.2.1 + dA.2.2, z.2.2)

def klR (g : V 4 → Mat 4 4) (A Q : TS ℝ → ℝ) (z : TS ℝ) : ℝ :=
  b.klAlgR (g (b.seatR z)) Q z (gradTSR A z)

end Booth
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
