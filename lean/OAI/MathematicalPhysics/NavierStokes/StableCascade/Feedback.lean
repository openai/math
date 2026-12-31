module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDK.Tests
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open LocalizedVorticity Analysis.AsymptoticField
open ResponseSwitch (Phase)
open scoped FastNormed FastVector

/-! ## Timing -/

namespace Concert

inductive Movement
  | entry | forge | exit
deriving DecidableEq

namespace Movement

/-- In the negative chamber, entry, restoration-script, exposure;
in the positive, entry, restoration-script, writing. -/
def start : Phase → Movement → ℝ
  | .late, .entry => 0.020
  | .late, .forge => 0.030
  | .late, .exit => 0.042
  | .early, .entry => 0.130
  | .early, .forge => 0.147
  | .early, .exit => 0.153

def finish : Phase → Movement → ℝ
  | p, .entry => start p .forge
  | p, .forge => start p .exit
  | .late, .exit => 0.055
  | .early, .exit => 0.180

def slot (p : Phase) (m : Movement) := Set.Ico (start p m) (finish p m)

end Movement

abbrev score [Overture] : Phase → RepresentativeSequence MotionSchedule
  | .late => Overture.minus
  | .early => Overture.main

end Concert

/-! ## Reporting -/

namespace Feedback

open SDK MemoryGeometry Set Filter
open scoped ContDiff Topology

/-- Output through all times. In the model this is one raw component
of the proxy representative (see `CapsuleExposure.Fax`). -/
abbrev Fax (c : Caps) := SmTime 1000200 c.L

/-- Also used on complex inputs. -/
def emit (c : Caps) (S : MotionSchedule) (J : ℝ → VF) : ℝ → VF :=
  S.J.indicator (c.proxyOf J)

/-- Total even on invalid runs. -/
def send (c : Caps) (S : MotionSchedule) (J : ℝ → VF) : Fax c :=
  Classical.epsilon fun F => ∀ t x, F t x = reVec ℂ (emit c S J t x)

section
variable {c : Caps} {S : MotionSchedule} {J : ℝ → VF} {t : ℝ}

lemma emit_mem (ht : t ∈ S.J) : emit c S J t = c.project (J t) :=
  indicator_of_mem ht _

lemma emit_notMem (ht : t ∉ S.J) : emit c S J t = 0 :=
  indicator_of_notMem ht _

/-- Full strong estimate budget. -/
abbrev price (c : Caps) (E : ℝ) := E ^ (-80 : ℝ) / c.V

/-- Radius in a fixed chamber (doesn't change in spectator-writing).
The jet estimate also holds to *all* orders; here we need only one
generous radius. -/
abbrev pitch (c : Caps) := c.proxyRad / c.M

/-- Two jets: the second is an `m!`-weighted *fixed* unit
pitch budget truncated at the full invoice order. -/
structure PaceBill (c : Caps) (E : ℝ) (f : VF) : Prop where
  gev (k : ℕ) : JetBoundOn k 2 (pitch c) f univ (price c E)
  jets : Jets 1000200 (price c E) f

/-- For complex witnesses. -/
structure Signal (c : Caps) (E : ℝ) (F : ℝ → VF) : Prop where
  bill (t : ℝ) : PaceBill c E (F t)
  valid : c.Proxy univ F

/-- Through real runs. -/
structure Disclosed (c : Caps) (E : ℝ) (S : MotionSchedule) (J : ℝ → VF) : Prop where
  eqn (t : ℝ) (x : R3) :
    emit c S J t x = ofRealVec ℂ (send c S J t x)
  norm_le : ‖send c S J‖ ≤ price c E

/-- For comparison also to exact through evolutions. -/
structure Cadence (c : Caps) (S : MotionSchedule) (J : ℝ → VF) : Prop where
  reg : CxRPer ∞ c.L J S.I
  limit : ∀ t ∈ Ioc S.a S.b, ∃ g : VF, SpatiallyPeriodic ∞ c.L g ∧
    ∀ k, Tendsto (fun s => bcNorm k (J s - g)) (𝓝[<] t) (𝓝 0)

lemma cadence {e : Env} (h : Trajectory c S e J) : Cadence c S J :=
  ⟨h.reg, h.limit⟩

end

/-- Warrant supplied en bloc. -/
structure Kit (c : Caps) : Prop where
  bill {E : ℝ} {f : VF} :
    c.Allows E → SpatiallyPeriodic ∞ c.L f → c.Light E f → PaceBill c E (c.project f)
  signal {E S e J} :
    c.Allows E → Radiant c E S e J → Signal c E (emit c S J)
  reveal {E S e J} :
    c.Allows E → Radiant c E S e J → (∀ t ∈ S.J, RealVF (J t)) → Disclosed c E S J
  test {m : Mode} {E S} {e : ℂ → Env} {J} :
    (∀ z ∈ disk, Radiant c E S (e z) (J z)) →
    TestTape m S.J J → TestTape m univ (fun z => emit c S (J z))
  rule {S J} :
    Cadence c S J → ∀ t x, send c S J t x = reVec ℂ (emit c S J t x)
  inside {S J t} :
    Cadence c S J → t ∈ S.J →
    let w := fun x => reVec ℂ (J t x)
    ⇑(send c S J t) = biotSavart c.L w - biotSavart c.proxyRad w
  compare {S J K t} {δ : ℝ} :
    Cadence c S J → Cadence c S K → 0 ≤ δ →
    (t ∈ S.J → SupLe (J t - K t) δ) →
    ‖send c S J t - send c S K t‖ ≤ c.V * δ

lemma Kit.off {c : Caps} {S J t} (kit : Kit c)
    (h : Cadence c S J) (ht : t ∉ S.J) : send c S J t = 0 := by
  apply SolX.ext
  intro x
  rw [kit.rule h, emit_notMem ht, Pi.zero_apply, map_zero, SolX.zero_apply]

class Granted [Scale] [Params] [Rental] : Prop where
  grants : Rental.Grants (fun c _ => Kit c)

end Feedback

namespace Aura

open CapsuleExposure MemoryGeometry Concert

variable [Scale] [Params]

abbrev velocity : (p : Phase) → (Weather p).X → Bell.X
  | .late, x => x.1
  | .early, x => x.1

/-- Rooms at ground viscosity, needed in GT. -/
def Ground : (p : Phase) → (Weather p).X → Prop
  | .late, _ => True
  | .early, x => x.2 = (1, 1)

def still {i : ℕ} (v : Bell.raw i) : Env where
  w t x := ofRealVec ℂ (v t x)
  ν _ := ((((Root.system i).V ^ 2)⁻¹ : ℝ) : ℂ)

abbrev seam (c : Caps) : VF → Prop := fun f =>
  SupLe f (c.Q ^ (-0.405 : ℝ))

/-- Common signature requirement (uses each solver's own `E`).
`e` is any implemented environment; in particular clipping is fine. -/
structure Paid {i : ℕ} (c : Caps) (m : Movement) (S : MotionSchedule)
    (v : Bell.raw i) (ground : Prop) (J : ℝ → VF) : Prop where
  radiant : ∃ E e, c.Allows E ∧ Radiant c E S e J ∧
    (ground → Set.EqOn e.w (still v).w S.J ∧ Set.EqOn e.ν (still v).ν S.J)
  reality : ∀ t ∈ S.I, RealVF (J t)
  start : m ≠ .entry → seam c (J S.a)
  finish : m ≠ .exit → seam c (J S.b)
  pace : Pace S.J 20 ((c.tax 20) ^ (50000 : ℝ)) J
  cheap : ∀ t ∈ S.J, ‖v t‖ ≤ 1

variable [Rental]

/-- A receipt, on velocity representative `v`. -/
structure Note (p : Phase) (m : Movement) (S : RepresentativeSequence MotionSchedule)
    (w : (Weather p).X) (f : Fax.X) (v : ∀ i, Bell.raw i)
    (J : RepresentativeSequence (ℝ → VF)) : Prop where
  paid : Ev i, Paid (Rental.caps p i) m (S i) (v i) (Ground p w) (J i)
  emits : Represents (fun i => Feedback.send (Rental.caps p i) (S i) (J i)) f

/-- A family of receipts. Can even prescribe an arbitrary
velocity representative. -/
def CanPlay (p : Phase) (m : Movement) (S : RepresentativeSequence MotionSchedule)
    (w : (Weather p).X) (f : Fax.X) : Prop :=
  ∀ v, Represents v (velocity p w) → ∃ J, Note p m S w f v J

variable [Width] [Gates]

/-- Through entry. -/
def Enters (p : Phase) (S : RepresentativeSequence MotionSchedule) : Prop :=
  ∀ x, (Gates.enter p).Ok x →
    CanPlay p .entry S x.1 ((Gates.enter p).out x)

def Forges (p : Phase) (S : RepresentativeSequence MotionSchedule) : Prop :=
  ∀ s x, (Gates.flash p s).Ok x →
    CanPlay p .forge S x.1 ((Gates.flash p s).out x)

def Exposes (S : RepresentativeSequence MotionSchedule) : Prop :=
  ∀ x, Gates.expose.Ok x →
    CanPlay .late .exit S x.1 (Gates.expose.out x).1

end Aura
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
