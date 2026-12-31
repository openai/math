module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Warm
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Data
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open LayerGeneration VortexLayer Analysis.AsymptoticField Filter Set Function
open scoped ContDiff FastVector FastPacket

namespace Entry

/-! ## The lens -/

/-- Aperture geometry at entrance. Used for samples in split labels
at section zero:

* longitude affine from flat longitude;
* horizontal translation `a`, horizontal frame `L` (both may vary vertically),
  and a packet residual;
* assigning angle numbers to carrier sums on the wide lane.

All estimates needed here are entrance estimates; no spectral sampling after
the launch.
-/
structure Lens where
  off : ℝ
  L : ℝ → R2 →L[ℝ] R2
  a : ℝ → R2
  δ : World → R2
  modes : ℝ → AngIdx → ℤ

/-- Camera assumptions, including an exact packet realization
of the placement itself in the aperture. -/
structure Stage (p : ChamberPackets.CostBounds) (c : Camera p) : Prop where
  ok : c.Ok
  jac : c.Jac
  mono : ∀ t z, ∀ m ≤ p.M, c.w 0 t z m ≤ carat p m
  packet : ∃ E : World → R3,
    (Packet c 390 (c.w 0) p.M (fun _ => E) (p.a 899) (p.a 899)) ∧
    Zoned E (c.W 100) ∧
    ∀ x ∈ c.C 200, E (x, 0) = c.e x

namespace Lens

variable {p : ChamberPackets.CostBounds} (l : Lens)

def origin (x : R3) : R2 := l.L (x 2) (hor x) + l.a (x 2)

def sample (x : R3) : R3 := put (l.origin x + l.δ (x, 0)) (x 2 + l.off)

/-- Geometry for the layer sample (main term). -/
structure Frame (c : Camera p) : Prop where
  L : ContDiff ℝ ∞ l.L
  a : ContDiff ℝ ∞ l.a
  tall : ∀ x ∈ c.C 200,
    JetBoundAt 400 1 (p.V ^ (-0.2 : ℝ)) l.L (x 2) (p.V ^ (0.2 : ℝ)) ∧
    JetBoundAt 400 1 (p.V ^ (-0.2 : ℝ)) l.a (x 2) (p.V ^ (0.2 : ℝ))
  lip : ∀ x ∈ c.C 200, ‖l.L (x 2)‖ ≤ p.κ ^ (0.001 : ℝ)
  size : ∀ x ∈ c.C 200,
    ‖x‖ ≤ p.a 861 ∧ ‖l.origin x‖ ≤ p.a 861 ∧ |x 2 + l.off| ≤ p.a 861

/-- Geometry for the layer sample (remaining distortion). -/
structure Coated (c : Camera p) : Prop where
  packet : Packet c 390 (caratW p) p.minor (fun _ => l.δ) (p.a 862)⁻¹ (p.a 862)⁻¹
  zone : Zoned l.δ (c.W 100)

/-- Carrier-to-phase arithmetic. Off the orientation lane,
the whole neighborhood of the origin must be quiet. We allow the arithmetic
identity itself to be inexact since the speed of the horizontal
compensated generators is very small. -/
structure Aimed (c : Camera p) (b : LayerGeneration.TierBudgets)
    (P : Plan) (Λ : Carriers) : Prop where
  freq : ∀ r ∈ Λ.sums b.rows, |r| ≤ p.a 861
  zero : l.modes 0 = 0
  probe_ok : ∀ r ∈ Λ.sums b.rows,
    (l.modes r probe).natAbs = (Λ.probe r).natAbs
  earlier : ∀ r ∈ Λ.sums b.rows, ∀ i, i ≠ probe →
    (|(l.modes r i : ℝ)| * p.ra i) ≤ (p.a 795)⁻¹
  lane : ∀ x ∈ c.C 200,
    ({y | dist (hor y) (l.origin x) ≤ 3} ⊆ P.B) ∨
    (x ∈ c.W 100 ∧ ∀ r ∈ Λ.sums b.rows, ∀ j : Fin 2,
      |r * l.L (x 2) (unitVec j) 0 -
        2 * Real.pi * (∑ i, (l.modes r i : ℝ) * c.phase (c.lane (x 2)) (unitVec j.castSucc) i)| ≤
        p.κ ^ (0.992 : ℝ))

end Lens

/-! ## Scene for the replay -/

abbrev Work (p : RepresentativeSequence ChamberPackets.CostBounds) := ∀ i, Camera (p i)

section

variable {p : ChamberPackets.CostBounds} (c : Camera p)

/-- Nominal vorticity, localized to the two active patches. -/
structure ModelLaunch (η : R3 → R3) : Prop where
  ball : PlusBall c 380 0 (fun _ => η) (p.a 899)
  supp : support η ⊆ c.e '' (c.A 0 ∪ c.B 0)

structure Framed (b : LayerGeneration.TierBudgets) (P : Plan) (Λ : Carriers)
    (l : Lens) (η : R3 → R3) : Prop where
  stage : Stage p c
  room : 100 * b.seat ≤ c.radius ∧ 100 * c.radius ≤ P.L
  frame : l.Frame c
  coated : l.Coated c
  aim : l.Aimed c b P Λ
  model : ModelLaunch c η

end

section Col

variable [Params] [Scale]

structure Scene (c : Work bills) (b : RepresentativeSequence LayerGeneration.TierBudgets)
    (P : RepresentativeSequence Plan)
    (Λ : RepresentativeSequence Carriers) (S : Stove) (F : Fire) (l : RepresentativeSequence Lens)
    (η : RepresentativeSequence (R3 → R3)) : Prop where
  seats : Seats b P S
  burns : Burns S F
  frame : Ev i, Framed (c i) (b i) (P i) (Λ i) (l i) (η i)
  mimics {Y y} : VRep Y y → VRep (fun i => η i (Y i)) (F.w S.f y)
  path {u : RepresentativeSequence R3} {y x} : (Ev i, u i ∈ (c i).C 200) →
    VRep (fun i => (c i).e (u i)) y →
    VRep (fun i => (l i).sample (u i)) x →
    Path S F y x

end Col

/-! ## Visits -/

section

variable {p : ChamberPackets.CostBounds} (c : Camera p)

/-- Requirement on physical launches (also variations): tiny exterior tail. -/
structure Tiniest (P : Plan) (f : R3 → R3) : Prop where
  div : coordDivergence f = 0
  smooth : SpatiallyPeriodic ∞ P.L f
  small (y : R3) : y ∈ cube 0 P.L → 1.66 * c.radius ≤ ‖y‖ → ‖f y‖ ≤ (p.x 1.2)⁻¹

/-- Precision requirement on the ledger. `W` will set the solver
precision; `ε` is the ledger matching scale. -/
structure Limit (p : ChamberPackets.CostBounds) (W ε : ℝ) : Prop where
  low : (p.a 920) ^ 100 ≤ W
  fee : ε ≤ (W ^ (10 ^ 20 : ℕ))⁻¹

structure ScanTail (P : Plan) (C : Viscous) : Prop where
  base : Tiniest c P (C.base P.f)
  first : Tiniest c P (C.δ P.f)
  second : Tiniest c P (C.δ₂ P.f)

/-- Ledger input: we need the deep Euler echo and the ledger, but do
not require a viscous ascent through the visitor slot `s`. The would-be
viscous history is inspected only at the endpoint. -/
structure Glass (b : LayerGeneration.TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ)
    (s' : Scan) (ε : ℝ) (x : Exhibit) : Prop where
  euler : x.E.Good b P Λ k s'
  ledger : x.l.Good b P Λ k ε x.C x.E
  first : JetBoundOn 400 1 1 (x.C.δ P.f) univ (1000000 * b.loose)
  second : JetBoundOn 400 1 1 (x.C.δ₂ P.f) univ (1000000 * b.loose)

lemma Glass.of_good {b : LayerGeneration.TierBudgets} {P : Plan} {Λ : Carriers} {k : ℕ}
    {s s' : Scan} {ε : ℝ} {x : Exhibit} (ht : P.f ∈ P.I) (hk : 400 ≤ k)
    (hg : x.Good b P Λ k s s' ε) : Glass b P Λ k s' ε x := by
  have hs := hg.visc.slope ht hk
  have h : 0 ≤ b.loose := by
    have := (hs 0 (mem_univ _)).nonneg
    norm_num at this
    linarith
  exact ⟨hg.euler, hg.ledger,
    hs.weaken (mul_le_mul_of_nonneg_right (by norm_num) h),
    (hg.visc.curvature ht hk).weaken
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (by norm_num) h))⟩

/-- Input for one experiment. The visitor slot `s` is retained as
metadata (a full Exhibit with an admitted scan would have a full
viscous history in that slot). Only the `Echo` condition asks about this
slot, and only its metadata, not an actual solution history. -/
structure Guest (b : LayerGeneration.TierBudgets) (P : Plan) (Λ : Carriers) (k : ℕ) (W ε : ℝ)
    (s s' : Scan) (x : Exhibit) : Prop where
  fee : Limit p W ε
  echo : Echo b P Λ k s s' ε
  goods : Glass b P Λ k s' ε x
  tail : ScanTail c P x.C

end

section

variable [Params] [Scale]
  (c : Work bills) (b : RepresentativeSequence LayerGeneration.TierBudgets)
    (P : RepresentativeSequence Plan) (Λ : RepresentativeSequence Carriers)
  (S : Stove) (F : Fire)
  (k : ℕ) (W ε : RepresentativeSequence ℝ)
    (s s' : RepresentativeSequence Scan) (x : RepresentativeSequence Exhibit)

structure Visit : Prop where
  guest : Ev i, Guest (c i) (b i) (P i) (Λ i) k (W i) (ε i) (s i) (s' i) (x i)
  echo : Echoes P Λ s' S F

/-- Off, post-only or deep-only launches have zero tangent profile through
the echo. -/
def Cold : Prop := Ev i, profile (Λ i) (s' i).tan.f = 0

/-- Also zero ambient tangent through the deep comparison. -/
def Dark : Prop :=
  Cold Λ s' ∧ (Ev i, ∀ t ∈ (P i).deep, (s' i).tan.w t = 0)

/-- A spark carried by the active patch. Allowed at a unit visit
in place of a cold launch. -/
structure Carried (K : Spark) (r : RepresentativeSequence ℝ) : Prop where
  lights : Lights S F K
  solo : Solo P Λ s' S K r
  active (y : AsymptoticVector3) : K.π S.f y ≠ 0 →
    ∃ Y, VRep Y y ∧ (Ev i, Y i ∈ (c i).e '' ((c i).A 0 ∪ (c i).B 0))

/-- Optional credential for a unit visit. -/
def Oriented (r : RepresentativeSequence ℝ) : Prop :=
  Cold Λ s' ∨ ∃ K, Carried c P Λ S F s' K r

end

/-! ## Launch output -/

/-- Compact registration datum. `first`, `second` before unit tangent scaling. -/
structure Register where
  d : R3 → R3
  ξ : R3 → R3
  first : R3 → R3
  second : R3 → R3

def slot : Slot := ⟨1, 0.01⟩

def tiny (W : ℝ) : ℝ := (W ^ 1000)⁻¹

def Register.X (R : Register) := id + R.d

section

variable {p : ChamberPackets.CostBounds} (c : Camera p)

structure Seal (f : R3 → R3) : Prop where
  compact : c.wall.In 0 (fun _ => f)
  div : coordDivergence f = 0
  smooth : ContDiff ℝ ∞ f

namespace Register

structure Core (W : ℝ) (η : R3 → R3) (R : Register) : Prop where
  d : PlusBall c 350 slot (fun _ => R.d) (tiny W)
  compact : c.wall.In 0 (fun _ => R.d)
  sealed : Seal c R.ξ
  close : Ball c 350 slot (fun _ => R.ξ - η) (tiny W)

structure Stock (f : R3 → R3) : Prop extends Seal c f where
  cost : Ball c 350 slot (fun _ => f) (p.big 928.1)

end Register

end

end Entry

namespace RN

/-- Physical launches for one experiment; last datum is second derivative. -/
structure Start where
  u : R3 → R3
  v : R3 → R3
  w : R3 → R3

abbrev Start.atTime (a : ℝ) (C : Viscous) : Start :=
  ⟨C.base a, C.δ a, C.δ₂ a⟩

variable {p : ChamberPackets.CostBounds} (L : ℝ) (c : Camera p)

/-- The physical datum is (up to exponential accuracy) a compact field;
pulling the latter back gives exactly the registered two-form. -/
structure Start.One (X ζ u : R3 → R3) : Prop where
  div : coordDivergence u = 0
  smooth : SpatiallyPeriodic ∞ L u
  registration : ∃ w : R3 → R3, Entry.Seal c w ∧ ζ = pullTwo X w ∧
    JetBoundOn 200 1 1 (u - periodize L w) univ (p.x 1.14)⁻¹

structure Start.OK (R : Entry.Register) (D : Start) : Prop where
  base : Start.One L c R.X R.ξ D.u
  first : Start.One L c R.X R.first D.v
  second : Start.One L c R.X R.second D.w

end RN

namespace Entry

section

variable {p : ChamberPackets.CostBounds} (c : Camera p)

/-- For the basic solve, the registered data comprise one near-identity
map, one base two-form close to the model, and rough registered first and
second variations with a coarser price. All match the physical launches. -/
structure Register.Good (W : ℝ) (η : R3 → R3) (L : ℝ)
    (D : RN.Start) (R : Register) : Prop where
  base : R.Core c W η
  first : Register.Stock c R.first
  second : Register.Stock c R.second
  physical : D.OK L c R

/-! ### Sharpening the first variation -/

/-- Model impulse launch (one-form), with control also on its curl. -/
structure Lead (π : R3 → R3) : Prop where
  price : Ball c 350 slot (fun _ => π) (p.a 899)
  wall : c.wall.In 0 (fun _ => π)
  curl : Ball c 350 slot (fun _ => curl π) (p.a 920)

structure Offcut (W : ℝ) (g : R3 → R3) : Prop where
  cost : Ball c 350 slot (fun _ => g) (tiny W)
  compact : c.wall.In 0 (fun _ => g)

structure Offcuts (W : ℝ) (f π g q : R3 → R3) : Prop where
  eqn : f = g + curl (π + q)
  direct : Offcut c W g
  potential : Offcut c W q

/-- Impulse split of a rescaled tangent launch. Two types of tiny
remainders: direct and (to avoid derivative loss) under a curl. -/
structure Hand (W : ℝ) (f π : R3 → R3) : Prop extends Lead c π where
  split : ∃ g q, Offcuts c W f π g q

structure Shows (u : World → R3) : Prop where
  packet : Packet c 350 (caratW p) p.M (fun _ => u) (p.a 880.15) (p.a 880.15)
  lives : Lives u (c.A 1 ∪ c.B 1)

/-- Sharp packet marking of the model impulse for angular readout. -/
structure Marked (π : R3 → R3) : Prop where
  support : support π ⊆ c.e '' (c.A 1 ∪ c.B 1)
  presents : ∃ u, Shows c u ∧ π = c.push (slice u 0)

end

/-! ## Registration theorem -/

section
variable [Params] [Scale]
  (c : Work bills) (P : RepresentativeSequence Plan) (Λ : RepresentativeSequence Carriers)
  (S : Stove) (F : Fire) (η : RepresentativeSequence (R3 → R3)) (W : RepresentativeSequence ℝ)
    (s' : RepresentativeSequence Scan) (x : RepresentativeSequence Exhibit)
  (R : RepresentativeSequence Register)

/-- The leading potential matches the ledger echo to rapid accuracy,
and, for an oriented launch, admits a sharp symbol. -/
structure Given (r : RepresentativeSequence ℝ) (π : RepresentativeSequence (R3 → R3)) : Prop where
  hand : Ev i, Hand (c i) (W i) (r i • (R i).first) (π i)
  close (D : ℝ) : Ev i, JetBoundOn 200 1 1 (π i - r i • (x i).E.π (P i).f)
    (cube 0 (P i).L) (scalePower (-D) i)
  marked : Oriented c P Λ S F s' r → (Ev i, Marked (c i) (π i))
  zero : Dark P Λ s' → (Ev i, π i = 0)
  nominal : ∀ K, Carried c P Λ S F s' K r →
    ∀ ⦃Y y⦄, VRep Y y → VRep (fun i => π i (Y i)) (K.π S.f y)

/-- Registration, including an offer of impulse split for any
permitted scaling of the first tangent, once the coarse data
(including registration chart) have been fixed. -/
structure Issued : Prop where
  /-- Alignment of nominal and Euler launches to all powers. -/
  align (D : ℝ) : Ev i, ∀ y ∈ cube 0 (P i).L, dist (η i y) ((x i).E.ω (P i).f y) ≤ (scalePower D i)⁻¹
  good : Ev i, (R i).Good (c i) (W i) (η i) (P i).L (.atTime (P i).f (x i).C)
  offer (r : RepresentativeSequence ℝ) :
    (Ev i, |r i| ≤ (bills i).a 856) → ∃ π, Given c P Λ S F W s' x R r π

end

def EntryTheorem [Params] [Scale] : Prop :=
  ∀ (b : RepresentativeSequence LayerGeneration.TierBudgets), PinnedBank b →
    ∀ c P Λ S F l η, Scene c b P Λ S F l η →
      ∀ k : ℕ, 500 ≤ k →
        ∀ W ε s s' x, Visit c b P Λ S F k W ε s s' x →
          ∃ R, Issued c P Λ S F η W s' x R

class EntryTheory : Prop where
  invoke : ∀ᶠ e in separated, ∀ [Scale], @EntryTheorem e _

end Entry

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
