module
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Pins
public import OAI.Analysis.AsymptoticField.VectorRepresentation


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Entry

open LayerGeneration VortexLayer Analysis.AsymptoticField Filter Set Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff FastVector

section Pure

variable [Scale]

/-- Split geometry. Labels in `A` have core clearance; `D` is the wider aperture,
containing all core labels (including all moderate longitude lifts). -/
structure Stove where
  s : 𝓡
  f : 𝓡
  R : 𝓡 → 𝓡
  D : Set AsymptoticVector3
  A : Set AsymptoticVector3
  T : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  zone : 𝓡 → Set AsymptoticVector3
  H : 𝓡 → AsymptoticVector3 → AsymptoticVector3

structure Stove.OK (S : Stove) : Prop where
  lt : S.s < S.f
  isOpen : IsOpen S.D
  sub : S.A ⊆ S.D

abbrev Stove.I (S : Stove) := Icc S.s S.f

def Stove.Collar (S : Stove) (P : Set 𝓡 → Prop) :=
  ∃ a b, S.I ⊆ Ioo a b ∧ P (Ioo a b)

/-- Regularity on a slightly larger time interval. On the closed working
interval the nonzero set is covered by core labels; near it we have ambient
velocity identification. -/
structure Stove.Traces (S : Stove) (w : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : S.Collar fun J => RegularOn (uncurry w) (J ×ˢ univ)
  supp (t : 𝓡) : t ∈ S.I → support (w t) ⊆ S.T t '' S.A
  near (t : 𝓡) : t ∈ S.I → tsupport (w t) ⊆ interior (S.zone t)

structure Fire where
  w : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  ψ : AsymptoticVector3 → 𝓡

structure Spark where
  π : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  ψ : AsymptoticVector3 → 𝓡

variable (S : Stove) (F : Fire)

def Stove.v (t : 𝓡) := S.H t + NearlyInternal.cBs (F.w t)

/-- Nominal compact vorticity, loading the profile as initial impulse. -/
structure Burns : Prop extends S.Traces F.w where
  payload : RegularOn F.ψ S.D
  load (x : AsymptoticVector3) : x ∈ S.D → F.w S.s (S.T S.s x) =
    jacobianWithin univ (S.T S.s) x *ᵥ ccurl univ (fun p => F.ψ p • asymptoticUnitVec 2) x
  div (t : 𝓡) : t ∈ S.I → cdiv univ (F.w t) = 0
  eqn (t : 𝓡) : t ∈ S.I → ∀ y,
    dirDerivWithin univ 1 (F.w · y) t + dirDerivWithin univ (S.v F t y) (F.w t) y =
      dirDerivWithin univ (F.w t y) (S.v F t) y
  bound (t : 𝓡) : t ∈ S.I → ∀ y, ‖F.w t y‖ ≤ ‖S.R t‖ ^ (-0.99 : ℝ)

/-- Nominal impulse for a tangent in the profile data. -/
structure Lights (K : Spark) : Prop extends S.Traces K.π where
  payload : RegularOn K.ψ S.D
  load (x : AsymptoticVector3) : x ∈ S.D →
    (jacobianWithin univ (S.T S.s) x)ᵀ *ᵥ K.π S.s (S.T S.s x) = K.ψ x • asymptoticUnitVec 2
  eqn (t : 𝓡) : t ∈ S.I → ∀ y,
    dirDerivWithin univ 1 (K.π · y) t + dirDerivWithin univ (S.v F t y) (K.π t) y +
      (jacobianWithin univ (S.v F t) y)ᵀ *ᵥ K.π t y =
      crossProduct (NearlyInternal.cLeray (K.π t) y) (F.w t y)

/-- The sample `x` over final position `y` is justified by a split trajectory. -/
def Path (y x : AsymptoticVector3) : Prop :=
  x ∈ S.A ∧
  ∃ q : 𝓡 → AsymptoticVector3,
    S.Collar (RegularOn q) ∧ MapsTo q S.I S.A ∧
    (∀ t ∈ S.I, jacobianWithin univ (S.T t) (q t) *ᵥ dirDerivWithin univ 1 q t =
      NearlyInternal.cBs (F.w t) (S.T t (q t))) ∧
    y = S.T S.f (q S.f) ∧
    x = ![q S.f 0, q S.f 1, q S.s 2]

end Pure

/-! ## Deployment -/

abbrev PinnedBank [Params] [Scale] (p : RepresentativeSequence LayerGeneration.TierBudgets) : Prop :=
  Ev i, Pinned (Scale.n i) (p i)

structure Clear (p : LayerGeneration.TierBudgets) (P : Plan) : Prop where
  ok : P.OK p
  period : 1000 * p.seat ≤ P.L
  period_le : P.L ≤ p.tierBudget 280000
  core_per : ZPer P.T.per (fun x => x ∈ P.core)
  chart_per : P.T.per ≤ p.loose
  width (x : R3) : x ∈ P.core → ‖hor x‖ ≤ p.loose
  reg : CxRPer ∞ P.L P.H P.deep
  div (t : ℝ) : t ∈ P.deep → coordDivergence (P.H t) = 0
  jet (t : ℝ) : t ∈ P.deep → ∀ k, JetBoundOn k 2 p.loose⁻¹ (P.H t) univ p.loose

variable [Scale] (p : RepresentativeSequence LayerGeneration.TierBudgets)
  (P : RepresentativeSequence Plan)

structure Through (u : RepresentativeSequence ℝ) (t : 𝓡) : Prop where
  rep : Represents u t
  mem : Ev i, u i ∈ (P i).deep

/-- Through the deep Euler replay. Compatibility at all matching times;
label aperture `D` includes all moderate longitude lifts over the core. -/
structure Seats (S : Stove) : Prop where
  clear : Ev i, Clear (p i) (P i)
  stove : S.OK
  s : Represents (fun i => (P i).s) S.s
  f : Represents (fun i => (P i).f) S.f
  depth {u t} : Through P u t → Represents (fun i => (P i).R (u i)) (S.R t)

  core {X x} : VRep X x → x ∈ S.A → (Ev i, X i ∈ (P i).core)
  aperture {X x} : VRep X x → (Ev i, X i ∈ (P i).core) → x ∈ S.D
  dom {X x} : VRep X x → x ∈ S.D → (Ev i, X i ∈ (P i).T.dom)
  chart {X x u t} : Through P u t → VRep X x → x ∈ S.D →
    VRep (fun i => (P i).T.F (u i) (X i)) (S.T t x)
  ambient {Y y u t} : Through P u t → VRep Y y →
    y ∈ S.zone t →
    VRep (fun i => (P i).H (u i) (Y i)) (S.H t y)

/-! ## The Echo request -/

/-- Compatibility only uses the profile; spectra themselves are off-interface. -/
def Loads (S : Stove) (ψ : AsymptoticVector3 → 𝓡) (f : RepresentativeSequence (R3 → ℝ)) : Prop :=
  ∀ ⦃X x⦄, VRep X x → x ∈ S.D → Represents (fun i => f i (X i)) (ψ x)

variable (Λ : RepresentativeSequence Carriers) (s' : RepresentativeSequence Scan)

structure Echoes (S : Stove) (F : Fire) : Prop where
  load : Loads S F.ψ (fun i => profile (Λ i) (s' i).base.f)
  zero : Ev i, ∀ t ∈ (P i).deep, (s' i).base.w t = 0

structure Solo (S : Stove) (K : Spark) (r : RepresentativeSequence ℝ) : Prop where
  load : Loads S K.ψ (fun i => r i • profile (Λ i) (s' i).tan.f)
  zero : Ev i, ∀ t ∈ (P i).deep, (s' i).tan.w t = 0

/-! ## Warm comparison -/

/-- Comparison on a closed period cube. -/
def Mimics (w : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (W : RepresentativeSequence (ℝ → R3 → R3)) : Prop :=
  ∀ ⦃u t Y y⦄, Through P u t → VRep Y y →
    (Ev i, Y i ∈ cube 0 (P i).L) →
    VRep (fun i => W i (u i) (Y i)) (w t y)

/-- Comparison for the induced velocity on an inner cube. -/
def Sounds (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (W : RepresentativeSequence (ℝ → R3 → R3)) : Prop :=
  ∀ ⦃u t Y y⦄, Through P u t → VRep Y y →
    (Ev i, ‖Y i‖ ≤ (P i).L / 5) →
    VRep (fun i => biotSavart (P i).L (W i (u i)) (Y i)) (v t y)

structure BridgeSpark (K : Spark) (r : RepresentativeSequence ℝ)
    (E : RepresentativeSequence Deep) : Prop where
  impulse : Mimics P K.π (fun i => r i • (E i).π)
  curl : Mimics P (fun t => ccurl univ (K.π t)) (fun i => r i • (E i).tangent)
  velocity : Sounds P (fun t => NearlyInternal.cLeray (K.π t)) (fun i => r i • (E i).tangent)

/-- Identification with the Col fields. Also for the tangent impulse
when loaded at a polynomial scaling by a spark. -/
structure Bridge (S : Stove) (F : Fire) (E : RepresentativeSequence Deep) : Prop where
  curl : Mimics P F.w (fun i => (E i).ω)
  velocity : Sounds P (fun t => NearlyInternal.cBs (F.w t)) (fun i => (E i).ω)
  tangent (K : Spark) (r : RepresentativeSequence ℝ) : Lights S F K → PolyGrowth r →
    Solo P Λ s' S K r → BridgeSpark P K r E

def WarmTheorem [Params] : Prop :=
  ∀ (p : RepresentativeSequence LayerGeneration.TierBudgets), PinnedBank p →
    ∀ (P : RepresentativeSequence Plan) (S : Stove), Seats p P S →
      ∀ F, Burns S F →
        ∀ Λ s', Echoes P Λ s' S F →
          ∀ k, 500 ≤ k →
            ∀ E : RepresentativeSequence Deep,
              (Ev i, (E i).Good (p i) (P i) (Λ i) k (s' i)) →
              Bridge P Λ s' S F E

class WarmTheory : Prop where
  invoke : ∀ᶠ e in separated, ∀ [Scale], @WarmTheorem _ e

end PressureFeedback.ChamberPackets.Entry

end

end OAI.MathematicalPhysics.NavierStokes
