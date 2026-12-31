module

public import OAI.Analysis.AsymptoticField.MovingDomain
public import OAI.Analysis.AsymptoticField.Piola
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential


open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section Slice
variable (Ω K : Set AsymptoticVector3) (Y v h : AsymptoticVector3 → AsymptoticVector3)

/-- Physical gradient of a vector field. -/
def jacAt (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  jacobianWithin univ v x * (jacobianWithin univ Y x)⁻¹

def curlAt (x : AsymptoticVector3) : AsymptoticVector3 := axial (jacAt Y v x)

def divAt (x : AsymptoticVector3) : 𝓡 := (jacAt Y v x).trace

def gradAt (p : AsymptoticVector3 → 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ((jacobianWithin univ Y x)⁻¹)ᵀ *ᵥ cgrad univ p x

/-- Divergence of a stress (row-wise; no sign). -/
def sdivAt (σ : AsymptoticVector3 → AsymptoticMatrix3) (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun i => divAt Y (fun y => σ y i) x

/-- Self-generated ambient velocity. -/
def glowAt : AsymptoticVector3 → AsymptoticVector3 :=
  NearlyInternal.cBs (put Ω Y (curlAt Y v))

/-- Velocity at one time. `h` is the incident (imposed) velocity. -/
structure Velocity (Ω K : Set AsymptoticVector3)
    (Y v h : AsymptoticVector3 → AsymptoticVector3) : Prop where
  place : Place Ω Y
  reg : RegularOn v Ω
  inset : Inset Ω K
  inside : Inside Ω K (curlAt Y v)
  div : ∀ x ∈ Ω, divAt Y v x = 0
  velo : ∀ x ∈ Ω, v x = h x + glowAt Ω Y v (Y x)

/-- Cauchy datum: velocity one-form and launch one-form `m` have
the same curl, as measured on labels. -/
structure Launch (Ω : Set AsymptoticVector3)
    (Y v m : AsymptoticVector3 → AsymptoticVector3) : Prop where
  place : Place Ω Y
  reg : RegularOn v Ω
  reg_m : RegularOn m Ω
  curl : ∀ x ∈ Ω, ccurl univ (fun a => (jacobianWithin univ Y a)ᵀ *ᵥ v a) x = ccurl univ m x

end Slice

section
variable {T : Type} (S : Set (T × AsymptoticVector3))
  (Y v : T × AsymptoticVector3 → AsymptoticVector3)

def jacY (p : T × AsymptoticVector3) : AsymptoticMatrix3 := frame v p * (frame Y p)⁻¹
def curlY (p : T × AsymptoticVector3) : AsymptoticVector3 := axial (jacY Y v p)
def divY (p : T × AsymptoticVector3) : 𝓡 := (jacY Y v p).trace

def gradY (f : T × AsymptoticVector3 → 𝓡) (p : T × AsymptoticVector3) : AsymptoticVector3 :=
  gradAt (freeze Y p.1) (freeze f p.1) p.2

def sdivY (σ : T × AsymptoticVector3 → AsymptoticMatrix3)
    (p : T × AsymptoticVector3) : AsymptoticVector3 :=
  fun i => divY Y (fun q => σ q i) p

def glow (q : T × AsymptoticVector3) : AsymptoticVector3 :=
  glowAt (fibre S q.1) (freeze Y q.1) (freeze v q.1) q.2

/-- Velocity law with parameters. No time evolution yet. -/
structure Current {T₀ : ℕ → Type} [Model T T₀] [NormedAddCommGroup T] [NormedSpace 𝓡 T]
    (S K : Set (T × AsymptoticVector3))
      (Y v h : T × AsymptoticVector3 → AsymptoticVector3) : Prop where
  move : Move S Y
  reg : RegularOn v S
  inset : ∀ t, Inset (fibre S t) (fibre K t)
  inside : Inside S K (curlY Y v)
  div : ∀ p ∈ S, divY Y v p = 0
  velo : ∀ p ∈ S, v p = h p + glow S Y v (along Y p)

end

local notation "ST" => 𝓡 × AsymptoticVector3

/-- Velocity gradient of motion (full matrix, **not** symmetrized). -/
abbrev strainY (Y : ST → AsymptoticVector3) : ST → AsymptoticMatrix3 := jacY Y (dot Y)

/-- Forced Euler evolution. Pressure eliminated by taking curl. -/
structure Euler (S K : Set ST) (Y h f : ST → AsymptoticVector3) : Prop
    extends Current S K Y (dot Y) h where
  reg_force : RegularOn f S
  eqn : ∀ p ∈ S, curlY Y (dot (dot Y)) p = curlY Y f p

/-- Linearized acceleration for Eulerian velocity variation v. -/
def recoil (Y v : ST → AsymptoticVector3) (p : ST) : AsymptoticVector3 := dot v p + strainY Y p *ᵥ v p

/-- Linearized Euler evolution. Does not assume Y itself solves Euler. -/
structure Delta (S K : Set ST) (Y v h f : ST → AsymptoticVector3) : Prop
    extends Current S K Y v h where
  reg_force : RegularOn f S
  eqn : ∀ p ∈ S, curlY Y (recoil Y v) p = curlY Y f p

/-- Launch for a spacetime field at a given time. -/
abbrev Starts (S : Set ST) (Y v : ST → AsymptoticVector3)
    (t : 𝓡) (m : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  Launch (fibre S t) (freeze Y t) (freeze v t) m

/-- Stress for the skew correction. Its (physical) divergence
equals recoil on the divergence of `K`. -/
def recoilStress (Y : ST → AsymptoticVector3)
    (K : ST → AsymptoticMatrix3) (p : ST) : AsymptoticMatrix3 :=
  MovingDomain.dot K p + strainY Y p * K p - K p * (strainY Y p)ᵀ

end AsymptoticField.MovingDomain

end

end OAI.Analysis
