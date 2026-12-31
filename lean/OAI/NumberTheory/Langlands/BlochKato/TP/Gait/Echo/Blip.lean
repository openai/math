module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Radar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreRect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed

/-!
# Positive-primitive pulse test

We count all kernels as primitives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {J : Type} [Fintype J]
    (r : Radar K J) (D : Cadre K) (U : Coef) (x y p : ℕ) (e : Seam K)
    (g w v : ℕ →₀ Pole K) (i : J)

abbrev kernel (t : Pole K → Pole K → Prop) (v : ℕ →₀ Pole K) :
    Submodule D.E.R (D.M U) :=
  (D.rect U).J x y t v

/-- Candidate movement output via congruences on teeth. -/
structure Hit (j : J) (b c : D.M U) : Prop where
  section_ : c ∈ D.X U v
  tooth (t : (r.comb p e).I) :
    c - r.sample p e i j t • b ∈ kernel D U x y (Reads ((r.comb p e).F t)) v

structure Ping (a : D.M U) (b : J → D.M U) (ε : D.M U)
    (c : J → D.M U) (u z : D.M U) : Prop where
  hits (j) : Hit r D U x y p e v i j (b j) (c j)
  whole : u ∈ D.X U g
  far : z ∈ D.X U w
  seam : factor p • a - (∑ j, c j) - u - z - ε ∈ kernel D U x y e.Grip v

/-- A positive-primitive test over the modulus pulses, with error channel ε.
Scalar output entry; use one such test per output entry. -/
def Blip (a : D.M U) (b : J → D.M U) (ε : D.M U) : Prop :=
  ∃ c u z, Ping r D U x y p e g w v i a b ε c u z

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
