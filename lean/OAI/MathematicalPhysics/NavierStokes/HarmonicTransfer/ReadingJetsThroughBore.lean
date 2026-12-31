module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ObservationCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket

/-!
# Reading jets through the bore

Interface to the jet interpolation argument in Paper II (§A11). Input: the
effective Neumann datum on the unit cylinder, i.e. radial velocity after
converting the displaced wall back to radius one. For angular mode zero,
take its axial primitive instead. The characteristic features are:

* probes are continuous linear, local to unit distance, kill high frequencies;
* the symbol matrix in sparse observation coordinates has triangular
  structure in the angular mode and exact axial-power diagonal blocks;
* summing the probes gives (in the real case) the actual velocity jet,
  excluding the constant background velocity.

For the last property see `PhysicalExtension/CylinderSelfPotential.lean`, `bulk_observe`. There we also
account for the harmless normalization of the axial primitive on high
labels, which are invisible to the jet on a carrier class anyway.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

class Meters where
  /-- Probe a single angular mode, returning one observation as a function of time. -/
  probe {d : ℕ} (l : ObsKey d) (m : ℤ) : TrigonometricField slab →L[𝓒] TrigonometricField timeTile
  /-- Symbol of the probe, its response to a pure axial harmonic. -/
  probeSym {d : ℕ} (l : ObsKey d) (m : ℤ) (k : 𝓡) : 𝓒
  /-- Diagonal weight used in the block-triangular interpolation. -/
  probeDiag (m : ℕ) (k : 𝓡) : 𝓒
  /-- Sum of the probes, applied label-wise. -/
  readProbe {d : ℕ} (l : ObsKey d) : Skt →L[𝓒] TrigonometricField timeTile

export Meters (probe probeSym probeDiag readProbe)

class MetersLaw [Meters] : Prop where
  probe_high {d : ℕ} (l : ObsKey d) (m : ℤ) {w : Width} {i : Label} (hi : ¬i.low)
      {f : TrigonometricField slab} (hf : TrigonometricField.ZSlow w i f) : probe l m f = 0
  probe_local {d : ℕ} (l : ObsKey d) (m : ℤ) {t : 𝓡} (ht : t ∈ timeTile.dom)
      {f : TrigonometricField slab} {A : ℝ} (h : ∀ z : 𝓡, ‖z‖ ≤ 1 → ‖f (t, z)‖ ≤ A) :
    ‖probe l m f t‖ ≤ A
  probe_approx {d : ℕ} (l : ObsKey d) (m : ℤ) {t : 𝓡} (ht : t ∈ timeTile.dom)
      {f : TrigonometricField slab} {k : 𝓡} {b : 𝓒} {A : ℝ}
      (h : ∀ z : 𝓡, ‖z‖ ≤ 1 → ‖f (t, z) - wave (k * z) * b‖ ≤ A) :
    ‖probe l m f t - probeSym l m k * b‖ ≤ A
  norm_probeSym_le {d : ℕ} (l : ObsKey d) (m : ℤ) (k : 𝓡) : ‖probeSym l m k‖ ≤ 1
  probeSym_tri {d : ℕ} (l : ObsKey d) {m : ℤ} (h : l.mode < m.natAbs) (k : 𝓡) :
    probeSym l m k = 0
  probeSym_diag {d : ℕ} (l : ObsKey d) (k : 𝓡) :
    probeSym l (l.mode : ℤ) k =
      probeDiag l.mode k * (cI * (k : 𝓒)) ^ l.k * (if l.i = 1 then cI else 1)
  probeSym_zero {d : ℕ} (l : ObsKey d) :
    probeSym l 0 0 = if l.i = 2 ∧ l.k = 0 then -2 else 0
  norm_probeDiag (m : ℕ) (k : ℝ) : ‖probeDiag m (fixed k)‖ = 1
  readProbe_hasSum {d : ℕ} (l : ObsKey d) (f : Skt) :
    HasSum (fun h : Label => probe l (Label.m h) (f h)) (readProbe l f)
  readProbe_rate {d : ℕ} (l : ObsKey d) {w : Width} {f : Skt} (hf : f.Macro w) :
    TrigonometricField.Rate 1 (fun _ => w.tRate) (readProbe l f)
  readProbe_star {d : ℕ} (l : ObsKey d) (f : Skt) :
    readProbe l (star f) = star (readProbe l f)
  norm_readProbe_le {d : ℕ} (l : ObsKey d) (f : Skt) : ‖readProbe l f‖ ≤ ‖f‖

export MetersLaw (probe_high probe_local probe_approx norm_probeSym_le
  probeSym_tri probeSym_diag probeSym_zero norm_probeDiag readProbe_hasSum
  readProbe_rate readProbe_star norm_readProbe_le)

theorem readProbe_apply [Meters] [MetersLaw] {d : ℕ} (l : ObsKey d) (f : Skt) (t : 𝓡) :
    readProbe l f t = ∑' i : Label, probe l (Label.m i) (f i) t :=
  ((TrigonometricField.evL t).hasSum (readProbe_hasSum l f)).tsum_eq.symm

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
