module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec.Jets
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Film

/-!
# Through-slot sensitivity: the snapshot bill

`P.Image` prices the data at a single knot (including the
boost for inward transfer and that for physical placement).
`P.Movie` prices one year, adding a half-derivative
on reported vorticity at the edit operations.

This keeps the output required for the panel comparisons
(§§13–15) small; in particular it doesn't travel with a bill
on the time derivative of vorticity.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec

open Analysis.AsymptoticField StableCascade.PhysicalCascade StableCascade.Calendar Set
open scoped Analysis.VectorCalculus.FastVector

variable [Scale] [Params] [Calendar]

structure Image (P : Sec) (i a j : ℕ) (s : Fork → Spot) : Prop where
  arm : P.Frames (high 949 i) (high 949 i) (fun b => (s b).arm)
  flash : P.Bill (high 949 i) (fun b => (s b).flash)
  duration : P.Bill (high 949 i * delta i a j) (fun b => (s b).duration)
  K : P.Bill (high 949 i) (fun b => (s b).K)
  J : P.Bill (high 949 i) (fun b => (s b).J)
  q : P.Jets (m + 2) (m + 1) m (high 949 i) (high 949 i) (fun b => (s b).q) univ

variable [Markers]

structure Movie (P : Sec) (i a : ℕ) (f : Fork → Film) : Prop where
  node {j} : j ≤ K i → P.Image i a j (fun b => f b a j)
  minus : a = 0 → ∀ z ∈ Markers.donors i,
    P.Holders (m + 2) (m + 1) (high 949 i) (high 949 i)
      (fun b => (f b 0 (dona i)).q) z.band
  main : a = 0 →
    P.Holders (m + 2) (m + 1) (high 949 i) (high 949 i)
      (fun b => (f b 0 (assign i)).q) (assist i).band

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sec
