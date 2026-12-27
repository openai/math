module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.FrameProof.Wedge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm.DivisionGm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof

/-!
# Polarized classical frames

We fix frames at all places of the Tate object and elliptic H₁, also
with positive twists. These frames have determinant measured by a
signed Tate period, normalize projection to Lie, and admit integral
(co)pairings compatible with the frame coordinates. We include Rose
and its positive twists; these have one extra phase in normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common P4 Hodge Module CategoryTheory
open scoped _root_.Matrix ComplexConjugate

theorem nonempty_pack : Nonempty FramePack := by
  exact FrameProof.result (@GS.Gm.cofLieChart_tate) EC.card_cof EC.det_cof_act

/-- Our choice of calibrated frames. -/
def frames : FramePack := Classical.choice nonempty_pack

variable (Y : SampleSeed) (n : ℕ)

/-- Chosen de Rham basis at a sample. -/
abbrev bp (p : Nat.Primes) : Basis Y.coeff.ι ℚ_[p]
    (DR (base p) ((Y.obj n).localRep p).V) := (frames.atSeed Y n).bp p

theorem bp_four (p : Nat.Primes) :
    ((((Y.obj n).localRep p).columns .dr (base p) (Y.bp n p)).det *
      (BDR.t p) ^ (Y.w n)) ^ 4 = 1 := by
  rw [bp, LocalFrame.bp_norm, turnP_four]

theorem bp_norm (p : Nat.Primes) [h : Y.NotRose] :
    (((Y.obj n).localRep p).columns .dr (base p) (Y.bp n p)).det *
      (BDR.t p) ^ (Y.w n) = 1 := by
  rw [bp, LocalFrame.bp_norm]
  cases Y with
  | rose => cases h.1 rfl
  | _ => rfl

/-- Archimedean period matrix. -/
abbrev bc : Matrix Y.coeff.ι Y.coeff.ι ℂ := (frames.atSeed Y n).bc

theorem bc_real (i : Y.coeff.ι) :
    (Y.obj n).conj.castInt ℂ *ᵥ (Y.bc n).col i = fun j => conj ((Y.bc n).col i j) :=
  (frames.atSeed Y n).bc_real i

theorem bc_norm :
    ‖(Y.bc n).det * (2 * Real.pi * Complex.I) ^ (Y.w n)‖ = 1 := by
  calc
    _ = ‖(Y.bc n).det * framePeriod ^ (Y.w n)‖ := by
      rw [norm_mul, norm_pow, norm_mul (Y.bc n).det, norm_pow, framePeriod, norm_neg]
    _ = 1 := by rw [bc, LocalFrame.bc_norm, norm_turnC]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
