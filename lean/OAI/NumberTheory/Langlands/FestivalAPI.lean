module

public import OAI.NumberTheory.Langlands.Soloist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound

/-!
# Fixing an arithmetic Festival

Construction from the P1 physical data. The result doesn't depend on
correctness proofs; the speed bounds hold everywhere (using fallback).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Compression

class TunerAPI : Prop where
  available : ∃ t : Tuner, thermalC ≤ t.d.val

/-- One tuner. -/
def mainTuner [TunerAPI] := TunerAPI.available.choose

lemma mainTuner_spec [TunerAPI] : thermalC ≤ mainTuner.d.val :=
  TunerAPI.available.choose_spec

namespace Festival

def BoundedSpeed (f : Micro → ℝ) : Prop := ∃ c, 0 < c ∧ ∀ m, f m ∈ Set.Icc c c⁻¹

lemma BoundedSpeed.pos {f : Micro → ℝ} (h : BoundedSpeed f) (m : Micro) : 0 < f m := by
  obtain ⟨c,hc,H⟩ := h
  exact hc.trans_le (H m).1

open Classical in
def safeSpeed (f : Micro → ℝ) : Micro → ℝ := if BoundedSpeed f then f else 1

lemma safeSpeed_bdd (f : Micro → ℝ) : BoundedSpeed (safeSpeed f) := by
  unfold safeSpeed
  split
  · assumption
  · exact ⟨1, zero_lt_one, fun _ => ⟨le_rfl, by simp⟩⟩

lemma BoundedSpeed.safe {f : Micro → ℝ} (h : BoundedSpeed f) : safeSpeed f = f :=
  ite_eq_left h

end Festival
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
open Arith LatticeModifications Festival Meters Compression

variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {N : Sky K B.R}
    (M : Screen B N ((Physical.script T).multi R))
    {p : Nat.Primes}
variable [HaveSys] [LengthComplete B.R.G] [TunerAPI]

/-- The Festival on the given display. -/
def festival (G : GLift N) : Festival B T R where
  sky := N
  screen := M
  lift := G
  tuner := mainTuner
  lam := safeSpeed (fun m => speed (N.gen.pull (R 1)) 1 (mainTuner.scale m))
  lam_pos := (safeSpeed_bdd _).pos
  lam_bdd := safeSpeed_bdd _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith Meters

/-- From a sound physical payload we may construct a Ready Festival. -/
class FestivalAPI : Prop where
  ready [HaveSys] [GenericKit.{0}] [VelocityKit.{0}] [TunerAPI]
      {B : Base} [Coherent B.R] [SlopeTensor B.R] [NeutralTensor B.R]
      {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {N : Sky K B.R}
      {p : Nat.Primes} [(B.prime p).Central]
      {M : Sky.Screen B N ((Physical.script T).multi R)} {E r} (G : GLift N) [G.Sound] :
      M.Valid E r 1 →
      (∀ (w : PosReal) A, r (R w A) = w * Physical.rate A) →
      p ∈ E → (M.festival G).Ready p

end OAI.NumberTheory.Langlands.LatticeModifications
