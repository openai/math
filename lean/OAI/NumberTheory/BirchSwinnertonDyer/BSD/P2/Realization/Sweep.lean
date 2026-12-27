module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Plays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PGood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSweep

/-!
# Sweeping archimedean sheets
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P2.Realization
open P3 P3.Odd P4 Log SharedCat

variable (R : Realization) [R.World]

-- Keep uniform width hypotheses in API.
/-- A swing sends section images to section images, even dropping
the cutoff when the sweep acts by zero throughout the gap.
The fee, possibly signed, can involve the *start* and *end* independently. -/
lemma swing_sheet_low (x : ℝ) (P : Primary)
    {b b' : Backdrop} {a a' s t s' t' : ℝ}
    (p : Nat.Primes) (n : ℕ)
    {d : Pole} (f : R.OSat (realAxis x) d)
    (lo : P.obj.DRWeights 0 1) (ha : 0 < a) (ha' : 0 < a') :
    (hs : s ≤ b.mass) → (hs' : s' ≤ b'.mass) →
    (hd : b.atDepth s + d ≤ b'.atDepth s') →
    (ht : d.PaysArch t t') →
    (gap : ∀ h : a' < a, (R.ops (realAxis x)).Plays (PGood p) f.motion ⟨(a',a), h.le⟩ 0) →
    (R.sheet x P b a s t p n).push ((R.eye p n).map (R.swing x P.obj.ι s t s' t' f)) ≤
    R.sheet x P b' a' s' t' p n :=
  fun _ _ hd ht gap => R.swing_sheet_core x P p n f lo ha ha' hd ht gap

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
