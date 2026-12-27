module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Tuning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Size
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Solo

/-!
# Compact recurrence theorem

Integral comparisons for the output of the concrete signal, and separately
for the disc node.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb

open Common SharedCat Opposite P3.Raw Spiral Strict

variable {C : Context} (D : Sheet C) (e : ℕ ↪o ℝ)

variable {p : Nat.Primes} {S : Finset Nat.Primes}

/-- Exact amplification. -/
theorem spread (p : Nat.Primes) : Nonempty (Spread p D.W) := by
  exact Solo.spread D p

/-- Integral comparison for compact recurrence. -/
theorem pact (live : ∀ i, e i ∈ C.model.axes)
    (hp : p ∈ S) (h₂ : ⟨2,Nat.prime_two⟩ ∈ S) (u : Spread p D.W) :
    Nonempty (Pact (signal D e S) u) := by
  exact Concert.pact D e live h₂ hp u

/-- Integral comparison for disc recurrence. -/
theorem disc {q : Nat.Primes} (live : ∀ i, e i ∈ C.model.axes)
    (hp : p ∈ S) (h : q ∉ S)
    (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]
    [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
    {Y : ℕᵒᵖ ⥤ CochainComplex (Curr C) ℤ} (c : Cone Y) (conv : Converges c)
    (a : ∀ n : ℕ,
      Axis Pro.const ((discCoil D e h).obj (reduced M n)) (Y.obj (op n)))
    (ha : ∀ {n m} (u : op n ⟶ op m),
      (a n).Square (a m) ((discCoil D e h).map (descend M u)) (Y.map u))
    (i : ℤ) :
    Nonempty ((amp p D.W).obj ((M.unram (Ref.canon ℚ) (ratPlace q)).H i) ≅
      c.pt.homology i) := by
  exact Solo.disc_amp live (fun he : q = p => h (he ▸ hp)) (⟨a, ha⟩ :
    Solo.Spin D e (ratDisc q) (rational.discDial h) M Y) conv i

end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
