module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.CoeffTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsMore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalBasic

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Coeff.LocClosureImpl
open Common

variable {A B : Coeff} {a b c d : ℤ} {p : Nat.Primes}

private theorem anti (p : Nat.Primes) : Antitone (localUpper ℚ_[p]) :=
  antitone_localUpper _

private theorem sub (p : Nat.Primes) : localUpper ℚ_[p] 0 ≤ localInertia ℚ_[p] :=
  localUpper_le_inertia ..

private theorem ofLocalIso (e : A ≅ B) (p : Nat.Primes) :
    (∀ a b, (A.localRep p).DRWeights a b → (B.localRep p).DRWeights a b) ∧
    ((A.localRep p).IsCris → (B.localRep p).IsCris) := by
  let f := (toMIso e).map (Int.castRingHom ℤ_[p])
  have hf : (A.localRep p).IsEquivariant (B.localRep p) f.val :=
    e.hom.isEquivariant.atPrime p p
  exact ⟨fun _ _ h => h.of_iso f hf, fun h => h.of_iso f hf⟩

/- Triviality on a given subgroup, uniformly away from p -/

private def Away (A : Coeff) {p : Nat.Primes} (H : Subgroup (GalAbs ℚ_[p])) : Prop :=
  ∀ ℓ, ℓ ≠ p → ∀ g ∈ H, (A.atPrime p ℓ).act g = 1

section
variable {H K : Subgroup (GalAbs ℚ_[p])}

private theorem Away.mono (h : Away A H) (hk : K ≤ H) : Away A K :=
  fun ℓ hℓ g hg => h ℓ hℓ g (hk hg)

private theorem Away.ofIso (h : Away A H) (e : A ≅ B) : Away B H := by
  intro ℓ hℓ g hg
  calc
    _ = (B.atPrime p ℓ).act g * ((e.hom.matrix * e.inv.matrix).castInt _) := by simp
    _ = 1 := by
      rw [Matrix.castInt_mul, ← Matrix.mul_assoc, e.hom.isEquivariant.atPrime p ℓ g,
        h ℓ hℓ g hg, Matrix.mul_one, ← Matrix.castInt_mul]
      simp

private theorem Away.sum (h : Away A H) (k : Away B H) : Away (A.sum B) H := by
  intro ℓ hℓ g hg
  erw [atPrime_sum, MatRep.sum_act, h ℓ hℓ g hg, k ℓ hℓ g hg]
  exact Matrix.fromBlocks_one

private theorem Away.tensor (h : Away A H) (k : Away B H) : Away (A.tensor B) H := by
  intro ℓ hℓ g hg
  erw [atPrime_tensor, MatRep.tensor_act, h ℓ hℓ g hg, k ℓ hℓ g hg, Matrix.one_kronecker_one]

private theorem Away.dual (h : Away A H) : Away A.dual H := by
  intro ℓ hℓ g hg
  erw [atPrime_dual, MatRep.dual_act, h ℓ hℓ g⁻¹ (H.inv_mem hg), Matrix.transpose_one]

private theorem Away.tate (p : Nat.Primes) : Away Coeff.tate (localInertia ℚ_[p]) := by
  intro ℓ hℓ g hg
  have : cyc ℚ ℓ ((ratPlace p).loc g) = 1 :=
    cyc_inertia (ratPlace p) hℓ.symm ⟨g,hg,rfl⟩
  rw [atPrime_act, tate_act, this]
  simp

end

private theorem good :
    A.GoodAt p ↔ (A.localRep p).IsCris ∧ Away A (localInertia ℚ_[p]) :=
  goodAt_iff

private theorem ram :
    A.RamBounded p ↔ ∃ r : ℝ, Away A (localUpper ℚ_[p] r) :=
  ramBounded_iff

private theorem ramOfGood (h : A.GoodAt p) : A.RamBounded p :=
  ram.mpr ⟨0, (good.mp h).2.mono (sub p)⟩

private theorem ramBinary {C : Coeff} (h : A.RamBounded p) (k : B.RamBounded p)
    (f : ∀ {H : Subgroup (GalAbs ℚ_[p])}, Away A H → Away B H → Away C H) :
    C.RamBounded p := by
  obtain ⟨r, hr⟩ := ram.mp h
  obtain ⟨s, hs⟩ := ram.mp k
  exact ram.mpr ⟨max r s, f (hr.mono (anti p (le_max_left _ _)))
    (hs.mono (anti p (le_max_right _ _)))⟩

public theorem DRWeights.mono (h : A.DRWeights a b) (ha : c ≤ a) (hb : b ≤ d) :
    A.DRWeights c d :=
  drWeights_iff.mpr fun p => (h.localRep p).mono ha hb

public theorem DRWeights.of_iso (h : A.DRWeights a b) (e : A ≅ B) :
    B.DRWeights a b :=
  drWeights_iff.mpr fun p => (ofLocalIso e p).1 _ _ (h.localRep p)

public theorem DRWeights.sum (h : A.DRWeights a b) (k : B.DRWeights a b) :
    (A.sum B).DRWeights a b :=
  drWeights_iff.mpr fun p => (h.localRep p).sum (k.localRep p)

public theorem DRWeights.tensor (h : A.DRWeights a b) (k : B.DRWeights c d) :
    (A.tensor B).DRWeights (a + c) (b + d) :=
  drWeights_iff.mpr fun p => (h.localRep p).tensor (k.localRep p)

public theorem DRWeights.dual (h : A.DRWeights a b) :
    A.dual.DRWeights (-b) (-a) :=
  drWeights_iff.mpr fun p => (h.localRep p).dual

public theorem DRWeights.trivial (ι : Shape) :
    (triv ι).DRWeights 0 0 :=
  drWeights_iff.mpr fun p => MatRep.DRWeights.triv p ι

public theorem DRWeights.tate :
    Coeff.tate.DRWeights 1 1 :=
  drWeights_iff.mpr fun p => by rw [localRep_tate]; exact .tate ..

public theorem GoodAt.of_iso (h : A.GoodAt p) (e : A ≅ B) :
    B.GoodAt p :=
  good.mpr ⟨(ofLocalIso e p).2 h.isCris, (good.mp h).2.ofIso e⟩

public theorem GoodAt.sum (h : A.GoodAt p) (k : B.GoodAt p) :
    (A.sum B).GoodAt p :=
  good.mpr ⟨h.isCris.sum k.isCris, (good.mp h).2.sum (good.mp k).2⟩

public theorem GoodAt.tensor (h : A.GoodAt p) (k : B.GoodAt p) :
    (A.tensor B).GoodAt p :=
  good.mpr ⟨h.isCris.tensor k.isCris, (good.mp h).2.tensor (good.mp k).2⟩

public theorem GoodAt.dual (h : A.GoodAt p) :
    A.dual.GoodAt p :=
  good.mpr ⟨h.isCris.dual, (good.mp h).2.dual⟩

public theorem GoodAt.trivial (ι : Shape) (p : Nat.Primes) :
    (triv ι).GoodAt p :=
  good.mpr ⟨MatRep.IsCris.triv p ι, fun _ _ _ _ => rfl⟩

public theorem GoodAt.tate (p : Nat.Primes) :
    Coeff.tate.GoodAt p :=
  good.mpr ⟨(by rw [localRep_tate]; exact .tate ..), Away.tate p⟩

public theorem RamBounded.of_iso (h : A.RamBounded p) (e : A ≅ B) :
    B.RamBounded p :=
  ram.mpr ((ram.mp h).imp fun _ hh => hh.ofIso e)

public theorem RamBounded.sum (h : A.RamBounded p) (k : B.RamBounded p) :
    (A.sum B).RamBounded p :=
  ramBinary h k Away.sum

public theorem RamBounded.tensor (h : A.RamBounded p) (k : B.RamBounded p) :
    (A.tensor B).RamBounded p :=
  ramBinary h k Away.tensor

public theorem RamBounded.dual (h : A.RamBounded p) :
    A.dual.RamBounded p :=
  ram.mpr ((ram.mp h).imp fun _ hh => hh.dual)

public theorem RamBounded.trivial (ι : Shape) (p : Nat.Primes) :
    (triv ι).RamBounded p :=
  ramOfGood (GoodAt.trivial _ _)

public theorem RamBounded.tate (p : Nat.Primes) :
    Coeff.tate.RamBounded p :=
  ramOfGood (GoodAt.tate _)

end BSD.P4.Coeff.LocClosureImpl

end OAI.NumberTheory.BirchSwinnertonDyer
