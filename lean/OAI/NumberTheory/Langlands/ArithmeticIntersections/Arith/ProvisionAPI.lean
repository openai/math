module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI
public import OAI.NumberTheory.Langlands.SeedBounded
public import OAI.NumberTheory.Langlands.CouplingAttainment
public import OAI.NumberTheory.Langlands.Law.PointPort
import OAI.NumberTheory.Langlands.SeedTransport

/-!
# Provisions for law realization and lifting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

class ProvisionAPI : Prop where
  supply : ∃ B, ∀ (R : Arith) [Rich R], SeedBounded R.N B

open Law

section
variable (R : Arith) [Rich R]

theorem Rich.hasSeed [ProvisionAPI] : HasSeed R.N := by
  obtain ⟨B,h⟩ := ProvisionAPI.supply
  exact ⟨B,(h R).seedAt⟩

theorem Rich.hasSeedRat [ProvisionAPI] : HasSeed R.RatCat :=
  (Rich.hasSeed R).transport nRat_scales zero_lt_one

theorem Rich.allLengthsRat : AllLengths R.RatCat where
  exists_len t h := by
    obtain ⟨X,hX⟩ := AllLengths.exists_len (C := R.N) t h
    exact ⟨R.nRat X,hX⟩

theorem Rich.batteryRich [PowerAPI] : BatteryRich R.N := by
  have h := Rich.compresses R (j := TFun.id _) (fun _ => rfl)
  have c := (TFun.id R.N).covered
  have := h.neBot
  exact {
    match_iso X Y e := ((batteryFilter.mass _).and (h.iso (c X) (c Y) e)).exists
    split {_ Y} _ hf := ((batteryFilter.mass _).and (h.mono (c Y) hf)).exists
    sequences := Rich.tails R
  }

end

variable [PowerAPI]

private theorem splitsAfter (R : Arith) [Rich R] {K : Ac.{0}}
    [Abel K] [Tensor K] [Measured K] [TensorMeasured K]
    (j : TFun R.N K) (hm : ∀ X, len K (j X) = len _ X)
    (hd : j.toAF.SubquotDense) : SplitsAfter K := by
  have h := Rich.compresses R hm
  have := h.neBot
  intro X Y f hf
  obtain ⟨W,hW,s,hs⟩ := ((batteryFilter.mass _).and (h.mono (hd Y) hf)).exists
  refine ⟨j W, (hm W).trans hW, (tBraid ..).hom ≫ₐ s ≫ₐ (tBraid ..).inv, ?_⟩
  rw [← Mor.seq_assoc,tBraid_nat,Mor.seq_assoc,← Mor.seq_assoc _ s,hs]
  simp

theorem Rich.splitsAfter (R : Arith) [Rich R] : SplitsAfter R.N :=
  Arith.splitsAfter R (.id _) (fun _ => rfl) ((TFun.id _).covered)

theorem Ready.splitsAfterRat (R : Arith) [Ready R] : SplitsAfter R.RatCat :=
  Arith.splitsAfter R R.nRat (fun _ => rfl) Basy.rat

theorem Ready.ampRat (R : Arith) [Ready R] (X : R.RatCat) :
    ∃ (n m : R.N) (_ : IsoA (X ⊗ₒ R.nRat n) (R.nRat m)),
      len _ n = 1 ∧ len _ m = len _ X := by
  have h := Rich.compresses_nRat R
  have := h.neBot
  obtain ⟨n,hn,m,⟨e⟩⟩ := ((batteryFilter.mass _).and (h.iso_some (Basy.rat X))).exists
  refine ⟨n,m,e,hn,?_⟩
  exact ((len _).iso e).symm.trans (by rw [len_tObj,h.mass,hn,mul_one])

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
