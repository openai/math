module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Room
public import OAI.NumberTheory.Langlands.TransverseStable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
public import OAI.NumberTheory.Langlands.Transverse.Balance

import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.Transverse.Echo.StairConclusion
import OAI.NumberTheory.Langlands.TransverseWeight

/-!
# Portable: compression of neutral wires

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability


open Transverse
open scoped Ac
variable {R : Arith} [Full R]


structure Stocks (R : Arith) [Full R] : Prop where
  countable : CountableInterFilter (batteryFilter (len R.N))
  compress : R.nGenT.Compresses (len R.N)

theorem stocks [NeutralEchoAPI] [ApproxAPI] [Trimmed R] [DiagRet R]
    (hs : Sizes R) : Stocks R := by
  have := NeutralEchoAPI.of_ret R
  obtain ⟨e⟩ := NeutralEchoAPI.echo R
  have hw := weighting_len R.N
  constructor
  · apply batteryFilter.countable hw.unit hw.mul
    intro A hA
    obtain ⟨B,hB,i⟩ := e.tails hw A hA
    refine ⟨B 0,hB _,fun n => ?_⟩
    have p : FitsIn (B n) (B 0) := by
      induction n with
      | zero => exact .refl _
      | succ n ih =>
        apply FitsIn.trans _ ih
        exact ⟨A n, ⟨(tBraid ..).trans (i n).some.symm⟩⟩
    exact FitsIn.trans ⟨B (n+1), ⟨(i n).some.symm⟩⟩ p
  · exact (e.strong hw (fun t ht => by
      obtain ⟨X,h,k⟩ := hs t ht
      exact ⟨h.inN,k⟩)).universal.compresses (fun _ => rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
