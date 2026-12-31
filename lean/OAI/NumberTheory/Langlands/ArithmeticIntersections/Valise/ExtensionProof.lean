module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Link.Lattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Degree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Link.Push
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.Link.Window

/-!
# The loop through a diagonal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

theorem api [LimitsAPI] [DiagonalAPI] [LimitSpecAPI] [GoodModelAPI] : API where
  loop {R Λ} h := by
    obtain ⟨S, L, n, l, m, δ, b, full, trimmed, _⟩ := h.exists_loop UFrame.omega
    have := h.full
    have seq := UFrame.omega_le_atTop
    exact ⟨{
      ι := Return m
      F := b.l
      ne := b.neBot
      big := b.inter
      link := Link δ b
      load := load δ b seq
      const := link_const δ b
      sup := Link.sup
      inf := Link.inf
      push := fun f h => h.push f
      tensor := Link.tensor
      gap_eq := fun x y => x.gap_eq y seq
      degree := fun x => x.degree seq
      window := Link.window h.large.cof_gt
    }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise
