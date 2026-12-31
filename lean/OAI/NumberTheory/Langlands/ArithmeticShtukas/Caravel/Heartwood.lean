module

public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Peep
import OAI.NumberTheory.Langlands.Wires.Running.RunMap
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Marks in any bank, for filling holes -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open Confluence
open scoped Ac

theorem heartwood (D : Cloud) (X : D.N) (t e : ℝ) {r} (h : D.S.Bank r) :
    ∃ f : D.W.Mat X X, Marked D.W t e f ∧ D.R.stored.Supports r f := by
  obtain ⟨f, p⟩ := D.W.exists_period X e
  obtain ⟨m, hm⟩ := h
  refine ⟨D.R.stored.move m f, ?_, (D.R.stored.supports_move m f).mono hm⟩
  have delay : D.W.Delay (D.R.stored.move m f) e := by
    have h : D.W.coeff f e = 0 := p.delay
    rw [Wires.Delay, D.R.coeff_move, h]
    apply Stored.move_zero
  unfold Marked
  by_contra ne
  have lt := ((len_faithful D.C).sb_strictMono _) ((delay.range_le t).lt_of_ne ne)
  rw [D.R.coeff_move, ← p.range] at lt
  exact lt.ne (D.R.rk_move m (D.W.coeff f t))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
