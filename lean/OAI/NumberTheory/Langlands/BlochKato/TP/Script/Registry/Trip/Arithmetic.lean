module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Trip
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Check
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Fold
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Setup.Binomial

/-! # Arithmetic stencils for the registry -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
open Spike ED Poles ArithmeticGeometry.Langlands.Script Compiler
open scoped Scalar

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  {n : ℕ}

variable {C : Ac.{0}} [Abel C] [Scalar C] [Division] [TorsionData]
  [AddCommGroup V] {b : Board C (Fin n) P V} {D : Desk b}
  {s : Setup P V} {m : Motor D s.h n}

theorem Trip.arithmetic {N} {hN : 0 < N} {r} (tr : Trip s m (Ruler.stage hN) r) :
    (s.plan n).Arithmetic D.limitBox r (fee s.h n) (s.eqnAt n) N 2 where
  fits t _ := (tr.ticket t).hem.fits
  narrow t _ := (tr.ticket t).narrow
  scalar _ _ _ _ _ _ := (tr.ticket _).thin trivial
  check q hq := by
    obtain ⟨hq, hl⟩ := (s.mem_eqnAt ..).mp hq
    cases hq with
    | driver h =>
      exact .inl ⟨fun t ht => t.y_cab (driver_cab h t ht), tr.driver h hl⟩
    | champ hc h =>
      exact .inl ⟨champ_y h, tr.champ hc h hl⟩
    | marker i j t =>
      have hh := hl (.marker i j t) (by simp [Spec.Word.vars_diff])
      have : i < n ∧ j < n := max_le_iff.mp hh
      exact .inr (.inl ⟨⟨i,this.1⟩, ⟨j,this.2⟩, t, rfl⟩)
    | binomial h =>
      obtain ⟨hi, he⟩ := s.bin_guard h hl
      exact .inr (.inr ⟨⟨_,hi⟩, he⟩)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
