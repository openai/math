module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Price
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
public import OAI.NumberTheory.Langlands.FPi

/-!
# Thermal rates of SR registers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

theorem cards_entries (n : ℕ) : (Fintype.card (Entries n) : ℝ) = (n:ℝ)^2 := by
  simp [sq]

lemma rate_fpi_const (G : Geo finiteKit) (ι : Type) [Fintype ι] (A : ALab finiteKit) :
    G.rate (ALab.fpi (fun _ : ι => A)).lab = G.rate A.lab * Fintype.card ι := by
  simpa [mul_comm] using Tone.rate_parts G (Lab.Parts.fpi fun _ : ι => A.lab)

namespace Screen

/-- Arbitrary letter array. -/
abbrev wire (T : Screen B S) (i : T.I) (ι : Type) [Finite ι] : ALab finiteKit :=
  .ofFinite (ι → T.Letter i)

/-- Arbitrary block array. -/
abbrev stack (T : Screen B S) (i : T.I) (ι : Type) [Finite ι] : ALab finiteKit :=
  .ofFinite (ι → T.Block i)

abbrev tile (T : Screen B S) (i : T.I) := block B (T.k i)

abbrev inkRate (T : Screen B S) (i : T.I) (A : ALab finiteKit) : ℝ :=
  (T.E i).X.rate A.lab

namespace Running

variable (h : T.Running) (i : T.I)
include h

theorem rate_wire (ι : Type) [Fintype ι] :
    T.inkRate i (T.wire i ι) = speed n * Fintype.card ι := by
  rw [← h.rate i]
  exact rate_fpi_const _ _ (.ofFinite (T.Letter i))

theorem rate_block : T.inkRate i (T.tile i) = 1 := by
  change T.inkRate i (T.wire i (Entries n)) = _
  rw [h.rate_wire, cards_entries, speed, div_mul_cancel₀]
  have := T.cast.n_pos
  positivity

theorem rate_stack (ι : Type) [Fintype ι] :
    T.inkRate i (T.stack i ι) = Fintype.card ι := by
  rw [← one_mul (Fintype.card ι : ℝ), ← h.rate_block i]
  exact rate_fpi_const (T.E i).X ι (T.tile i)

theorem rate_house : T.inkRate i (T.Y i) = mass n m := by
  change T.inkRate i (T.wire i (_ × _)) = _
  rw [h.rate_wire]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    speed, mass]
  have := T.cast.n_pos
  field_simp
  ring

theorem rate_reg : T.inkRate i (T.reg i a) = T.size a := by
  rw [size, ← h.rate_wire i, ← h.rate_house i]
  exact rate_prod (T.E i).X (T.Y i).lab (T.wire i a.ι).lab

end Running
end Screen
end OAI.NumberTheory.Langlands.BlochKato.SR
