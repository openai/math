module

public import OAI.NumberTheory.Langlands.Wires.Size
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Linarith

/-! Mark error just from two width ranks. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence


open scoped Ac

variable {N C : Ac.{0}} [Abel C] [Depths C] [Measured C] (W : Wires N C)
  {X Y Z : N}

def Marked (t e : ℝ) (f : W.Mat X Y) : Prop :=
  (W.coeff f t).range = Depths.D e _

def flaw (t e : ℝ) (f : W.Mat X Y) : ℝ :=
  (len C).sbDist (W.coeff f t).range (Depths.D e _)

variable {W} {t e : ℝ}

theorem flaw_eq (h : e ≤ t) (f : W.Mat X Y) :
    flaw W t e f =
      (max t 0 * W.rank Y - max e 0 * W.rank Y) + 2 * W.crk e f - W.crk t f := by
  have a := (len C).rk_seq_add (W.coeff f t) (W.down h Y)
  rw [W.coeff_down, (len C).rk_epic_seq (W.down_epic h _)] at a
  have b := (len C).ker_add_rk (W.down h Y)
  rw [(len C).rk_epic (W.down_epic h _), W.len_eval, W.len_eval] at b
  have c := (len C).modular (W.coeff f t).range (W.down h Y).ker
  rw [flaw, Length.sbDist, ← W.down_ker h, Wires.crk, Wires.crk]
  unfold Length.rk at *
  linarith

theorem Marked.zero {f : W.Mat X Y} (hf : Marked W t e f) :
    flaw W t e f = 0 := by
  unfold Marked at hf
  simp [flaw, hf, Length.sbDist]

theorem coeff_iso (t : ℝ) {f : W.Mat X Y} (h : f.IsIso) : (W.coeff f t).IsIso := by
  obtain ⟨g, a, b⟩ := h
  exact ⟨W.coeff g t, by rw [← W.coeff_seq, a, W.coeff_aid],
    by rw [← W.coeff_seq, b, W.coeff_aid]⟩

theorem Marked.pre {f : W.Mat X Y} (h : Marked W t e f)
    {a : W.Mat Z X} (u : a.IsIso) : Marked W t e (a ≫ₐ f) := by
  rwa [Marked, W.coeff_seq, (coeff_iso _ u).epic.range_seq]

theorem Marked.post {f : W.Mat X Y} (h : Marked W t e f)
    {a : W.Mat Y Z} (u : a.IsIso) : Marked W t e (f ≫ₐ a) := by
  rw [Marked, W.coeff_seq, Mor.range_seq, h, Depths.push_D _ (coeff_iso _ u).epic]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
