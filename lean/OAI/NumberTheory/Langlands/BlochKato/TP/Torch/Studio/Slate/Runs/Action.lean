module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Cut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Run
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Cal.Map

/-!
# Matrix action under identification

The decoder intertwines a Plays pipe and the matrix arrow. Thus image
and kernel transport to the tape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Slate

variable (R S : Slate g μ) (F : GField) (V W : (frame g).Width)

variable {R S F V W} {A : Mat F S.m R.m} {p : Film μ}

namespace Runs

variable (h : R.Runs S V W A p)
include h

lemma load_square {i : Pool} (x : Run i (vec F R.m V)) :
    sing g (alter p.fn (alter (R.load F V) x)) =
      sing g (alter (S.load F W) (alter (operate V W (matrix A)) x)) := by
  have hf := h.bd.fits (add_sub_cancel V.w W.w).le
  refine Eq.trans ?_ (S.sung_loadSheet (hf (Controlled.write x)) (fun _ _ => rfl))
  exact sing_congr (h.play.sheet.mono fun _ hn _ => hn _)

variable [BookAPI]

lemma line :
    (R.tapeChart F V).line (S.tapeChart F W) (p.tune g h.sends) =
    First.row W V A := by
  refine Chart.line_rep (R.tapeChart F V) (S.tapeChart F W) (φ := step V W (matrix A))
    (f := operate V W (matrix A)) (fun _ => rfl) (fun i x => ?_)
  exact out_mono i (h.load_square x)

variable {Λ : PlaceTower} (M : Machine (frame g) Λ)

lemma gate :
    lead M (R.tapeChart F V) (S.tapeChart F W) (p.tune g h.sends) =
    M.gen.map (First.row W V A) :=
  congrArg _ h.line

lemma pull {X : Word μ U.ultra} (hx : Legal X) (e : X ≤ R.pad F V) :
    (M.gen.map (First.row W V A)).pull (ofDual (R.cut F V M X)) =
    ofDual (S.cut F W M (p.im X)) := by
  rw [← h.gate M]
  exact (calibrated M).fill_im _ _ _ _ (R.tuned hx) e

lemma ker :
    (M.gen.map (First.row W V A)).ker =
    ofDual (S.cut F W M (p.im (R.pad F V))) := by
  rw [← h.gate M]
  exact (calibrated M).ker _ _ _ _ (R.tuned_pad F V)

lemma range :
    (M.gen.map (First.row W V A)).range =
    ofDual (R.cut F V M (p.null (R.pad F V))) := by
  rw [← h.gate M]
  exact (calibrated M).range _ _ _ _ (R.tuned_pad F V)

end Runs

end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
