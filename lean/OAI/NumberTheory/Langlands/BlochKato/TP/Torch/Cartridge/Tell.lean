module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.TellBase
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Gap
public import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Dial transfer of level correlations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Topology

namespace Cartridge

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {C : Cartridge μ L} {u : Ultrafilter ℕ} {F E : GField}
variable {w : ℝ} {a : μ → ℝ} {c : ℝ} {d : Dial μ}

lemma ge_stack (C : Cartridge μ L) (d : Dial μ) (s : ℝ) (e : Dial μ) (t : ℝ) :
    (C.eval (d.stack s e t)).ge 0 = (C.eval d).ge s ⊓ (C.eval e).ge t := by
  simp [Dial.stack]

variable [Finite μ] [SceneAPI]
variable {e : Dial μ} {p : Pin}

namespace TellsFor

variable (H : C.TellsFor u F w a c) (hu : (u : Filter ℕ) ≤ atTop)
include H hu

lemma ge_rate (hp : p.Through F) (hw : Pin.width p = w) (hd : d.Over F) (t : ℝ) :
    rk ((C.eval d).ge t) = c * rate F (d.lit u F p a t) := by
  rw [H hd, Dial.rate_lit hu hp hd, hw]

lemma ge_gap (hp : p.Through F) (hw : Pin.width p = w)
    (hd : d.Over F) (he : e.Over F) (s t : ℝ) :
    gap ((C.eval d).ge s) ((C.eval e).ge t) =
      c * gapW F (d.lit u F p a s) (e.lit u F p a t) := by
  rw [gap, gapW, mul_sub, ← ge_stack, ← Dial.lit_stack,
    H.ge_rate hu hp hw hd, H.ge_rate hu hp hw (hd.stack he)]

lemma ge_dist (hp : p.Through F) (hw : Pin.width p = w)
    (hd : d.Over F) (he : e.Over F) (s t : ℝ) :
    rdist ((C.eval d).ge s) ((C.eval e).ge t) =
      c * distW F (d.lit u F p a s) (e.lit u F p a t) := by
  rw [rdist, distW, mul_add, H.ge_gap hu hp hw hd he, H.ge_gap hu hp hw he hd]

lemma ge_le (hp : p.Through F) (hw : Pin.width p = w)
    (hd : d.Over F) (he : e.Over F) {s t}
    (h : d.lit u F p a s ≤ e.lit u F p a t) :
    (C.eval d).ge s ≤ (C.eval e).ge t := by
  rw [← gap_eq_zero, H.ge_gap hu hp hw hd he, gapW_of_le F h, mul_zero]

end TellsFor

lemma Tells.ge_le (H : C.Tells u w a c) (hu : (u : Filter ℕ) ≤ atTop)
    (hw : Pin.width p = w) {s t}
    (h : ∀ᶠ F in atTop, d.lit u F p a s ≤ e.lit u F p a t) :
    (C.eval d).ge s ≤ (C.eval e).ge t := by
  obtain ⟨F,hF,hp,hd,he⟩ := (h.and (p.eventually_galois.and
    (d.eventually_over.and e.eventually_over))).exists
  exact TellsFor.ge_le (H.part F) hu hp hw hd he hF

end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
