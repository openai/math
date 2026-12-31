module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bulb
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mirror

/-!
# Spectating the illuminated pixels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open Press DG.Brand
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} (W : Stock K S)
  (e : Stock.Tandem S) {V X Y Z : K}
set_option backward.isDefEq.lazyProjDelta false

open Probe Filter LatticeModifications
variable [Db.Law] [W.Sound] {σ : Type} {d : σ → ℕ}

abbrev light (d : σ → ℕ) (V) := (beacon W e V).post (shape ℚ d)

variable {W}

lemma Candle.blaze {q : Line ℚ d → K} {k : ∀ {t s}, (t ⟶ s) → Mor (q t) (q s)}
    {L : Line ℚ d → Prop} {D : (cat ℚ d (Db W.C)).Obj}
    {p : Line ℚ d → Brand (Db W.C).Obj}
    (h : Candle W q k L X D p) (V) :
    Candle W q k L (V ⊗ₒ X) ((light W e d V).ob D)
      (fun t => bulb W e V X (q t) (p t)) where
  high := h.high
  fits ht := (neutral_fits W _).trans (lumen_fits e V (h.fits ht))
  tick f ht hs := by
    change Across _ _ _ (Galley.belt ((beacon W e V).comp D) f)
    erw [Galley.Mirror.post_line (beacon W e V) D f]
    exact bulb_tick W e V (h.tick f ht hs)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
