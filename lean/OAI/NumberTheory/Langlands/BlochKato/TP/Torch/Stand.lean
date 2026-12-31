module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Back
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Leg
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Pile
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Taylor.Taylor

/-!
# Scene sites stand on Deck's Taylor rows
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open LinearAlgebra.Langlands

open Filter OrderDual ArithmeticIntersections Toric Toric.Axis Toric.Deck

variable {μ : Type} [Finite μ] {g : ℕ} {e : μ ≃ Fin g} {a : Vec g} {F : GField}

private lemma taylor (i : μ) (p : Apple) (hp : p.Over F) (s : ℝ) :
    TayKernel e (Rmat F (flag (e i) p) a (notch a (e i) s)) i p.value s := by
  refine ⟨fun n => deg n s + 1, by simpa using len_limit s, Eventually.of_forall fun n v => ?_⟩
  refine (Taylor.kernel hp e i s v (slotPoly e v) ?_ ?_).trans ?_
  · intro m hm
    obtain ⟨z, rfl⟩ := scroll_support hm
    exact ⟨z, fun _ => rfl⟩
  · intro m z hz
    rw [show m = slotIx e a n z from Finsupp.ext hz]
    exact scroll_coeff (slotIx_inj ..) ..
  · cases p.value <;> rfl

private lemma card {y : Vec g} (hy : Deck.Depth a y) :
    ∀ᶠ n in U.f, Nat.card (Slot y n) ≤ Nat.card (Slot a n) := by
  filter_upwards [eventually_all.mpr fun i => deg_le (hy.pos i).le (hy.le i)] with n hn
  simp only [Slot, BinaryJet.I, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fin]
  exact Finset.prod_le_prod (fun i _ => Nat.add_le_add_right (hn i) 1)

variable {T : PlaceTower} {M : Press g T} {W : Width g}

lemma Display.leg [SceneAPI] (D : Display M e F a W) (ha : Pos a) {i : μ} {x}
    (h : (Dial.site i x).Ready F) :
    Leg (e i) (.mk x) (D.reel.emit (.site i x)) where
  pos := ha
  over := h.2
  low {t} l := by
    rw [Cartridge.gt_emit]
    change (D.reel.eval _).ge (-t) = ⊥
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [D.tells h.over, Dial.pile_high UFrame.omega_le_atTop
      (show a (e i) < -t by linarith), mul_zero, rk_bot]
  high {t} u := by
    rw [Cartridge.gt_emit]
    change (D.reel.eval _).ge (-t) = ⊤
    apply eq_of_le_of_rk_ge le_top
    have k := D.tells (d := .const 0) trivial 0
    rw [Dial.pile_const UFrame.omega_le_atTop, ite_eq_left le_rfl, Cartridge.eval,
      Score.ge_constant, ite_eq_left le_rfl] at k
    rw [D.tells h.over, k, Dial.pile_low UFrame.omega_le_atTop (show -t ≤ 0 by linarith)]
  rows {t} l u Z hi := by
    rw [Cartridge.gt_emit, Mor.push_top]
    have d : Deck.Depth a (notch a (e i) (-t)) :=
      ⟨notch_pos ha (by linarith), notch_le (by linarith)⟩
    exact D.site Z (card d) _ (Leg.tall (flag_over h.2) d hi).2 h.over
      (taylor _ _ h.2 _)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
