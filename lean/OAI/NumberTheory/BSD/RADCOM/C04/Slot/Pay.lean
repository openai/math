module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Window
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum

/-!
# Crossing payment

Evaluate a fixed cut X of the tape on an arbitrary small/thin box.
Loss bounded by cut cost there, plus fixed cost of X.
At a prime crossing some old box on which X vanishes,
this pays duration times image rank.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table.WeakRF
open Arr Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} (h : F.WeakRF P)
  {w : ℝ} {X : W.G.Cut} (hx : W.Reg (F.T w) X)
include h hx

theorem pay_cross {B A : Box} (le : X ≤ F.evalKer B w)
    {p : Nat.Primes} (hp : p ∈ P) {d} (hd : 0 ≤ d) (c : Box.Cross p d B A) :
    d * len ((W.η.arr (F.eval A w)).map X) ≤
      (W.place p).totalCutDefect (F.eval A w) X ⊥ := by
  have zero : (W.η.arr (F.eval B w)).map X = ⊥ :=
    (Arr.map_eq_bot_iff (by wt)).mpr le
  have vanish := (hx.dom (W.place p)).map_spec hd ((h.bundle_S B w).reg_bot.dom _)
    (h.valid.eval B w) zero.le
  rw [(W.place p).spec_bot hd (h.bundle_S B w), le_bot_iff] at vanish
  refine le_trans ?_ ((W.place p).cutDefect_le_total (h.valid.eval A w) hx
    (h.bundle_S A w).reg_bot hd)
  rwₒ [(W.place p).cutDefect_eq d (h.valid.eval A w), W.place_weight, one_mul,
    ← (h.isCross hp hd c).eval, map_comp, vanish, Arr.map_bot,
    (W.place p).spec_bot hd (h.bundle_S A w), gap_eq]
  simp [Charge.gap]

theorem eval_cutLoss_le (A : Box) :
    W.cutLoss (F.eval A w) X ⊥ ≤
      - W.deg (F.T w) X + W.deg (F.S A w) ((W.η.arr (F.eval A w)).map X) := by
  rw [W.cutLoss_eq (h.valid.eval A w), sup_bot_eq, comap_bot, (h.bundle_S A w).deg_bot]
  have k := (h.neutral_T w).le (hx.inf (h.reg_evalKer A w))
  unfold evalKer at k
  linarith

omit hx in
theorem thin_cut (hw : 0 < w) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, ∀ A : Box, A.h < h₀ →
      ∀ Y, W.Reg (F.S A w) Y →
      W.deg (F.S A w) Y ≤ A.nuLo * (w * len Y + C * A.mass * (A.ell + A.allowance)) := by
  obtain ⟨p,hp⟩ := P.exists_mem
  obtain ⟨K,hK,b⟩ := h.bound_pos
  have lp := logPrime_pos p
  have nn := F.ρ_nonneg
  let M := max w (logPrime p + K)
  have wM : w ≤ M := le_max_left ..
  have lM : logPrime p + K ≤ M := le_max_right ..
  refine ⟨w / logPrime p, by positivity, 2 * F.ρ * M, fun A ha Y y ↦ ?_⟩
  have hy : len Y ≤ F.ρ * A.mass := by
    rw [← h.rank_S A w]; exact len_mono y.le
  have yn := Y.len_nonneg
  have an := A.allowance_nonneg
  have e : A.h * logPrime p + K * A.allowance ≤ A.allowance * M := calc
    _ ≤ A.allowance * logPrime p + K * A.allowance := by
      gcongr; exact A.h_le_allowance
    _ = A.allowance * (logPrime p + K) := by ring
    _ ≤ _ := by gcongr
  apply (h.deg_cut_le_period hp ((lt_div_iff₀ lp).mp ha).le y).trans
  calc
    _ ≤ F.ρ * (2 * A.nuLo * A.mass) * (A.allowance * M) +
        w * (A.nuLo * (1 + 2*A.ell)) * len Y := by
      apply add_le_add
      · apply (b ..).trans
        gcongr
        exact A.vol_le_two_mul
      · gcongr
        exact A.band.nuHi_lt.le
    _ = A.nuLo * (w * len Y + 2 * A.ell * w * len Y +
        2 * F.ρ * A.mass * A.allowance * M) := by ring
    _ ≤ A.nuLo * (w * len Y + 2 * A.ell * M * (F.ρ * A.mass) +
        2 * F.ρ * A.mass * A.allowance * M) := by gcongr
    _ = _ := by ring

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table.WeakRF
