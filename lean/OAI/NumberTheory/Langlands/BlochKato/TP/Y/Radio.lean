module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Reef
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Brook
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Crystal
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.SoundOps

/-!
# Hoisting the unary turn
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal
open Shape

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

def radio (x : ℕ) (v : Place ℚ) (b : ℝ) : Prism W.B :=
  ⟨horn W x v b, sharp W.B⟩

variable {x : ℕ} {v : Place ℚ} {b : ℝ}

theorem radio_halves (hb : 0 ≤ b) : Halves W (radio W x v b) :=
  ⟨unary_sound W.excellent.radial (smul_nonneg hb (tack_nonneg ..)),
    sharp_sound W.excellent.radial⟩

theorem radio_score (hb : 0 ≤ b) : (radio W x v b).score = horn W x v b :=
  (radio_halves W hb).left.toRegular.triangle_sharp W.excellent.radial.closed

variable [Code.Phases] [RadAPI] {m M : ℕ}

theorem radio_base (hb : 0 ≤ b) {q} (hq : 0 < q)
    (g : Turn V) (f : Fiber m M) (d s) :
    ((stall W (radio W x v b) g f).booth W.E (J M) d q s).L =
      W.B.slot W.E _ (d - (q*b) • tack K x v) := by
  change (horn W x v b).slot .. ⊔ (sharp W.B).slot .. = _
  rw [frozen_slot W _ _ hq, sup_bot_eq, horn_slot W hb hq.le]

variable {W} [NeZero m] [NeZero M]

theorem Yard.radio_hoist (yard : Yard W c μ) {g : Turn V} (sg : SingleTurn w g)
    (hit : Paint h m g.w) (hb : 0 ≤ b) (f : Fiber m M) (v j : Place ℚ) :
    Hoist W (radio W g.x v b) g f 0 (wing K g.x v) j (fun q => q*b) where
  nonneg hq := mul_nonneg hq.le hb
  doubles := by linarith
  cast := by
    intro q r s hq _ hs le
    let p := badge K v (q*b)
    have hp := badge_nonneg K v (mul_nonneg hq.le hb)
    have ep : (Chart.little K).width p = q*b := width_badge ..
    have y : h g.v = 0 := by rw [sg.v, yard.height_zero]
    filter_upwards [sg.charge (K := K) hit yard.height_zero v j ((Chart.little K).width p) hs le]
      with t ht
    intro D
    constructor
    · intro n _
      have base : (radio W g.x v b).slot (J n) D q = W.B.pulse (J n) (D - poi g.x p) := by
        change (horn W g.x v b).pulse .. ⊔ (sharp W.B).pulse .. = _
        rw [frozen W _ _ hq, sup_bot_eq, horn_pulse W hb hq.le, poi_badge]
      rw [base]
      obtain ⟨a,k⟩ := ht (Real.log (Nat.card (J n)))
      exact a.unary (yard.pulse (J n) g hit.pos D) (branchTip_injective f) y hp
        (k.trans (by rw [ep]))

    · intro I hi
      have base : (radio W g.x v b).band I D q = W.B.ray I (D - poi g.x p) := by
        change (horn W g.x v b).cone .. ⊔ (sharp W.B).cone .. = _
        rw [sharp_cone W.excellent.radial.closed hi hq D, sup_bot_eq, horn_band W hb hq.le, poi_badge]
      rw [base]
      obtain ⟨a,k⟩ := ht (I.mass 0)
      exact a.unary (yard.ray hi g hit.pos D) (branchTip_injective f) y hp
        (k.trans (by rw [ep]))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
