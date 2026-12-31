module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Ice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.YardHoist
import OAI.NumberTheory.Langlands.BlochKato.TP.RadTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.SoundOps

/-!
# Hoisting the blank turn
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

def ice : Prism W.B := ⟨sharp W.B,sharp W.B⟩

theorem ice_halves : Halves W (ice W) :=
  ⟨sharp_sound W.excellent.radial, sharp_sound W.excellent.radial⟩

theorem ice_score : (ice W).score = sharp W.B :=
  (ice_halves W).left.toRegular.triangle_sharp W.excellent.radial.closed

variable [RadAPI]

theorem frozen (G : Type) [AddCommGroup G] (d : Costs K) {q : ℝ} (hq : 0 < q) :
    (sharp W.B).pulse G d q = ⊥ :=
  (ice_halves W).left.pulse_bot_of_high W.excellent.radial
    (sharp_cone W.excellent.radial.closed Band.high_pos hq d) G

theorem frozen_slot (G : Type) [AddCommGroup G] (d : Costs K) {q : ℝ} (hq : 0 < q) :
    (sharp W.B).slot W.E G d q = ⊥ := by
  rw [Shape.slot,frozen W _ _ hq]
  simp

variable [Code.Phases] {m M : ℕ}

theorem ice_bot (g : Turn V) (f : Fiber m M)
    (G : Type) [AddCommGroup G] (d : Costs K) {q : ℝ} (hq : 0 < q) (r) :
    ((stall W (ice W) g f).booth W.E G d q r).L = ⊥ := by
  change (sharp W.B).slot .. ⊔ (sharp W.B).slot .. = _
  rw [sup_idem,frozen_slot W _ _ hq]

variable {W} [NeZero m] [NeZero M] {g : Turn V} {d : Costs K}

theorem Yard.blank_hoist (yard : Yard W c μ)
    (unlit : Unlit g w d) (hit : Paint h m g.w) (f : Fiber m M) (v : Place ℚ) :
    Hoist W (ice W) g f d 0 v (fun _ => (Chart.little K).vol w d) where
  nonneg := fun _ => (Chart.little K).vol_nonneg w d
  doubles := by linarith [(Chart.little K).vol_nonneg w d]
  cast := by
    intro q r s hq _ hs le
    refine Eventually.of_forall fun t => ?_
    rw [smul_zero,add_zero]
    have x : h g.u = 0 := by rw [unlit.u,yard.height_zero]
    have y : h g.v = 0 := by rw [unlit.v,yard.height_zero]
    let D := d+r • tack K g.z v
    constructor
    · intro n _
      have bot : (ice W).slot (J n) D q = ⊥ := by
        change (sharp W.B).pulse .. ⊔ (sharp W.B).pulse .. = _
        rw [sup_idem, frozen W _ _ hq]
      rw [bot]
      obtain ⟨a,k⟩ := unlit.charge hit yard.height_zero v hs le (Real.log (Nat.card (J n)))
      have A := a.blank (yard.pulse (J n) g hit.pos D) (branchTip_injective f) x y k
      exact A


    · intro I hi
      have bot : (ice W).band I D q = ⊥ := by
        change (sharp W.B).cone .. ⊔ (sharp W.B).cone .. = _
        rw [sup_idem, sharp_cone W.excellent.radial.closed hi hq D]
      rw [bot]
      obtain ⟨a,k⟩ := unlit.charge hit yard.height_zero v hs le (I.mass 0)
      have A := a.blank (yard.ray hi g hit.pos D) (branchTip_injective f) x y k
      exact A


end OAI.NumberTheory.Langlands.BlochKato.TP.Y
