module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Accord
import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Ready
import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Zoom
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Shine.ShineVertical

/-!
# Hoisting on a joint slot

Together pin p and seam e contribute width(p) times vertical marginal.
Reading at level q scales both widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {χ : Chime K d} {w : Widths}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable (R : Rates K) (W : World (Chart.little K) w χ.weight)

open Light Slot Filter
open scoped NNReal
variable {x y M : ℕ} {e : Profile K}

namespace Scene
variable {R W} (s : Scene R W) [NeZero M]
include s

theorem accord_hoist {g} (du : Duet w g) (hit : Paint χ.weight M g.w)
    {τ} (fair : Fair R e τ) {p : Pole K} (hp : 0 ≤ p)
    {D : Costs K} (D₀ : Decked g.x g.y D)
    (i j v : Place ℚ) :
    Hoist W (accord R W g.x g.y e p) g (Fiber.full M) D (breeze K g.x g.y i j) v
      (fun q => q * Pole.width p * (q * e.moment)) where
  nonneg := fun hq => mul_nonneg
    (mul_nonneg hq.le (width_nonneg (sky K) hp))
    (mul_nonneg hq.le (Shine.moment_nn e))
  doubles := le_of_eq (by ring)
  cast := by
    intro q r l hq _ hl le
    let b := (sky K).width (q • p)
    let ρ := (Slot.Rate.mixed R χ e g.u g.v τ).scale q
    have rr : Slot.Ready R.catalog (R.mix χ) χ.weight (q.toNNReal • e) g.u g.v ρ := by
      have h := ready_mixed s.triangular s.sound fair.2 fair.1 g.u g.v
      simpa [hq.le] using h.scale s.triangular q.toNNReal (by positivity)
    have eq : (sky K).width (q • p) = q * Pole.width p := map_smul ..
    have he : R.catalog.Good e := fair.1.gentle

    filter_upwards [du.charge hit D₀ i j v ρ.τ b hl le] with t ht
    intro d
    have bill (f : ℝ) :
        (g.rim (sky K) w χ.weight f d).f * ((sky K).width (q • p) * ρ.ν) =
        q * Pole.width p * (q * e.moment) * f := by
      have k : (g.rim (sky K) w χ.weight f d).f = f := (ht f).2
      rw [k,eq,mul_comm]
      rfl
    constructor
    · intro n _
      have slot : (accord R W g.x g.y e p).slot (J n) d q =
          W.B.pulse (J n) (d - poi g.x (q • p)) ⊔
          R.catalog.seam (W.B.pulse (J n)) g.x g.y (q.toNNReal • e) d := by
        change (Shape.unary ..).pulse .. ⊔ (notchSeam ..).pulse .. = _
        rw [notchSeam,s.gallery.pulse _ _ he,Shape.unary_pulse _
          W.excellent.radial.closed (poi_nonneg.mpr hp),posPart_of_nonneg hq.le,map_smul]
      rw [slot]
      obtain ⟨a,k⟩ := ht (Real.log (Nat.card (J n)))
      have h := Permit.joint (width := (sky K).width) (p := q • p) (ρ := ρ) (e := q.toNNReal • e)
        a (s.slot.pulse (J n) g hit.pos d)
        (branchTip_injective (.full M)) rr (smul_nonneg hq.le hp) (bill _)
      exact h

    · intro I hi
      have band : (accord R W g.x g.y e p).band I d q =
          W.B.ray I (d - poi g.x (q • p)) ⊔
          R.catalog.seam (W.B.ray I) g.x g.y (q.toNNReal • e) d := by
        change (Shape.unary ..).cone .. ⊔ (notchSeam ..).cone .. = _
        rw [notchSeam,s.gallery.cone _ _ he,Shape.unary_cone
          W.excellent.radial.closed (poi_nonneg.mpr hp),posPart_of_nonneg hq.le,map_smul]
      rw [band]
      obtain ⟨a,k⟩ := ht (I.mass 0)
      have h := Permit.joint (width := (sky K).width) (p := q • p) (ρ := ρ) (e := q.toNNReal • e)
        a (s.slot.ray hi g hit.pos d)
        (branchTip_injective (.full M)) rr (smul_nonneg hq.le hp) (bill _)
      exact h

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
