module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Accord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Slipstream
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Scene.PreludeChord

/-!
# Joint stability, ripeness and passive estimates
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
variable {R W} (s : Scene R W) [NeZero M] {D : Costs K} {p : Pole K}
  {τ : ℝ} {i : Place ℚ}
include s

theorem stable (xy : x ≠ y) (rate : R.Rated e τ) (slip : Slip p i)
    (wide : OpenXY w x y τ (D-poi x p)) {t : ℝ} (ht : 0 ≤ t) :
    queue W M D ⊓ joint R W M x y e p (D+t • breeze K x y i i) = joint R W M x y e p D := by
  rw [breeze_eq]
  obtain ⟨sep,miss⟩ := slip.self ht
  exact ((s.flick_marks (M := M) xy).stable rate sep miss (d := D) wide).1

private theorem stays {g} (rate : R.Rated e τ) (slip : Slip p i)
    (D : Costs K) {q : ℝ} (hq : 0 < q) :
    (concourse R W g M e p).Stays W.E (J M) D (breeze K g.x g.y i i) q := by
  let a := breeze K g.x g.y i i
  let r := (q.toNNReal:ℝ) * τ
  filter_upwards [breeze_open (w := w) (τ := r) g.xy (D-poi g.x (q • p)) i i] with t wide
  filter_upwards [eventually_ge_atTop t] with u ge
  rw [Port.row, Port.row,s.accord_base rate.gentle slip.nonneg _ hq.le,
    s.accord_base rate.gentle slip.nonneg _ hq.le,
    pry (t := t) (u := u) a, ← add_assoc,breeze_eq (D := D+t • a)]

  obtain ⟨sep,miss⟩ := slip.scaled hq.le (sub_nonneg.mpr ge)
  rw [sub_add_eq_add_sub] at wide
  exact ((s.flick_marks (M := M) g.xy).stable (rate.smul q.toNNReal) sep miss
    (d := D+t • a) wide).1.le

variable [RadAPI]

theorem ripe {g} (du : Duet w g) (hit : Paint χ.weight M g.w)
    (fair : Fair R e τ) (slip : Slip p i) (D₀ : Decked g.x g.y D) :
    Ripe ((concourse R W g M e p).row W.E (J M) D (breeze K g.x g.y i i) 1) :=
  s.yard.ripe (s.accord_halves fair.1.gentle slip.nonneg) hit (breeze_nn ..)
    (s.accord_hoist du hit fair slip.nonneg D₀ i i i) zero_lt_one
    (s.stays fair.1 slip D zero_lt_one)

variable [ActorLaws] [W.B.Scalar]

theorem opens {g} (du : Duet w g) (hit : Paint χ.weight M g.w)
    (fair : Fair R e τ) (slip : Slip p i) (v) :
    Rolling W (accord R W g.x g.y e p) g (Fiber.full M)
      0 (breeze K g.x g.y i i) v (Pole.width p * e.moment) := by
  have sail1 : tack K g.x i ≤ breeze K g.x g.y i i :=
    le_add_of_nonneg_right (tack_nonneg ..)
  have sail2 : tack K g.y i ≤ breeze K g.x g.y i i :=
    le_add_of_nonneg_left (tack_nonneg ..)
  simpa only [one_mul] using s.yard.opens (s.accord_halves fair.1.gentle slip.nonneg)
    hit (breeze_nn ..) (mark_sailed W _ _ i sail1) (mark_sailed W _ _ i sail2)
    (s.accord_hoist du hit fair slip.nonneg Decked.zero i i v)
    (fun _ hq => s.stays fair.1 slip _ hq)

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
