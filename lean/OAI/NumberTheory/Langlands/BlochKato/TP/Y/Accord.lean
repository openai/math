module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Backdrop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Duet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.YardHoist
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.SoundOps

/-!
# Prism for the pin-seam slot

Bases in seam geometry represented by a film. Here identify with the
wire and slot shapes from the prism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {χ : Chime K d} {w : Widths}
variable [Division] [TorsionData]
variable (R : Rates K) (W : World (Chart.little K) w χ.weight)

open Light Slot Filter
open scoped NNReal
variable {x y M : ℕ} {e : Profile K}

abbrev queue (M : ℕ) := W.B.slot W.E (J M)

def flick (M x y : ℕ) :=
  Light.pad R (Aspect.standard (Chart.little K) w (Real.log (Nat.card (J M))))
    (queue W M) x y

abbrev lineout (M x y : ℕ) (e : Profile K) := (flick R W M x y).z e

abbrev joint (M x y : ℕ) (e : Profile K) := (flick R W M x y).marked e

abbrev notchSeam (x y : ℕ) (e : Profile K) :=
  R.catalog.seamShape W.B x y e

def accord (x y : ℕ) (e : Profile K) (p : Pole K) : Prism W.B :=
  ⟨Shape.unary W.B (poi x p), notchSeam R W x y e⟩

variable [Code.Phases] [Quartic] [Package]

def concourse (g : Turn (d → GaussRat)) (M : ℕ) (e : Profile K) (p : Pole K) :=
  stall W (accord R W g.x g.y e p) g (Fiber.full M)

namespace Scene
variable {R W} (s : Scene R W) {p : Pole K}
include s

theorem accord_halves (he : Gentle e) (hp : 0 ≤ p) :
    Halves W (accord R W x y e p) :=
  ⟨Shape.unary_sound W.excellent.radial (poi_nonneg.mpr hp),s.gallery.sound _ _ he⟩

variable [NeZero M]

theorem flick_lit (ne : x ≠ y) : (flick R W M x y).Lit R := s.lit (J M) ne

theorem flick_marks (ne : x ≠ y) : (flick R W M x y).Marks R :=
  s.mark (s.flick_lit ne)

theorem lineout_eq (he : Gentle e) (D) :
    lineout R W M x y e D = (notchSeam R W x y e).slot W.E (J M) D 1 := by
  rw [notchSeam,s.gallery.slot _ _ he,Real.toNNReal_one,one_smul]
  rfl

theorem accord_base (he : Gentle e) (hp : 0 ≤ p) (g) {q} (hq : 0 ≤ q) (D v) :
    ((concourse R W g M e p).booth W.E (J M) D q v).L =
    joint R W M g.x g.y (q.toNNReal • e) (q • p) D := by
  change (Shape.unary ..).slot .. ⊔ (notchSeam ..).slot .. = _
  rw [notchSeam,s.gallery.slot _ _ he,sup_comm]
  rw [Shape.slot,Shape.unary_pulse _ W.excellent.radial.closed (poi_nonneg.mpr hp),
    posPart_of_nonneg hq,← map_smul]
  rfl

theorem lineout_mono (he : Gentle e) : Monotone (lineout R W M x y e) := by
  intro D D' le
  rw [s.lineout_eq he,s.lineout_eq he]
  exact (s.gallery.sound x y he).toRegular.slot_mono le le_rfl

theorem joint_mono (he : Gentle e) : Monotone (joint R W M x y e p) :=
  fun _ _ le => sup_le_sup (s.lineout_mono he le)
    (Budget.slot_mono W.excellent.radial.closed (by gcongr))

theorem lineout_le (he : Gentle e) (D) : lineout R W M x y e D ≤ queue W M D := by
  rw [s.lineout_eq he]
  exact (s.gallery.sound x y he).toRegular.slot_le_budget _ _

theorem joint_le (he : Gentle e) (hp : 0 ≤ p) (D) :
    joint R W M x y e p D ≤ queue W M D :=
  sup_le (s.lineout_le he D) (Budget.slot_mono W.excellent.radial.closed
    (sub_le_self D (poi_nonneg.mpr hp)))

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
