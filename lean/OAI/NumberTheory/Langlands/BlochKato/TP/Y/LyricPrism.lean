module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Balcony
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent.Shimmer
import OAI.NumberTheory.Langlands.BlochKato.TP.TriTransfer

/-!
# Passage from deeper joint reply and triangular discrepancies
to ordinary joint kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable {W : World (Chart.little K) w χ.weight}

def Seat.prism (s : Seat R w z) (W : World (Chart.little K) w χ.weight) :=
  accord R W s.x s.y s.seam s.pin

namespace Scene
variable (h : Scene R W) (s : Seat R w z)
include h

theorem lyric_halves : Halves W (s.prism W) :=
  h.accord_halves s.fair4.1.gentle s.slip4.nonneg

variable [NeZero M] {D D' : Costs K}

theorem lyric_quarter (D) :
    s.kernel W M D =
      (s.prism W).first.slot W.E (J M) D (1/4) ⊔ (s.prism W).second.slot W.E (J M) D (1/4) := by
  let g : Turn (d → GaussRat) := ⟨s.x,s.y,z,0,0,0,s.xy,s.hx.1,s.hy.1⟩
  have a := h.accord_base (M := M) s.fair4.1.gentle s.slip4.nonneg g
    (q := 1/4) (by norm_num) D 1
  have peg : (1/4 : ℝ) • s.pin = s.peg := by
    rw [s.peg4,smul_smul]
    norm_num
  have seam : (1/4 : ℝ).toNNReal • s.seam = s.e := by
    have one : (1/4 : ℝ).toNNReal * 4 = 1 := by ext; norm_num
    rw [Seat.seam,smul_smul,one,one_smul]
  rw [peg,seam] at a
  exact a.symm

theorem lyric_widen (le : D ≤ D') :
    (s.prism W).first.slot W.E (J M) D 1 ⊔ (s.prism W).second.slot W.E (J M) D 1 ≤
      s.kernel W M D' := by
  obtain ⟨hp,hq⟩ := h.lyric_halves s
  rw [h.lyric_quarter s]
  exact sup_le_sup (hp.toRegular.slot_mono le (by norm_num))
    (hq.toRegular.slot_mono le (by norm_num))

variable [RadAPI]

theorem lyric_sound : (s.prism W).score.Sound W.E :=
  (h.lyric_halves s).left.triangle W.excellent.radial (h.lyric_halves s).right

theorem lyric_score (le : D ≤ D') {x}
    (hx : x ∈ (s.prism W).score.pulse (J M) D (3/4)) :
    x ∈ s.kernel W M D' := by
  have pass : (s.prism W).score.slot W.E (J M) D (3/4) ≤ s.kernel W M D := by
    obtain ⟨hp,hq⟩ := h.lyric_halves s
    rw [Prism.score,hp.triangle_slot W.excellent.radial hq W.excellent.shimmers,h.lyric_quarter s]
    exact tri_le_split (by norm_num) (by norm_num) (by norm_num)
  exact h.joint_mono s.gently le (pass ((h.lyric_sound s).mem_slot.mpr hx))

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
