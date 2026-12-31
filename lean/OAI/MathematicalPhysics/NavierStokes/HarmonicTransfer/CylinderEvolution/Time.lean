module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Brake
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Times for the long flight

Paper II A14.1. Terminal units, so negative times run forward toward focus at 0.
The long flight starts in the quiet overlap, and goes through the handoff
to pre-emission focusing. All three phases share continuous-time overlaps.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.CylinderEvolution

open AsymptoticField Set

variable [Scale] [Params]

abbrev duration := Slot.Bg / Slot.rStar

def start := -(1.15 * duration)

def stop := -(Dawn / 2)

def overlap := Slot.term Slot.onset

/-- A slightly larger endpoint than `overlap`. -/
def covered := -(0.85 * duration)

theorem duration_pos : 0 < duration := div_pos (cpowN_pos _) Slot.rStar_pos

theorem duration_eq : duration = Slot.t0 / Slot.hStar := by
  rw [Slot.t0, div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ Slot.hStar_pos.ne']

theorem overlap_eq : overlap = -(0.9 * duration) := by
  rw [overlap, Slot.term_onset, neg_div, mul_div_assoc, duration_eq]

theorem start_lt_overlap : start < overlap := by
  rw [start, overlap_eq, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_right (by norm_num) duration_pos

theorem overlap_lt_covered : overlap < covered := by
  rw [covered, overlap_eq, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_right (by norm_num) duration_pos

theorem covered_neg : covered < 0 := neg_neg_of_pos (mul_pos (by norm_num) duration_pos)

theorem norm_start : ‖start‖ = ‖duration‖ := by
  rw [start, norm_neg, norm_mul, show (1.15 : 𝓡) = 23/20 by norm_num,
    norm_div, norm_ofNat_col, norm_ofNat_col, div_one, one_mul]

theorem norm_covered : ‖covered‖ = ‖duration‖ := by
  rw [covered, norm_neg, norm_mul, show (0.85 : 𝓡) = 17/20 by norm_num,
    norm_div, norm_ofNat_col, norm_ofNat_col, div_one, one_mul]

omit [Params] in
theorem norm_stop : ‖stop‖ = ‖Dawn‖ := by
  rw [stop, norm_neg, norm_div, norm_ofNat_col, div_one]

omit [Params] in
theorem stop_neg : stop < 0 := neg_neg_of_pos (div_pos (cpowN_pos _) zero_lt_two)

section

variable [FarApart]

theorem duration_large : ‖Dawn‖ < ‖duration‖ := by trop []

theorem covered_length : emissionTimescale ≤ stop - covered := by
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', ← neg_le_neg_iff]
  by_contra! h
  have h := AsymptoticField.norm_mono (neg_nonneg.mpr covered_neg.le) h.le
  trop [h, norm_covered, norm_stop, duration_large, norm_emissionTimescale_lt_Dawn]

theorem covered_lt_stop : covered < stop :=
  sub_pos.mp ((cpowN_pos _).trans_le covered_length)

def win : Span :=
  ⟨start, stop, covered_length.trans
    (sub_le_sub_left (start_lt_overlap.trans overlap_lt_covered).le _)⟩

variable {t : 𝓡}

theorem mem_win : t ∈ win.tile.dom ↔
    ∃ u ∈ Icc start stop, ‖t - u‖ ≤ Time.radius := Iff.rfl

theorem win_bounds (ht : t ∈ win.tile.dom) :
    t < 0 ∧ ‖Dawn‖ ≤ ‖t‖ ∧ ‖t‖ ≤ ‖duration‖ := by
  obtain ⟨u, hu, hu'⟩ := mem_win.mp ht
  have un := (lt_of_le_of_lt hu.2 stop_neg)
  have h₁ := AsymptoticField.norm_mono (neg_nonneg.mpr stop_neg.le) (neg_le_neg hu.2)
  have h₂ := AsymptoticField.norm_mono (neg_nonneg.mpr un.le) (neg_le_neg hu.1)
  rw [norm_neg, norm_neg, norm_stop] at h₁
  rw [norm_neg, norm_neg, norm_start] at h₂
  have h := lt_of_le_of_lt hu'
    (lt_of_lt_of_le (Time.radius_lt.trans norm_emissionTimescale_lt_Dawn) h₁)
  have : ‖t‖ = ‖u‖ := by trop [h]
  rw [this]
  refine ⟨lt_of_not_ge fun k => ?_, h₁, h₂⟩
  have b := AsymptoticField.norm_mono (neg_nonneg.mpr un.le) (le_sub_iff_add_le.mpr
    (show -u + u ≤ t by simpa))
  rw [norm_neg] at b; exact h.not_ge b

end

/-!
## Time cutoffs for the long solver

Freeze the inherited vacuum with `zeta`. Its range stays where the
launch solution is known; during overlap it simply gives the current
time. The separate cutoff `dimmer.fade` is for initializing the dynamics
in forward time.
-/

/-- Through here we seed directly from the old solution,
including for computing the reference jump diagnostics. -/
def hold := -(0.88 * duration)

def rest := -(0.89 * duration)
def dim := -(0.87 * duration)

theorem overlap_lt_rest : overlap < rest := by
  rw [overlap_eq]
  exact neg_lt_neg (mul_lt_mul_of_pos_right (by norm_num) duration_pos)

theorem rest_lt_hold : rest < hold :=
  neg_lt_neg (mul_lt_mul_of_pos_right (by norm_num) duration_pos)

theorem hold_lt_dim : hold < dim :=
  neg_lt_neg (mul_lt_mul_of_pos_right (by norm_num) duration_pos)

theorem dim_lt_covered : dim < covered :=
  neg_lt_neg (mul_lt_mul_of_pos_right (by norm_num) duration_pos)

theorem overlap_lt_hold : overlap < hold := overlap_lt_rest.trans rest_lt_hold

theorem hold_lt_covered : hold < covered := hold_lt_dim.trans dim_lt_covered

def limitAt (u : 𝓡) (h : u ∈ Icc overlap covered) : Brake ‖duration‖ :=
  let n := h.2.trans_lt covered_neg
  { atRest := u
    neg := n
    size := by
      have l := norm_mono (neg_nonneg.mpr covered_neg.le) (neg_le_neg h.2)
      have r := norm_mono (neg_nonneg.mpr n.le) (neg_le_neg (start_lt_overlap.le.trans h.1))
      rw [norm_neg, norm_neg, norm_start] at r
      rw [norm_neg, norm_neg, norm_covered] at l
      exact le_antisymm r l }

def suppression : Brake ‖duration‖ :=
  limitAt rest ⟨overlap_lt_rest.le, (rest_lt_hold.trans hold_lt_covered).le⟩

def dimmer : Brake ‖duration‖ :=
  limitAt dim ⟨(overlap_lt_hold.trans hold_lt_dim).le, dim_lt_covered.le⟩

def zeta := suppression.clock

variable {t : 𝓡}

theorem dimmer_one (h : t ≤ hold) : dimmer.fade t = 1 := by
  refine dimmer.fade_one (h.trans (show hold ≤ 1.005 * dim from ?_))
  unfold hold dim
  rw [mul_neg, ← mul_assoc, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (by norm_num) duration_pos.le

theorem zeta_overlap (h : t ≤ overlap) : zeta t = t := by
  refine suppression.live (h.trans (show overlap ≤ 1.005 * rest from ?_))
  rw [overlap_eq, rest]
  rw [mul_neg, ← mul_assoc, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (by norm_num) duration_pos.le

theorem regular_zeta : Regular zeta := suppression.reg

theorem jet_zeta (ht : ‖t‖ ≤ ‖duration‖) :
    JetBound {v | ‖v‖ ≤ ‖duration‖} zeta t ‖duration‖ :=
  suppression.jet ht

theorem zeta_le_rest (t) : zeta t ≤ rest := suppression.le t

theorem zeta_lt_hold (t) : zeta t < hold := (zeta_le_rest t).trans_lt rest_lt_hold

variable [FarApart]

theorem zeta_mem (ht : t ∈ win.tile.dom) : zeta t ∈ win.tile.dom :=
  suppression.mem win.ordConnected (win.sub
    ⟨(start_lt_overlap.trans overlap_lt_rest).le,
     (rest_lt_hold.trans (hold_lt_covered.trans covered_lt_stop)).le⟩) ht

theorem norm_zeta (ht : t ∈ win.tile.dom) : ‖zeta t‖ = ‖duration‖ :=
  suppression.norm_clock (win_bounds ht).2.2

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
