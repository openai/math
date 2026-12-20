module

public import OAI.NumberTheory.BSD.C13.Layout.View
public import OAI.NumberTheory.BSD.C13.Layout.Width
public import OAI.NumberTheory.BSD.C07.Payload.Settings

import OAI.NumberTheory.BSD.C13.Frame.Good

/-!
# Raw data parameters in a layout

Marker-only studio (live markers, all y,z pairs), and combined diagonal
width. This width can be read as

* C07 coupled diagonal width (definitionally);
* C13 center at zero shift;
* pure split width.

The translations enable comparing the raw data in the C13 total module,
using either decomposition (varying-width naturality will use pure-action
steps).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C13.Layout
open C07
open scoped ComplexOrder

variable {X : Case} {d : ℕ} (L : Layout X d)

def studio (B : Box) (w : ℝ) :
    Studio (Fin d) (Fin d) (yScope X d) L.zScope L.markers where
  B := B
  w := w
  view := vView X d
  z := L.zEquiv.symm

theorem studio_valid (B : Box) (w : ℝ) : (L.studio B w).Valid :=
  ⟨vView_valid X d, L.z_uniform, L.parts_markers⟩

/-- Combined diagonal width of a layout. -/
def wt (a c : Fin d → ℚ) : Width :=
  diagW (a ∘ yEquiv X d) + diagW (c ∘ L.zEquiv)

variable (a c : Fin d → ℚ)

theorem wt_eq_add : L.wt a c = vWidth X a 0 + L.hWidth c 0 := by
  rw [wt, vWidth_diagW, hWidth_diagW]

theorem wt_eq_center : L.wt a c = L.pairs.center a c 0 := by
  rw [wt_eq_add, center_eq]

theorem wt_eq_diag : L.wt a c = L.totalSplit.diag (L.pairs.coef a c) := by
  rw [wt_eq_center, Pairs.center_zero]

theorem total_diag_wt (b : Axis → ℚ) :
    L.totalSplit.diag b = L.wt (b ∘ y X) (b ∘ L.z) := by
  rw [total_diag_center, wt_eq_center]

theorem wt_markers : GoodWidthIn L.markers (L.wt a c) := by
  rw [wt_eq_diag]
  exact L.totalSplit.good_diag_m _

theorem wt_total : GoodWidthIn L.total (L.wt a c) := by
  rw [wt_eq_diag]
  exact L.totalSplit.good_diag _

variable {a c} (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
include ha hc

theorem wt_pd : (L.wt a c).PD L.markers := by
  rw [wt_eq_diag]
  exact (L.pairs.positive_coef.mpr ⟨ha, hc⟩).pd

theorem wt_pos : L.totalSplit.pos (L.wt a c) := by
  rw [wt_eq_diag]
  exact (L.pairs.positive_coef.mpr ⟨ha, hc⟩).pos_diag

end OAI.NumberTheory.BSD.C13.Layout
