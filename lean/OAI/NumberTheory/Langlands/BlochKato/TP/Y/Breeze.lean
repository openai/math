module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Kite

/-!
# Two-axis geometry for bridge estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {x y z : ℕ} {w : Widths}

def Decked (x y : ℕ) (D : Costs K) := On {.inl x,.inl y} D

def OpenXY (w : Widths) (x y : ℕ) (τ : ℝ) (D : Costs K) : Prop :=
  τ < spanAt w x D ∧ τ < spanAt w y D

variable (K) in
def breeze (x y : ℕ) (i j : Place ℚ) := tack K x i + tack K y j

variable {D D' : Costs K} {τ t : ℝ}

theorem breeze_nn (i j) : 0 ≤ breeze K x y i j :=
  add_nonneg (tack_nonneg ..) (tack_nonneg ..)

theorem breeze_eq (i j) (t : ℝ) :
    D+t • breeze K x y i j = D + poi x (badge K i t) + poi y (badge K j t) := by
  rw [breeze, smul_add t (tack K x i) (tack K y j),poi_badge,poi_badge,add_assoc]

namespace Decked

theorem x_only (p : Pole K) : Decked x y (poi x p) :=
  on_poi (by simp) _

theorem y_only (p : Pole K) : Decked x y (poi y p) :=
  on_poi (by simp) _

theorem add (h : Decked x y D) (h' : Decked x y D') : Decked x y (D+D') :=
  On.add h h'

theorem zero : Decked x y (0 : Costs K) := on_zero

theorem raise (h : Decked x y D) (i j) (t : ℝ) :
    Decked x y (D+t • breeze K x y i j) := by
  rw [breeze_eq]; exact (h.add (x_only _)).add (y_only _)

theorem clear (h : Decked x y D) (xz : x ≠ z) (yz : y ≠ z) :
    spanAt w z D = w.b z :=
  span_off h (by simp [xz.symm,yz.symm])

end Decked

theorem OpenXY.mono (h : OpenXY w x y τ D) (le : D ≤ D') :
    OpenXY w x y τ D' :=
  ⟨h.1.trans_le (add_le_add_right ((sky K).gw_mono _ le) _),
   h.2.trans_le (add_le_add_right ((sky K).gw_mono _ le) _)⟩

theorem breeze_x (xy : x ≠ y) (i j) (t : ℝ) :
    spanAt w x (D+t • breeze K x y i j) = spanAt w x D + t := by
  rw [breeze_eq,spanAt,wide_add_ne _ _ _ xy,wide_add]
  rw [sky,Chart.little_width,width_badge]

theorem breeze_y (xy : x ≠ y) (i j) (t : ℝ) :
    spanAt w y (D+t • breeze K x y i j) = spanAt w y D + t := by
  rw [breeze,add_comm (tack K x i)]
  exact breeze_x xy.symm j i t

theorem breeze_open (xy : x ≠ y) (D : Costs K) (i j) :
    ∀ᶠ t : ℝ in atTop, OpenXY w x y τ (D+t • breeze K x y i j) := by
  filter_upwards [eventually_gt_atTop (τ-spanAt w x D),
    eventually_gt_atTop (τ-spanAt w y D)] with t tx ty
  rw [OpenXY,breeze_x xy,breeze_y xy]
  exact ⟨by linarith, by linarith⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
