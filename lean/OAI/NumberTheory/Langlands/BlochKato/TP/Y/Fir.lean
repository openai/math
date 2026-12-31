module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dock

/-!
# Widening along a wing

A pin at the active place v keeps its full width when call budgets
are raised by the corresponding auxiliary wing. The critical width
equal to the pin is where we place unary solutions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {w : Widths} {x z : ℕ} {v : Place ℚ} {b t u : ℝ}

def perch (x : ℕ) (v : Place ℚ) (b : ℝ) :=
  (b-1) • wing K x v

theorem perch_nonneg (x v) (hb : 1 ≤ b) : 0 ≤ perch K x v b :=
  smul_nonneg (sub_nonneg.mpr hb) (wing_nonneg ..)

theorem perch_mono (x v) : Monotone (perch K x v) :=
  fun _ _ h => smul_le_smul_of_nonneg_right (by linarith) (wing_nonneg ..)

theorem perch_wide (hx : w.b x = 1) (v b) :
    (Chart.little K).wide w (.inl x) (perch K x v b) = b := by
  simp [Chart.wide, perch, wing,-Chart.gw_inl,gw_tack,hx]

theorem perch_other (ne : z ≠ x) (v b) :
    (Chart.little K).wide w (.inl z) (perch K x v b) = w.b z := by
  simp [Chart.wide,perch,wing,-Chart.gw_inl,gw_tack,ne]

theorem perch_vol (hx : w.b x = 1) (v) (hb : 0 ≤ b) :
    (Chart.little K).vol w (perch K x v b) = b := by
  rw [perch,wing,← poi_badge,← zero_add (poi _ _),vol_add]
  simp [Chart.rest_zero,Chart.wide,Chart.little_width,width_badge,hx,hb]

theorem pry {A : Type} [AddCommGroup A] [Module ℝ A] (a : A) :
    u • a = t • a + (u-t) • a := by rw [sub_smul]; abel

theorem wing_pull (hb : 0 ≤ b) (le : t ≤ u) :
    t • wing K x v ⊓ (u • wing K x v - b • tack K x v) =
      t • wing K x v - b • tack K x v := by
  have e : u • wing K x v = t • wing K x v + (u-t) • wing K x v := pry (t := t) (u := u) (wing K x v)
  have sep : Apart (badge K v b) (badge K (berth v) (u-t)) :=
    badge_inf K (berth_ne v) hb (sub_nonneg.mpr le)
  rw [e, wing, ← poi_badge K _ _ (u-t),← poi_badge K _ _ b]
  exact (sep.poi' x).restrict _

variable {K}
variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {W : Costs K → Submodule E.R X} {c : ℝ}

theorem perch_seat (H : Dock (Chart.little K) w E W c)
    (hx : w.b x = 1) (hb : 0 ≤ b) (le : b-1 ≤ u) :
    let A := W (perch K x v b)
    let d := u • wing K x v
    let L := W (d - b • tack K x v)
    W d ≤ A ⊔ L ∧ A ⊓ L ≤ ⊥ := by
  have sep : Apart (badge K v b) (badge K (berth v) (u-(b-1))) :=
    badge_inf K (berth_ne v) hb (sub_nonneg.mpr le)
  have wide : (Chart.little K).width (badge K v b) =
      (Chart.little K).wide w (.inl x) (perch K x v b) :=
    (width_badge ..).trans (perch_wide K hx v b).symm

  rw [show u • wing K x v = perch K x v b + poi x (badge K (berth v) (u-(b-1))) by
        rw [perch,wing,poi_badge]
        exact pry (t := b-1) (u := u) (tack K x (berth v)),
    ← poi_badge K _ _ b]
  constructor
  · exact H.stair sep wide.le
  · rw [H.pull sep]
    exact (H.bot (x := x) (by rw [wide_sub,wide,sub_self])).le

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
