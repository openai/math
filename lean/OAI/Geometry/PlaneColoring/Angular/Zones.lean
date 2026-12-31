module

public import OAI.Geometry.PlaneColoring.Angular.GapTriangles

/-! Fixed pins of a configuration. -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD

variable {K A M : Type}

def Params.isOpenZone (p : Params K A M) (k : K) (z : Zone) : Bool :=
  (!p.useA k || isOpenGap z.da) &&
  (!p.useB k || isOpenGap z.db)

namespace Setup

variable {H : Cover} {s : Score H} (w : Setup s K A M)

theorem validZone_read (c : w.Config) (a : Ang) :
    w.validZone (w.key c) (w.zone (w.key c) (w.read c a)) := by
  rw [Params.validZone, w.zone_ok]
  by_cases hb : w.useB (w.key c)
  · obtain ⟨ha, e⟩ := w.pins_ok c hb
    simp only [hb, ha, e, ↓reduceIte]
    exact diff_feasible ..
  · cases ha : w.useA (w.key c) <;> simp [hb, diff_valid]

theorem exists_zone (c : w.Config) (z : Zone) (hz : w.validZone (w.key c) z) :
    ∃ a, w.zone (w.key c) (w.read c a) = z := by
  simp only [w.zone_ok]
  induction z with | mk da db =>
    by_cases hb : w.useB (w.key c)
    · obtain ⟨ha, e⟩ := w.pins_ok c hb
      simp only [Params.validZone, hb, ha, e, ↓reduceIte, Zone.mk.injEq] at hz ⊢
      obtain ⟨a, h1, h2⟩ := (feasible_iff ..).mp hz
      exact ⟨a, h2, h1⟩
    · cases ha : w.useA (w.key c) <;>
        simp only [Params.validZone, hb, ha, Bool.false_eq_true, ↓reduceIte,
                   Zone.mk.injEq, Bool.and_eq_true, beq_iff_eq] at hz ⊢
      · exact ⟨0, hz.1.symm, hz.2.symm⟩
      · obtain ⟨a, e⟩ := exists_diff (w.ambient c) (w.pinA c) da hz.1
        exact ⟨a, e, hz.2.symm⟩

theorem compat_read (c : w.Config) (a b : Ang) :
    w.compat (w.key c) (w.zone (w.key c) (w.read c a)) (diff (w.ambient c) a b)
      (w.zone (w.key c) (w.read c b)) := by
  rw [Params.compat, w.zone_ok, w.zone_ok]
  cases w.useA (w.key c) <;> cases w.useB (w.key c) <;> simp [diff_valid, diff_feasible]

theorem zone_shift (c : w.Config) (a : Ang) {i : SlotId} (hi : i.valid) :
    w.zone (w.key c) (w.read c (shift (w.ambient c) a i)) =
      w.shiftZone (w.key c) (w.zone (w.key c) (w.read c a)) i := by
  rw [w.zone_ok, Params.shiftZone, w.zone_ok]
  cases w.useA (w.key c) <;> cases w.useB (w.key c) <;> simp [diff_shift _ _ _ hi]

end Setup
end OAI.Geometry.PlaneColoring.Angular
