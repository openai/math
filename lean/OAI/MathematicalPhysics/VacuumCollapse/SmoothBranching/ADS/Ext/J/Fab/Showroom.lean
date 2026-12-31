module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FabCatalog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Desk

/-!
# Three vendors

The junction catalog arithmetic exits via three separate constructions:
solos, reserve locks, Tanner fabrics. Here we put them together.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

open Det

class SoloTheory [Request] [Design] [Forecast] : Prop where
  issue [Zoom] {s : Stage} {t : ℝ} {G : Rest} :
    s.Valid → 0 < t → Bond.TrueScale s t → s.Timber G →
    ∀ {u : Team}, u = .soloR ∨ u = .soloT →
    ∃ a, Stock a s t G u ∧ a.ReserveWF s ∧ ∃ F, a.Restores s u F

class ReserveTheory [Request] [Design] [Forecast] [Stencil] [Chime] : Prop where
  issue [Zoom] {s : Stage} {t : ℝ} {G : Rest} :
    s.Valid → 0 < t → Bond.TrueScale s t → s.Timber G →
    ∃ a, Stock a s t G .reserve ∧ a.ReserveWF s ∧ a.Reserved s t

class LayKTheory [Request] [Design] [Forecast] [Stencil] [Chime] : Prop where
  issue [Zoom] {s : Stage} {t : ℝ} {G : Rest} :
    s.Valid → 0 < t → Bond.TrueScale s t → s.Timber G →
    ∃ a, Stock a s t G .tanner ∧ a.ReserveWF s ∧ a.TannerWF s ∧ a.Tanned s t

namespace Stock

variable {s : Stage} {t : ℝ} {G : Rest} {a : Album} {u : Team} (h : Stock a s t G u)
include h

private theorem lead (i : a.Wave) :
    (a.lab s (a.pair s i).1).q < (a.lab s (a.bond (a.pair s i).1)).q := by
  rcases lt_or_gt_of_ne (h.retail.ne i) with e | e
  · have g : (a.reed s i).q < (a.reed s (a.bond i)).q := e
    rwa [Book.pair, ite_eq_left g]
  · have g : ¬ (a.reed s i).q < (a.reed s (a.bond i)).q := not_lt.mpr e.le
    rw [Book.pair, ite_eq_right g, Prod.fst, h.valid.bond_bond]
    exact e

private theorem coupon (i : a.Wave) :
    a.coupon s i = (a.reed s (a.pair s i).1, a.reed s (a.bond (a.pair s i).1)) := by
  rw [h.valid.toStructural.bond_pair_fst]
  rfl

theorem issue (r : a.ReserveWF s) (v : a.TannerWF s) :
    a.Issue s t G u where
  master :=
    { valid := h.valid
      wheel := fun w => by
        by_cases e : u = w
        · exact e ▸ h.wheel
        · exact Ray.Wheel.vacant (fun i hi => e ((h.only i).symm.trans hi))
      pairs := fun i => by
        have g := (h.retail.pair _ (h.lead i)).1
        rw [← h.coupon, h.valid.toStructural.weight_pair_fst] at g
        exact g
      fresh := h.retail.fresh
      gap_pos := fun i => by
        rw [h.coupon]
        exact (h.retail.pair _ (h.lead i)).2
      discrepancy := fun i => by
        have g := h.retail.discrepancy _ (h.lead i)
        dsimp only at g
        rw [← h.coupon, h.valid.toStructural.weight_pair_fst] at g
        exact g
      reserveWF := r
      tannerWF := v }
  only := h.only
  bias i := by
    rw [h.coupon]
    apply h.birth _ (h.lead i)
    rw [h.valid.toStructural.bond_pair_fst]
    rcases a.pair_cases s i with h | h
    · rw [h]; exact .inl rfl
    · rw [h]; exact .inr rfl

private theorem no_probe (hne : u ≠ .tanner) : a.TannerWF s := by
  intro p
  exfalso
  have z : a.probe p = 0 := by
    ext i
    by_contra hc
    have m : i ∈ (a.probe p).support := Finsupp.mem_support_iff.mpr hc
    apply hne
    rw [← h.only i, Book.team, h.valid.probe_support p i m]
    rfl
  have g := h.valid.probe_len p
  rw [z, Word.len_zero] at g
  suffices 0 < s.probeLen (a.layer p) from this.ne g
  refine Nat.ceil_pos.mpr (div_pos ?_ ?_)
  · have : 0 ≤ (a.layer p : ℝ) := by positivity
    apply add_pos_of_pos_of_nonneg
    · eprice [s.weight_pos]
    · exact mul_nonneg this (by eprice [s.weight_pos])
  · eprice [s.weight_pos]

end Stock

omit [Zoom] in
theorem makeCatalog [Stencil] [Chime] [SoloTheory] [ReserveTheory] [LayKTheory] :
    CatalogMaker where
  solo hs ht ht' hG _ hu := by
    obtain ⟨a, h, r, f⟩ := SoloTheory.issue hs ht ht' hG hu
    exact ⟨a, h.issue r (h.no_probe (by rcases hu with rfl | rfl <;> decide)), f⟩
  reserve hs ht ht' hG := by
    obtain ⟨a, h, r, f⟩ := ReserveTheory.issue hs ht ht' hG
    exact ⟨a, h.issue r (h.no_probe (by decide)), f⟩
  tanner hs ht ht' hG := by
    obtain ⟨a, h, r, v, f⟩ := LayKTheory.issue hs ht ht' hG
    exact ⟨a, h.issue r v, f⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.makeCatalog

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
