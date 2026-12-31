module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemCellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.API

/-!
# Comparing to the reference dose

Reflecting proof, angular synthesis with satellites. Even in a wide tube problem,
the cell inverse respects narrower widths. In particular, suppose a cell correction
changes satellite activation with unit slope while installing only coarse-bandwidth
changes in field and forcing. Then it differs from the *reference* unit response
only by a coarse-bandwidth change. This is the reason the fine radiation profile
is an invariant of the activations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Mem

variable [Request] [Design] [Block] [Loom] [Through]

namespace Mem.Stem

variable {s : Stem} {p : ℝ} {y : Bud}

private def embed (y : Bud) : Aux := ⟨y, 0, 0⟩

private theorem out_embed_X : (s.out false (embed y)).y.X = s.dG y := by
  show s.dG y + s.cols (embed y) = _
  simp [cols, embed]

private theorem Perfect.pull (h : s.Perfect false p) {a : Aux}
    (ha : a.Fits s.can false auxTop)
    (ho : (s.out false a).Fits s.can false p) :
    a.Fits s.can false p := by
  have e := (h.kit le_rfl (Bool.false_le _) h.top le_rfl).back_out ha
  exact e ▸ (h.kit le_rfl (Bool.false_le _) le_rfl h.top).back ho

/-- Bootstrap the width of a local solution. -/
theorem Perfect.narrow (h : s.Perfect false p)
    (hy : y.Fits s.can false auxTop)
    (hl : s.can.Mobile p y.lam) (hw : EvenZ p y.W)
    (hg : Sheaf.Fits s.can false p (s.dG y)) :
    y.Fits s.can false p := by
  change (embed y).Fits s.can false p
  exact h.pull hy ⟨hl, hw, out_embed_X.symm ▸ hg⟩

private def unit : Aux := { (0 : Aux) with y.lam := 1 }

omit [Through] in
private theorem price_unit : Price 0 unit :=
  ⟨⟨Price.one, Price.zero, Price.zero, Price.zero, Price.zero, Price.zero⟩,
    Price.zero, Price.zero⟩

variable [CellarTheory]

private theorem unit_fits (h : s.Ready false auxTop) (hs : s.Active 0) :
    unit.Fits s.can false auxTop := by
  have h0 := ((CellarTheory.sky h.deck le_rfl).cash.zero (p := 0)).1
  exact ⟨fun _ => ⟨hs, h.full⟩, h0.W, h0.X⟩

theorem Perfect.dose_stake (h : s.Perfect false auxTop) (hs : s.Active 0) :
    s.dose.Fits s.can false auxTop ∧ Price (-(c 29 : ℝ)) s.dose := by
  have hu := unit_fits h.toReady hs
  have k := h.kit le_rfl (Bool.false_le _) le_rfl le_rfl
  refine ⟨k.back hu, ?_⟩
  change Price _ (s.back false false unit)
  simpa only [zero_sub] using k.price hu price_unit

private theorem sub_fits (h : s.Ready false auxTop) {a b : Aux}
    (ha : a.Fits s.can false auxTop) (hb : b.Fits s.can false auxTop) :
    (a - b).Fits s.can false auxTop := by
  have sky := CellarTheory.sky h.deck le_rfl
  let wallet : Wallet Bud := ⟨_, sky.cash⟩
  have gw {u : Aux} (hu : u.Fits s.can false auxTop) : wallet.Has u.y :=
    let ⟨_, h⟩ := sky.finite hu
    ⟨_, hu, h⟩
  obtain ⟨_, h⟩ := (gw ha).sub (gw hb)
  exact h.1

theorem Perfect.narrow_dose (h : s.Perfect false p) (ht : s.Perfect false auxTop)
    (hy : y.Fits s.can false auxTop)
    (hl : y.lam = 1) (hw : EvenZ p y.W) (hg : Sheaf.Fits s.can false p (s.dG y)) :
    (y - s.dose.y).Fits s.can false p := by
  let z := embed y - s.dose
  change z.Fits s.can false p
  have hs : s.Active 0 := (hy.lam (by rw [hl]; exact one_ne_zero)).1
  have hd := (ht.dose_stake hs).1
  have hz : z.Fits s.can false auxTop := sub_fits ht.toReady hy hd
  have e : s.out false z = s.out false (embed y) - unit := by
    have ed : s.out false s.dose = unit :=
      (ht.kit le_rfl (Bool.false_le _) le_rfl le_rfl).out_back (unit_fits ht.toReady hs)
    have ha : z + s.dose = embed y := sub_add_cancel ..
    have exam := CellarTheory.exam ht.toReady le_rfl
    rw [eq_sub_iff_add_eq, ← ed, ← exam.out_add false hz hd, ha]
  apply h.pull hz
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · change s.can.Mobile p (y.lam - 1)
    rw [hl, sub_self]
    exact fun g => (g rfl).elim
  · change EvenZ p (y.W - 0)
    rwa [sub_zero]
  · change Sheaf.Fits _ _ _ ((s.out false (embed y)).y.X - 0)
    rwa [sub_zero, out_embed_X]

end Mem.Stem

/-- Comparison with the reference dose, as needed for angular synthesis.
The base aperture is 1. A natural satellite width may require a larger aperture;
we only assume a priori that `y` fits at the top tier.
On output we allow pulling to body coordinates. -/
class DoseComparison : Prop where
  leak {s : Stem} {y : Bud} :
    s.Perfect false 1 → s.Perfect false auxTop →
    y.Fits s.can false auxTop → Price (-(c 58 : ℝ)) y →
    y.lam = 1 → EvenZ 1 y.W → Sheaf.Fits s.can false 1 (s.dG y) →
    ∀ r, Angle.Leak (fun n =>
      difZ Bud.ρ s.toBud y (KS2.rotate r n) -
      difZ Bud.ρ s.toBud s.dose.y (KS2.rotate r n))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
