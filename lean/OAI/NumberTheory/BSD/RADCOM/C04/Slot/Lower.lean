module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Triangle
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Speed
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpLoss
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum

/-!
# Lowering the triangles

Radix motion of size x takes level t to level t−x at natural scale.
Containment from the speed lemma; equality from the area formula
and degree slope bound. Also gives sharpness with prescribed upper depth.

For smaller scale one has strictly quicker lowering at thickness below x.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Overlap
namespace Scene
open Coh Sheet Table

variable {W : Coh} [W.Here] {s : Scene W}
  {I : Band} {z z' g t H a r x u w : ℝ}

/-- Length loss. -/
@[expose] def drop (s : Scene W) (u : ℝ) {w} (X : s.L w) : ℝ :=
  s.wtL X - s.wtL (s.move u X)

/-- Scale comparison. -/
private theorem scaled (le : g ≤ s.lip * Real.exp z) (J : Band) :
    g*J.nuLo ≤ s.lip * (J.translate z).nuLo := by
  rw [J.nuLo_translate, mul_comm J.nuLo, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right le J.nuLo_pos.le

namespace Fits

theorem cross (f : s.Fits I z g t H) (f' : s.Fits I z' g t H)
    (weak : s.F.WeakRF s.P)
    (step : z' = z + s.lip)
    (le : g ≤ s.lip * Real.exp z)
    (ht : t ≤ H) (hH : 0 ≤ H) :
    s.tri I z g t H w = s.tri I z' g t H w := by
  have p := s.pos.le
  have le' : g ≤ s.lip * Real.exp z' :=
    le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) p)
  unfold tri
  refine iSup_congr fun J ↦ iSup_congr fun h ↦ ?_
  have e := f.sub h
  exact e.see.cap_cross (f'.sub h).see weak e.lo e.dur_lo
    (scaled le J) (scaled le' J) ht hH (by rw [step, Band.translate_translate])

theorem lower_quick (f : s.Fits I z g t H)
    (step : s.Step u w x) {t'} (early : t' ≤ t)
    (hr : 1 ≤ r) (le : r*g ≤ s.lip * Real.exp z)
    (ht : t' ≤ H) (ha : 0 ≤ a) (aH : a ≤ H)
    (save : t-x-t' ≤ (r-1)*max (x-a) 0) :
    s.move u (s.tri I z g t a w) ≤ s.tri I z g t' a u := by
  rw [s.gc .., tri_le_iff]
  intro J h
  rw [← s.gc ..]
  have e := f.sub h
  exact (e.see.move_cap e.lo e.dur_lo step (e.earlier early).dur_lo hr
    (by rw [← mul_assoc]; exact scaled le J) ht ha aH save).trans (cap_le_tri h)

variable (f : s.Fits I 0 s.lip t H)
    (step : s.Step u w x)

-- Use drop ≤ shortfall = defect ≤ loss ≤ natural scale area.
include f step
private theorem loss_chain (ha : 0 ≤ a) (aH : a ≤ H) :
    let r := (s.F.slot (I.box a)).rad s.p u w
    s.drop u (s.tri I 0 s.lip t a w) ≤ s.pl.defect s.D r ∧
    s.pl.defect s.D r ≤ W.loss r ∧ W.loss r ≤ s.lip * (s.F.ρ * I.dNu) * a * x := by
  have i := s.ok.isogeny_rad s.good (I.box a) step.le
  refine ⟨?_,s.pl.defect_le_loss s.nn i.on.tgt i.target, ?_⟩
  · apply (s.drop_mono (f.pkt_bound aH) u).trans
    rw [pkt, (f.see.thinner aH).drop_rect s.nn le_rfl, Band.translate_zero,
      s.pl.shortfall_eq_defect s.nn i.on.tgt i.target i.generic.epi]
  · rw [i.loss]
    apply (s.slope _ _ _ step.le).trans
    rw [Box.vol, I.h_box_of_nonneg ha, I.band_box, step.eq]
    exact (by ring : _ = _).le

theorem drop_le (ha : 0 ≤ a) (aH : a ≤ H) :
    s.drop u (s.tri I 0 s.lip t a w) ≤ s.lip * (s.F.ρ * I.dNu) * a * x :=
  let ⟨l,m,r⟩ := f.loss_chain step ha aH
  l.trans (m.trans r)

variable (ht : t-x ≤ H)
include ht

private theorem lower_le (ha : 0 ≤ a) (aH : a ≤ H) :
    s.move u (s.tri I 0 s.lip t a w) ≤ s.tri I 0 s.lip (t-x) a u :=
  f.lower_quick step (sub_le_self t step.nn) le_rfl (by simp) ht ha aH (by simp)

private theorem exact_width (ha : 0 ≤ a) (le : a ≤ t-x) :
    s.move u (s.tri I 0 s.lip t a w) = s.tri I 0 s.lip (t-x) a u ∧
    s.pl.defect s.D ((s.F.slot (I.box a)).rad s.p u w) =
      W.loss ((s.F.slot (I.box a)).rad s.p u w) := by
  have aH := le.trans ht
  have m := f.lower_le step ht ha aH
  obtain ⟨low,mid,high⟩ := f.loss_chain step ha aH
  unfold drop at low
  have e := sub_le_self t step.nn
  have diff : s.wtL (s.tri I 0 s.lip t a w) - s.wtL (s.tri I 0 s.lip (t-x) a u) =
      s.lip * (s.F.ρ * I.dNu) * a * x := by
    rw [f.weight aH ha (le.trans e), (f.earlier e).weight aH ha le]
    unfold area; ring
  rw [← diff] at high
  refine ⟨eq_of_ge m ?_, le_antisymm mid ?_⟩
  · exact (sub_le_sub_iff_left _).mp (low.trans (mid.trans high))
  · exact high.trans ((sub_le_sub le_rfl (s.strict.monotone m)).trans low)

/-- Exact lowering at natural scale. -/
theorem lower (ha : 0 ≤ a) (aH : a ≤ H) :
    s.move u (s.tri I 0 s.lip t a w) = s.tri I 0 s.lip (t-x) a u := by
  rcases le_total a (t-x) with lt|lt
  · exact (f.exact_width step ht ha lt).1
  apply le_antisymm (f.lower_le step ht ha aH)
  rcases lt_or_ge (t-x) 0 with neg|pos
  · rw [tri_bot neg]; exact bot_le
  rw [tri_full lt, ← (f.exact_width step ht pos le_rfl).1]
  exact s.move_mono u (tri_mono le_rfl lt)

end Fits

theorem sharp (uw : u ≤ w) (hi : s.M.highDepth s.p (w-u) = s.D) :
    s.pl.Sharp (s.F.S s.M u) (s.F.S s.M w) ((s.F.slot s.M).rad s.p u w)
      (s.M.lowDepth s.p (w-u)) (s.M.highDepth s.p (w-u)) := by
  have nn := sub_nonneg.mpr uw
  apply Place.sharp_of_defect (s.ok.isogeny_rad s.good s.M uw)
    (s.M.lowDepth_nonneg ..) (s.M.lowDepth_le_highDepth s.p nn)
    (s.lower s.M u w uw)
  rw [hi]
  let x := (w-u)/s.lip
  have step : s.Step u w x :=
    ⟨div_nonneg nn s.pos.le, (div_mul_cancel₀ _ s.pos.ne').symm⟩
  have f : s.Fits s.M.band 0 s.lip (s.M.h+x) s.M.h := by
    refine ⟨s.pos.le, ?_, by simpa using s.sees_self⟩
    rw [← hi, Box.highDepth, step.eq]
    unfold lip
    exact (by ring : _ = _).le
  have r : s.M.h+x-x = s.M.h := add_sub_cancel_right ..
  simpa using (f.exact_width step r.le s.M.h_nonneg r.ge).2

end Scene

open Coh Sheet Table

/-- Obtain slot sharpness after completion. -/
theorem upgrade {W : Coh} [W.Here] [W.TorComplete] {P : GoodSet} {F : W.C.RF}
    (h : F.PeriodRF P)
    (lower : ∀ (B : Box) (p : Nat.Primes), p ∈ P → ∀ u v, u ≤ v →
      ((F.slot B).rad p u v).im ≤ (W.place p).power (B.lowDepth p (v-u)) (F.S B v))
    (slope : ∀ (B : Box) (u v : ℝ), u ≤ v →
      W.d (F.S B v) - W.d (F.S B u) ≤ F.ρ * B.vol * (v-u)) :
    F.SharpRF P where
  toPeriodRF := h
  sharp B {p} hp {u v} le :=
    let s : Scene W := ⟨inferInstance, F,P,h,p,hp,(fun A ↦ lower A p hp),slope,B,
      B.highDepth p (v-u), B.highDepth_nonneg p (sub_nonneg.mpr le)⟩
    Scene.sharp (s := s) le rfl

end OAI.NumberTheory.BSD.RADCOM.C04.Overlap
