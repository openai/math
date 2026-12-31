module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Deck.Beacon
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintGain
import Mathlib.Tactic.LinearCombination

/-!
# Night lens

Exceptional ray lens for a pair of light torches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

variable (D : Deck F)

open _root_.MeasureTheory _root_.Filter

variable {s : Scale} {p : Nat.Primes} {r t : ℝ}

variable {D} {X Y : Score2 F.Generic} [F.Sound] [VentAPI]
  (h : D.Valid) (w : FarRay B s p r t)
include h w

omit w in
private theorem pulse_gain (hy : D.Torch s Y) {v} (hv : 0 ≤ v) (p) :
    logPrime p * v * D.g F.free false Y ≤ D.pay (D.beacon (pulseD B p v) Y) := by
  have hd := (B.prime p).nonneg (Mask.const.nonneg hv)
  have g := h.affine.free.gain_paint_axis h.affine true
    (smul_nonneg D.upos.le hd) (X:=Y) hy.finite hy.reg
  rw [map_smul, map_smul,
    show B.mass (B.prime p (Mask.const v)) = logPrime p*v by simp [B.mass_prime],
    smul_eq_mul] at g
  have g' := mul_le_mul_of_nonneg_left g (sq_nonneg D.u)
  rw [mul_add, show D.u^2*F.free.chi.toReal = 0 from D.pay_free, zero_add, Bool.not_true] at g'
  apply le_trans _ g'
  rw [D.g_eq]
  have := D.pos
  apply le_of_eq; field_simp

private theorem pulse_shadow (hx : D.Torch s X) (hy : D.Torch s Y)
    {v} (hv : s.Cap (-40) v) :
    Budget (legMeasure G p) (D.shadow s p r (D.beacon (pulseD B p v) Y) X) (s (-1300)) := by
  have hd := pulse_window (B:=B) (p:=p) hv.nonneg
  have hm := h.tame hy hd
  have filled := hy.filled hd.1
  refine h.shadow_cost w hx hm filled.lo (fun a => ?_)
  apply (split_le hm.adm.finite (hx.reg a) (filled.mild (hx.fit.cut a))).trans
  simp only [map_smul, pulse_deg, Pi.smul_apply, smul_eq_mul,
    show wp true (logPrime p*v) 0 false = 0 from rfl, wp_self, mul_zero, add_zero]
  have m := w.pcap.mul hv
  have fee := (hy.fit false).le (D.g_zero_dom ..)
  rw [g_zero, zero_sub] at fee
  rw [sub_eq_add_neg]
  apply (add_le_add le_rfl ((neg_le_neg (pulse_gain h hy hv.nonneg p)).trans
    (show -(_ * _) ≤ logPrime p*v*(s (-4000)*dist Y 0) by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left fee m.nonneg))).trans
  exact ((s.two.mul ((s.cap _).mul ((s.cap _).add ((s.cap _).mul m)))).add
    (m.mul ((s.cap _).mul hy.norm))).atMost _

variable [Radar.BlendAPI]

private theorem axis_haze (hx : D.Torch s X) (hy : D.Torch s Y)
    (hdist : s.Cap 3 (dist X Y)) {v} (hv : 0 ≤ v) :
    Budget (legMeasure G p) (fun z => D.haze (D.radar.axis true p z.2).scope X Y v)
      (s (-3900)) := by
  have a := h.axis_arc w.good true
  have c := a.haze_cost hv hx.fit hy.fit
  simp only [one_mul] at c
  refine ⟨_, fun z => D.haze_nn _ _ (a.sees.valid _) hv, c.1.comp_snd _, ?_,
    Eventually.of_forall fun _ => le_rfl⟩
  rw [integral_fun_snd (fun z => D.haze (D.radar.axis true p z).scope X Y v),
    smul_eq_mul, phaseMeasure_real_univ]
  exact (mul_le_mul_of_nonneg_left c.2 w.pcap.nonneg).trans
    ((w.pcap.mul (((s.const 4).mul (s.cap _)).mul hdist)).atMost _)

variable [SecondCountableTopology G]

private theorem ray_haze (hx : D.Torch s X) (hy : D.Torch s Y)
    (hdist : s.Cap 3 (dist X Y)) {v} (hv : s.Cap (-40) v) :
    Budget (legMeasure G p) (fun z => D.haze (D.radar.ray p r z) X Y (r*v))
      (s (-100)) := by
  have c₁ := (axis_haze h w hx hy hdist hv.nonneg).times w.rcap
  have c₂ := (pulse_shadow h w hx hy hv).times s.two
  have c₃ := w.const ((w.rcap.mul hv).mul (s.cap (-300)))
  have c₄ := (h.dusk_cost w hy).times (s.cap 500)
  apply (((c₁.plus c₂).plus (c₃.plus c₄)).widen (-100)).below
  filter_upwards [h.echo w hx hy (pulse_window (p:=p) hv.nonneg), h.vertical w hy hv.nonneg]
    with z e f
  exact (e f).2

theorem Valid.night (hx : D.Torch s X) (hy : D.Torch s Y)
    (hdist : s.Cap 3 (dist X Y)) :
    Budget (legMeasure G p) (fun z => dist X Y^2 - D.flash (D.radar.ray p r z) X Y t)
      (s (-10)) := by
  let a := r * s (-40)
  have ha : s (-1 + -40) ≤ a := ((s.mul (-1) (-40)).symm.trans_le
    (mul_le_mul_of_nonneg_right w.slope.1 (s.nn _)))
  have pos := (s.pos _).trans_le ha
  have sm : a ≤ s (-30)*t :=
    ((w.rcap.mul (s.cap (-40))).atMost (-30 + -1)).trans
      ((s.mul ..).symm.trans_le (mul_le_mul_of_nonneg_left w.depth (s.nn _)))
  have haze := (ray_haze h w hx hy hdist (s.cap _)).times ((s.const 1).div _ ha)
  apply ((haze.plus (w.const (s.cap (-20)))).widen (-10)).below
  refine Eventually.of_forall fun z => ?_
  rw [← sub_le_iff_le_add, one_div, le_inv_mul_iff₀ pos]
  exact D.melt (h.ray_valid w.good w.rpos z) hdist w.tpos pos.le sm

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Forward estimate

An exceptional ray reading controlled by a relative leg reading.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D}

namespace Deck

open Analysis.Langlands

variable (D : Deck F)

open _root_.MeasureTheory _root_.Filter

variable {s : Scale} {p : Nat.Primes} {r t : ℝ}

def offCost (s : Scale) (p) (r) (X Y) z :=
  s (-300) + s 1 * (2*D.dusk s p r X z + s 500*D.dusk s p r Y z)

variable {D} {X Y : Score2 F.Generic} [F.Sound] [VentAPI]
  (h : D.Valid) (w : FarRay B s p r t)
include h w

theorem Valid.off_cost (hx : D.Torch s X) (hy : D.Torch s Y) :
    Budget (legMeasure G p) (D.offCost s p r X Y) (s (-100)) :=
  ((w.const (s.cap _)).plus ((((h.dusk_cost w hx).times s.two).plus
    ((h.dusk_cost w hy).times (s.cap _))).times (s.cap _))).widen _

variable [SecondCountableTopology G]

private theorem tile_fwd (hx : D.Torch s X) (hy : D.Torch s Y)
    {u} (hu : 0 < u) (n : ℤ) {a b : ℝ} (short : b-a < logPrime p) :
    ∀ᵐ z ∂legMeasure G p,
      let y := phaseLeg (B.phi p) n z
      y.1.toAdd ∈ Set.Ioc a b → 2*t ≤ u * Surface.rayFactor r y →
        D.flash (D.radar.ray p r z) X Y t ≤
          2 * D.flash (D.radar.rel y).scope X Y u + D.offCost s p r X Y z := by
  let f : Age G := (u/2) • Age.box (1/2) a b
  have hf : 0 ≤ f := smul_nonneg (by positivity) (Age.box_nonneg _ _ _)
  have hw : f.InPitch (Set.Icc a b) :=
    ((Age.box_inPitch _ _ _).smul _).mono Set.Ioc_subset_Icc_self
  have hd : Windowed (B.rel f) := ⟨B.rel_nonneg.mpr hf, by
    simpa using (hw.compact (Metric.isBounded_Icc a b))⟩
  filter_upwards [h.echo w hx hy hd, h.relative w hy short hf hw n] with z e he
  intro y hz deep
  have spot := he (Set.Ioc_subset_Icc_self hz)
  have fy : f (phaseLeg (B.phi p) n z) = u/2 := by
    change f y = _
    simp [f, Age.box_apply, hz]
  rw [fy] at spot
  set c := Surface.rayFactor r y
  have cp : 0 ≤ c := spot.nonneg
  have base := D.tintSq_half X Y spot.reads.valid hu
  have big : t ≤ c * (u/2) := by linear_combination deep / 2
  apply le_of_mul_le_mul_left _ (w.tpos.trans_le big)
  apply (D.le_tintSq X Y (h.ray_valid w.good w.rpos z) w.tpos big).trans
  apply (e spot).1.trans
  have le : 1 ≤ c * (u/2) * s 1 :=
    ((s.mul (-1) 1).trans (show s (-1+1) = 1 by simpa using s.zero)).symm.trans_le
      (mul_le_mul_of_nonneg_right (w.depth.trans big) (s.nn _))
  have pos : 0 ≤ 2*D.dusk s p r X z + s 500*D.dusk s p r Y z :=
    add_nonneg (mul_nonneg (by norm_num) (h.dusk_nn w hx z))
      (mul_nonneg (s.nn _) (h.dusk_nn w hy z))
  unfold offCost
  linear_combination c * base + mul_le_mul_of_nonneg_right le pos

theorem Valid.forward (hx : D.Torch s X) (hy : D.Torch s Y)
    {u} (hu : 0 < u) (n : ℤ) :
    ∀ᵐ z ∂legMeasure G p,
      let y := phaseLeg (B.phi p) n z
      2*t ≤ u * Surface.rayFactor r y →
        D.flash (D.radar.ray p r z) X Y t ≤
          2 * D.flash (D.radar.rel y).scope X Y u + D.offCost s p r X Y z := by
  have lp := logPrime_pos p
  have short (a : ℝ) : (a + logPrime p/2)-a < logPrime p := by linarith
  filter_upwards [ae_all_iff.mpr (fun a : ℚ => tile_fwd h w hx hy hu n (short a))]
    with z hz
  intro y
  obtain ⟨a, ha, hb⟩ := exists_rat_btwn (show y.1.toAdd-logPrime p/2 < y.1.toAdd by linarith)
  exact hz a ⟨hb, (sub_lt_iff_lt_add.mp ha).le⟩

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Pump
