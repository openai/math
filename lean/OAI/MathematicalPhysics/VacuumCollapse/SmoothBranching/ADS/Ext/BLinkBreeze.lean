module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Estimate

/-!
# Prices under background tolerance

In a pen satisfying `Snap.Ready`, replacing the nominal metric within
the tolerance preserves health in the sense of `Logic.Background`. We
compare values, inverses, volumes, and the first two derivatives. Standard
prices with a bonus on the differences (`Logic.PairPay`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

open ZoomCalc

namespace Logic

variable [Zoom] {w d : ℝ} {g g' : KM}

/-- Cost of inverse. -/
theorem PairPay.matrix_inv (h : PairPay d (-w) g g') (hw : 0 ≤ w)
    (hg : Background w g) (hg' : Background w g') :
    PairPay d (-(10*w)) g⁻¹ g'⁻¹ := by
  have hm : (PairPay.rel hw d).mat 1 g g' := by
    change ∀ i j, PairPay d (-(↑(1:ℕ)*w)) (g i j) (g' i j)
    rw [Nat.cast_one, one_mul]
    exact h.entry
  have ha := (PairPay.rel hw d).adjugate hm
  rw [Fintype.card_fin, mul_one] at ha
  change ∀ i j, PairPay d (-(↑(4:ℕ)*w)) (g.adjugate i j) (g'.adjugate i j) at ha
  rw [Nat.cast_ofNat] at ha
  rw [Matrix.inv_def g, Matrix.inv_def g', Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact matrix fun i j => ((h.det_inv hw hg hg').mul (ha i j)).mono (by linarith only)

/-- Persistence of health under small increments. -/
theorem PairPay.background (h : PairPay d (-w) g g') (hw : 0 ≤ w)
    (hd : 5*w < d) (hs : g.IsSymm) (hg' : Background w g') :
    Background w g := by
  have hdet : High w (g.det.re - g'.det.re) := by
    rw [← KC.sub_re]
    exact (h.det hw).diff.re.high (by linarith only [hd])
  refine ⟨hs, h.left, ?_, ?_⟩
  · have hh := hdet.abs_lt hg'.lower
    rw [abs_of_neg hg'.negative, ← zero_sub, abs_lt] at hh
    exact (sub_lt_sub_iff_right _).mp hh.2
  · simpa only [add_sub_cancel] using hg'.lower.add hdet

end Logic

namespace Pen.Snap
open Logic Ultra DSL

variable [Zoom] {k : Key} {s : Staff} {p : Snap s K} {g : MF}

theorem Ready.background_nominal (h : p.Ready k) (x : K4) :
    Background (k.w 0) (p.nominal x) := by
  rcases h with ⟨_, _, r, _, P, _, v, h, rfl⟩
  have hn := (h.good.stave.legal v).nominal
  have d : ((P v).nominal x).det.re = ((P v).nom x).det := by
    have he : ((P v).nominal x).det = KC.ofK ((P v).nom x).det :=
      ((algebraMap K KC).map_det _).symm
    rw [he, KC.ofK_re]
  refine Background.mono ?_ h.aligned.entry
  exact ⟨(hn.symm x).map _, fun i j => (hn.price x i j).ofK,
    d.symm ▸ hn.det_neg x, d.symm ▸ hn.det_low x⟩

/-- Estimates on value, inverse and volume. -/
structure Breeze (k : Key) (p : Snap s K) (g : MF) (x : K4) : Prop where
  background : Background (k.w 0) (g x)
  nominal : Background (k.w 0) (p.nominal x)
  value : PairPay (k.w 700000) (-k.w 0) (g x) (p.nominal x)
  inv : PairPay (k.w 700000) (-k.w 1) (g x)⁻¹ (p.nominal x)⁻¹
  vol : PairPay (k.w 700000) (-k.w 1) (Raw.vol g x) (Raw.vol p.nominal x)

private theorem windPair {i : ℕ} {g m : KM}
    (hm : Price (-k.w i) m) (h : Price (k.w 700000) (g - m)) :
    PairPay (k.w 700000) (-k.w i) g m := by
  have hw := neg_nonpos.mpr (k.pos i).le
  refine ⟨?_, hm, h.mono (add_le_of_nonpos_left hw)⟩
  simpa only [add_sub_cancel] using hm.add (h.mono (hw.trans (k.pos _).le))

theorem Ready.breeze_point (h : p.Ready k) {x : K4}
    (hp : Price (k.w 700000) (g x - p.nominal x)) (hs : (g x).IsSymm) :
    Breeze k p g x := by
  have h0 := k.pos 0
  have hd := k.gap 0 1 (by decide) (by decide)
  have hd' : 5*k.w 0 < k.w 700000 :=
    lt_of_lt_of_le (by linarith only [hd, h0]) (k.mono (show 1 ≤ 700000 by decide))
  have hm := h.background_nominal x
  have he := windPair hm.price hp
  have hg := he.background h0.le hd' hs hm
  exact ⟨hg, hm, he,
    (he.matrix_inv h0.le hg hm).mono (by linarith only [hd, h0]),
    (he.root h0.le hg hm).mono (by linarith only [hd, h0])⟩

theorem Ready.breeze (h : p.Ready k) (hw : Weather k p g)
    {x : K4} (hx : x ∈ p.area) (hs : (g x).IsSymm) :
    Breeze k p g x :=
  h.breeze_point (hw.value x hx) hs

variable [ArcTheory]

/-- Estimates on first and second partials, still with a bonus. -/
structure Wind (k : Key) (p : Snap s K) (g : MF) (x : K4) : Prop where
  first (i) : PairPay (k.w 700000) (-k.w 1)
    (partialMetric i g x) (partialMetric i p.nominal x)
  second (i j) : PairPay (k.w 700000) (-k.w 1)
    (partialMetric i (partialMetric j g) x) (partialMetric i (partialMetric j p.nominal) x)

/-- Use with `h.nominal_uniform` for the regularity hypothesis. -/
theorem Ready.wind (h : p.Ready k) (hu : UniformZ (k.w 0) p.nominal)
    (hw : Weather k p g) {x : K4} (hx : x ∈ p.area) : Wind k p g x := by
  have hh := hu.hol x
  have hv (i) : Price 0 (Pi.single i 1 : K4) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  have h0 := k.pos 0
  have hd := k.gap 0 1 (by decide) (by decide)
  have h₁ (i y) (hy : y ∈ disc (k.w 0) x) :=
    hh.price_difZ_disc (fun z _ => (h.background_nominal z).price) hy (hv i)
  have h₂ (i j) :=
    (hh.hol_difZ_const (.disc _ _) _).price_difZ_disc (h₁ j) mem_disc_self (hv i)
  exact ⟨
    fun i => windPair ((h₁ i x mem_disc_self).mono (by linarith only [hd, h0])) (hw.first x hx i),
    fun i j => windPair ((h₂ i j).mono (by linarith only [hd, h0])) (hw.second x hx i j)⟩

end Pen.Snap

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
