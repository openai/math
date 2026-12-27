module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture

/-!
# Compatibility of bead gauges through glass changes

This is immediate from calibration when reading bead representatives.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 _root_.CategoryTheory CategoryTheory Log Bead

variable {C : Context} {W : WX C} {g : Glass C.R}

theorem Box.CapturesG.Calibrated.unique {x : W.Box} {D : W.α → Dress C}
    {h : x.CapturesG g D} {v : W.vpG g} {r s : RepBy (x.secG g) v}
    (a : h.Calibrated r) (b : h.Calibrated s) : r = s := by
  have e : (r.cmp s).hom = 𝟙 _ := by
    ext i : 1
    exact a.cmp b i
  exact (r.eq_iff s).mpr (e ▸ r.rel_cmp s)

variable (W) (h : W.b.Light) (r : W.I) (s : Spec) (w : Wrd Unit) (τ : ℕ)

theorem more_beadBoxRep (hg : W.Loose g) (k : g.Over) (hk : W.Loose (g.trans k)) :
    (W.beadBox h r s w τ).moreRep k (W.beadBoxRep h r s w τ hg) =
      W.beadBoxRep h r s w τ hk :=
  ((W.beadBox_calibrated h r s w τ hg).more k).unique (W.beadBox_calibrated h r s w τ hk)


theorem fromHub_beadBoxRep (hg : (hub C).Loose g) (kv : W.Loose g) :
    (W.beadStep h r).stepRep
      ((hub C).beadTray_blankG (hub_light C) () s w τ hg)
      (W.beadTray_blankG h r s w τ kv)
      ((W.beadStep h r).match_beadBox (hub_light C) () s w h τ)
      ((hub C).beadBoxRep (hub_light C) () s w τ hg) =
      W.beadBoxRep h r s w τ kv :=
  (((hub C).beadBox_calibrated (hub_light C) () s w τ hg).step _ _).unique
    (W.beadBox_calibrated h r s w τ kv)

/-- At the hub, for reaxis-literal words we may compute by the initial
representative through a glass. -/
theorem through_one (hg : (hub C).Loose g) :
    (box C s 1 τ).moreRep (g := .clear _) g (boxRep C s 1 τ) =
      (hub C).beadBoxRep (hub_light C) () s 1 τ hg :=
  ((hub_calibrated C s 1 τ 0 ((hub C).beadBase_zero ..).symm).more g).unique
    ((hub C).beadBox_calibrated (hub_light C) () s 1 τ hg)

variable (V : Primary) (c : ℝ)

theorem through_plus (hg : (hub C).Loose g) :
    (box C s (plus V c) τ).moreRep (g := .clear _) g (boxRep C s (plus V c) τ) =
      (hub C).beadBoxRep (hub_light C) () s (plus V c) τ hg :=
  ((hub_calibrated C s (plus V c) τ 0 ((hub C).beadBase_zero ..).symm).more g).unique
    ((hub C).beadBox_calibrated (hub_light C) () s (plus V c) τ hg)

theorem through_minus (hg : (hub C).Loose g) :
    (box C s (minus V c) τ).moreRep (g := .clear _) g (boxRep C s (minus V c) τ) =
      (hub C).beadBoxRep (hub_light C) () s (minus V c) τ hg :=
  ((hub_calibrated C s (minus V c) τ 0 ((hub C).beadBase_zero ..).symm).more g).unique
    ((hub C).beadBox_calibrated (hub_light C) () s (minus V c) τ hg)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
