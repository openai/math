module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.DressHub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hop

/-!
# Captures and representatives for bead families

Any light window, with one selected axis. Fixed Spec, word, multiplicity;
nominal twist with any fixed background. Works through any glass where
leg cuts are allowed (`Loose`; e.g. integrally at bounded budget,
or rationally).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 _root_.CategoryTheory CategoryTheory Log Bead

@[expose] public noncomputable section

namespace WX

variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec)
  (w : Wrd Unit)

abbrev beadDress (τ : ℕ) (L : Leg) (i) :=
  (W.beadAt r s i).dress w τ L

abbrev beadFun (g : Glass C.R) : Hub C ⥤ W.vpG g :=
  (W.beadStep h r).hopF g

abbrev beadVP (g : Glass C.R) (τ : ℕ := 1) (L : Leg := 0) :=
  (W.beadFun h r g).obj ((family C s).word w τ L)

variable (τ : ℕ) (L : Leg) {g : Glass C.R} (hg : W.Loose g)
variable {d : W.T} (hd : d = W.beadBase h r L)

include hd hg

theorem bead_sees (i : W.α) :
    ((W.beadTray h r s w τ).box d).SeesG g i (W.beadDress r s w τ L i) where
  blank := W.beadTray_blankG h r s w τ hg
  valid := Bead.valid _ _ _ _
  subset := Set.singleton_subset_iff.mpr (W.beadAt_mem ..)
  addr := W.beadTray_addr h r s w τ hd i

omit hg in
theorem match_bead {e} (he : e = hubBase C L) :
    (W.beadStep h r).MatchBox ((tray C s w τ).box e)
      ((W.beadTray h r s w τ).box d) :=
  (W.match_beadTray h r s w τ).box (by rw [he,hd,beadStep_hubBase])

theorem bead_captures :
    ((W.beadTray h r s w τ).box d).CapturesG g (W.beadDress r s w τ L) where
  sound := by subst d; exact W.beadTray_soundG h r s w τ hg L
  sees := W.bead_sees h r s w τ L hg hd

/-- Our selected representative by the bead family VP. -/
noncomputable def beadRep (hg : W.Loose g) (hd : d = W.beadBase h r L) :
    RepBy (((W.beadTray h r s w τ).box d).secG g) (W.beadVP h r s w g τ L) :=
  (W.beadStep h r).hopRep (hub_blank ..) (W.beadTray_blankG h r s w τ hg)
    (W.match_bead h r s w τ L hd rfl) (hubRep C s w τ L rfl)

/-- It matches hub transport, with either side's twist expressed flexibly. -/
theorem bead_along {e} (he : e = hubBase C L) :
    (hubRep C s w τ L he).Along (W.beadFun h r g) (W.beadRep h r s w τ L hg hd)
      ((W.beadStep h r).hop (hub_blank ..) (W.beadTray_blankG h r s w τ hg)
        (W.match_bead h r s w τ L hd he)) := by
  subst e
  exact (W.beadStep h r).along_hop ..

end WX

namespace Bead

variable (C : Context) (s : Spec) (w : Wrd Unit) (τ : ℕ) (L : Leg)
  {e : (hub C).T} (he : e = hubBase C L)
include he

theorem hub_captures :
    ((tray C s w τ).box e).Captures ((hub C).beadDress () s w τ L) where
  sound := hub_sound ..
  sees := hub_sees C s w τ L he

theorem hub_calibrated :
    (hub_captures C s w τ L he).Calibrated (hubRep C s w τ L he) where
  raw _ := rfl
  ray x := by
    have h := congrArg (RepBy.ray (VP.eval x)) (hub_see C s w τ L he x)
    exact h.trans (RepBy.ray_change ..)

theorem hub_strict : (hub_captures C s w τ L he).Strict :=
  WX.Box.CapturesG.strict_of_calibrated _
    (hub_calibrated C s w τ L he)
    ((family C s).word_concrete ..)

end Bead

namespace WX

variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec)
  (w : Wrd Unit) (τ : ℕ) (L : Leg) {g : Glass C.R} (hg : W.Loose g)
  {d : W.T} (hd : d = W.beadBase h r L)

theorem bead_calibrated :
    (W.bead_captures h r s w τ L hg hd).Calibrated (W.beadRep h r s w τ L hg hd) :=
  ((hub_calibrated C s w τ L rfl).more g).step
    (W.match_bead h r s w τ L hd rfl)
    (W.beadTray_blankG h r s w τ hg)

theorem beadVP_concrete (g : Glass C.R) :
    (W.beadVP h r s w g τ L).IsConcrete := by
  let y := (g.pushVP (hub C)).obj ((family C s).word w τ L)
  have hy : y.IsConcrete := g.map.isConcrete _ ((family C s).word_concrete ..)
  exact y.license_pull hy _ (W.beadStep h r).linLe.le

theorem bead_strict : (W.bead_captures h r s w τ L hg hd).Strict :=
  (W.bead_captures h r s w τ L hg hd).strict_of_calibrated
    (W.bead_calibrated h r s w τ L hg hd) (W.beadVP_concrete ..)

theorem bead_see (i) :
    (W.bead_sees h r s w τ L hg hd i).see =
      (W.beadRep h r s w τ L hg hd).change (VP.eval i) :=
  (RepBy.ray_inj (VP.eval i)).mp
    (((W.bead_calibrated h r s w τ L hg hd).ray i).trans
      (RepBy.ray_change ..).symm)

/-- At the base. -/
abbrev beadBoxRep (hg : W.Loose g) :
    RepBy ((W.beadBox h r s w τ).secG g) (W.beadVP h r s w g τ) :=
  W.beadRep h r s w τ 0 hg (W.beadBase_zero ..).symm

theorem beadBox_captures (hg : W.Loose g) :
    (W.beadBox h r s w τ).CapturesG g (W.beadDress r s w τ 0) :=
  W.bead_captures h r s w τ 0 hg (W.beadBase_zero ..).symm

theorem beadBox_calibrated :
    (W.beadBox_captures h r s w τ hg).Calibrated (W.beadBoxRep h r s w τ hg) :=
  W.bead_calibrated h r s w τ 0 hg (W.beadBase_zero ..).symm

theorem beadBox_strict : (W.beadBox_captures h r s w τ hg).Strict :=
  W.bead_strict h r s w τ 0 hg (W.beadBase_zero ..).symm

theorem beadBox_along :
    (boxRep C s w τ).Along (W.beadFun h r g) (W.beadBoxRep h r s w τ hg)
      ((W.beadStep h r).hop (hub_blank ..) (W.beadTray_blankG h r s w τ hg)
        (W.match_beadBox h r s w τ)) :=
  W.bead_along h r s w τ 0 hg (W.beadBase_zero ..).symm
    ((hub C).beadBase_zero ..).symm

abbrev beadLayerRep (hg : W.Loose g) :
    RepBy (((W.beadTray h r s w).box
      (LegTwist.base W.ref - (W.beadCut h r s).val)).secG g)
      (W.beadVP h r s w g 1 (-s.leg)) :=
  W.beadRep h r s w 1 (-s.leg) hg (W.beadBase_neg ..).symm

end WX
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
