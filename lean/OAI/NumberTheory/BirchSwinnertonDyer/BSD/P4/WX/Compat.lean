module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep

/-!
# Compatibility at the bead in a general window

Coefficient arrows given by station operations on ambient rooms.
Push along a glass if needed (`pushXMap`).
Cut to the bead slot and take sections in nominal degree.
The result matches the bead-family arrow in the calibrated gauge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 Bead LegTwist SharedCat

variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I)
variable (s : Spec)
variable (v w : Wrd Unit) (M : Matrix w.ι v.ι ℤ)

abbrev beadWord (v : Wrd Unit) (_ : W.α) := v.reaxis fun _ => r

abbrev hubCoeff : (hub C).α → WOp v w :=
  fun _ => (WAtom.coeff v w M).op

abbrev beadCoeff (i) : WOp (W.beadWord r v i) (W.beadWord r w i) :=
  (WAtom.coeff (W.beadWord r v i) (W.beadWord r w i) M).op

variable (k : (hub C).station.WorksCoeff (fun _ => v) (fun _ => w) (fun _ => M))
variable (l : W.station.WorksCoeff (W.beadWord r v) (W.beadWord r w) (fun _ => M))

include k l

lemma beadCoeff_matches :
    (W.beadStep h r).Matches [] []
      (x := fun _ => v) (y := fun _ => w)
      (hubCoeff v w M) (W.beadCoeff r v w M) :=
  .of_works k l (fun _ => rfl) (fun _ _ _ _ => HEq.rfl)

abbrev hubMatrix (C : Context) (v w : Wrd Unit) (M : Matrix w.ι v.ι ℤ) :
    hubX C v ⟶ hubX C w :=
  (hub C).station.ofMatrix (fun _ => v) (fun _ => w) (fun _ => M)

abbrev beadMatrix :=
  W.station.ofMatrix (W.beadWord r v) (W.beadWord r w) (fun _ => M)

abbrev hopWord (g : Glass C.R) (v : Wrd Unit) :=
  (W.beadStep h r).hopX (x := fun _ => v) (y := W.beadWord r v) g
    (C.model.valid (hub_light C) (hub C).allows (.const ..)) rfl

lemma beadMatrix_hop (g : Glass C.R) :
    (W.hopWord h r g v).NatRel (W.hopWord h r g w)
      (hubMatrix C v w M) (W.pushXMap g (W.beadMatrix r v w M)) :=
  (((W.beadCoeff_matches h r v w M k l).natRelX k.has l.has rfl rfl).seq
    (W.pushXMap_natRel g (W.beadMatrix r v w M))).of_same
      (Step.same_hopX ..) (Step.same_hopX ..)

/-- Ambient arrow at clear: push and act at the bead slot box. -/
abbrev beadAction (g : Glass C.R) (τ : ℕ)
    {x y : W.α → Wrd W.I} (f : W.XG (.clear _) x ⟶ W.XG (.clear _) y) :=
  (Γmap (QSlot.map [W.beadCut h r s τ] (W.pushXMap g f))).app (base W.ref)

lemma beadBoxRep_matrix {g : Glass C.R} (hg : W.Loose g) (τ : ℕ)
    (m : (family C s).word v τ 0 ⟶ (family C s).word w τ 0)
    (rel : (boxRep C s v τ).Rel (boxRep C s w τ)
      (deskAction C s τ (hubMatrix C v w M)) m) :
    (W.beadBoxRep h r s v τ hg).Rel (W.beadBoxRep h r s w τ hg)
      (W.beadAction h r s g τ (W.beadMatrix r v w M)) ((W.beadFun h r g).map m) :=
  (W.beadBox_along h r s v τ hg).rel (W.beadBox_along h r s w τ hg) rel
    ((W.beadStep h r).hop_nat (hub_blank ..) (W.beadTray_blankG h r s v τ hg)
      (W.match_beadTray ..) (hub_blank ..) (W.beadTray_blankG h r s w τ hg)
      (W.match_beadTray ..) (W.beadMatrix_hop h r v w M k l g)
      (W.beadStep h r).tm_base)

omit k l

variable {g : Glass C.R}

lemma beadAction_clear (τ : ℕ)
    {x y : W.α → Wrd W.I} (f : W.XG (.clear _) x ⟶ W.XG (.clear _) y) :
    W.beadAction h r s (.clear _) τ f =
      (Γmap (QSlot.map [W.beadCut h r s τ] f)).app (base W.ref) := by
  rw [beadAction, pushXMap_clear]

lemma beadBoxRep_pmap (V Y : Primary) (f : Coeff.GeoMap V.obj Y.obj) (c)
    (τ) (hg : W.Loose g) :
    (W.beadBoxRep h r s (plus V c) τ hg).Rel (W.beadBoxRep h r s (plus Y c) τ hg)
      (W.beadAction h r s g τ (W.beadGeo r V Y f c))
      ((W.beadFun h r g).map ((family C s).pmap V Y f c τ)) :=
  W.beadBoxRep_matrix h r s (plus V c) (plus Y c) f.matrix
    ((hub C).beadPlus_geo (hub_light C) () V Y f c)
    (W.beadPlus_geo h r V Y f c)
    hg τ _ (boxRep_pmap ..)

lemma beadBoxRep_asc (V : Primary) (τ) (hg : W.Loose g) :
    (W.beadBoxRep h r s (plus V s.lo) τ hg).Rel (W.beadBoxRep h r s (plus V s.hi) τ hg)
      (W.beadAction h r s g τ (W.beadAsc r s V))
      ((W.beadFun h r g).map ((family C s).asc V τ)) :=
  W.beadBoxRep_matrix h r s (plus V s.lo) (plus V s.hi) 1
    ((hub C).beadPlus_cutoff (hub_light C) () s V)
    (W.beadPlus_cutoff h r s V)
    hg τ _ (boxRep_asc ..)

lemma beadBoxRep_punit (c) (τ) (hg : W.Loose g) :
    (W.beadBoxRep h r s (plus .unit c) τ hg).Rel (W.beadBoxRep h r s 1 τ hg)
      (W.beadAction h r s g τ (W.beadUnit h r c).hom)
      ((W.beadFun h r g).map ((family C s).punit c τ).hom) :=
  W.beadBoxRep_matrix h r s (plus .unit c) 1 1
    ((hub C).beadPlus_unit_out (hub_light C) () c)
    (W.beadPlus_unit_out h r c)
    hg τ _ (boxRep_unit ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
