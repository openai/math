module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchVP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde.ScalarAccessor

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BreezeAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SingleCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Stamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-!
# Recovering the unary wire in the family scalar scan

The family rectangle comparison computes the wire representation
at nonnegative width, compatibly through sensors by the unary
wire-in-rectangle (`wireTxn_rect`). This controls all archimedean
slots through `HasArch`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain

attribute [local instance 2000] Preorder.smallCategory
open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat Log

variable {α : Type} (R : Realization) [R.World]
variable (b : Budget α) (B : α → AxBlock ℝ Unit)
variable (P : Ctrl b.u Pole)

private abbrev axes (i) := ((B i).map phy).ord

omit [R.World] in
private lemma wire_box (i : α) :
    Box.single (realAxis ((B i).k ())) (P i) = R.frectBox b (axes B) (solo P) i := by
  have e : (axes B i).k = AxBlock.spot (realAxis ((B i).k ())) := by ext; rfl
  have a : (fun j => solo P j i) = solo (P i) := by ext; simp
  change _ = Box.window R.ref (axes B i).k (fun j => solo P j i)
  rw [e,a,solo_win]

private def deckIso :
    R.wireVP b B P ≅ (R.frectDeck b (axes B)).obj (solo P) :=
  let e := funext (wire_box R b B P)
  let g := R.frectFits b (axes B) (solo P)
  let f := e.symm ▸ g
  { hom := R.cert.map f g e.le
    inv := R.cert.map g f e.ge
    hom_inv_id := (R.cert.map_map f g f e.le e.ge).trans (R.cert.map_id _)
    inv_hom_id := (R.cert.map_map g f g e.ge e.le).trans (R.cert.map_id _) }

private abbrev g (v : Vec (R.smallWireVP b B P)) :=
  (v.push (R.enlargeHouse b B)).ap (deckIso R b B P).hom

private lemma g_eval (k : Sonde R b B) (v) :
    Vec.push (VP.evalOver k.i) (g R b B P v) =
      R.stamp (B := axes B k.i) (i := ()) rfl (wire_box R b B P k.i) (k.sampleWire v) := rfl

variable (hw : 0 ≤ mass P)

private def wireIso :
    (reps _).obj (R.wireVP b B P) ≅ (Γ (Plain R b B)).obj ((Dial.ord b Unit).axis P) :=
  (reps _).mapIso (deckIso R b B P) ≪≫
    (R.frectIso b (axes B) (solo P) (by simpa)).symm

private lemma wireIso_fromSmall (v) :
    Scan.fromSmall (wireIso R b B P hw).hom v =
      R.frectPt b (axes B) (solo P) (by simpa) (g R b B P v) := by
  unfold Scan.fromSmall wireIso
  erw [Iso.trans_hom, Functor.mapIso_hom, Vec.ap_comp, Vec.push_ap]
  rfl

private lemma through_wire (k : Sonde R b B) (v) :
    ((scan R b B).test k).pt (Scan.fromSmall (wireIso R b B P hw).hom v) =
      k.sense.breeze.pt (P k.i) (k.sampleWire v) := by
  have test (x) : ((scan R b B).test k).pt x =
      k.sense.basePt (((R.refine k.p).senseTxn b (fun i => (B i).map phy) k.n k.i).pt x) := by
    exact k.pt_scalarTest x
  rw [wireIso_fromSmall, k.sense.breeze_eq, k.sense.breezeCore_pt, test,
    Refinement.senseTxn_pt, Refinement.pointTxn_pt]
  erw [R.eval_frectPt b (axes B), g_eval R b B P k, R.reduce_rectPt,
    R.wireTxn_rect _ _ (wire_box R b B P k.i)]
  rfl

public theorem hasArchCore : (scan R b B).HasArch where
  wire P hw := ⟨wireIso R b B P hw, through_wire R b B P hw⟩
  desc {_ _ _ _} _ k :=
    Txn.descends _ (k.rays_tw _) (scan R b B).pm.toIsWeak
      (k.sense.isPMat 1).toIsWeak (scan R b B).pm.conc_high
      ((frame R b B).regular_single (scan R b B).pm.toIsSheaf _)
      (QSlot.regular_singleton.mpr (k.sense.reg 1 _)) (fun _ => Iff.rfl)
  critical {s t z} h := by
    apply (frame R b B).critical (scan R b B).pm.toIsSheaf
    change (Twist.unary (S := Ctrl b.u Seam) () (s.τArch t)).width () = _
    simp [h.eq, Ctrl.mass_τArch]
    ext i
    change _ = ((_ : ℝ) • Pole.H).width
    rw [Pole.width_smul, Pole.width_H, mul_one]
  inert {s t Q Q' z} h h' l := by
    let c : Cut (Ctrl b.u Pole) := ⟨(t-s)⁺ • Ctrl.const _ Pole.H,
      fun i => smul_nonneg (posPart_nonneg _) Pole.H_nonneg⟩
    rw [show z = unaryCut () c from Subtype.ext h.eq]
    apply (frame R b B).inert (scan R b B).pm.toIsSheaf _ l
    intro i
    rw [Pole.apart_def]
    intro x
    by_cases a : x ∈ Label.baseSet (.infinite ())
    · obtain ⟨y,hy,rfl⟩ := a
      let y' : PlaceOver (.infinite ()) := ⟨y,hy⟩
      right
      change Q' i y'.lab - Q i y'.lab = _
      rw [h.aligned,h'.aligned,sub_self]
    · left
      simp [c,Pole.H,Pole.atBase_apply,a]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain
