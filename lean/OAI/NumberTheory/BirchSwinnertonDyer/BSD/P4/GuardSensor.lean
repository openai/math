module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AwaySite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh

/-!
# Pin inversion after a sensor change

Lift the away-from-support pin result to the integral model
postcomposed with that coefficient change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log

variable {I α : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}

lemma Station.Has.pin_iso
    {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {D : Dial b I T} {S : Station R B D} {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}
    (hf : S.Has [] 0 f) {ps}
    (hx : S.Slot ps x) (hy : S.Slot ps y) (s : Sonde R b B)
    (hi : ∀ d, IsIso (hf.actSlot hx hy d s)) :
    IsIso ((Sh.push (Obj.change s.change)).map (QSlot.map ps (S.evalX0 f))) := by
  refine (hx.scan.pm.toIsSheaf.push _).isIso_of_high (hy.scan.pm.toIsSheaf.push _)
    (.of_forall fun d => ?_)
  have e := (hx.scan.ap_eq_iff hy.scan _ _).mp (hf.ap_actSlot hx hy d) s
  rw [← isIso_comp_left_iff ((Sh.Γpush _ _).hom.app d),
    ← NatTrans.comp_app, ← Sh.Γpush_naturality, NatTrans.comp_app, isIso_comp_right_iff,
    Functor.whiskerRight_app]
  have h := (isIso_comp_left_iff ((hx.scan.test s).app d).hom (hf.actSlot hx hy d s)).mpr (hi d)
  rw [← e, isIso_comp_right_iff] at h
  exact h

open P3

lemma Model.sensor_pin_iso (M : Model R) (a : Letter) (j : I)
    {c d : α → ℝ} (hh : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (fun i => .ins a j (c i)))
    (hd : M.Valid b B (fun i => .ins a j (d i)))
    {w} (hw : M.Valid b B w)
    (p : Cut (Ctrl b.u Pole)) (s : Sonde R b B)
    (away : (ordinary (RefinedPole s.p) (p.val s.i)).here = 0) :
    IsIso ((Sh.push (Obj.change s.change)).map
      (QSlot.map [unaryCut j p]
        ((M.station b B).evalX0 (fun i => (WOp.cutoff a j (c i) (d i)).right (w i))))) := by
  have f := (M.distance j hh hc hd).right hw
  refine f.has.pin_iso (M.single (hc.mul hw) _) (M.single (hd.mul hw) _) s fun t => ?_

  change IsIso (((WOp.fair_cutoff j (hh s.i)).right (w s.i)).app s.sense
    [(s.tw (.ord b I)).cut ((Dial.ord b I).cut (unaryCut j p))] (s.tw (.ord b I) t))
  rw [Sonde.tw_cut_unaryCut]
  exact WOp.iso_cutoff_right _ _ (s := p.atIndex s.i) away (hh _) _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
