module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftPure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TintsAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Runs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WeftCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpsAvail

/-!
# Sensor comparison for a woven product
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log

namespace Sense

open P3
open scoped Kronecker

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

section
variable {x y : Wrd I} (w : WW.Weave x y) (ps : List (Cut (STw p I)))

abbrev slotWeave : S.slot x ps ⟶ S.slot y ps :=
  (((WOp.weave w).eval S ps).relax (by simp)).nat

lemma tints_weave (i : I) :
    S.Tints i (S.slotWeave w ps) (w.mat.castInt _) := by
  have dye : S.Dyed i x y w.mat (w.mat.castInt _) := by
    unfold Dyed
    have he : ((w.mat.castInt (Brume p)).map (Brume.red p S.n)).map S.per.incl =
        w.mat.castInt S.per.L := by ext; simp
    rw [he]
    exact (w.uniform.act _).symm
  exact Tints.eval (by simp [WOp.Single]) ((WOp.weave_avail w).ready S) dye (by
    ext; simp [WOp.testMat]) _

end

private lemma inverse_pt {D : Type*} [Category* D] [HasVectors D] {X Y : D}
    (f : X ≅ Y) {a : Vec X} {b : Vec Y} (h : a.ap f.hom = b) : b.ap f.inv = a := by
  rw [← h, ← Vec.ap_comp, f.hom_inv_id, Vec.ap_id]

section
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

variable (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C)
    (hd : Disjoint S.B.s B.s)
variable {x x' : Wrd I} {z : Wrd J}
variable {ps : List (Cut (STw p I))} {ms : List (Cut (STw p J))} {qs : List (Cut (STw p K))}

variable (d : (S.stack e l h k hd x z).Descends ps ms qs)
    (d' : (S.stack e l h k hd x' z).Descends ps ms qs)
variable {y y' : Wrd K}
variable (w : WW.Weave (x.reaxis e * z.reaxis l) y)
    (w' : WW.Weave (x'.reaxis e * z.reaxis l) y')

abbrev woven (a : Pt (S.slot x ps)) (b : Pt ((S.withB B).slot z ms)) :
    Pt ((S.withB C).slot y qs) :=
  (((S.stack e l h k hd x z).qslot d).pt a b).ap ((S.withB C).slotWeave w qs)

lemma linear_woven (b) : Pt.Linear (Obj.change (S.enlarge h.subset))
    (fun a => S.woven e l h k hd d w a b) := by
  let sys := (R.refine p).palettePlus S.n
  let P := sys.kron ⟨h.subset, k.subset, hd⟩
  let r := RawOver.enlargeReindex (sys.mono h.subset)
  exact (((S.stack e l h k hd x z).qslot d).linear_day_right (P.biRUnit r).inv
    (inverse_pt ((P.biRUnit r).app _) (P.vec_runit r _)) b).ap _

lemma flow_woven (b) (rays : ∀ d,
    ((LegTwist.joinMap S.ref e l).right d).Rays S.rays (S.withB C).rays) :
    Pt.Flow S.rays (S.withB C).rays (fun a => S.woven e l h k hd d w a b) :=
  (((S.stack e l h k hd x z).qslot d).flow_right b (rays _)).trans (Pt.flow_ap _ _)

lemma woven_tints
    (rx : QSlot.Regular (S.X x) ps)
    (rx' : QSlot.Regular (S.X x') ps)
    (rz : QSlot.Regular ((S.withB B).X z) ms)
    (ry : QSlot.Regular ((S.withB C).X (x.reaxis e * z.reaxis l)) qs)
    (ry' : QSlot.Regular ((S.withB C).X (x'.reaxis e * z.reaxis l)) qs)
    {i : I} (m : S.Moored ps i) (m' : (S.withB C).Moored qs (e i))
    {M} {f : S.slot x ps ⟶ S.slot x' ps}
    {N} {g : (S.withB C).slot y qs ⟶ (S.withB C).slot y' qs}
    (hf : S.Tints i f M)
    (hg : (S.withB C).Tints (e i) g N)
    (eqn : N.submatrix w'.e w.e = M ⊗ₖ 1)
    (a b) :
    (S.woven e l h k hd d w a b).ap g =
      S.woven e l h k hd d' w' (a.ap f) b := by
  let j := ((S.withB C).slotWeave w qs ≫ g) ≫ (S.withB C).slotWeave w'.symm qs
  have tg := ((S.withB C).tints_weave w qs _).comp hg
  have tj : (S.withB C).Tints (e i) j (M ⊗ₖ 1) := by
    refine (tg.comp ((S.withB C).tints_weave ..)).congr ?_
    rw [w.mul_cast_mat, w'.symm.cast_mat_mul, ← eqn]
    rfl
  have eq : (S.withB C).slotWeave w qs ≫ g = j ≫ (S.withB C).slotWeave w' qs := by
    refine tg.unique ((tj.comp ((S.withB C).tints_weave ..)).congr ?_) m'
    rw [← eqn,w'.cast_mat_mul,w.mul_cast_mat]
    ext
    simp
  have rel := (S.tints_stack_left e l h k hd rx rz d d' ry rx' ry' m m' hf tj).pt a b
  rw [Pt.ap_id] at rel
  unfold woven
  rw [← Pt.ap_comp,eq,Pt.ap_comp,rel]

end


end Sense

namespace WX

variable {C : Context} {W : WX C}

private lemma test_weave
    {x y : W.α → Wrd W.I} {ps : List (Cut W.T)}
    (hx : (⟨x,ps⟩ : W.Tray).Solid) (hy : (⟨y,ps⟩ : W.Tray).Solid)
    (w : ∀ i, WW.Weave (x i) (y i)) (t : W.Probe)
    (a : Pt (⟨x,ps⟩ : W.Tray).slot) :
    (hy.test t).pt (a.ap (QSlot.map ps (W.station.weaveMap w))) =
      ((hx.test t).pt a).ap (t.sense.slotWeave (w t.i) (t.cuts W.dial ps)) := by
  have rel := ((Station.Slot.has_weave hx hy w).rel t).relax le_rfl
    (show STw.ofTT _ _ ≤ 0 from by simp) (.zero _)
  refine (congrArg (hy.test t).pt (Station.Slot.pt_weave hx hy w a).symm).trans ?_
  have e := (rel.nat.pt a).symm
  rw [Sat.ap_nat, Sat.relax_refl] at e
  exact e

namespace Limb.QWeft
variable {L M : W.Limb}
variable {x : L.wx.Tray} {z : M.wx.Tray} {y : W.Tray}
variable (w : QWeft L M (.clear _) x z y)
    (hx : x.Solid) (hz : z.Solid) (hy : y.Solid)
variable (t : W.Probe)

abbrev tester :=
  (L.probe t).sense.stack L.e M.e (L.step.probe_sub t) (M.step.probe_sub t)
    (w.apart.probe_disjoint t) (x.w t.i) (z.w t.i)


include hx hz hy in
lemma desc : (w.tester t).Descends
    ((L.probe t).cuts L.wx.dial x.ps) ((M.probe t).cuts M.wx.dial z.ps) (t.cuts W.dial y.ps) := by
  obtain ⟨d,_⟩ := w.stacks_core hx hz (w.core_solid hy) t
  exact d

abbrev sensor (a : Pt (x.probeSlot (L.probe t))) (b : Pt (z.probeSlot (M.probe t))) :
    Pt (y.probeSlot t) :=
  (L.probe t).sense.woven _ _ _ _ _ (w.desc hx hz hy t) (w.w t.i) a b

lemma linear (b) : Pt.Linear (Obj.change (L.step.probePull t))
    (fun a => w.sensor hx hz hy t a b) :=
  Sense.linear_woven _ _ _ _ _ _ _ _ _

lemma flow_sensor (b) :
    Pt.Flow (L.probe t).sense.rays t.sense.rays (fun a => w.sensor hx hz hy t a b) := by
  obtain ⟨_,h⟩ := w.stacks_core hx hz (w.core_solid hy) t
  exact Sense.flow_woven _ _ _ _ _ _ _ _ _ h.rays_right'

lemma test_pt (a : Pt x.slot) (b : Pt z.slot) :
    (hy.test t).pt (w.stack.pt a b) =
      w.sensor hx hz hy t ((hx.test _).pt a) ((hz.test _).pt b) := by
  rw [w.pt_core]
  obtain ⟨d,h⟩ := w.stacks_core hx hz (w.core_solid hy) t
  refine (test_weave (w.core_solid hy) hy w.w t _).trans ?_
  exact congrArg (Pt.ap _) (h.pt a b)

end Limb.QWeft
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
