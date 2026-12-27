module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BranchPose.Fire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Valid.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Motion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SectionMap

/-!
# Executing removals

Use a restriction play with two right divisions for the removal
zigzag. Its intermediates have addresses coming from the branch
and the ribbons. Thus it coheres whenever it can be run with
blank intermediates and gate/check monic, as we know how to do
in any layout of the branch.

Use for maps on high sections inside the fee; by their compatibility
(here just through caps increases; no marking), extend uniquely
to the global Wide map.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory

attribute [local instance_reducible] Matrix.map Matrix.of Equiv.refl

namespace Branch

/-- Removal play. -/
private def play (b : Branch) (C : Context) (X Y : Ribbon) (x y : TCell) :
    Play C :=
  let p := PlayG.res C (.clear _)
  ((p.div (b.gateCell X x y) p).comp (b.midCell X x y) p).div (b.lockCell X Y y) p

/-- Action on would-be cells. -/
private def act (b : Branch) (C : Context) (X Y : Ribbon)
    (a d : Wide.Pole (Place ℚ)) :
    (X.wide C).E a ⟶ (Y.wide C).E d :=
  let x := (X.wire C).dressE a
  let y := (Y.wire C).dressE d
  (b.play C X Y x.cell y.cell).arrow x y

end Branch


namespace WX

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

variable [Nonempty W.α] {a c : W.Cap} (pay : a + h.cost ≤ c)


private lemma runs (i) :
    ((b i).play C (X i) (Y i)
      (((X i).wire C).cellE (a i))
      (((Y i).wire C).cellE (c i))).Runs
        i (h.fired pay).hom := by
  rw [← hx.records.addrE, ← hy.records.addrE]
  have f := h.fired pay
  obtain ⟨t,te,tl⟩ := f.through
  refine ⟨_, h.addr_lock .., h.blank_Z, f.zig.check, f.mono, ?_, PlayG.runs_res f.toLock.sends _⟩
  refine ⟨_, h.addr_mid .., h.blank_F.tail, t, f.zig.lock, ?_,
    PlayG.runs_res f.midLock.sends _,tl.symm⟩
  exact ⟨_, h.addr_gate .., h.blank_F, f.zig.gate, f.monic,
    ⟨f.toGate.sends,te⟩,PlayG.runs_res f.midGate.sends _⟩

end BranchPose
end WX

namespace Branch

variable {C : Context} {X Y : Ribbon} {b : Branch}

private lemma Fits.works (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C)
    {a c : Wide.Pole (Place ℚ)} (pay : (b.fee X Y).pay a ≤ c) :
    let x := ((X.wire C).dressE a).cell
    let y := ((Y.wire C).dressE c).cell
    (b.play C X Y x y).Works x y := by
  apply PlayG.works_of_covers _ hx.block
  intro W i covers

  have : Nonempty W.α := ⟨i⟩
  obtain ⟨_,_,u,v,⟨H⟩⟩ := covers.branchPose hx hy h
  have e := (H.pay (P2.Ctrl.const _ a) (P2.Ctrl.const _ c)).mpr fun _ => pay
  exact PlayG.hit _ (u.records.addrE i (P2.Ctrl.const _ a)) (v.records.addrE i (P2.Ctrl.const _ c))
    (u.records.valid.blankE _) (v.records.valid.blankE _) (H.runs e i)

end Branch

namespace WX

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

variable [Nonempty W.α] {a c : W.Cap}

private lemma send_fire (pay : a + h.cost ≤ c) (i) (ha hc) :
    (hx.records.seesE a i ha).send (hy.records.seesE c i hc) (h.fired pay).hom =
      (b i).act C (X i) (Y i) (a i) (c i) :=
  ((h.fits i).works (hx.valid i) (hy.valid i) ((h.pay ..).mp pay i)).arrow _ _ (h.runs pay i)


omit [Nonempty W.α] in
private lemma fills {x : W.WireBox} (le : a ≤ c) :
    (x.boxE a).Fills (x.boxE c) := by
  exact .inc (x.refinesE le).d


private lemma natural {a' c' : W.Cap} (aa : a ≤ a') (cc : c ≤ c')
    (pay : a + h.cost ≤ c) (pay' : a' + h.cost ≤ c') (i) (ha hc) :
    ((X i).wire C).wide.inc ha (aa i) ≫ (b i).act C (X i) (Y i) (a' i) (c' i) =
      (b i).act C (X i) (Y i) (a i) (c i) ≫ ((Y i).wire C).wide.inc hc (cc i) := by
  rw [← hx.records.send_inc aa i ha, ← hy.records.send_inc cc i hc,
    ← h.send_fire pay' i (ha.trans (Wide.deg_mono (aa i))) (hc.trans (Wide.deg_mono (cc i))),
    ← h.send_fire pay i ha hc,
    ← Box.SeesG.send_comp, ← Box.SeesG.send_comp]
  exact congrArg _ ((h.fired pay).naturality (h.fired pay') (fills aa) (fills cc)).symm

end BranchPose
end WX


namespace Branch

variable {C : Context} {X Y : Ribbon} {b : Branch}

private def Fits.motion (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    Wide.SectionMap (X.wide C) (Y.wide C) (b.fee X Y) where
  app {_ _} _ _ _ := b.act ..
  natural {a d a' d'} ha hd aa dd pay pay' := by
    obtain ⟨W,i,covers⟩ := hx.block.exists_cover
    obtain ⟨_,_,_,_,⟨H⟩⟩ := covers.branchPose hx hy h
    have : Nonempty W.α := ⟨i⟩
    exact H.natural (fun _ => aa) (fun _ => dd)
      ((H.pay (P2.Ctrl.const _ a) (P2.Ctrl.const _ d)).mpr fun _ => pay)
      ((H.pay (P2.Ctrl.const _ a') (P2.Ctrl.const _ d')).mpr fun _ => pay') i ha hd

open Classical in
/-- Execution. -/
def removal (b : Branch) (C : Context) (X Y : Ribbon) :
    X.wide C ⟶ Y.wide C :=
  if h : b.Fits X Y ∧ X.Valid C ∧ Y.Valid C then (h.1.motion h.2.1 h.2.2).hom else 0


private lemma motion_eq (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    b.removal C X Y = (h.motion hx hy).hom := by
  rw [removal,dite_eq_left ⟨h,hx,hy⟩]

lemma Fits.fits_removal (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (b.removal C X Y).Fits (b.fee X Y) := by
  rw [motion_eq h hx hy]
  exact (h.motion hx hy).fits

private lemma Fits.onE_act (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C)
    {a c} (pay : (b.fee X Y).pay a ≤ c) (ha hc allow) :
    (b.removal C X Y).onE (a := a) (b := c) ha hc allow =
      b.act C X Y a c := by
  revert allow
  rw [motion_eq h hx hy]
  exact fun _ => (h.motion hx hy).onE ha hc pay

end Branch

namespace WX

variable {C : Context} {W : WX C}
variable {p q : W.Pose} {X Y : W.α → Ribbon} {b : W.α → Branch}
variable {hx : p.Lays X} {hy : q.Lays Y}

namespace BranchPose

variable (h : W.BranchPose hx hy b)

variable [Nonempty W.α] {a c : W.Cap}

lemma onE_removal (pay : a + h.cost ≤ c) :
    hx.records.OnE hy.records a c (fun i => (b i).removal C (X i) (Y i)) (h.fired pay).hom where
  allows i := ((h.fits i).fits_removal (hx.valid i) (hy.valid i)).allows ((h.pay ..).mp pay i)
  sees i ha hc := (h.send_fire pay i ha hc).trans
    ((h.fits i).onE_act (hx.valid i) (hy.valid i) ((h.pay ..).mp pay i) _ _ _).symm

end BranchPose
end WX

namespace Branch

variable {C : Context} {X Y : Ribbon} {b : Branch}

/-- Support: test on E in a singleton window on no more axes
than those of the original ribbon. -/
lemma Fits.removal_over (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (b.removal C X Y).Over (C.inBlock (X.axes C)) := by
  obtain ⟨W,i,covers,base⟩ := hx.block.exists_exact
  obtain ⟨_,_,x,y,⟨H⟩⟩ := covers.branchPose hx hy h
  have : Nonempty W.α := ⟨i⟩
  obtain ⟨_,fx⟩ := hx.wire.exists_frame
  obtain ⟨_,fy⟩ := hy.wire.exists_frame
  apply Wide.Hom.Over.of_onE fx (fy.mono (C.inBlock_mono (h.live _)))
  intro a ha
  obtain ⟨d,hd,pay⟩ := (Y.wide C).exists_high_ge ((b.fee X Y).pay a)
  have e := (H.pay (P2.Ctrl.const _ a) (P2.Ctrl.const _ d)).mpr fun _ => pay
  have m := H.onE_removal e
  refine ⟨d,hd,m.allows i,?_⟩
  erw [← m.sees i ha hd]
  erw [Context.inBlock,← base]
  exact WX.Box.SeesG.send_over _ _ _

end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
