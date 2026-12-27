module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Dispatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Buys
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Notch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Transmission
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Credit


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin

open SharedCat P2 P4

variable {C : Context} {D : Sheet C} {b : Cabin C} {a a' : Spokes}
  {x y : Ceiling}

structure Voyage (b : Cabin C) (D : Sheet C) (a a' : Spokes) (x y : Ceiling) : Prop where
  src : b.Covers D a
  tgt : b.Covers D a'
  sub : a ≤ a'
  pay : ∀ v, a.Buys a' v (x v) (y v)

namespace Voyage

variable (h : b.Voyage D a a' x y) (M : FAb)

include h

theorem allows : (D.shift D a a' M).Allows x y :=
  fun v => Sheet.shift_allowB M
    (Ribbon.scalar_allows (D.valid h.src.valid) (D.valid h.tgt.valid) h.sub le_rfl (h.pay v))

theorem receives : b.Receives M a a' := h.src.receives h.tgt M h.sub

/-! Division by guards on the target slot. -/

omit h
open QSlot

private lemma credit_one {p q : Cut b.T} {i : ℝ}
    (hi : a'.Leaf i) (hp : Reg (b.Y M a') p) (g : FrameRule (b.seam a' i) p q) :
    Sat.Credit (b.Y M a') (q.val - p.val) := by
  have t : Killed (QSlot (b.X M) (p :: b.spokes a')) q :=
    ((b.frame M).killed_pair (b.isSheaf M) g).res
      (killed_of_subset _ (by simp [b.seam_mem a' hi]))
  exact (Sat.Slides.of_killed hp (t.of_iso (appendIso _ [p] (b.spokes a')))).credit hp

private def markUp (x : Ceiling) : Cut Pole :=
  ⟨Pole.uniform (x ⊔ 0),
    by rw [← Pole.uniform_zero,Pole.uniform_le]; exact (le_sup_right (a := x))⟩

include h
private lemma credit :
    Sat.Credit (b.Y M a') (b.top D a' y - b.top D a x - 0) := by
  by_cases e : a.root = a'.root
  · rw [sub_zero]
    exact .nonneg _ (sub_nonneg.mpr (b.top_mono _ _ le_rfl e fun v => (h.pay v).same e))
  have i : a'.Leaf a.root := ⟨h.sub.1 a.root_mem,e⟩
  have buy := fun v => (h.pay v).move e
  have ne : b.axis a.root ≠ b.axis a'.root :=
    fun n => e (b.axis_inj h.src.fits.hub h.tgt.fits.hub n)
  have pos : FrameRule (b.seam a' a.root) (b.stamp a (markUp x)) (b.stamp a' (markUp y)) :=
    .costPin ne ((Seam.costPin_pole ..).mpr
      ⟨(markUp x).property, Pole.isPin_uniform _, Spoke.guardsBuys_pos buy⟩)
  have neg : FrameRule (b.seam a' a.root) (b.stamp a' (markUp (-y))) (b.stamp a (markUp (-x))) := by
    rw [seam, ← seamCut_rev]
    exact .costPin ne.symm ((Seam.costPin_pole ..).mpr
      ⟨(markUp (-y)).property, Pole.isPin_uniform _, Spoke.guardsBuys_neg buy⟩)
  suffices b.top D a' y - b.top D a x - 0 =
      (b.rise a' (y ⊔ 0) - b.rise a (x ⊔ 0)) + (b.rise a (-x ⊔ 0) - b.rise a' (-y ⊔ 0)) by
    rw [this]
    exact (credit_one M i (h.tgt.fits.reg _ _ _) pos).add
      (credit_one M i (h.tgt.fits.reg _ _ _) neg)
  rw [top,top]
  conv_lhs => rw [← posPart_sub_negPart x,← posPart_sub_negPart y,map_sub,map_sub]
  simp only [posPart,negPart]
  abel

omit h

private abbrev step {z w : b.T} (a : Spokes) (l : z ≤ w) :
    Folio.Sends (b.X M) (b.roomier a z) (b.roomier a w) :=
  Folio.sends _ (Folio.le_of_subset l (fun _ => id))

private lemma step_eq {z w : b.T} (a : Spokes) (l : z ≤ w) :
    (step M a l).fwd = (b.Y M a).map (homOfLE l) :=
  Folio.Sends.fwd_eq _ _ ((QSlot.π _ _).naturality _).symm

include h
/-- Chart transfer: restrict then divide. -/
def push :
    (b.upper D a x).page (b.X M) ⟶ (b.upper D a' y).page (b.X M) :=
  ((h.receives M).roomier le_rfl).fwd ≫
    ((Sat.id (b.Y M a')).advance (b.top D a' y - b.top D a x)).app
      (b.top D a x) (b.top D a' y) (by simp)

private lemma clears {z : b.T} (l : b.top D a x ≤ z) (r : b.top D a' y ≤ z) :
    h.push M ≫ ((b.receives_refl M a').roomier r).fwd =
      ((h.receives M).roomier l).fwd := by
  rw [push,Category.assoc]
  have s := step_eq M a' r
  change ((b.receives_refl M a').roomier r).fwd = _ at s
  rw [s,(credit h M).advance_post _ _ _ ((add_zero _).trans_le l),Sat.id_app]
  rw [← step_eq,Folio.Sends.fwd_comp]

lemma push_eq (u : Folio.Sends (b.X M) (b.upper D a x) (b.upper D a' y)) :
    h.push M = u.fwd := by
  have e : h.push M ≫ ((b.receives_refl M a').upper (le_refl _)).fwd = u.fwd :=
    clears h M u.le le_rfl
  simpa using e

@[reassoc] lemma send_push :
    h.src.send M x ≫ (D.shift D a a' M).mapTotal =
      (sections ..).map (h.push M) ≫ h.tgt.send M y := by
  obtain ⟨z,l,r,e⟩ := higher (d := b.top D a x) (e := b.top D a' y) (by simp)
  refine (h.src.cleared_shift h.tgt M le_rfl h.sub (by simp [← e]) l r
    ((sections ..).map (h.push M))).mpr ?_
  exact ((sections ..).map_comp ..).symm.trans
    (congrArg _ (clears h M l r))

private lemma mono {z : b.T} (r : b.top D a' y ≤ z)
    (e : (b.top D a' y).seam = z.seam) :
    Mono ((b.receives_refl M a').roomier r).fwd := by
  change Mono (step M a' r).fwd
  rw [step_eq M a' r]
  have g := h.tgt.fits.reg_rect M.obj (p := Cut.ofLE r) (by simp [Cut.ofLE,← e])
  exact g.mono_map _ (by simp [Cut.ofLE])

@[reassoc] lemma natural {x' y' : Ceiling} (k : b.Voyage D a a' x' y')
    (u : Folio.Sends (b.X M) (b.upper D a x) (b.upper D a x'))
    (v : Folio.Sends (b.X M) (b.upper D a' y) (b.upper D a' y')) :
    h.push M ≫ v.fwd = u.fwd ≫ k.push M := by
  obtain ⟨z,l,r,e⟩ := higher (d := b.top D a x') (e := b.top D a' y') (by simp)
  have := mono k M r e
  rw [← cancel_mono ((b.receives_refl M a').roomier r).fwd,
    Category.assoc,Category.assoc,clears k M l r,Folio.Sends.fwd_comp,
    Folio.Sends.fwd_comp]
  exact clears h M (u.le.trans l) (v.le.trans r)

lemma killed {t : Folio b.T} (u : Folio.Sends (b.X M) t (b.upper D a x))
    (p : QSlot.Killed (b.Y M a') (Cut.ofLE u.le)) :
    u.fwd ≫ h.push M = 0 := by
  obtain ⟨z,l,r,e⟩ := higher (d := b.top D a x) (e := b.top D a' y) (by simp)
  have := mono h M r e
  rw [← cancel_mono ((b.receives_refl M a').roomier r).fwd,
    Category.assoc,clears h M l r,Folio.Sends.fwd_comp,zero_comp,
    ← cancel_epi (t.drop (b.X M)),Folio.Sends.fac,comp_zero]
  unfold Folio.drop
  rw [NatTrans.naturality,p.eq_zero _ ?_, comp_zero]
  simpa [Cut.ofLE,upper] using l

end Voyage
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
