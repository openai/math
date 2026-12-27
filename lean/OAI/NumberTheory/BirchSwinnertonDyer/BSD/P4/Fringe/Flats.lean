module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftRow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lens

/-!
# Fan propagation for T
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot Factor
open scoped NNReal

variable {α I : Type} {b : Budget α}

lemma Fringe.expBatch (e : Fringe b) : b.ExpBatch e.fiber := by
  change Bound.ExpLin b.u (fun i => ↑(Fintype.card (e.fiber i)))
  simpa [Fringe.fiber] using e.pins.exp_n

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {β : Type} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

namespace Fringe.Fan

variable {e : Fringe b} {A : OTb b I} {N : OTb e.top I}
    (f : e.Fan j.x A N D) (a : j.Early A)

include f a

omit [Finite I] [LinearOrder I] in
lemma earlyD : j.Early D :=
  (f.shift j.π.val).wideD a.ok

omit [LinearOrder I] in
lemma earlyN : (j.pull e.drop).Early N :=
  (f.shift j.π.val).wideN a.ok

lemma cover_o :
    Rig.Cover (Seen.adj e.fiber) (x := j.o (wire D))
      ((j.pull e.drop).ow C N)
      (without_expected_type (j.pull e.drop).ow C (e.up D))
      (without_expected_type (j.pull e.drop).o.hop (wi f.ND)) := by
  let g := f.shift j.Δ.val
  have eq : (j.pull e.drop).o.hop (wi f.ND) = without_expected_type g.inward R j.A j.O .nil :=
    without_expected_type (rise_eq R (j.pull e.drop).A (j.pull e.drop).O .nil
      (add_le_add_left f.ND (j.pull e.drop).Δ.val)).symm
  rw [eq]
  exact without_expected_type
    ((C.urn_pulls j.okA e.drop .rfl).cover g (a.old_wire C) ((f.earlyD a).old_wire C)).replace
      (Rig.lIso_refl _) (j.ow_pull C e.drop .rfl D)

variable {v : Sail j} (r : Suit v)

lemma cover_w :
    Rig.Cover (S.adj e.expBatch) (x := v.wq (wire D))
      ((r.pull e.drop).ww X C (f.earlyN a))
      (without_expected_type (r.pull e.drop).ww X C ((f.earlyD a).pull e.drop))
      (without_expected_type (v.pull e.drop).wq.hop (wi f.ND)) :=
  without_expected_type (f.cover_o C a).as_kw e.expBatch r X
    ((f.earlyN a).ow_repr C) (((f.earlyD a).pull e.drop).ow_repr C)

variable {X C r} {u : Wing v} {u' : Wing (v.pull e.drop)}

lemma turns (k : u.Pull e.drop u') (h : u'.Turns X C (r.pull e.drop) (f.earlyN a)) :
    u.Turns X C r (f.earlyD a) := by
  have d := f.earlyD a
  have m := d.pull e.drop
  have n := f.earlyN a
  have rs := (Liminal.resums e.expBatch (r.ww X C d) (r.ww X C d.ok.early)).replace
    (Rig.lIso_refl _) (Rig.lIso_refl _)
    (r.pull_ww X C e.drop d) (r.pull_ww X C e.drop d.ok.early)
  refine (f.cover_w X C a r).test rs ?_
  erw [k.move d, u'.nat_move n m f.ND]
  exact Rig.Lift.comp h ((r.pull e.drop).inc X C n.ok.early m.ok.early ((j.pull e.drop).up_mono f.ND)).lift

end Fringe.Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
