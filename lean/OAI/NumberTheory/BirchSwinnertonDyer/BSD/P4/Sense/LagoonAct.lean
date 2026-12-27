module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lagoon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseSky

/-!
# Action on scalar slice slots
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Sense

open P2 P3 Patch SharedCat LegTwist Surf

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {ps : List (Cut (SBase p I))} {x : I}

private lemma base_respects :
    S.scalar.Respects (S.sliceSky 1 0) (Sat.ofNat S.base.hom) := by
  exact S.respects_base

lemma lagoon_split (ps t) :
    (S.lagoonAt ps t).hom =
      (QSlot.map ps S.base.hom).app t ≫
      (QSlot.reindex (S.X 1) ps (LegTwist.slice 0)).hom.app t := by
  rw [← cancel_epi ((QSlot.π S.mat ps).app t), π_lagoon]
  erw [QSlot.π_map_app_assoc, QSlot.π_reindex_hom_app]
  rfl

private lemma base_slot (l : QSlot.Live S.mat [S.unet.c x] ps)
    (k : QSlot.Live (S.slice 1 0) [S.unet.c x] ps)
    (a : Spume p S.n) :
    S.pondAct x l a ≫ QSlot.map ps S.base.hom =
      QSlot.map ps S.base.hom ≫ (S.sliceSky 1 0).act x k a := by
  have e := S.base_respects.slot x l k a
  rw [Sat.ofNat_qslot] at e
  rw [← Sat.nat_ofNat (QSlot.map ps S.base.hom)]
  exact congrArg Sat.nat e

@[reassoc] lemma pondAct_lagoon_live
    (l : QSlot.Live S.mat [S.unet.c x] ps)
    (k : QSlot.Live (S.X 1) [S.net.c x] (shallow ps))
    (t) (a : Spume p S.n) :
    (S.pondAct x l a).app t ≫ (S.lagoonAt ps t).hom =
      (S.lagoonAt ps t).hom ≫ ((S.sky 1).act x k a).app (plain t) := by
  have h : QSlot.Live (S.slice 1 0) [S.unet.c x] ps :=
    QSlot.Live.reindex (LegTwist.slice 0) k
  have u : (S.pondAct x l a).app t ≫ (QSlot.map ps S.base.hom).app t =
      (QSlot.map ps S.base.hom).app t ≫ ((S.sliceSky 1 0).act x h a).app t :=
    NatTrans.congr_app (S.base_slot l h a) t
  erw [lagoon_split, ← Category.assoc, u, Category.assoc, Category.assoc]
  congr 1
  exact Skylight.pull_hom_app (LegTwist.slice 0) S.unet (S.sky 1) x a k t

@[reassoc] lemma pondAct_lagoon (m : S.Moored (shallow ps) x)
    (t) (a : Spume p S.n) :
    (S.pondAct x m.pond a).app t ≫ (S.lagoonAt ps t).hom =
      (S.lagoonAt ps t).hom ≫ ((S.sky 1).act x (m.live 1) a).app (plain t) :=
  S.pondAct_lagoon_live ..

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
