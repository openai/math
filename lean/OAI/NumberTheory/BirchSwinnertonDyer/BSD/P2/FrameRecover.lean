module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CalcCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Pullbacks.RKE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
import Mathlib.Algebra.Category.ModuleCat.AB
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Recovery


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

section

variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : T → Prop} {r : RayData I W T} {R S : ChDiagram T C}
variable {V V' : Subtype p ⥤ C}
variable [IsOrderedAddMonoid W]

theorem RayData.isSheaf_loc [IsDirectedOrder W] [HasColimitsOfShape (Cut W) C]
    (r : RayData I W T) (F : T ⥤ C) :
    r.IsSheaf (r.loc F) := by
  exact Recovery.isSheaf_loc r F

variable [IsDirectedOrder W]

namespace RayData

namespace Sound

section
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

/-- Recover the field by chart localization. -/
theorem loc_rel [LinearOrder I] (h : r.Sound R) : DQRel R (RΓ (r.loc (H0 R))) := by
  exact Recovery.loc_rel r h

private lemma aux_pullbacks (h : r.Sound R) : r.Pullbacks (H0 R) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  exact (r.isSheaf_loc (H0 R)).toIsWeak.pullbacks.of_iso
    ((ΓzeroIso _).symm ≪≫ h.loc_rel.symm.homologyIso 0)

theorem unique_rel (h : r.Sound R) (k : r.Sound S) (hp : ∀ᶠ d in r.high, p d)
    (e : includePred p ⋙ H0 R ≅ includePred p ⋙ H0 S) :
    DQRel R S := by
  let e' := k.aux_pullbacks.descIso hp h.aux_pullbacks e
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  exact h.loc_rel.trans ((DQRel.iso ((globalComplex T I).mapIso
    (r.localization.mapIso e'))).trans k.loc_rel.symm)

end

universe v u

private local instance fm_ab5 (R : Type u) [Ring R] : AB5OfSize.{0,0} (ModuleCat.{u} R) :=
  AB5OfSize_shrink.{0,0,u,u} _

theorem pullbacks (h : r.Sound R) : r.Pullbacks (H0 R) := by
  let F := FM.embedding C
  have H : r.Pullbacks (H0 R ⋙ F) :=
    ((h.post F).aux_pullbacks).of_iso (cohomPost F R 0)
  exact fun i x y d => IsPullback.of_map F
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) (H i x y d)

variable (h : r.Sound R) (k : r.Sound S) (hp : ∀ᶠ d in r.high, p d)
variable (e : includePred p ⋙ H0 R ≅ includePred p ⋙ H0 S)
include h k hp e

/-- Recovery for slot cohomology diagrams, without colimit hypotheses. -/
theorem slot_compare (ps : List (Cut T)) (n : ℤ) :
    Nonempty (cohom (KSlot R ps) n ≅ cohom (KSlot S ps) n) := by
  let F := FM.embedding C
  have d : DQRel (cpost F R) (cpost F S) :=
    (h.post F).unique_rel (k.post F) hp
      (Functor.isoWhiskerLeft _ (cohomPost F R 0) ≪≫ Functor.isoWhiskerRight e F ≪≫
       Functor.isoWhiskerLeft _ (cohomPost F S 0).symm)
  exact ⟨((Functor.whiskeringRight _ _ _).obj F).preimageIso
    ((slotPost F R ps n).symm ≪≫ (KSlot.dqrel d ps).homologyIso n ≪≫ slotPost F S ps n)⟩

theorem compare (n : ℤ) : Nonempty (cohom R n ≅ cohom S n) :=
  ⟨cohomIso (KSlot.nil R).symm n ≪≫ (h.slot_compare k hp e [] n).some ≪≫
   cohomIso (KSlot.nil S) n⟩

theorem sends : Sends R S :=
  .of_zero (fun ps n _ _ f => (zero_of_iso (h.slot_compare k hp e ps n).some f).mp)

end Sound
end RayData


lemma RayData.Sound.sends_full (h : r.Sound R) (k : r.Sound S) (e : H0 R ≅ H0 S) :
    Sends R S :=
  h.sends k (p := fun _ => True) (Eventually.of_forall fun _ => trivial)
    (Functor.isoWhiskerLeft _ e)

lemma Outputs.sends (h : Outputs V R) (k : Outputs V S)
    (hp : ∀ᶠ d in r.high, p d) (hr : r.Recovers R) (hs : r.Recovers S) :
    Sends R S :=
  (h.sound hp hr).sends (k.sound hp hs) hp (h.iso.some ≪≫ k.iso.some.symm)

lemma Outputs.unique_rel [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    (h : Outputs V R) (k : Outputs V S)
    (hp : ∀ᶠ d in r.high, p d) (hr : r.Recovers R) (hs : r.Recovers S) :
    DQRel R S :=
  (h.sound hp hr).unique_rel (k.sound hp hs) hp (h.iso.some ≪≫ k.iso.some.symm)

end


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {R R' : ChDiagram (Twist I P S) C}
variable {V V' : WideTwist P S hi ⥤ C}
variable [Finite I] [SeamSite S] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [Nonempty (Atlas P)]

namespace Calculates

variable (h : Calculates V R) (k : Calculates V R')
include h k

theorem slot_compare (ps : List (Cut (Twist I P S))) (n : ℤ) :
    Nonempty (cohom (KSlot R ps) n ≅ cohom (KSlot R' ps) n) :=
  let A := Classical.arbitrary (Atlas P)
  (h.sound A).slot_compare (k.sound A) (A.wideWith_high hi)
    (h.iso.some ≪≫ k.iso.some.symm) ps n

theorem compare (n : ℤ) : Nonempty (cohom R n ≅ cohom R' n) :=
  let A := Classical.arbitrary (Atlas P)
  (h.sound A).compare (k.sound A) (A.wideWith_high hi)
    (h.iso.some ≪≫ k.iso.some.symm) n

theorem sends : Sends R R' :=
  .of_zero (fun ps n _ _ f => (zero_of_iso (h.slot_compare k ps n).some f).mp)

theorem frame (hR : IsFrame lo hi G R) : IsFrame lo hi G R' :=
  (h.sends k).frame hR

variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

theorem unique_rel : DQRel R R' :=
  let A := Classical.arbitrary (Atlas P)
  (h.sound A).unique_rel (k.sound A) (A.wideWith_high hi) (h.iso.some ≪≫ k.iso.some.symm)

end Calculates
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
