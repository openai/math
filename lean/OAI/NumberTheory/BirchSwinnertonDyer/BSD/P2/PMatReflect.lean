module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CalcCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SplitTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.HighTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Reflection on matrix sheaves

Results on matrix sheaves derived from tests on the high readings. We also
state field versions: `MatSound` is the condition on the derived global
sections.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
universe h
variable {B B' : Type*} [Category.{h} B] [Preadditive B] [Category.{h} B'] [Preadditive B']
variable {R S : ChDiagram T (Obj B)} {ps : List (Cut T)} {d : T}

namespace RayData

structure MatSound (r : RayData I W T) (R : ChDiagram T (Obj B)) : Prop
    extends r.Sound R where
  repr : ∀ᶠ d in r.high, (reps B).essImage ((H0 R).obj d)

namespace MatSound

section

omit [IsOrderedAddMonoid W] [IsDirectedOrder W]

lemma of_outputs [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
    {B : Type*} [Category.{h} B] [Preadditive B]
    {R : ChDiagram T (Obj B)} {p : T → Prop} {X : Subtype p ⥤ B}
    (hp : ∀ᶠ d in r.high, p d) (h : Outputs (X ⋙ reps B) R) (hr : r.Recovers R) :
    r.MatSound R :=
  ⟨h.sound hp hr,hp.mono fun d hd => ⟨X.obj ⟨d,hd⟩,⟨(h.iso.some.app ⟨d,hd⟩).symm⟩⟩⟩

lemma rel [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
    {B : Type*} [Category.{h} B] [Preadditive B]
    {R S : ChDiagram T (Obj B)} (h : r.MatSound R) (e : DQRel R S) : r.MatSound S :=
  ⟨(Sends.rel e).sound h.toSound,
   h.repr.mono fun d hd => hd.ofIso ((e.homologyIso 0).app d)⟩

lemma exists_outputs [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
    {B : Type*} [Category.{h} B] [Preadditive B]
    {R : ChDiagram T (Obj B)} (h : r.MatSound R) :
    ∃ (p : T → Prop) (X : Subtype p ⥤ B),
      (∀ᶠ d in r.high, p d) ∧ Outputs (X ⋙ reps B) R := by
  let p := fun d => InZero (R.obj d) ∧ (reps B).essImage ((H0 R).obj d)
  let V := (reps B).essImage.lift (includePred p ⋙ H0 R) (fun d => d.2.2)
  let e := (reps B).toEssImage.asEquivalence
  exact ⟨p,V ⋙ e.inverse,h.high.and h.repr,fun _ hd => hd.1,
    ⟨Functor.isoWhiskerLeft V (Functor.isoWhiskerRight e.counitIso.symm (reps B).essImage.ι)⟩⟩

end

variable (h : r.MatSound R)
include h

lemma change (F : B ⥤ B') [F.Additive] :
    r.MatSound (cpost (Obj.change F) R) := by
  obtain ⟨p,X,hp,o⟩ := h.exists_outputs
  exact of_outputs (X := X ⋙ F) hp (o.post (Obj.change F)) (h.recovers.post _)

variable [HasFiniteBiproducts B]
variable (F : B ⥤ B') [F.Additive]

lemma bounds_of_change (hf : ReflectsSplit F) :
    SendsBounds (cpost (Obj.change F) R) R :=
  let ⟨_,_,hp,o⟩ := h.exists_outputs
  o.bounds_of_map hp h.recovers F hf (o.post (Obj.change F)) (h.recovers.post _)

lemma sends_of_change [F.Faithful] (hf : ReflectsSplit F) :
    Sends (cpost (Obj.change F) R) R :=
  let ⟨_,_,hp,o⟩ := h.exists_outputs
  o.sends_of_map hp h.recovers F hf (o.post (Obj.change F)) (h.recovers.post _)

lemma guard_of_change [F.Faithful] (hn : SlotNonneg R ps)
    {g} (hg : IsGuard (cpost (Obj.change F) R) ps g) :
    IsGuard R ps g :=
  let ⟨_,_,hp,o⟩ := h.exists_outputs
  o.test_guard hp h.recovers hn (fun _ => F ⋙ reps B') (.single _) (fun _ =>
    ⟨_,o.post (Obj.change F),h.recovers.post _,hg⟩)

variable [IsIdempotentComplete B]

lemma repr_slot (hc : InZero ((KSlot R ps).obj d)) :
    (reps B).essImage ((H0 (KSlot R ps)).obj d) :=
  let ⟨_,_,hp,o⟩ := h.exists_outputs
  o.repr_slot hp h.recovers hc

lemma repr_at (hc : InZero (R.obj d)) :
    (reps B).essImage ((H0 R).obj d) :=
  (h.repr_slot (hc.rel (.iso ((KSlot.nil R).symm.app d)))).ofIso
    ((cohomIso (KSlot.nil R) 0).app d)


lemma slot (hn : SlotNonneg R ps) : r.MatSound (KSlot R ps) :=
  ⟨h.toSound.slot hn, (h.high.slot hn).mono fun _ => h.repr_slot⟩

end MatSound
end RayData

variable [LinearOrder I]
variable {X : Sh I T (Obj B)}

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] [LinearOrder I] in
lemma RayData.MatSound.isPMat
    [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
    {B : Type*} [Category.{h} B] [Preadditive B]
    [LinearOrder I] {X : Sh I T (Obj B)}
    (h : r.MatSound (RΓ X)) (hx : r.IsSheaf X) :
    IsPMat r X :=
  ⟨hx,h.high,h.repr.mono fun d hd => hd.ofIso ((ΓzeroIso X).app d)⟩

namespace IsPMat

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] [LinearOrder I] in
lemma matSound [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
    {B : Type*} [Category.{h} B] [Preadditive B]
    [LinearOrder I] {X : Sh I T (Obj B)} (h : IsPMat r X) : r.MatSound (RΓ X) :=
  ⟨⟨h.toIsWeak.recovers,h.conc_high⟩,
    h.repr_high.mono fun d hd => hd.ofIso ((ΓzeroIso X).symm.app d)⟩

variable (h : IsPMat r X)
include h

variable [HasFiniteBiproducts B]
variable (F : B ⥤ B') [F.Additive]

lemma repr_slot [IsIdempotentComplete B] (hc : InZero ((KSlot (RΓ X) ps).obj d)) :
    (reps B).essImage ((H0 (KSlot (RΓ X) ps)).obj d) :=
  h.matSound.repr_slot hc

lemma bounds_of_change (hf : ReflectsSplit F) :
    SendsBounds (RΓ ((Sh.push (Obj.change F)).obj X)) (RΓ X) :=
  (Sends.iso (Sh.RΓpush _ X).symm).toSendsBounds.trans (h.matSound.bounds_of_change F hf)

lemma sends_of_change [F.Faithful] (hf : ReflectsSplit F) :
    Sends (RΓ ((Sh.push (Obj.change F)).obj X)) (RΓ X) :=
  (Sends.iso (Sh.RΓpush _ X).symm).trans (h.matSound.sends_of_change F hf)

lemma guard_of_change [F.Faithful] (hn : SlotNonneg (RΓ X) ps)
    {g} (hg : IsGuard (RΓ ((Sh.push (Obj.change F)).obj X)) ps g) :
    IsGuard (RΓ X) ps g :=
  h.matSound.guard_of_change F hn (hg.rel (.iso (Sh.RΓpush _ X).symm))

lemma conc_of_change (hf : ReflectsSplit F)
    (hc : Concentrated ((Sh.push (Obj.change F)).obj X) d) :
    Concentrated X d :=
  (h.bounds_of_change F hf).inZero hc

open scoped Cut

lemma regular_of_change (hf : ReflectsSplit F)
    (hp : QSlot.Regular ((Sh.push (Obj.change F)).obj X) ps) :
    QSlot.Regular X ps :=
  h.toIsSheaf.regular ((h.bounds_of_change F hf).clean hp.clean)

end IsPMat

namespace RayData.MatSound
open scoped Cut

lemma isPMat_loc (h : r.MatSound R) : IsPMat r (r.loc (H0 R)) :=
  (h.rel h.toSound.loc_rel).isPMat (r.isSheaf_loc _)

omit [LinearOrder I]

variable [HasFiniteBiproducts B] [IsIdempotentComplete B]
variable {J : Type*} [Finite J] {V : Type} [AddCommGroup V] [PartialOrder V]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {s : RayData J V U}

/-- Restricting to fewer axes: concentration high must also be checked
in the new axes, but representability there is automatic. -/
lemma precomp (h : r.MatSound R) {f : TMap U T} (hf : f.Rays s r)
    (hc : s.ConcentratedHigh (f.functor ⋙ R)) :
    s.MatSound (f.functor ⋙ R) :=
  ⟨⟨h.recovers.precomp hf,hc⟩, hc.mono fun _ hd => h.repr_at hd⟩

end RayData.MatSound
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
