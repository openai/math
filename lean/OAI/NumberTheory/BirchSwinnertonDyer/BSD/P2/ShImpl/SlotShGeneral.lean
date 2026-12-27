module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Slot.SlotRegular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-!
# GlobalSlots: implementation
-/
public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2.ShImpl
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

open QSlot _root_.HomologicalComplex HomologicalComplex
open scoped List Cut

variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T}
variable {X : Sh I T C} {ps : List (Cut T)} {p : Cut T} {d : T}
variable [LinearOrder I] {q : Cut T} {qs : List (Cut T)}

theorem slot_rel (hp : Regular X ps) :
    DQRel (KSlot (RΓ X) ps) (RΓ (QSlot X ps)) :=
  Slot.globalQuotient ps X hp

theorem clean (hp : Regular X ps) :
    Clean (RΓ X) ps :=
  fun _ h d => (((slot_rel (hp.subperm h)).app d).isGE _).mpr inferInstance

theorem qslot (hp : SlotAcyclic (RΓ X) ps) (hq : Regular X qs) :
    SlotAcyclic (RΓ (QSlot X qs)) ps :=
  fun d => ((((DQRel.iso (KSlot.append (RΓ X) ps qs)).trans
    (KSlot.dqrel (slot_rel hq) ps)).app d)).acyclic.mp
      (hp.subperm (List.sublist_append_left ..).subperm d)
lemma recovers (h : r.IsWeak X) :
    r.Recovers (RΓ X) := by
  intro i x y d
  let ps := [r.rayCut i false x, r.rayCut i true y]
  let R : ChDiagram T (Chart I ⥤ C) := X ⋙ HomologicalComplex.single _ _ 0
  apply (QRel.iso (((Slot.over ps R) ≪≫ (slot ps).mapIso (Global.single₀ X)).app d)).acyclic.mp
  apply Global.acyclic
  suffices SlotAcyclic R ps from this d
  let E := (evaluation (Chart I) C).obj
  apply (SlotDetects.of_post E (fun _ hc => NatTrans.ext (funext hc)) R).slotAcyclic
  intro c
  let S := X ⋙ E c ⋙ HomologicalComplex.single _ (.up ℤ) 0
  let e : cpost (E c) R ≅ S :=
    Functor.isoWhiskerLeft X (singleMapHomologicalComplex (E c) _ 0)
  suffices SlotAcyclic S ps from this.rel (.iso e.symm)
  obtain ⟨b,hb⟩ := (c i).property
  let w := if b then y else x
  let p := r.rayCut i b w
  suffices SlotAcyclic S [p] from this.subperm
    (List.singleton_subperm_iff.mpr (by cases b <;> simp [ps,p,w]))
  intro t
  apply (Slot.acyclic_one_iff ..).mpr
  have a : IsIso ((X.map (Slot.up p t)).app c) := by
    generalize hf : Slot.up p t = f
    clear hf
    generalize hu : t - p.val = u at *
    obtain rfl : t = u + (r.rayCut i b w).val := (sub_eq_iff_eq_add.mp hu)
    exact h.invert _ c i b hb w
  change QuasiIso ((HomologicalComplex.single ..).map ((X.map _).app _))
  infer_instance

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
variable (h : r.IsSheaf X)
include h

theorem reg (hp : SlotNonneg (RΓ X) [p]) : Reg X p :=
  (h.reg_iff p).mpr (.of_iso
    (fun d => Slot.mono_inc p _ d 0 ((CochainComplex.isGE_iff _ _).mp (hp d) _ (by decide)))
    (ΓzeroIso X))

theorem reg_qslot (hp : Regular X ps) (hq : SlotNonneg (RΓ X) (q :: ps)) :
    Reg (QSlot X ps) q :=
  reg (h.qslot ps) (fun d => ((((DQRel.iso (KSlot.append (RΓ X) [q] ps)).trans
    (KSlot.dqrel (slot_rel hp) [q])).app d).isGE 0).mp (hq d))

theorem regular_iff :
    Regular X ps ↔ Clean (RΓ X) ps := by
  refine ⟨clean,fun hp => ?_⟩
  induction hn : ps.length using Nat.strong_induction_on generalizing ps with
  | h n ih =>
    intro q qs hq
    have hlen := hq.length_le
    rw [List.length_cons,hn] at hlen
    exact reg_qslot h (ih _ hlen (hp.subperm ((List.sublist_cons_self ..).subperm.trans hq)) rfl)
      (hp _ hq)

omit h in
private lemma guard_of_killed (hp : Regular X ps) (hq : Killed (QSlot X ps) q)
    (hs : ps <+~ qs) : IsGuard (RΓ X) qs q := by
  obtain ⟨R,e,k⟩ := Slot.killed_model q ps qs X hp hq hs
  exact fun d n => (e.map_zero n _).mpr ((k.map (homologyFunctor _ _ n)).eq_zero _ le_rfl)

theorem killed_qslot_iff (hp : Regular X ps) :
    Killed (QSlot X ps) q ↔ IsGuard (RΓ X) ps q :=
  ⟨fun k => guard_of_killed hp k (.refl _),fun g => ((h.qslot ps).killed_iff q).mpr (.of_iso
    (fun _ => ((slot_rel hp).map_zero 0 _).mp
      (g.map_eq_zero (sub_add_cancel _ _).le _ _))
    (ΓzeroIso (QSlot X ps)))⟩

theorem guard_slot (hp : Regular X ps) (hg : IsGuard (RΓ X) ps q) (hs : ps <+~ qs) :
    IsGuard (RΓ X) qs q :=
  guard_of_killed hp ((killed_qslot_iff h hp).mpr hg) hs

theorem zero_qslot_iff (hp : Regular X ps) :
    IsZero (QSlot X ps) ↔ SlotAcyclic (RΓ X) ps := by
  rw [← guard_zero_iff,← killed_qslot_iff h hp]
  constructor
  · intro e d
    exact ((evaluation _ _).obj d |>.map_isZero e).eq_of_tgt ..
  · intro e
    apply (IsZero.iff_id_eq_zero _).mpr
    exact NatTrans.ext (funext fun d => by simpa using e.eq_zero (𝟙 d) (by simp))

private lemma inc_iso (e : ∀ d, IsIso (inc (H0 (RΓ X)) q d)) :
    ∀ d, IsIso (inc X q d) := by
  have ht (t : T) : r.IsSheaf (Sat.translateBack t ⋙ X) := by
    rw [show Sat.translateBack t = (TMap.translate (-t)).functor from
      CategoryTheory.Functor.ext (fun _ => sub_eq_add_neg _ _) (fun _ _ _ => Subsingleton.elim ..)]
    exact h.translate _
  have : IsIso (increase X q) := (ht q).isIso_of_high h (.of_forall fun d =>
    (NatIso.isIso_map_iff (ΓzeroIso X) _).mp (e d))
  intro d
  change IsIso ((increase X q).app d)
  infer_instance

theorem iso_qslot_iff (hp : Regular X ps) :
    (∀ d, IsIso (inc (QSlot X ps) q d)) ↔ SlotAcyclic (RΓ X) (q :: ps) := by
  constructor
  · intro he d
    apply (KSlot.acyclic_cons_iff q).mpr
    apply ((slot_rel hp).quasiIso_map _).mpr
    change QuasiIso ((cech I).cochainFunctor.map (inc (QSlot X ps) q d))
    infer_instance
  · intro he
    apply inc_iso (h.qslot ps)
    intro d
    have : QuasiIso (inc (RΓ (QSlot X ps)) q d) :=
      ((slot_rel hp).quasiIso_map _).mp ((KSlot.acyclic_cons_iff q).mp (he d))
    change IsIso (homologyMap (inc (RΓ (QSlot X ps)) q d) 0)
    infer_instance

end BSD.P2.ShImpl

end OAI.NumberTheory.BirchSwinnertonDyer
