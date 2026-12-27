module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Regularity and slot consequences for frames
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.SharedCat.QSlot.Regular
open P2
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T}
variable {X Y : Sh I T C} {ps : List (Cut T)} {p : Cut T} {d : T}
variable [LinearOrder I] (h : Regular X ps)
include h

theorem isGE {b : ℤ} (hl : ((KSlot (RΓ X) ps).obj d).IsGE b) :
    ((RΓ (QSlot X ps)).obj d).IsGE b :=
  ((h.slot_rel.app d).isGE b).mp hl

theorem isLE {b : ℤ} (hl : ((KSlot (RΓ X) ps).obj d).IsLE b) :
    ((RΓ (QSlot X ps)).obj d).IsLE b :=
  ((h.slot_rel.app d).isLE b).mp hl

theorem concentrated_iff :
    Concentrated (QSlot X ps) d ↔ ((KSlot (RΓ X) ps).obj d).IsLE 0 :=
  P2.concentrated_iff.trans ((h.slot_rel.app d).isLE _).symm

theorem Γ_zero_iff :
    IsZero ((Γ (QSlot X ps)).obj d) ↔ ((KSlot (RΓ X) ps).obj d).IsGE 1 :=
  P2.Γ_zero_iff.trans ((h.slot_rel.app d).isGE _).symm


theorem Γ_zero {b : ℤ} (hl : ((KSlot (RΓ X) ps).obj d).IsGE b) (hb : 0 < b) :
    IsZero ((Γ (QSlot X ps)).obj d) :=
  Γ_zero_of_ge (h.isGE hl) hb

theorem slot_rel_append (qs : List (Cut T)) :
    DQRel (KSlot (RΓ X) (qs ++ ps)) (KSlot (RΓ (QSlot X ps)) qs) :=
  .trans (.iso (KSlot.append ..)) (KSlot.dqrel h.slot_rel _)

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
variable (hx : r.IsSheaf X) {q : Cut T}
include hx

theorem crt (ha : SlotAcyclic (RΓ X) [p,q]) :
    CartSq (QSlot X ps) p q ∧ CoCartSq (QSlot X ps) p q := by
  have ha' := ha.qslot h
  exact ⟨(hx.qslot ps).cartSq ha'.nonneg, (hx.qslot ps).cocartSq ha'⟩

/-- Freshness instance, e.g. a pin disjoint from a mark. -/
theorem iso_of_mem (hp : p ∈ ps) (ha : SlotAcyclic (RΓ X) [p,q]) :
    ∀ d, IsIso (inc (QSlot X ps) q d) :=
  (hx.iso_qslot_iff h).mpr (ha.subperm
    ((List.Perm.swap _ _ []).subperm.trans
      (((List.singleton_sublist.mpr hp).cons_cons _).subperm)))

end BSD.SharedCat.QSlot.Regular

namespace BSD.P2
open SharedCat QSlot
attribute [local instance] Abelian.hasFiniteBiproducts


variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

variable [IsOrderedAddMonoid W] [Finite I]
variable {C : Type*} [Category* C] [Abelian C]
variable {lo hi : I → W} {G : Rules (Twist I P S)} {p q g : Cut (Twist I P S)}

namespace IsFrame

section
variable {R : ChDiagram (Twist I P S) C} (h : IsFrame lo hi G R)
include h

omit h [Finite I] in
theorem clean_single [Finite I] {C : Type*} [Category* C] [Abelian C]
    {lo hi : I → W} {G : Rules (Twist I P S)} {p : Cut (Twist I P S)}
    {R : ChDiagram (Twist I P S) C} (h : IsFrame lo hi G R)
    (hp : OneCut p) : Clean R [p] :=
  .single h.toInertia.ge (h.single hp).ge

omit h [Finite I] in
theorem clean_contact [Finite I] {C : Type*} [Category* C] [Abelian C]
    {lo hi : I → W} {G : Rules (Twist I P S)} {p q : Cut (Twist I P S)}
    {R : ChDiagram (Twist I P S) C} (h : IsFrame lo hi G R)
    (hc : Contact p q) : Clean R [p,q] :=
  .pair h.toInertia.ge (h.single hc.first).ge (h.single hc.second).ge (h.contact hc).ge

omit h [Finite I] in
theorem clean_pair [Finite I] {C : Type*} [Category* C] [Abelian C]
    {lo hi : I → W} {G : Rules (Twist I P S)} {p q g : Cut (Twist I P S)}
    {R : ChDiagram (Twist I P S) C} (h : IsFrame lo hi G R)
    (hp : OneCut p) (hq : OneCut q) (hg : G p q g) : Clean R [p,q] :=
  .pair h.toInertia.ge (h.single hp).ge (h.single hq).ge (h.pair hg).ge
end

variable [LinearOrder I]
variable {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [IsDirectedOrder V]
variable {r : RayData I V (Twist I P S)}
variable [HasColimitsOfShape (Cut V) C] [HasExactColimitsOfShape (Cut V) C]
variable {X : Sh I (Twist I P S) C} (h : IsFrame lo hi G (RΓ X)) (hx : r.IsSheaf X)
include h hx

omit h hx [IsOrderedAddMonoid W] [LinearOrder I] [Finite I] in
theorem reg [IsOrderedAddMonoid W] [Finite I] {C : Type*} [Category* C] [Abelian C]
    {lo hi : I → W} {G : Rules (Twist I P S)}
    [LinearOrder I] {V : Type} [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsDirectedOrder V] {r : RayData I V (Twist I P S)}
    [HasColimitsOfShape (Cut V) C] [HasExactColimitsOfShape (Cut V) C]
    {X : Sh I (Twist I P S) C} (h : IsFrame lo hi G (RΓ X)) (hx : r.IsSheaf X)
    (p : Cut (Twist I P S)) : Reg X p :=
  Twist.cut_induction (Reg X) (reg_zero X) (fun _ _ => Reg.add)
    (fun _ _ => hx.reg (h.single (.unary _ _)).ge)
    (fun _ _ hn _ => hx.reg (h.single (.seam hn _)).ge) p


theorem mono_map {a b : (Twist I P S)} (f : a ⟶ b) : Mono (X.map f) :=
  (h.reg hx (Cut.ofLE f.le)).mono_map f (by simp [Cut.ofLE])

theorem mono_Γ {a b : (Twist I P S)} (f : a ⟶ b) : Mono ((Γ X).map f) := by
  have := h.mono_map hx f
  change Mono ((sections I C).map (X.map f))
  infer_instance

theorem regular_single (p : Cut (Twist I P S)) : Regular X [p] :=
  regular_singleton.mpr (h.reg hx p)

theorem regular_contact (hc : Contact p q) : Regular X [p,q] :=
  hx.regular (h.clean_contact hc)

/-- Regularity for the pair guarded by a prescribed triple. -/
theorem regular_pair (hg : G p q g) : Regular X [p,q] :=
  hx.regular (.pair h.toInertia.ge
    (h.regular_single hx p).clean.nonneg (h.regular_single hx q).clean.nonneg
    (h.pair hg).ge)

theorem killed_pair (hg : G p q g) : Killed (QSlot X [p,q]) g :=
  hx.killed_qslot (h.regular_pair hx hg) (h.guard hg)

omit h hx [IsOrderedAddMonoid W] [LinearOrder I] [Finite I] in
theorem cartSq [IsOrderedAddMonoid W] [Finite I] {C : Type*} [Category* C] [Abelian C]
    {lo hi : I → W} {G : Rules (Twist I P S)} {p q : Cut (Twist I P S)}
    [LinearOrder I] {V : Type} [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsDirectedOrder V] {r : RayData I V (Twist I P S)}
    [HasColimitsOfShape (Cut V) C] [HasExactColimitsOfShape (Cut V) C]
    {X : Sh I (Twist I P S) C} (h : IsFrame lo hi G (RΓ X)) (hx : r.IsSheaf X)
    (hc : Contact p q) : CartSq X p q :=
  hx.cartSq (h.contact hc).ge

end IsFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
