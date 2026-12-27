module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Division.Division


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List

namespace RayData.Sound

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]
variable {ps qs : List (Cut T)} {d : T} {b : ℤ} {R S : ChDiagram T C}
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
variable {g p₁ p₂ g₁ g₂ : Cut T}
variable (h : r.Sound R)
include h

theorem guard_extend (hc : Clean R ps) (hg : IsGuard R ps g) (hq : ps <+~ qs) :
    IsGuard R qs g := by
  exact Division.guard_extend h hc hg hq

theorem lower_transfer (hc : Clean R ps)
    (h₁ : Guarded R (p₁::ps) g₁) (h₂ : Guarded R (p₂::ps) g₂)
    (ha : SlotAcyclic R [g₁,g₂]) (hq : ps <+~ qs)
    (hl : ((KSlot R qs).obj (d - (p₁.val - g₁.val))).IsGE b)
    (hr : ((KSlot R qs).obj (d - (p₂.val - g₂.val))).IsGE b)
    (hb : ((KSlot R qs).obj
      (d - ((p₁.val - g₁.val) + (p₂.val - g₂.val)))).IsGE (b-1)) :
    ((KSlot R qs).obj d).IsGE b := by
  exact Division.lower_transfer h hc h₁ h₂ ha hq hl hr hb

theorem upper_transfer (hc : Clean R ps)
    (h₁ : Guarded R (p₁::ps) g₁) (h₂ : Guarded R (p₂::ps) g₂)
    (ha : SlotAcyclic R [g₁,g₂]) (hq : ps <+~ qs)
    (hl : ((KSlot R qs).obj (d + (p₁.val - g₁.val))).IsLE b)
    (hr : ((KSlot R qs).obj (d + (p₂.val - g₂.val))).IsLE b)
    (hb : ((KSlot R qs).obj
      (d + ((p₁.val - g₁.val) + (p₂.val - g₂.val)))).IsLE (b+1)) :
    ((KSlot R qs).obj d).IsLE b := by
  exact Division.upper_transfer h hc h₁ h₂ ha hq hl hr hb


theorem acyclic_of_guard (hc : Clean R ps) (hg : IsGuard R ps g)
    (ha : SlotAcyclic R [g,p₁]) : SlotAcyclic R (p₁::ps) :=
  (h.guard_extend hc hg (List.sublist_cons_self _ _).subperm).acyclic
    (ha.subperm ((List.nil_sublist ps).cons_cons _ |>.cons_cons _).subperm)

end RayData.Sound

namespace IsFrame

variable {C : Type*} [Category* C] [Abelian C]

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

variable {lo hi : I → W} {R R' : ChDiagram (Twist I P S) C}
variable {ps qs : List (Cut (Twist I P S))} {G : Rules (Twist I P S)}
variable {p q g : Cut (Twist I P S)}


variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S] [PoleSite P]
variable (h : IsFrame lo hi G R)
include h

theorem clean_cut (p : Cut (Twist I P S)) : Clean R [p] := by
  exact Division.clean_cut h p

theorem clean_guard (t : G p q g) : Clean R [p,q] :=
  .pair (slotNonneg_nil.mp (h.clean_cut p [] (List.nil_sublist _).subperm))
    (h.clean_cut p).nonneg (h.clean_cut q).nonneg (h.pair t).ge

theorem guard_extend (t : G p q g) (hp : [p,q] <+~ ps) : IsGuard R ps g :=
  (h.sound (Classical.choice PoleSite.atlas_exists)).guard_extend (h.clean_guard t) (h.guard t) hp

theorem guardSlot (t : G p q g) (ps) : IsGuard R (p::q::ps) g :=
  h.guard_extend t ((List.nil_sublist ps).cons_cons _ |>.cons_cons _).subperm

end IsFrame
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
