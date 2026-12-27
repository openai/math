module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sliced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 SharedCat _root_.CategoryTheory CategoryTheory
open scoped List

variable {I P S L C : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Apart S] [Nulls S]
variable [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable [Category* C] [Abelian C]

variable {R : ChDiagram (LegTwist I P S L) C}
variable {b : Bool} {E : Cut S → Prop} {lo hi : (I → L) → I → W}
variable {G : Rules (Twist I P S)}

theorem SliceFrame.sliced (h : SliceFrame R lo hi G) :
    Sliced plain G R :=
  fun d => ⟨slice d.leg,d.twist,rfl,rfl,_,_,h d.leg⟩

variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S] [PoleSite P]

theorem SliceFrame.flex (h : SliceFrame R lo hi G) (pay : Pays G E) :
    Flex R false E lo hi :=
  ⟨fun l => (h l).toInertia, {
    mark m := by
      cases m with
      | pin p => exact (h.sliced.allows pay).mark ⟨p,rfl⟩
      | leg _ h => cases h
    edge ne m := by
      cases m with | seam s hs => exact (h.sliced.allows pay).edge ne ⟨s,hs,rfl⟩
  }⟩

theorem SliceFrame.flex_empty (h : SliceFrame R lo hi G) :
    Flex R false (fun _ => False) lo hi :=
  h.flex Pays.empty

open Limits QSlot
open scoped Cut
variable [LinearOrder I] [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
variable {r : RayData I W (LegTwist I P S L)}
variable {X : Sh I (LegTwist I P S L) C}
variable {ps : List (Cut (LegTwist I P S L))}

theorem SliceFrame.reg_plain (h : SliceFrame (RΓ X) lo hi G)
    (hX : r.IsSheaf X) (p : Cut (Twist I P S)) :
    Reg X (plainCut p) :=
  hX.reg ((h.sliced.clean_cut p) _ (.refl _))

theorem SliceFrame.reg_pin (h : SliceFrame (RΓ X) lo hi G)
    (hX : r.IsSheaf X) (i : I) (p : Cut P) :
    Reg X (pinCut i p) :=
  h.reg_plain hX _

theorem SliceFrame.reg_edge (h : SliceFrame (RΓ X) lo hi G)
    (hX : r.IsSheaf X) (i j : I) (s : Cut S) :
    Reg X (edgeCut i j s) :=
  h.reg_plain hX _

section
omit [PoleSite P] [LinearOrder I] [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]

theorem Flex.regular [PoleSite P] [LinearOrder I]
    [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    {r : RayData I W (LegTwist I P S L)} {X : Sh I (LegTwist I P S L) C}
    {ps : List (Cut (LegTwist I P S L))}
    (h : Flex (RΓ X) b E lo hi)
    (hX : r.IsSheaf X) (f : Forest b E ps) :
    Regular X ps :=
  hX.regular (h.clean f)

theorem Flex.reg_leg [PoleSite P] [LinearOrder I]
    [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    {r : RayData I W (LegTwist I P S L)} {X : Sh I (LegTwist I P S L) C}
    (h : Flex (RΓ X) true E lo hi)
    (hX : r.IsSheaf X) (i : I) (l : Cut L) :
    Reg X (legCut i l) :=
  hX.reg (h.slotNonneg ⟨[i],0,.cons (.mark (.leg _ rfl)) (by simp) .nil⟩)

end

theorem Flex.concentrated_of_length (h : Flex (RΓ X) b E lo hi)
    (hX : r.IsSheaf X) (f : Forest b E ps) (hlen : ps.length = Nat.card I) (d) :
    Concentrated (QSlot X ps) d := by
  apply (h.regular hX f).concentrated_iff.mpr
  simpa [hlen] using h.forest_le f d

theorem Flex.concentrated_move {I P S L C : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Apart S] [Nulls S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W] [Category* C] [Abelian C]
    {b : Bool} {E : Cut S → Prop} {lo hi : (I → L) → I → W}
    [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S] [PoleSite P]
    [LinearOrder I] [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    {X : Sh I (LegTwist I P S L) C} {ps : List (Cut (LegTwist I P S L))}
    (h : Flex (RΓ X) b E lo hi)
    (hr : Regular X ps) {δ : I → W} (m : Move rectangle (RΓ X) ps δ) {d}
    (hw : Corners ps d (fun x =>
      x.twist.seam.Fits .univ (x.twist.width + δ - hi x.leg))) :
    Concentrated (QSlot X ps) d := by
  apply hr.concentrated_iff.mpr
  simpa using h.upper_move m hw

theorem Flex.Γ_zero_move {I P S L C : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Apart S] [Nulls S]
    [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W] [Category* C] [Abelian C]
    {b : Bool} {E : Cut S → Prop} {lo hi : (I → L) → I → W}
    [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S] [PoleSite P]
    [LinearOrder I] [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
    {X : Sh I (LegTwist I P S L) C} {ps : List (Cut (LegTwist I P S L))}
    (h : Flex (RΓ X) b E lo hi)
    (hr : Regular X ps) {δ : I → W} (m : Move rectangle (RΓ X) ps δ) {d U}
    (hw : Corners ps d (fun x =>
      x.twist.seam.Fits U (δ - x.twist.width - lo x.leg)))
    (hlen : ps.length < U.ncard) :
    IsZero ((Γ (QSlot X ps)).obj d) := by
  have l := h.lower_move m hw
  exact hr.Γ_zero l (by omega)


theorem SliceFrame.leg_pin (h : SliceFrame (RΓ X) lo hi G)
    (hX : r.IsSheaf X) (i : I) (l : Cut L) (p : Cut P) :
    SlotAcyclic (RΓ X) [legCut i l, pinCut i p] ↔
      ∀ d, IsIso (inc (QSlot X [pinCut i p]) (legCut i l) d) :=
  (hX.iso_qslot_iff (hX.regular (h.sliced.clean_cut _))).symm

theorem SliceFrame.adjustable
    (h : SliceFrame (RΓ X) lo hi G) (hX : r.IsSheaf X)
    (clear : ∀ i l (w : W), ∃ p : Cut P, w ≤ mass p.val ∧
      ∀ d, IsIso (inc (QSlot X [pinCut i p]) (legCut i l) d)) :
    Adjustable (RΓ X) := by
  intro i l w
  obtain ⟨p,m,g⟩ := clear i l w
  exact ⟨p,m,(h.leg_pin hX ..).mpr g⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
