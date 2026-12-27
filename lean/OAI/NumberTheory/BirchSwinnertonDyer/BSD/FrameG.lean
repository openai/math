module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Builder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Forest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ToGlass


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory LegTwist QSlot
open scoped SharedCat.Cut

variable {C : Context} (W : WX C) (g : Glass C.R)
variable {w : W.α → Wrd W.I}

/-- Ordinary frames in every leg slice after any coefficient change. -/
theorem frameG (hw : W.Valid w) :
    SliceFrame (RΓ (W.XG g w)) (W.margins hw) (W.margins hw) FrameRule := by
  exact W.framePush g hw

abbrev edgeRule : Cut W.S → Prop := fun s => s.val.Capped

/-- Forest using any seam oriented with capped support.
Boolean: true permits leg marks. -/
abbrev Forest (leg : Bool) : List (Cut W.T) → Prop :=
  LegTwist.Forest leg W.edgeRule

abbrev Rooted (leg : Bool) : List (Cut W.T) → List W.I → Prop :=
  LegTwist.Rooted leg W.edgeRule

theorem flex_ord (hw : W.Valid w) :
    Flex (RΓ (W.XG g w)) false W.edgeRule (W.margins hw) (W.margins hw) :=
  (W.frameG g hw).flex Pays.ctrl

theorem reg_pin (hw : W.Valid w) (i : W.I) (p : Cut W.P) :
    Reg (W.XG g w) (pinCut i p) :=
  (W.frameG g hw).reg_pin (W.isPMatG g hw).toIsSheaf i p

theorem reg_edge (hw : W.Valid w) (i j : W.I) (e : Cut W.S) :
    Reg (W.XG g w) (edgeCut i j e) :=
  (W.frameG g hw).reg_edge (W.isPMatG g hw).toIsSheaf i j e

/-- Whether all requested forests allow width moves (leg marks need
adjustability, otherwise automatic). -/
def Loose (leg : Bool := true) : Prop :=
  leg → ∀ ⦃w⦄, W.Valid w → Adjustable (RΓ (W.XG g w))

theorem loose_ord : W.Loose g false :=
  fun h => by cases h

namespace Loose
variable {W g} {leg : Bool}

theorem flex (h : W.Loose g leg) (hw : W.Valid w) :
    Flex (RΓ (W.XG g w)) leg W.edgeRule (W.margins hw) (W.margins hw) := by
  cases leg
  · exact W.flex_ord g hw
  exact (W.flex_ord g hw).upgrade (h rfl hw)

theorem reg_leg (h : W.Loose g) (hw : W.Valid w) (i : W.I) (l : Cut W.L) :
    Reg (W.XG g w) (legCut i l) :=
  (h.flex hw).reg_leg (W.isPMatG g hw).toIsSheaf i l

theorem regular (h : W.Loose g leg) (hw : W.Valid w)
    {ps} (hf : W.Forest leg ps) : Regular (W.XG g w) ps :=
  (h.flex hw).regular (W.isPMatG g hw).toIsSheaf hf

theorem blankG (h : W.Loose g leg) {x : W.Tray} (hw : W.Valid x.w)
    (hf : W.Forest leg x.ps) : x.BlankG g :=
  ⟨hw, h.regular hw hf⟩

theorem soundG_of_length (h : W.Loose g leg) {x : W.Box} (hw : W.Valid x.w)
    (hf : W.Forest leg x.ps) (hlen : x.ps.length = Nat.card W.I) :
    x.SoundG g :=
  ⟨h.blankG hw hf, (h.flex hw).concentrated_of_length
    (W.isPMatG g hw).toIsSheaf hf hlen x.d⟩
end Loose

/-- Leg and pin have acyclic double slot on each axis. -/
def Unpinned (l : Cut W.L) (p : Cut W.P) : Prop :=
  ∀ ⦃w⦄, W.Valid w → ∀ i : W.I,
    SlotAcyclic (RΓ (W.XG g w)) [legCut i l, pinCut i p]

variable {W g} {l : Cut W.L} {p : Cut W.P}

/-- Variant of iso_qslot_iff with natural-transformation (rather than
component) isomorphism. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.IsSheaf.slot_increase_iff
    {I T D : Type*} [Finite I] [LinearOrder I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* D] [Abelian D]
    {A : Type} [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] [IsDirectedOrder A]
    [Limits.HasColimitsOfShape (Cut A) D] [HasExactColimitsOfShape (Cut A) D]
    {r : RayData I A T} {X : Sh I T D} {ps : List (Cut T)} {q : Cut T}
    (h : r.IsSheaf X) (hp : Regular X ps) :
    IsIso (increase (QSlot X ps) q) ↔ SlotAcyclic (RΓ X) (q :: ps) := by
  rw [← h.iso_qslot_iff hp]
  constructor
  · intro _ d; exact inferInstanceAs (IsIso ((increase (QSlot X ps) q).app d))
  · intro e; exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ e

theorem Unpinned.leg (h : W.Unpinned g l p) (hw : W.Valid w) (i : W.I) :
    IsIso (increase (QSlot (W.XG g w) [pinCut i p]) (legCut i l)) := by
  have hr := regular_singleton.mpr (W.reg_pin g hw i p)
  exact ((W.isPMatG g hw).toIsSheaf.slot_increase_iff hr).mpr (h hw i)

theorem Unpinned.pin (h : W.Unpinned g l p) (loose : W.Loose g)
    (hw : W.Valid w) (i : W.I) :
    IsIso (increase (QSlot (W.XG g w) [legCut i l]) (pinCut i p)) := by
  have hr := regular_singleton.mpr (loose.reg_leg hw i l)
  exact ((W.isPMatG g hw).toIsSheaf.slot_increase_iff hr).mpr
    ((h hw i).subperm (List.Perm.swap _ _ []).subperm)

theorem loose_of_unpinned
    (h : ∀ (l : Cut W.L) (w : Ctrl W.b.u ℝ), ∃ p : Cut W.P,
      w ≤ mass p.val ∧ W.Unpinned g l p) :
    W.Loose g := by
  intro _ x hw i l w
  obtain ⟨p, hp, u⟩ := h l w
  exact ⟨p, hp, u hw i⟩

variable {leg : Bool} {ps : List (Cut W.T)} {V : WX C} (s : W.Step V)

theorem Forest.step (hf : W.Forest leg ps) :
    V.Forest leg (ps.map s.tm.cut) :=
  hf.map (s.forestMap leg (fun _ h => Ctrl.Capped.reindex h s.r s.linLe.lin))

theorem Rooted.step {vs} (hf : W.Rooted leg ps vs) :
    V.Rooted leg (ps.map s.tm.cut) (vs.map s.e) :=
  hf.map (s.forestMap leg (fun _ h => Ctrl.Capped.reindex h s.r s.linLe.lin))

theorem Forest.stamp (hf : W.Forest leg ps) (i : W.α) :
    LegTwist.Forest leg (fun e => e.val.Capped) (ps.map (W.stamp i).cut) :=
  hf.map (W.stamp_forestMap i leg (fun _ h => Ctrl.Capped.eval h i))

theorem Loose.more (h : W.Loose g leg) (k : g.Over) :
    W.Loose (g.trans k) leg := by
  exact fun l _ hx => adjustPush k (h l hx)

theorem Loose.push (h : W.Loose (.clear _) leg) (g : Glass C.R) :
    W.Loose g leg :=
  h.more g

theorem Unpinned.more (h : W.Unpinned g l p) (k : g.Over) :
    W.Unpinned (g.trans k) l p := by
  exact fun _ hx i => acyclicPush k (h hx i)

theorem Unpinned.push (h : W.Unpinned (.clear _) l p) (g : Glass C.R) :
    W.Unpinned g l p :=
  h.more g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
