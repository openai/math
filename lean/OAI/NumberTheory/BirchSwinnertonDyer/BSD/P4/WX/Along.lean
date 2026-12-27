module

public import Mathlib.Data.Fintype.WithTopBot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepDay

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal
namespace BSD.P4
open P2 Log SharedCat


namespace WX

open LegTwist Bead

variable {C : Context} (W : WX C)

/-- An extra independent axis, with (possibly padded) support. -/
structure Along where
  loc : W.α → C.model.axes
  pad : W.α → Set ℝ := fun i => C.model.pool (loc i)
  ok : ∀ i, C.model.pool (loc i) ⊆ pad i := by intros; exact .rfl
  disjoint : ∀ i, Disjoint (W.support i) (pad i)

namespace Along

variable {W} (a : W.Along)


lemma mem (i) : (a.loc i : ℝ) ∈ a.pad i := a.ok i (C.model.mem_pool _)

lemma ne (i r) : W.k i r ≠ a.loc i := fun e =>
  Set.disjoint_left.mp (a.disjoint i) ((W.B i).mem r) (e.symm ▸ a.mem i)

/-- Bigger window. -/
abbrev both : WX C where
  α := W.α
  I := WithTop W.I
  b := W.b
  B i := {
    k := ⟨(Option.elim · (a.loc i : ℝ) (W.k i)), by
      rintro (_|r) (_|s) h
      · rfl
      · exact (a.ne i s h.symm).elim
      · exact (a.ne i r h).elim
      · exact congrArg _ ((W.k i).injective h)⟩
    s := W.support i ∪ a.pad i
    mem := by
      rintro (_|r)
      · exact Or.inr (a.mem i)
      · exact Or.inl ((W.B i).mem r) }
  allows i := by
    constructor
    · rintro (_|r)
      · exact (a.loc i).prop
      · exact (W.allows i).mem r
    · rintro (_|r)
      · exact (a.ok i).trans Set.subset_union_right
      · exact ((W.allows i).pool r).trans Set.subset_union_left

abbrev left : a.both.Limb where
  I := W.I
  B := W.B
  allows := W.allows
  e := ⟨some, Option.some_injective _⟩
  sub _ := ⟨Set.subset_union_left, fun _ => rfl⟩

abbrev right : a.both.Limb where
  I := Unit
  B i := {
    k := ⟨fun _ => a.loc i, fun _ _ _ => Subsingleton.elim ..⟩
    s := a.pad i
    mem _ := a.mem i }
  allows i := ⟨fun _ => (a.loc i).prop, fun _ => a.ok i⟩
  e := ⟨fun _ => ⊤, fun _ _ _ => Subsingleton.elim ..⟩
  sub _ := ⟨Set.subset_union_right, fun _ => rfl⟩

lemma apart : a.left.Apart a.right := a.disjoint

abbrev step : W.Step a.both := a.left.step

lemma ne_top (r : W.I) : a.left.e r ≠ ⊤ := Option.some_ne_none _

lemma card : Nat.card a.both.I = Nat.card W.I + 1 := by
  change Nat.card (Option W.I) = _
  simp


variable (g : Glass C.R)

abbrev tensor : BiAdd (W.vpG g) (a.right.wx.vpG g) (a.both.vpG g) :=
  a.apart.tensorG g

variable {g}
variable {w : W.α → Wrd W.I} (hw : W.Valid w)
variable (l : Cut W.L)

/-- Right-hand leg tray. -/
abbrev tray : a.right.wx.Tray :=
  ⟨1,[legCut () l]⟩

/-- Slot to the right of the left ambient system. -/
abbrev onTray (w : W.α → Wrd W.I) : a.both.Tray :=
  ⟨a.step.word w,[legCut ⊤ l]⟩

lemma peel (w : W.α → Wrd W.I) :
    Limb.PeelTray a.left a.right ⟨w,[]⟩ (a.tray l) (a.onTray l w) where
  apart := a.apart
  scalar := rfl
  word := rfl
  ps := .of_eq (congrArg (fun t => [t]) (a.right.step.tm_legCut () l))

lemma tray_sound (h : a.right.wx.Loose g) (d) : ((a.tray l).box d).SoundG g :=
  h.soundG_of_length (.one _ a.right.allows)
    ⟨[()],0,.cons (.mark (.leg _ rfl)) (by simp) .nil⟩
    (by change 1 = Nat.card Unit; simp)

include hw
lemma onTray_blank (h : a.both.Loose g) : (a.onTray l w).BlankG g :=
  h.blankG (a.step.valid hw)
    ⟨[⊤],0,.cons (.mark (.leg _ rfl)) (by simp) .nil⟩


variable (h₁ : a.right.wx.Loose g) (h₂ : a.both.Loose g)
include h₁ h₂

lemma frozen {d} {v} (r : RepBy (((a.tray l).box d).secG g) v) :
    Nonempty (Txn (Obj.change ((a.tensor g).right v)) ((a.left.joinMap a.right).right d)
      (W.XG g w) ((a.onTray l w).slotG g)) := by
  let snd := a.tray_sound l h₁ d
  let t := (a.peel l w).stack (.nil hw g) snd.blank (a.onTray_blank hw l h₂)
  exact ⟨(t.right snd.conc).changeF (r.freezeRight _)⟩

omit hw h₁ h₂
variable (h : W.b.Light) (s : Spec)

abbrev beadCoef (g : Glass C.R) : a.right.wx.vpG g :=
  a.right.wx.beadVP h () s 1 g

/-- Tensoring by a scalar bead on the fresh axis. -/
abbrev beadTensor (g : Glass C.R) : W.vpG g ⥤ a.both.vpG g :=
  (a.tensor g).right (a.beadCoef h s g)

abbrev beadTray (w : W.α → Wrd W.I) := a.onTray (W.beadFibre h s) w

include hw h₁ h₂ in
lemma frozen_bead :
    Nonempty (Txn (Obj.change (a.beadTensor h s g)) a.step.tm
      (W.XG g w) ((a.beadTray h s w).slotG g)) := by
  have t := a.frozen hw (W.beadFibre h s) h₁ h₂ (a.right.wx.beadBoxRep h () s 1 1 h₁)
  rwa [Limb.joinMap_right_base] at t

end Along
end WX
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
