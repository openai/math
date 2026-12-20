module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Basic
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Index

/-!
# Axes for padding

* Tier axes: add zero, one, or two first-kind blocks.
* Layer axes: one or two first-kind blocks alone.
* `PadEdge`: a split into primary axes plus a first-kind block.
* `Edge.pad`: canonical edge between tiers.
* `Tier.left`: embedding of primary axes.
* `DIso.tier`: promote a split along the first factor on the primary axes
  to all tiers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05

/-- Axes of a padding layer, for padding block axes `b`. -/
abbrev Layer.axes (l : Layer) (b : Type) : Type :=
  Layer.rec b (b ⊕ b) l

namespace Tier

/-- First-kind axes of tier `t`, starting with primary `α`. -/
abbrev first (t : Tier) (b α : Type) : Type :=
  Tier.rec α (α ⊕ b) (α ⊕ (b ⊕ b)) t

/-- Axes of tier `t`, starting with primary `DPair α β`. -/
abbrev axes (t : Tier) (b α β : Type) : Bool → Type :=
  DPair (t.first b α) β

/-- Inclusion of primary axes, in the first color. -/
def firstLeft (t : Tier) (b α : Type) : α ↪ t.first b α :=
  match t with
  | .lo => .refl α
  | .mid => .inl
  | .hi => .inl

/-- Inclusion of primary axes. -/
def left (t : Tier) (b α β : Type) : DInc (DPair α β) (t.axes b α β) :=
  dpair (t.firstLeft b α) (.refl β)

lemma lo_left (b α β : Type) : lo.left b α β = .refl (DPair α β) :=
  dpair_ext rfl rfl

end Tier

instance (l : Layer) (b : Type) [Finite b] : Finite (l.axes b) := by
  cases l
  · exact ‹Finite b›
  · exact inferInstanceAs (Finite (b ⊕ b))

instance (t : Tier) (b α : Type) [Finite b] [Finite α] : Finite (t.first b α) := by
  cases t
  · exact ‹Finite α›
  · exact inferInstanceAs (Finite (α ⊕ b))
  · exact inferInstanceAs (Finite (α ⊕ b ⊕ b))

/-- Padding edge: decomposition into a pair of axis sets and some first-kind axes. -/
structure PadEdge (ι : Bool → Type) (α : Type) (κ : Bool → Type) where
  equiv : DEquiv (DSum ι (DPair α Empty)) κ

namespace PadEdge

variable {ι κ : Bool → Type} {α : Type} (p : PadEdge ι α κ)

def left : DInc ι κ := p.equiv.toInc.left

def right : DInc (DPair α Empty) κ := p.equiv.toInc.right

variable [∀ b, Finite (ι b)] [Finite α]

def iso : DSplit ι (DPair α Empty) κ := p.equiv.toIso

lemma iso_left : p.iso.left = p.left.toEmb :=
  (DInc.trans_toEmb .inl p.equiv.toInc).symm

lemma iso_right : p.iso.right = p.right.toEmb :=
  (DInc.trans_toEmb .inr p.equiv.toInc).symm

end PadEdge

namespace Edge

variable (e : Edge) (b α β : Type)

/-- Canonical equivalence of axes, in the first color. -/
def first : e.src.first b α ⊕ e.layer.axes b ≃ e.dst.first b α :=
  match e with
  | .loMid => .refl _
  | .midHi => .sumAssoc α b b
  | .loHi => .refl _

lemma first_trans_left :
    ((e.src.firstLeft b α).trans .inl).trans (e.first b α).toEmbedding =
      e.dst.firstLeft b α := by
  cases e <;> rfl

/-- Canonical padding edge between tiers. -/
def pad : PadEdge (e.src.axes b α β) (e.layer.axes b) (e.dst.axes b α β) where
  equiv := dpair (e.first b α) (.sumEmpty β Empty)

lemma trans_left :
    (e.src.left b α β).trans (e.pad b α β).left = e.dst.left b α β := by
  cases e <;> exact dpair_ext rfl rfl

lemma pad_left_true : (e.pad b α β).left true = .refl β := rfl

end Edge

namespace DIso

def tierSwap (α b i : Type) : (α ⊕ b) ⊕ i ≃ (α ⊕ i) ⊕ b :=
  (Equiv.sumAssoc ..).trans
    (((Equiv.refl α).sumCongr (.sumComm b i)).trans (Equiv.sumAssoc ..).symm)

def tierBlock {α α' i : Type} [Finite α] [Finite i] [Finite α']
    (s : QIso (α ⊕ i) α') (b : Type) [Finite b] :
    QIso ((α ⊕ b) ⊕ i) (α' ⊕ b) :=
  (s.block (.id b)).comp (.reindex (tierSwap ..))

variable {α β α' β' : Type} {ι : Bool → Type}
    [Finite α] [Finite α'] [∀ c, Finite (ι c)]
    (s : DSplit (DPair α β) ι (DPair α' β')) (b : Type) [Finite b]

/-- Promote a split on primary axes to tier axes. Adds padding to the left block. -/
def tier : (t : Tier) → DSplit (t.axes b α β) ι (t.axes b α' β')
  | .lo => s
  | .mid => dpair (tierBlock (s false) b) (s true)
  | .hi => dpair (tierBlock (s false) (b ⊕ b)) (s true)

lemma tier_lo : s.tier b .lo = s := rfl

lemma tier_true (t : Tier) : s.tier b t true = s true := by
  cases t <;> rfl

end DIso

/-! ### Squares for the padding edges

The following identities say that lifting along a padded split is
compatible with further padding (commuting square, and the split acts
as identity on the extra axes).
-/

namespace DIso

section

open QEmb

variable {α α' i : Type} [Finite α] [Finite α'] [Finite i]
    (s : QIso (α ⊕ i) α') (b : Type) [Finite b]

lemma tierBlock_left_left : (tierBlock s b).left.left = (pad .inl).comp s.left := by
  rw [tierBlock, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_left, comp_left, QEmb.left, QEmb.left, pad_trans, pad_trans]
  rw [← comp_left, ← block_left s.toQEmb (QEmb.id b)]
  rw [QEmb.left, QEmb.left, QEmb.comp_assoc, pad_trans]
  rfl

lemma tierBlock_left_right : (tierBlock s b).left.right = pad .inr := by
  rw [tierBlock, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_left, comp_right, QEmb.right, QEmb.left, pad_trans, pad_trans]
  exact (block_right _ _).trans (QEmb.comp_id _)

lemma tierBlock_right : (tierBlock s b).right = (pad .inl).comp s.right := by
  rw [tierBlock, QIso.comp_toQEmb, QIso.block_toQEmb, QIso.id_toQEmb, QIso.reindex_toQEmb,
    comp_right, QEmb.right, pad_trans]
  rw [← comp_right, ← block_left s.toQEmb (QEmb.id b)]
  rw [QEmb.right, QEmb.left, QEmb.comp_assoc, pad_trans]
  rfl

variable {b} {c : Type} [Finite c]

open Function.Embedding in
lemma tierBlock_naturality
    (u : α ⊕ b ↪ α ⊕ c)
    (v : α' ⊕ b ↪ α' ⊕ c)
    (f : b ↪ c)
    (hu₁ : inl.trans u = inl)
    (hu₂ : inr.trans u = f.trans inr)
    (hv₁ : inl.trans v = inl)
    (hv₂ : inr.trans v = f.trans inr) :
    (tierBlock s c).left.comp (pad u) = (pad v).comp (tierBlock s b).left := by
  suffices ∀ (x y : QEmb (α ⊕ b) (α' ⊕ c)), x.left = y.left → x.right = y.right → x = y by
    apply this
    · rw [comp_left, comp_left, QEmb.left.eq_def (pad u), pad_trans, hu₁,
        ← QEmb.left, tierBlock_left_left, tierBlock_left_left, ← QEmb.comp_assoc, pad_trans, hv₁]
    · rw [comp_right, comp_right, QEmb.right.eq_def (pad u), pad_trans, hu₂,
        ← pad_trans, ← QEmb.comp_assoc, ← QEmb.right,
        tierBlock_left_right, tierBlock_left_right, pad_trans, pad_trans, hv₂]
  intro x y hl hr
  ext _ (_|_)
  · rw [← mat_left_apply, ← mat_left_apply, hl]
  · rw [← mat_right_apply, ← mat_right_apply, hr]

end

open QEmb in
lemma tierBlock_extra {α α' i b c : Type}
    [Finite α] [Finite α'] [Finite i] [Finite b] [Finite c]
    (s : QIso (α ⊕ i) α') (f : b ↪ c) :
    (tierBlock s c).left.comp (pad (f.trans .inr)) = pad (f.trans .inr) := by
  rw [← pad_trans, ← QEmb.comp_assoc, ← QEmb.right, tierBlock_left_right, pad_trans]

variable {α β α' β' : Type} {ι : Bool → Type}
    [Finite α] [Finite β] [Finite α'] [Finite β'] [∀ c, Finite (ι c)]
    (s : DSplit (DPair α β) ι (DPair α' β')) (b : Type) [Finite b]

lemma tier_left (t : Tier) :
    (s.tier b t).left.comp (t.left b α β).toEmb =
      (t.left b α' β').toEmb.comp s.left := by
  apply dpair_ext
  · cases t
    · exact (QEmb.comp_id _).trans (QEmb.id_comp _).symm
    · exact tierBlock_left_left (s false) b
    · exact tierBlock_left_left (s false) (b ⊕ b)
  · rw [DEmb.comp_apply, left_apply, tier_true]
    exact (QEmb.comp_id _).trans (QEmb.id_comp _).symm

lemma tier_right (t : Tier) :
    (s.tier b t).right = (t.left b α' β').toEmb.comp s.right := by
  apply dpair_ext
  · cases t
    · exact (QEmb.id_comp _).symm
    · exact tierBlock_right (s false) b
    · exact tierBlock_right (s false) (b ⊕ b)
  · rw [right_apply, tier_true]
    exact (QEmb.id_comp _).symm

lemma tier_edge₁ (e : Edge) :
    (s.tier b e.dst).left.comp (e.pad b α β).left.toEmb =
      (e.pad b α' β').left.toEmb.comp (s.tier b e.src).left := by
  apply dpair_ext
  · cases e
    · exact tierBlock_left_left (s false) b
    · exact tierBlock_naturality (b := b) (c := b ⊕ b) (s false)
        ((Edge.midHi.pad b α β).left false)
        ((Edge.midHi.pad b α' β').left false)
        .inl rfl rfl rfl rfl
    · exact tierBlock_left_left (s false) (b ⊕ b)
  · rw [DEmb.comp_apply, DEmb.comp_apply, left_apply, left_apply, tier_true, tier_true]
    exact (QEmb.comp_id _).trans (QEmb.id_comp _).symm

omit [Finite β'] in
lemma tier_edge₂ (e : Edge) :
    (s.tier b e.dst).left.comp (e.pad b α β).right.toEmb =
      (e.pad b α' β').right.toEmb := by
  apply dpair_ext
  · cases e
    · exact tierBlock_left_right (s false) b
    · exact tierBlock_extra (s false) (.inr : b ↪ b ⊕ b)
    · exact tierBlock_left_right (s false) (b ⊕ b)
  · ext _ i; cases i

lemma tier_edge₃ (e : Edge) :
    (s.tier b e.dst).right =
      (e.pad b α' β').left.toEmb.comp (s.tier b e.src).right := by
  rw [tier_right, tier_right, ← DEmb.comp_assoc, ← DInc.trans_toEmb, e.trans_left]

end DIso
end OAI.NumberTheory.BSD.C05
