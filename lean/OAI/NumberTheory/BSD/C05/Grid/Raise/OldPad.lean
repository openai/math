module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Concrete

/-!
# Coherent padding in the presence of old axes

This notion will allow padding the families given by appending probes:
the tiers become appended axes, and we need coherent split data on
diagrams with the old and new axes together.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness

namespace Edge

variable (e : Edge) (b : Type) (old : Bool → Type) (α β : Type)

/-- The padding edge for old + new. -/
def oldPad : PadEdge (DSum old (e.src.axes b α β)) (e.layer.axes b)
    (DSum old (e.dst.axes b α β)) where
  equiv := dpair
    ((Equiv.sumAssoc ..).trans ((Equiv.refl (old false)).sumCongr (e.first b α)))
    (.sumEmpty _ Empty)

lemma oldPad_left :
    (e.oldPad b old α β).left = (DInc.refl old).block (e.pad b α β).left := by
  funext c
  cases c <;> ext (_|_) <;> rfl

lemma oldPad_left_true :
    (e.oldPad b old α β).left true = .refl _ := rfl

lemma inl_trans_oldPad_left :
    DInc.inl.trans (e.oldPad b old α β).left = .inl :=
  dpair_ext rfl rfl

lemma inr_trans_oldPad_left :
    DInc.inr.trans (e.oldPad b old α β).left = (e.pad b α β).left.trans .inr :=
  dpair_ext rfl rfl

lemma oldPad_right :
    (e.oldPad b old α β).right = (e.pad b α β).right.trans .inr := by
  apply dpair_ext
  · rfl
  · ext i; cases i

/-- Coordinate coherence for two successive padding edges. The second-kind
part maps by the identity throughout (`oldPad_left_true`). -/
lemma oldPad_assoc :
    (((loMid.oldPad b old α β).equiv false).sumCongr (.refl b)).trans
      ((midHi.oldPad b old α β).equiv false) =
      (Equiv.sumAssoc ..).trans ((loHi.oldPad b old α β).equiv false) := by
  ext (((_|_)|_)|_) <;> rfl

lemma oldPad_left_left :
    (loMid.oldPad b old α β).left.trans (midHi.oldPad b old α β).left =
      (loHi.oldPad b old α β).left := by
  apply dpair_ext
  · ext (_|_) <;> rfl
  · rfl

lemma oldPad_left_right :
    ((loMid.oldPad b old α β).right false).trans ((midHi.oldPad b old α β).left false) =
      Function.Embedding.inl.trans ((loHi.oldPad b old α β).right false) :=
  rfl

lemma oldPad_right_right :
    (midHi.oldPad b old α β).right false =
      Function.Embedding.inr.trans ((loHi.oldPad b old α β).right false) :=
  rfl

end Edge

variable {M : MarkAlg} {b : Type} [Finite b] {C : Stage} [C.Tensor]

abbrev oldPadShape (M : MarkAlg) (b : Type) [Finite b]
    (old : Bool → Type) [∀ c, Finite (old c)] (α β : Type) [Finite α] [Finite β] :
    FamShape (padShape b) where
  shape t := FShape M (DSum old (t.axes b α β)) (fun _ => True)
  VSplit e := (e.oldPad b old α β).VSplit
  LSplit e := (e.oldPad b old α β).LSplit

variable (W : ∀ (ι : Bool → Type) [∀ c, Finite (ι c)], FDiag M ι C)

abbrev OldPads (Y : Pad b C)
    (old : Bool → Type) [∀ c, Finite (old c)] (α β : Type) [Finite α] [Finite β] :=
  Pads (oldPadShape M b old α β) Y (fun t => W (DSum old (t.axes b α β)))

/-- The diagrams support padding on axes given by appending the tier axes
to the old axes. -/
def HasOldPad (Y : Pad b C) : Prop :=
  ∀ (old : Bool → Type) [∀ c, Finite (old c)] (α β : Type) [Finite α] [Finite β],
    Nonempty (OldPads W Y old α β)

end OAI.NumberTheory.BSD.C05
