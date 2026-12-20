module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.FaceLift
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Pairing

/-!
# Reversing the order of a split
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.DIso

variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
variable (s : DSplit ι κ σ)

def swap : DSplit κ ι σ :=
  s.comp (DEquiv.sumComm κ ι).toIso

theorem swap_apply (b : Bool) :
    s.swap b = (s b).comp (.reindex (.sumComm ..)) := rfl

@[simp] theorem swap_swap : s.swap.swap = s := by
  have h : (DEquiv.sumComm κ ι).toIso.symm = (DEquiv.sumComm ι κ).toIso :=
    funext fun b => QIso.reindex_symm (.sumComm (κ b) (ι b))
  unfold swap
  rw [comp_assoc, ← h, comp_symm, comp_id]

@[simp] theorem swap_left : s.swap.left = s.right := by
  funext b
  change ((s b).toQEmb.comp (QEmb.pad (Equiv.sumComm ..).toEmbedding)).comp
      (QEmb.pad .inl) =
    (s b).toQEmb.comp (QEmb.pad .inr)
  rw [QEmb.comp_assoc, QEmb.pad_trans]
  rfl

@[simp] theorem swap_right : s.swap.right = s.left :=
  (swap_left s.swap).symm.trans (congrArg DIso.left s.swap_swap)

@[simp] theorem swap_joinWidth (V : DWidth κ) (U : DWidth ι) :
    s.swap.joinWidth V U = s.joinWidth U V := by
  unfold joinWidth
  rw [swap_left, swap_right, add_comm]

@[simp] theorem swap_joinPair (Q : DPairing κ) (P : DPairing ι) :
    s.swap.joinPair Q P = s.joinPair P Q := by
  unfold joinPair
  rw [swap_left, swap_right, add_comm]

variable [∀ b, Finite (σ b)]

@[simp] theorem swap_scale : s.swap.scale = s.scale := by
  rw [swap, comp_scale, DEquiv.toIso_scale, mul_one]

@[simp] theorem swap_joinFace (g : DFace κ) (f : DFace ι) :
    s.swap.joinFace g f = s.joinFace f g := by
  refine DFace.ext fun w => ?_
  rw [thick_joinFace, thick_joinFace, swap_left, swap_right, add_comm]

end OAI.NumberTheory.BSD.C05.DIso
