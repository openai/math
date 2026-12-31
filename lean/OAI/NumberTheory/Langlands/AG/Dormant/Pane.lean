module

public import OAI.NumberTheory.Langlands.AG.Dormant.CladAPI
public import OAI.NumberTheory.Langlands.AG.VDivReal

/-!
# Pricing measured lines

A pane comprises a room for working with support, a space of line classes
that count as measured, and a price given to each measured line. We use
price in two ways: trivial for making presentations, exponential for
detecting relations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

structure Pane (k : Type) [Field k] extends Room k where
  measured : AddSubgroup (EPic gd)
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℚ V]
  price : ELine gd → V

attribute [instance] Pane.add Pane.mod

variable {X Y Z : Pane k}

/-- An admissible line. -/
def Seen (X : Pane k) (L : ELine X.gd) : Prop := L.cls ∈ X.measured

lemma Seen.one (X : Pane k) : Seen X (ELine.one _) := by
  simp [Seen]

lemma Seen.mul {L M} (a : Seen X L) (b : Seen X M) : Seen X (L.mul M) := by
  simpa [Seen] using X.measured.add_mem a b

lemma Seen.dual {L} (a : Seen X L) : Seen X L.dual := by
  simpa [Seen] using X.measured.neg_mem a


lemma Seen.pow {L} (a : Seen X L) (n : ℤ) : Seen X (L.pow n) := by
  simpa [Seen] using X.measured.zsmul_mem a n

lemma Seen.iso {L M} (a : Seen X L) (e : L.sheaf ≅ M.sheaf) : Seen X M := by
  rwa [Seen, ← ELine.cls_eq e]

structure Rise (X Y : Pane k) extends Arrow Y.toRoom X.toRoom where
  push : X.V →ₗ[ℚ] Y.V
  seen {L} : Seen X L → Seen Y (L.pull gd)
  pay {L} : Seen X L → push (X.price L) = Y.price (L.pull gd)

namespace Rise

def refl (X : Pane k) : Rise X X where
  toArrow := Arrow.refl _
  push := .id
  seen h := h
  pay _ := rfl

def thenDo (u : Rise X Y) (v : Rise Y Z) : Rise X Z where
  toArrow := v.trans u.toArrow
  push := v.push.comp u.push
  seen h := v.seen (u.seen h)
  pay h := by rw [LinearMap.comp_apply,u.pay h,v.pay (u.seen h)]; rfl

end Rise

lemma Seen.pull (u : Rise X Y) {L} (h : Seen X L) : Seen Y (L.pull u.gd) := u.seen h

end OAI.NumberTheory.Langlands.AG.Dormant
