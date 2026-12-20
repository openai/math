module
public import OAI.NumberTheory.BSD.Cat.Grid.NetTens
public import OAI.NumberTheory.BSD.C11.B.QDegree
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-! # Quaternionic flatness -/

@[expose] public section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Net

variable {ι : Type*} [PartialOrder ι] {κ : Type} [Fintype κ] {L : Type*} [RankLat L]

def QFlat (N : Net ι L) (D : QDegree κ L) : Prop :=
  ∀ A hA, N.Flat (D.scalar A hA)

namespace QFlat

variable {N : Net ι L} {D : QDegree κ L}

theorem scalar (h : N.QFlat D) (A hA) : N.Flat (D.scalar A hA) := h A hA

theorem probe (h : N.QFlat D) (x : QCol κ) : N.Flat (D.probe x) :=
  h _ (QHerm.rankOne_nonneg x)

theorem reg (h : N.QFlat D) (s : LowerSet ι) : D.reg (N s) :=
  (h 0 le_rfl).reg s

theorem reg_hi (h : N.QFlat D) (i : ι) : D.reg (N.hi i) := h.reg _
theorem reg_lo (h : N.QFlat D) (i : ι) : D.reg (N.lo i) := h.reg _

theorem modular (h : N.QFlat D) (s t : LowerSet ι) :
    D.d (N s) + D.d (N t) = D.d (N s ⊓ N t) + D.d (N s ⊔ N t) := by
  apply QHerm.ext_eval
  intro x
  simp only [QHerm.eval_add, ← D.d_probe x]
  exact ((h.probe x).diamond s t).eq

theorem mk (hr : ∀ s : LowerSet ι, D.reg (N s))
    (hm : ∀ s t : LowerSet ι,
      D.d (N s) + D.d (N t) = D.d (N s ⊓ N t) + D.d (N s ⊔ N t)) :
    N.QFlat D := by
  intro A hA
  exact ⟨fun s t => ⟨hr s, hr t, by
    simp only [QDegree.d_scalar, ← inner_add_left, hm]⟩⟩

theorem of_probe (h : ∀ x, N.Flat (D.probe x)) : N.QFlat D := by
  apply mk (fun s => (h 0).reg s)
  intro s t
  apply QHerm.ext_eval
  intro x
  simp only [QHerm.eval_add, ← D.d_probe x]
  exact ((h x).diamond s t).eq

end QFlat

end OAI.NumberTheory.BSD.Net
