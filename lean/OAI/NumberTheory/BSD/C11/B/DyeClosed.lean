module
public import OAI.NumberTheory.BSD.C11.B.Rinse
public import OAI.NumberTheory.BSD.C05.Energy.PD

/-! # Closedness across realification -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD

open Paints HeckeWeil.AR

variable {ι : Type} [Fintype ι]

namespace QDegree
open QHerm

variable {L : Type*} [RankLat L] (D : QDegree ι L) (β : Set.Ioc (0:ℝ) 1)

lemma closed_real_iff : (D.real β).Closed ↔ D.Closed := by
  rw [MatrixDegree.closed_iff_view_pd]
  constructor
  · intro h
    rw [closed_iff_scalar]
    intro X hx
    rw [← view_real_rinse D β]
    exact h _ (rinse_pd β hx)
  · intro h X hx
    rw [view_real D hx.nonneg]
    exact h.scalar (wash_pd hx)

lemma Closed.real {D : QDegree ι L} (h : D.Closed) :
    (D.real β).Closed := (closed_real_iff _ _).mpr h

end QDegree
end OAI.NumberTheory.BSD
