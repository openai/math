module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimit

/-!
# Recovery of nested pairs
-/
@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy

variable {B : Blocks} {v : Dims B}
variable {ι : Type*} {u : Ultrafilter ι}
variable {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]
variable {d : ∀ i, Deg (L i) (Form v)} {D : Deg M (Form v)}
variable {e : ι → Euler v} {E : Euler v}
variable {C : RankCone u L M}

lemma EILimit.recover_pair (h : EILimit C d D e E)
    {x y} (hx : D.Reg x) (hy : D.Reg y) (le : x ≤ y) :
    ∃ xs ys, xs ≤ ys ∧ VRecover u C.Rep d D xs x ∧ VRecover u C.Rep d D ys y := by
  obtain ⟨xs,hx⟩ := h.relax.upper hx
  obtain ⟨ys,hy⟩ := h.relax.upper hy
  exact ⟨_,_,inf_le_sup,h.recover_inf_sup hx hy le⟩

end OAI.NumberTheory.BSD.RADCOM.Deg
