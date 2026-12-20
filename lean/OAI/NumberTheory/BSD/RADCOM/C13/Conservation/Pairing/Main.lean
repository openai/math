module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.PairingService
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Blocks
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.System
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Bracket
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Lift
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Basic
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD

/-!
# Pure pairing by Casimir split
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Eul Sheet
open scoped RealInnerProductSpace

section
variable [Pen.Laws] [GramTheory] [RuleService] [ExpansionService] [EnergyService]

section
variable {T : Tower} {W : Coh} [T.Laws] [W.Strict] [W.Linear KB] [W.Metric] [W.TensorCompat]

open QMat in
private theorem pairing_entry {A B : Flag T W} {H : Pen T W.C} {u Q} {Y : Tests T W.N}
    (p : B.Product A H) (r : Reference H u Q) (h : Y.Good)
    {x} (hx : x ∈ A.dom) {i j k l} (hi : i ∈ A.supp) (hj : j ∈ u)
    (hk : k ∈ A.supp) (hl : l ∈ u)
    (c : color i = color j) (c' : color k = color l) :
    q B.deg x ((unitRow i).cross (unitRow j)) ((unitRow k).cross (unitRow l)) =
      ⟪H.gram Y.c W.d 0 j l, cutGram A.F.gen Y.g A.X x i k⟫ := by
  have g := p.gleam r
  have t : Tensorial Y.J (A.supp ∪ H.supp) (B.sys Y u) := by
    change Tensorial Y.J (A.F.supp ∪ _) _
    rw [← p.supp]
    exact p.both.tensorial g h

  have e := t.casimir_split_entry h.test
    (h.tuned_g.tensorial p.left.sub.sound_true)
    (h.tuned_d.tensorial p.right.fine.sound_true)
    (p.blocks r h) (p.left.sound.width hx).on (HMat.on_zero _)
    hi (r.support ▸ hj) hk (r.support ▸ hl) c c'
  rw [p.both.empty g h, br, br, bra_eq_neg_d_cross, bra_eq_neg_d_cross, neg_mul_neg,
    (p.both.reads g).hess (p.mem hx r.zero_mem)
      ((Row.unit hi c).cross (Row.unit hj) g.disjoint)
      ((Row.unit hk c').cross (Row.unit hl) g.disjoint),
    add_zero, real_inner_comm] at e
  exact e


end
end

public theorem pairingService
    [Pen.Laws] [GramTheory] [RuleService] [ExpansionService] [EnergyService] :
    PairingService where
  pairing := by
    intro T _ W _ _ _ _ Y d M A H B ta tw Q h b hg X X' l a w ha hw y hy z hz i j

    have sound {F : Pen T W.C} {m u t} (f : Mixed F m u t) :
        F.Sound W.Bundle := ⟨⟨f.ex,f.linear,f.nonempty⟩,f.bun⟩
    have p : Flag.Product ⟨B,X'⟩ ⟨A,X⟩ H :=
      ⟨b.product, ⟨sound b.left, l.left⟩, sound b.ref.toMixed, ⟨sound b.both,l.both⟩, l.split⟩
    have hx : M.diag a w ∈ A.dom := b.left.mem
      ⟨(M.width_diag a w).mono Finset.subset_union_left,(b.marks.diag_mem ha hw).2⟩
    have s : M.markers ⊆ A.supp := b.left.supp ▸ Finset.subset_union_left
    have c {k} (hk : k ∈ M.markers) := b.marks.color k (M.markers_subset_all hk)
    have e := pairing_entry p b.ref h hx (s hy) (M.mu_mem_refs i j)
      (s hz) (M.vr_mem_refs i)
      (by rw [c hy,b.marks.color_mu]) (by rw [c hz,b.marks.color_vr])
    rw [hg, Marks.vr,b.entry] at e
    simpa [Marks.vr,Flag.deg] using e

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
