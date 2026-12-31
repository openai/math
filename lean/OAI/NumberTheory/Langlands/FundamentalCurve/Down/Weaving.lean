module

public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cam
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.AtlasLaw
import OAI.NumberTheory.Langlands.CohNat
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Coherence and transport for Atlas. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open CategoryTheory.Langlands

open Var Spindle
open scoped Ac

variable {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ]
variable {C D : Ac.{0}} [Tensor C] [Tensor D]

def TreeLens (g : TFun C D) (X : C) (w : Tree) :
    Lens g.toAF (w.eval X) (w.eval (g X)) := ⟨(w.tmap g X).symm⟩

variable (g : TFun C D) (X : C)

theorem treeLens_pair (w v) :
    TreeLens g X (w.pair v) = (TreeLens g X w).tensor (TreeLens g X v) := rfl

private theorem fit (w : Tree) :
    w.tmap g X = g.fit w.ctx (fun _ => X) := by
  induction w with
  | leaf => rfl
  | pair w v i j => rw [Tree.tmap, i, j]; rfl

theorem treeLens_reindex {w v : Tree} (e : w.pos ≃ v.pos) :
    (TreeLens g X w).send (TreeLens g X v) (Tree.reindex e X).hom =
      (Tree.reindex e (g X)).hom := by
  unfold Lens.send TreeLens Tree.reindex
  rw [fit, fit, ← Mor.seq_assoc]
  rw [IsoA.symm_inv,IsoA.symm_hom,g.fit_coh]
  simp

theorem braid (w v : Tree) :
    Tree.reindex (w := w.pair v) (v := v.pair w) (Equiv.sumComm ..) X =
      tBraid (w.eval X) (v.eval X) :=
  Ctx.Iso.coh_braid (fun _ => X) w.ctx v.ctx

variable {g X} [Abel C] [Abel D]

theorem Lens.tensor_cut [TensorExact D] {X Y : C} {A B : D}
    (x : Lens g.toAF X A) (y : Lens g.toAF Y B)
    (hg : g.toAF.Exact) (U V) :
    (x.tensor y).cut (U.tensor V) = (x.cut U).tensor (y.cut V) := by
  unfold Lens.cut
  rw [g.sub_tensor hg.rightExact, ← Mor.seq_push]
  change ((g.mul X Y).hom ≫ₐ (g.mul X Y).inv ≫ₐ x.i.hom ⊗ₐ y.i.hom).push _ = _
  simp only [IsoA.hom_inv_seq, Sb.push_tensor]

variable [Measured C]

theorem Atlas.Coherent.woven {a : Atlas M Λ X} (h : a.Coherent) :
    a.Woven where
  toCoherent := h
  right w v E hE := by
    let e : (v.pair w).pos ≃ (w.pair v).pos := Equiv.sumComm ..
    have p := h.perm e ((Ward.meas_pull (.inl : v.pos ↪ (v.pair w).pos)) hE)
    rw [patch (h := (.inr : v.pos ↪ (w.pair v).pos)) (fun _ => rfl), h.left _ _ hE] at p
    rw [p, braid, ← Sb.tensor_top, Sb.braid_push_tensor,Sb.top_tensor]

theorem Atlas.Coherent.of_cells [Measured D] [TensorExact D]
    (hg : g.toAF.Scales 1) (a : Atlas M Λ X) {b : Atlas M Λ (g X)}
    (hb : b.Coherent)
    (f : ∀ w E, (b.n w).cell E = (TreeLens g X w).cut ((a.n w).cell E)) :
    a.Coherent where
  size := by simpa [hg.len_mul] using hb.size
  perm e _ hE := by
    apply (TreeLens g X _).cut_injective hg.faithful_one
    rw [← f, hb.perm _ hE, f, Lens.cut_push _ _ hg.exact, treeLens_reindex]
  left w v _ hE := by
    apply (TreeLens g X _).cut_injective hg.faithful_one
    rw [← f, hb.left _ _ hE, f]
    rw [← Sb.tensor_top, ← Sb.tensor_top, treeLens_pair,Lens.tensor_cut _ _ hg.exact,Lens.cut_top]

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
