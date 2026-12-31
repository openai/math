module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Latitude
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Cube
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.AtlasLaw
import OAI.NumberTheory.Langlands.LabelTensor
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-! Cube marginals of an Atlas. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Atlas

open Var Spindle Vistas
open scoped Ac

variable {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ]
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {X : C}
    {A : Type} [AddCommGroup A] [Module ℝ A]

variable {d : ℕ} [NeZero d]

/-- Physical cube of Ward labels. -/
def cube (a : Atlas M Λ X) (π : A →ₗ[ℝ] M.Mat) (i : Index (Fin d)) :
    Cube d (a.data π) (i.w.eval X) where
  one := a.atIndex i
  two := a.atIndex (i.pair i)
  three := a.atIndex (i.pair (i.pair i))
  four := a.atIndex ((i.pair i).pair (i.pair i))

namespace Woven
variable {a : Atlas M Λ X} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

private abbrev tape (a : Atlas M Λ X) (i : Index I) :
    Tape (i.w.eval X) (Ward M Λ I) := a.atIndex i

variable (h : a.Woven)
include h

private theorem law [Nonempty I] (i : Index I) : (a.atIndex i).law = a.law I := by
  have := h.prob I
  rw [Meter.law, h.mu i]
  simp

private theorem L (i : Index I) (j : Index J) :
    (a.atIndex (i.pair j)).Read ((tape a i).cyl _) (Ward.pull .inl) := by
  refine ⟨Ward.meas_pull _, Meter.ext fun E hE => ?_⟩
  rw [Meter.cell_map _ hE]
  exact h.index_left _ _ hE

private theorem R (i : Index I) (j : Index J) :
    (a.atIndex (i.pair j)).Read ((tape a j).lcyl _) (Ward.pull .inr) := by
  refine ⟨Ward.meas_pull _, Meter.ext fun E hE => ?_⟩
  rw [Meter.cell_map _ hE, h.index_right _ _ hE]
  exact (TensorPP.ofCategory_lcyl ..).symm

private theorem move
    {i : Index I} {j : Index J} {S : Tape (i.w.eval X) (Ward M Λ K)} {f : K ↪ I}
    (hS : (a.atIndex i).Read S (Ward.pull f))
    {g : K ↪ J} (e : i.w.ctx.Iso j.w.ctx) (he : ∀ k, e (i.e (f k)) = j.e (g k))
    {b : IsoA (i.w.eval X) (j.w.eval X)} (hb : e.coh (fun _ => X) = b) :
    (a.atIndex j).Read (S.iso b) (Ward.pull g) := by
  subst b
  refine ⟨Ward.meas_pull _, Meter.ext fun E hE => ?_⟩
  rw [Meter.cell_map _ hE]
  change _ = (Tree.reindex e.equiv X).hom.push (S.cell E)
  rw [hS.cell_eq hE,
    atIndex_cell _ (Ward.meas_pull _ hE),
    atIndex_cell _ (Ward.meas_pull _ hE),
    ← h.perm _ (Ward.meas_pull _ (Ward.meas_pull _ hE))]
  congr 1
  rw [patch (g := i.e.toEmbedding) (h := f.trans i.e.toEmbedding) (fun _ => rfl)]
  exact patch_patch (fun k => (he k).symm) E

open Ctx.Iso

private def shuffle (W X Y Z : Ctx Unit) :
    ((W.pair X).pair (Y.pair Z)).Iso ((W.pair Y).pair (X.pair Z)) :=
  (assoc ..).trans <|
    (pair (refl W) <|
      (assoc ..).symm.trans <|
        (pair (braid X Y) (refl Z)).trans (assoc ..)).trans (assoc ..).symm

theorem valid (π : A →ₗ[ℝ] M.Mat) (i : Index (Fin d)) : (a.cube π i).Valid := by
  let Z := i.w.ctx
  have twelve : (a.atIndex (i.pair (i.pair i))).Read
      ((tape a (i.pair i)).cyl12 (i.w.eval X)) (Ward.pull (e12 d)) := by
    rw [Meter.cyl12_eq]
    exact h.move (j := i.pair (i.pair i)) (h.L (i.pair i) i) (assoc Z Z Z)
      (by rintro (_ | _) <;> rfl) (coh_assoc ..)
  refine ⟨h.law i, h.law (i.pair i), h.law (i.pair (i.pair i)),
    h.law ((i.pair i).pair (i.pair i)), h.L i i, h.R i i,
    h.L i (i.pair i), twelve, h.R i (i.pair i), ?_,
    h.L (i.pair i) (i.pair i), h.R (i.pair i) (i.pair i), ?_⟩
  · rw [Meter.cyl13_eq]
    exact h.move (j := i.pair (i.pair i)) twelve (g := e13 d)
      (pair (refl Z) (braid Z Z))
      (by rintro (_ | _) <;> rfl) (by rw [coh_pair, coh_refl, coh_braid])
  · exact h.move (j := (i.pair i).pair (i.pair i)) (h.R (i.pair i) (i.pair i))
      (g := e24 d) (shuffle Z Z Z Z).symm
      (by rintro (_ | _) <;> rfl)
      (by
        simp only [shuffle, coh_symm, coh_trans, coh_pair, coh_braid, coh_refl, coh_assoc]
        rfl)

theorem corner {i : Index I} {j : Index J} {Y Z : C} {f : Mor Y (i.w.eval X)}
    {g : Mor Z (j.w.eval X)} {s t}
    (hf : On f (a.atIndex i) s) (hg : On g (a.atIndex j) t) :
    On (f ⊗ₐ g) (a.atIndex (i.pair j)) (Ward.pull .inl ⁻¹' s ∩ Ward.pull .inr ⁻¹' t) where
  monic := hf.monic.tensor hg.monic
  meas := (Ward.meas_pull _ hf.meas).inter (Ward.meas_pull _ hg.meas)
  range := by
    rw [Meter.cell_inter _ (Ward.meas_pull _ hf.meas) (Ward.meas_pull _ hg.meas),
      h.index_left _ _ hf.meas, h.index_right _ _ hg.meas,
      Mor.range_tensor, hf.range, hg.range, Sb.tensor_eq_inf]

end Woven
end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
