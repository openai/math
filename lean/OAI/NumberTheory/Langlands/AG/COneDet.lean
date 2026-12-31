module

public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.QC.Determinant
import OAI.NumberTheory.Langlands.AG.Grass.Kernel

import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-! The degree-one Chern class depends only on the determinant. -/

public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [ChernAPI k] [ProjChowAPI k]
    {X : Space k}

lemma c1_det {E : QC X} {n : ℕ} (h : E.HasRank n) :
    c1 h.det = chern E 1 := by
  induction n generalizing X with
  | zero =>
    rw [chern_above h (by decide)]
    let L := QC.Line.one X
    rw [c1_iso (M:=L) E.exteriorZero]
    have e : c1 (L.mul L) = c1 L := c1_iso (QC.tensorLid L.sheaf)
    rw [c1_mul, add_eq_left] at e
    exact e
  | succ n ih =>
    apply (projLaw h).pull_injective
    let f := Grass.π E 1
    have m : (Grass.K E 1).HasRank n := Grass.hasRank_K _ h
    have q := Grass.hasRank_Q E 1
    rw [← c1_pull, ← chern_pull h.isBundle]
    have e : QC.RankedSES n 1 (Grass.ι E 1) (Grass.q E 1) :=
      fun _ x => ⟨m x,q x, Grass.exact_ι_q x, Grass.injective_ι x,
        Grass.surjective_q_app x⟩
    rw [c1_iso (M:=m.det.mul q.det) e.det.symm,c1_mul,ih m,
        show c1 q.det = chern (Grass.Q E 1) 1 from chern_iso
          q.det.isLine.isBundle (Grass.Q E 1).exteriorOne 1]
    rw [chern_ses m.isBundle (h.pull f).isBundle q.isBundle (Grass.ι E 1) (Grass.q E 1)
        (fun _ x => ⟨(e x).inj,(e x).exact,(e x).surj⟩)]
    rw [show Finset.antidiagonal (1:ℕ) = {(1,0),(0,1)} by decide]
    simp [chern_zero m.isBundle, chern_zero q.isBundle]

end OAI.NumberTheory.Langlands.AG
