module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.LieSplit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Result

/-!
Existence of arithmetic Lie coordinates: putting entrywise descent
back in basis-free packaging and allowing marks.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common

variable {C : Context} (P : Pool C)

private theorem entrywise (Y : GS ℚ) [Y.IsSplitSemiAV] :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℚ Y.Lie)
      (m : Matrix ι (P.J Y.primary).shape C.R.AQ)
      (n : Matrix (P.J Y.primary).shape ι C.R.AQ),
      m.map C.R.W.archAQ = P.cr Y b ∧
      n.map C.R.W.archAQ = P.crInv Y b ∧
      ∀ p, n.map (C.R.af p) = P.cpInv Y p b := by
  let b := Module.finBasis ℚ Y.Lie
  refine ⟨_, inferInstance,b,?_⟩
  exact P5.Lie.Descent.result P Y b

private theorem exists_lie_empty (Y : GS ℚ) [Y.IsSplitSemiAV] :
    ∃ A : Columns ℚ Y.Lie (Raw.unit C.R.A).rational (P.J Y.primary).rational,
      A.push (Raw.baseChange C.R.W.archAQ) = P.archLie Y.emptyMotive ∧
      ∀ p, A.push (Raw.baseChange (C.R.af p)) = P.finLie Y.emptyMotive p := by
  obtain ⟨ι,w,b,m,n,hm,hn,hp⟩ := entrywise P Y
  let : Subsingleton ((Raw.unit C.R.A).rational.shape) :=
    inferInstanceAs (Subsingleton Unit)
  obtain ⟨A,ha,-,he⟩ := Columns.descend_raw
    (S := (Raw.unit C.R.A).rational) (X := (P.J Y.primary).rational)
    C.R.W.archAQ () C.R.W.archAQ_injective b (P.archLie Y.emptyMotive)
    m n hm hn
  refine ⟨A,ha,fun p => ?_⟩
  let : Subsingleton (((Raw.unit C.R.A).finite p).shape) :=
    inferInstanceAs (Subsingleton Unit)
  apply Columns.ext_embed (S := (Raw.unit C.R.A).finite p) b ()
  rw [Columns.push_embed,he,finLie_embed]
  exact hp p

variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

theorem exists_lie :
    ∃ A : Columns ℚ Y.Lie (Raw.unit C.R.A).rational (P.J M.primary).rational,
      A.push (Raw.baseChange C.R.W.archAQ) = P.archLie M ∧
      ∀ p, A.push (Raw.baseChange (C.R.af p)) = P.finLie M p := by
  obtain ⟨A,ha,hp⟩ := exists_lie_empty P Y
  refine ⟨A.along (Iso.refl _) ((Raw.baseChange C.R.W.aAQ).mapIso (P.jι M)), ?_, ?_⟩
  · refine Columns.ext fun x => ?_
    rw [Columns.push_col,Columns.along_col,Iso.refl_inv,Category.id_comp,
      Functor.map_comp,← Columns.push_col,ha]
    exact P.archLie_col_ι M x
  · intro p
    refine Columns.ext fun x => ?_
    rw [Columns.push_col,Columns.along_col,Iso.refl_inv,Category.id_comp,
      Functor.map_comp,← Columns.push_col,hp]
    exact P.finLie_col_ι M p x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
