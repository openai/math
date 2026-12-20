module
public import OAI.NumberTheory.BSD.C11.B.Biform
public import OAI.NumberTheory.BSD.C11.B.Schedule

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Quaternion Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10

open QHerm

/-- Pair data. -/
structure Patch where
  q : QHerm Bool
  hess (ι : Type) [Fintype ι] [DecidableEq ι] : Biform (ι × Bool)
  hess_symm {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : QHerm (ι × Bool)) :
    hess ι X Y = hess ι Y X
  hess_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (X Y : QHerm (κ × Bool)) :
    hess ι (X.submatrix (Equiv.prodCongr e (.refl _)))
      (Y.submatrix (Equiv.prodCongr e (.refl _))) = hess κ X Y

/-- Test-coordinate estimates. -/
structure Patch.Close (P : Patch) (a δ : ℝ) : Prop where
  same {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (b c : Bool) :
    |P.hess ι (rankOne (QCol.e (i,b))) (rankOne (QCol.e (i,c))) -
      contract a P.q (rankOne (QCol.e b)) (rankOne (QCol.e c))| ≤ δ
  diff {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι} (h : i ≠ j) (b c : Bool) :
    P.hess ι (rankOne (QCol.e (i,b))) (rankOne (QCol.e (j,c))) =
      P.q.diag b * P.q.diag c

variable {axis idx pos row : Type} [DecidableEq idx] [DecidableEq pos]

namespace Schedule

variable (S : Schedule pos row) (q : QHerm Bool)
variable (coord : axis ≃ idx × pos × Bool)

/-- Form associated to a summand (one letter). -/
def mu (r : row) : QHerm (pos × Bool) :=
  blocks (S.reordering r).symm (fun _ => q)

/-- Mean (one letter). -/
def center : QHerm (pos × Bool) :=
  S.wt.avg (S.mu q)

/-- Form associated to a summand (word). -/
def wordMu (α : idx → row) : QHerm axis :=
  blocks coord (fun i => S.mu q (α i))

/-- Mean (word). -/
def wordCenter : QHerm axis :=
  blocks coord (fun _ => S.center q)

lemma avg_wordMu [Fintype idx] :
    (S.law idx).avg (S.wordMu q coord) = S.wordCenter q coord := by
  unfold wordMu wordCenter
  simp only [← blocksLinear_apply]
  rw [StrongArtin.Marked.Law.avg_map_linear]
  congr 1
  funext i
  rw [StrongArtin.Marked.Law.avg_apply]
  exact S.law_avg_eval i (S.mu q)

lemma wordMu_matched (α : idx → row) :
    S.wordMu q coord α = blocks (S.matched coord α).symm (fun _ => q) := by
  ext u v : 2
  obtain ⟨⟨⟨i,p⟩,b⟩, rfl⟩ := (S.matched coord α).surjective u
  obtain ⟨⟨⟨j,s⟩,c⟩, rfl⟩ := (S.matched coord α).surjective v
  simp only [wordMu, mu, blocks_apply, Equiv.symm_apply_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h]

end Schedule

namespace Patch

variable [Fintype axis] [Fintype idx] [Fintype pos]
variable (P : Patch) (a : ℝ) (S : Schedule pos row)
variable (coord : axis ≃ idx × pos × Bool)

/-- Raw error, normalized per one column. -/
def raw : Biform axis :=
  (S.law idx).avg (fun α => Biform.liftSub (S.matched coord α) (P.hess (idx × pos))) -
    contract a (S.wordCenter P.q coord)

lemma raw_apply (X Y : QHerm axis) :
    P.raw a S coord X Y =
      (S.law idx).avg (fun α =>
        P.hess (idx × pos) (X.submatrix (S.matched coord α))
          (Y.submatrix (S.matched coord α))) -
      contract a (S.wordCenter P.q coord) X Y := by
  simp [raw, StrongArtin.Marked.Law.avg, Biform.liftSub_apply]

lemma raw_symm (X Y : QHerm axis) :
    P.raw a S coord X Y = P.raw a S coord Y X := by
  rw [raw_apply, raw_apply, contract_symm]
  exact congrArg (· - _) ((S.law idx).avg_congr (fun _ _ => P.hess_symm ..))

end Patch
end OAI.NumberTheory.BSD.C10
