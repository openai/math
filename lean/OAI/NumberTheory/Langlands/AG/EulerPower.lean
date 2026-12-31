module

public import OAI.NumberTheory.Langlands.AG.Cy.EulerLift
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions
import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-! # Positive powers of the cutting parameter -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] {X Y : Space k} {f : Y ⟶ X} (s : (QC.unit X).Sec)

private lemma mul (t : (QC.unit X).Sec) :
    s * t = (s.tensor t).map (QC.tensorLid _).hom :=
  QC.Sec.ext fun _ _ => rfl

private lemma zero_pow {n : ℕ} (hn : 0 < n) : (s ^ n).zeroSet = s.zeroSet := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]
  | succ n _ ih =>
    rw [pow_succ,mul,QC.Sec.zeroSet_iso,QC.Sec.zeroSet_tensor,ih,Set.union_self]

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k]

lemma eulerAt_pow_of_pos (hf : Carries f s.zeroSet) {n : ℕ} (hn : 0 < n) :
    eulerAt (s ^ n) f = (n : ℚ) • eulerAt s f := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n pos ih =>
    have e := (zero_pow s pos).le
    have l := QC.unit_isLine X
    rw [pow_succ,mul,eulerAt_iso (l.tensor l) l _ hf
        (by rw [QC.Sec.zeroSet_tensor]; exact Set.union_subset e le_rfl),
      eulerAt_tensor l l _ _ hf e le_rfl,ih,Nat.cast_succ,add_smul,one_smul]

lemma Cy.eulerAt_eval_pow [Good X] (hf : Carries f s.zeroSet)
    {n : ℕ} (hn : 0 < n)
    {x : Cy X} {y : Cy Y}
    (h : eCut (s ^ n) x = (n : ℚ) • Cy.push f y) :
    (eulerAt s f).eval (classMap X x) = classMap Y y := by
  rw [← map_smul] at h
  have e := Cy.eulerAt_eval (QC.unit_isLine X) hf (zero_pow s hn).le h
  rw [eulerAt_pow_of_pos s hf hn,map_smul] at e
  unfold Op.eval at e
  rw [Op.smul_act,LinearMap.smul_apply] at e
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr hn.ne') e

end OAI.NumberTheory.Langlands.AG
