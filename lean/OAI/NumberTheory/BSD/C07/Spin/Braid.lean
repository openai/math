module

public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.Cat.VolLe

/-!
# A braided pencil injection

From `m` copies at width `W`, braid by a basepoint-free pencil at
increment `U` to `m+1` copies at `W+U`. Then collapse using monomials
in another pencil at increment `V`. Both arrows are monic, the second
provided vanishing at `W+U-V`. The composite is encoded as a row
of sections. Everything is elementary pencil algebra.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open AG

/-- Pencil data. -/
structure Pen (E : Geo) (J : Scope) (U : Width) where
  valid : GoodWidthIn J U
  s : MarkVal
  t : MarkVal
  s_mem : s ∈ marks E U
  t_mem : t ∈ marks E U
  ok : NoBase s t

namespace Pen

variable {E : Geo} {C : Stage} {J : Scope} {U V : Width}

def mon (P : Pen E J V) (m : ℕ) (i : Fin (m+1)) : MarkVal :=
  P.s ^ i.val * P.t ^ (m - i.val)

def col (P : Pen E J U) (Q : Pen E J V) (m : ℕ) (i : Fin m) : MarkVal :=
  Q.mon m i.castSucc * P.s - Q.mon m i.succ * P.t

theorem mon_mem [MarkAPI] (P : Pen E J V) (m : ℕ) (i : Fin (m+1)) :
    P.mon m i ∈ marks E (m • V) := by
  have h := mul_mem_sections (pow_mem_sections P.s_mem i.val)
    (pow_mem_sections P.t_mem (m-i.val))
  rw [← add_smul, Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)] at h
  exact h

theorem col_mem [MarkAPI] (P : Pen E J U) (Q : Pen E J V) (m : ℕ) (i : Fin m) :
    P.col Q m i ∈ marks E (U + m • V) := by
  rw [add_comm]
  exact Submodule.sub_mem _ (mul_mem_sections (Q.mon_mem ..) P.s_mem)
    (mul_mem_sections (Q.mon_mem ..) P.t_mem)

variable [EncodeAPI] [stage.GradeAPI] (F : LexMod (widthChart E J) C)

private theorem braid (P : Pen E J U)
    (W : Width) {m : ℕ} (v : Fin m → F.eval W)
    (h : ∀ i : Fin (m+1), F.act W (W+U) P.s (Fin.snoc (α:=fun _ => F.eval W) v 0 i) =
      F.act W (W+U) P.t (Fin.cons (α:=fun _ => F.eval W) 0 v i)) :
    ∀ i, v i = 0 := by
  induction m generalizing W with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    let a := F.act W (W+U) P.s
    have hz : a (v 0) = 0 := by
      simpa using h ((0 : Fin (m+1)).castSucc)
    have kill : ∀ j, a (v j) = 0 := by
      let y (i : Fin m) := a (v i.succ)
      refine Fin.cases hz (ih (W+U) y ?_)
      intro i
      have head : Fin.snoc (α:=fun _ => F.eval (W+U)) y 0 i =
          a (Fin.snoc (α:=fun _ => F.eval W) v 0 i.succ) := by
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last, map_zero]
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      have tail : Fin.cons (α:=fun _ => F.eval (W+U)) 0 y i = a (v i) :=
        Fin.cases hz.symm (fun _ => rfl) i
      rw [head, tail]
      dsimp only [a]
      rw [h, Fin.cons_succ, ← F.act_mul_add_apply _ P.valid P.valid P.s_mem P.t_mem, mul_comm,
        F.act_mul_add_apply _ P.valid P.valid P.t_mem P.s_mem]
    intro i
    apply (F.lExact_pencil W P.valid P.valid P.s_mem P.t_mem P.ok).1
    have hs (j : Fin (m+2)) :
        a (Fin.snoc (α:=fun _ => F.eval W) v 0 j) = 0 := by
      induction j using Fin.lastCases <;> simp only [Fin.snoc_last, map_zero,
        Fin.snoc_castSucc, kill]
    have ht := (h i.succ).symm.trans (hs i.succ)
    rw [Fin.cons_succ] at ht
    rw [map_zero, Obj.Hom.prod_apply, ht, show F.act W _ P.s (v i) = 0 from kill i]
    rfl

variable [MarkAPI]

/-- A relation between the leading column and an arbitrary multiple of the
other pencil element vanishes both ways. -/
private theorem lead (P : Pen E J V)
    (W : Width) (h : Subsingleton (F.eval (W - V))) (m : ℕ)
    (x : F.eval W) (y : F.eval (W + m • V))
    (r : F.act W (W+m • V+V) (P.t ^ (m+1)) x +
      F.act (W+m • V) (W+m • V+V) P.s y = 0) :
    x = 0 ∧ y = 0 := by
  have ex := (F.lExact_pencil (W-V) P.valid (P.valid.nsmul (m+1)) P.s_mem
    (pow_mem_sections P.t_mem (m+1)) (P.ok.pow_right _)).2
  rw [sub_add_cancel, show W-V + (m+1) • V = W + m • V by rw [add_smul, one_smul]; abel,
    add_smul, one_smul, ← add_assoc, LexMod.act_neg] at ex
  have mem : (-x, y) ∈ ((F.act (W-V) W P.s).prod
      (F.act (W-V) (W+m • V) (P.t ^ (m+1)))).range := by
    rw [ex]
    change (-F.act _ _ _) (-x) + _ = 0
    rw [Obj.Hom.neg_apply, map_neg, neg_neg]
    exact r
  obtain ⟨z, _, hz⟩ := mem
  rw [h.allEq z 0, map_zero] at hz
  exact ⟨neg_eq_zero.mp (congrArg Prod.fst hz.symm), congrArg Prod.snd hz.symm⟩

theorem mon_inj (P : Pen E J V) (W : Width) (h : Subsingleton (F.eval (W-V))) (m : ℕ)
    (v : Fin (m+1) → F.eval W)
    (r : ∑ i, F.act W (W+m • V) (P.mon m i) (v i) = 0) :
    ∀ i, v i = 0 := by
  induction m with
  | zero =>
    intro i
    rw [show i = 0 by omega]
    rw [zero_smul, add_zero] at r
    simpa [mon] using r
  | succ m ih =>
    have z : P.mon (m+1) 0 = P.t ^ (m+1) := by simp [mon]
    have step (i : Fin (m+1)) : P.mon (m+1) i.succ = P.s * P.mon m i := by
      simp only [mon, Fin.val_succ, Nat.add_sub_add_right, pow_succ', mul_assoc]
    rw [Fin.sum_univ_succ, add_smul, one_smul, ← add_assoc, z] at r
    simp_rw [step, F.act_mul_add_apply _ (P.valid.nsmul m) P.valid P.s_mem (P.mon_mem ..)] at r
    rw [← map_sum] at r
    obtain ⟨a,b⟩ := P.lead F W h m _ _ r
    exact Fin.cases a (ih (fun i => v i.succ) b)

/-- Column independence for the braided map. -/
theorem col_inj (P : Pen E J U) (Q : Pen E J V)
    (W : Width) (h : Subsingleton (F.eval (W+U-V))) (m : ℕ)
    (v : Fin m → F.eval W)
    (r : ∑ i, F.act W (W+U+m • V) (P.col Q m i) (v i) = 0) :
    ∀ i, v i = 0 := by
  let mid (i : Fin (m+1)) :=
    F.act W (W+U) P.s (Fin.snoc (α:=fun _ => F.eval W) v 0 i) -
      F.act W (W+U) P.t (Fin.cons (α:=fun _ => F.eval W) 0 v i)
  refine P.braid F W v (fun i => sub_eq_zero.mp (Q.mon_inj F (W+U) h m mid ?_ i))
  simp only [mid, map_sub, Finset.sum_sub_distrib]
  conv_lhs =>
    lhs; rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    rhs; rw [Fin.sum_univ_succ]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ, map_zero, zero_add,
    add_zero]
  simpa only [col, LexMod.act_sub, Obj.Hom.sub_apply,
    F.act_mul_add_apply W P.valid (Q.valid.nsmul m) (Q.mon_mem ..) P.s_mem,
    F.act_mul_add_apply W P.valid (Q.valid.nsmul m) (Q.mon_mem ..) P.t_mem,
    Finset.sum_sub_distrib] using r

omit [MarkAPI] in
theorem vol_le (P : Pen E J U) (W : Width) :
    (F.eval W).vol ≤ 2 * (F.eval (W+U)).vol := by
  rw [two_mul, ← Obj.vol_prod]
  exact Obj.Hom.vol_le_of_injective
    (F.lExact_pencil W P.valid P.valid P.s_mem P.t_mem P.ok).1

end Pen
end OAI.NumberTheory.BSD.Spin
