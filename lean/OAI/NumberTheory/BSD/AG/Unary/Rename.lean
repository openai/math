module
public import OAI.NumberTheory.BSD.AG.Unary.MarkLemma
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.FMat.Vec

/-!
# Renaming a marker in the unary comparison
-/

public section
set_option autoImplicit false

-- Avoid expensive failed scalar restriction searches on MarkVal.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC FMat

variable [MarkAPI] [ToSAPI] {E : Geo} {i j : Axis} {n : ℕ} {s : MarkVal}

/-- Pull back a unary section, renaming its axis. -/
theorem match_rename (h : i.color = j.color) (hs : s ∈ sections E false (n • i.sq)) :
    MatchS E j n (pullM (single i j 1) s) (toS E i n s) := by
  rw [← rowAt_single]
  change MatchS E j n (pullM (rowAt i j.row) s) _
  have ha := (j.agRow (t := true)).toRatRow.rowAt h
  replace hs := mem_span_monomials hs
  induction hs using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a,b,c,e,_,rfl⟩ := ht
    rw [mul_comm 2 b, mul_comm 3 c] at e
    subst n
    rw [(((match_markZ_pow E i a).mul ((match_markX E i).pow b)).mul
         ((match_markY E i).pow c)).eq,
      map_mul, map_mul, map_pow, map_pow, map_pow,
      pullM_markZ E ha, pullM_markX E ha, pullM_markY E ha, rf_rowAt, h]
    exact ((match_markZ_pow E j a).mul ((match_markX E j).pow b)).mul
      ((match_markY E j).pow c)
  | zero =>
    rw [map_zero, map_zero]
    exact ⟨Submodule.zero_mem _, map_zero _⟩
  | add _ _ _ _ i j =>
    rw [map_add, map_add]
    exact i.add j
  | smul _ _ _ i =>
    rw [map_smul,map_smul]
    exact ⟨Submodule.smul_mem _ _ i.mem, by rw [map_smul,i.eq]⟩

theorem toS_rename (h : i.color = j.color) (hs : s ∈ sections E false (n • i.sq)) :
    toS E j n (pullM (single i j 1) s) = toS E i n s :=
  (match_rename h hs).eq

end OAI.NumberTheory.BSD.AG
