module
public import OAI.NumberTheory.BSD.AG.Marks.API

import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.FMat.Order

set_option autoImplicit false
open scoped ComplexOrder
noncomputable section

namespace OAI.NumberTheory.BSD.C13
open FMat
open RankCircuits.EC (Geo)

-- Speed up synthesis of Module Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

/-- A pair of marker sections of the same degree with no common zero. -/
@[ext] public structure MarkPair (E : Geo) (W : Width) where
  s : MarkVal
  t : MarkVal
  s_mem : s ∈ marks E W
  t_mem : t ∈ marks E W
  noBase : NoBase s t

namespace Factor

variable {c : Color} {x y : MarkRow} {i j : Axis}

private def push (i j : Axis) (x y : MarkRow) : Width :=
  rowAt i x + rowAt j y

private lemma good_push (ne : i ≠ j) (ic : i.color = c) (jc : j.color = c)
    (hx : GoodRow c x) (hy : GoodRow c y) :
    GoodSubst (push i j x y) := by
  refine (hx.rowAt ic).add_disjoint (hy.rowAt jc)
    (.rowAt (Finset.mem_singleton_self i)) (.rowAt (Finset.mem_singleton_self j)) ?_
  simpa using ne

private lemma x_image (ne : i ≠ j) (x y : MarkRow) :
    (push i j x y).vecMul i.row = x := by
  rw [Axis.row_vecMul]
  ext1 k
  simp [push, rowAt_apply, ne]

private lemma y_image (ne : i ≠ j) (x y : MarkRow) :
    (push i j x y).vecMul j.row = y := by
  rw [Axis.row_vecMul]
  ext1 k
  simp [push, rowAt_apply, ne.symm]

private lemma surface_pd (ne : i ≠ j) {q h : ℚ} (hq : 4 < q) (hh : 0 < h) :
    ((q*h) • outer i.row + (q*h) • outer j.row
      - 2 • (h • outer (i.row + j.row))).PD {i,j} := by
  have ep : outer i.row + outer j.row = projW {i,j} := by
    rw [← sum_sq, Finset.sum_pair ne]
  have eq : (q*h) • outer i.row + (q*h) • outer j.row
      - 2 • (h • outer (i.row + j.row))
      = ((q-4)*h) • projW {i,j} + (2*h) • outer (i.row - j.row) := by
    rw [← ep, outer_add, outer_sub]
    module
  rw [eq, ← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ (2*h)]
  have sx : (i.row - j.row).support ⊆ ({i,j} : Scope) :=
    (Finsupp.support_sub.trans (Finset.union_subset
      (Axis.support_row_subset (by simp)) (Axis.support_row_subset (by simp))))
  exact (PD.proj.smul (Rat.cast_pos (K := ℝ) |>.mpr (mul_pos (sub_pos.mpr hq) hh))).add_psd
    ((In.outer sx).smul _) ((PSD.outer _).smul (Rat.cast_nonneg.mpr (by positivity)))

end Factor

namespace MarkPair

variable {E : Geo} {P D J : Width}

/-- One of the two entries. -/
@[expose] public def Uses (f : MarkPair E P) (x : MarkVal) : Prop :=
  x = f.s ∨ x = f.t

public theorem Uses.mem {f : MarkPair E P} {x : MarkVal} (h : f.Uses x) :
    x ∈ marks E P :=
  h.elim (fun hx => hx.symm ▸ f.s_mem) (fun hx => hx.symm ▸ f.t_mem)

/-- Every product factors through pencil row `j`. -/
@[expose] public def Factors (f : MarkPair E P) (g : MarkPair E D) (j : MarkPair E J) :
    Prop :=
  ∀ ⦃x y : MarkVal⦄, f.Uses x → g.Uses y →
    ∃ a ∈ marks E (P+D-J), ∃ b ∈ marks E (P+D-J), x*y = j.s*a + j.t*b

variable [MarkAPI]

public lemma row (E : Geo) {c : Color} {x : MarkRow} (hx : GoodRow c x)
    {h : ℚ} (hh : 0 ≤ h) : Nonempty (MarkPair E (h • outer x)) := by
  rcases hh.eq_or_lt with hh|hh
  · rw [← hh, zero_smul]
    exact ⟨⟨1,1, one_mem_sections .., one_mem_sections .., .one_left _⟩⟩
  obtain ⟨s,hs,t,ht,hn⟩ := exists_row_pencil E hx hh
  exact ⟨⟨s,t,hs,ht,hn⟩⟩

private theorem factors_of_PD [MarkRR] (f : MarkPair E P) (g : MarkPair E D)
    (j : MarkPair E J) (p : GoodWidth P) (d : GoodWidth D) (j' : GoodWidth J)
    {S : Scope} (js : J.In S) (pd : (P+D-2•J).PD S) :
    f.Factors g j := by
  intro x y hx hy
  rw [two_smul, ← sub_sub] at pd
  exact NoBase_surj j'.toRawWidth j'.toRawWidth (p.add d).toRawWidth
    j.noBase j.s_mem j.t_mem js js pd (mul_mem_sections hx.mem hy.mem)

variable {A P' D' J' : Width}

private def pull (f : MarkPair E P) (p : GoodWidth P)
    (a : GoodSubst A) (pa : pullW A P = P') : MarkPair E P' where
  s := pullM A f.s
  t := pullM A f.t
  s_mem := by rw [← pa]; exact pullM_mem_marks a p f.s_mem
  t_mem := by rw [← pa]; exact pullM_mem_marks a p f.t_mem
  noBase := f.noBase.pullM A

private theorem uses_pull (f : MarkPair E P) (p : GoodWidth P)
    (a : GoodSubst A) (pa : pullW A P = P') {x : MarkVal} (h : (f.pull p a pa).Uses x) :
    ∃ z, f.Uses z ∧ x = pullM A z :=
  h.elim (fun hx => ⟨_, .inl rfl, hx⟩) (fun hx => ⟨_, .inr rfl, hx⟩)

private lemma Factors.pull {f : MarkPair E P} {g : MarkPair E D} {j : MarkPair E J}
    (h : f.Factors g j)
    (p : GoodWidth P) (d : GoodWidth D) (j' : GoodWidth J)
    (a : GoodSubst A) (pa : pullW A P = P') (da : pullW A D = D') (ja : pullW A J = J') :
    (f.pull p a pa).Factors (g.pull d a da) (j.pull j' a ja) := by
  intro x' y' hx' hy'
  obtain ⟨x,hx,rfl⟩ := uses_pull _ _ _ _ hx'
  obtain ⟨y,hy,rfl⟩ := uses_pull _ _ _ _ hy'
  obtain ⟨m,hm,n,hn,r⟩ := h hx hy
  have mm {z : MarkVal} (hz : z ∈ marks E (P+D-J)) : pullM A z ∈ marks E (P'+D'-J') := by
    rw [← pa, ← da, ← ja, ← pullW_add, ← pullW_sub]
    exact pullM_mem_marks a ((p.add d).sub j') hz
  refine ⟨_, mm hm, _, mm hn, ?_⟩
  rw [← map_mul, r, map_add, map_mul, map_mul]
  rfl

private lemma pull_congr (f : MarkPair E P) (p : GoodWidth P)
    {B : Width} (a : GoodSubst A) (pa : pullW A P = P')
    (b : GoodSubst B) (pb : pullW B P = P')
    {S : Scope} (hs : P.In S) (e : ∀ i ∈ S, ∀ j, A.mat i j = B.mat i j) :
    f.pull p a pa = f.pull p b pb :=
  MarkPair.ext ((in_of_mem_sections f.s_mem hs).pullM_congr a.toRatBlock b.toRatBlock e)
    ((in_of_mem_sections f.t_mem hs).pullM_congr a.toRatBlock b.toRatBlock e)

open Factor

/-- Sections for the mixed-degree and amplification arguments. The first pencil
is fixed independently of the second row. -/
public theorem factor [MarkRR] (E : Geo) {c : Color} {x : MarkRow} (hx : GoodRow c x)
    {q h : ℚ} (hq : 4 < q) (hh : 0 ≤ h) :
    ∃ f : MarkPair E ((q*h) • outer x), ∀ ⦃y : MarkRow⦄, GoodRow c y →
      ∃ g : MarkPair E ((q*h) • outer y), ∃ j : MarkPair E (h • outer (x+y)), f.Factors g j := by
  -- Work on a fixed auxiliary surface.
  let i : Axis := ⟨c,true,0⟩
  let j : Axis := ⟨c,true,1⟩
  have ne : i ≠ j := by simp [i,j]
  have gi : GoodRow c i.row := i.goodRow rfl
  have gj : GoodRow c j.row := j.goodRow rfl
  have hn : 0 ≤ q*h := mul_nonneg (by linarith only [hq]) hh
  obtain ⟨f⟩ := row E gi hn
  obtain ⟨g⟩ := row E gj hn
  obtain ⟨s⟩ := row E (gi.add gj) hh
  have ad : AllDiv {i,j} := by simp [AllDiv,i,j]
  have si : i.row.support ⊆ ({i,j} : Scope) := Axis.support_row_subset (by simp)
  have sj : j.row.support ⊆ ({i,j} : Scope) := Axis.support_row_subset (by simp)
  have sk := Finsupp.support_add.trans (Finset.union_subset si sj)
  have gp := gi.outer.qsmul (.outer si) ad (q*h)
  have gd := gj.outer.qsmul (.outer sj) ad (q*h)
  have gs := (gi.add gj).outer.qsmul (.outer sk) ad h
  have fact : f.Factors g s := by
    rcases hh.eq_or_lt with h0|h0
    · refine factors_of_PD f g s gp gd gs (S := ∅) ?_ ?_
      · rw [← h0, zero_smul]; exact .zero
      · simpa [← h0] using (PD.empty (m := Axis) (R := ℂ))
    exact factors_of_PD f g s gp gd gs ((In.outer sk).smul h) (surface_pd ne hq h0)
  -- Pulling along (x,y) preserves the factorization.
  have pa (y : MarkRow) :
      pullW (push i j x y) ((q*h) • outer i.row) = (q*h) • outer x := by
    rw [pullW_smul, pullW_outer, x_image ne]
  have a0 := good_push ne rfl rfl hx .zero
  refine ⟨f.pull gp a0 (pa 0), ?_⟩
  intro y hy
  have a := good_push ne rfl rfl hx hy
  have da : pullW (push i j x y) ((q*h) • outer j.row) = (q*h) • outer y := by
    rw [pullW_smul, pullW_outer, y_image ne]
  have ja : pullW (push i j x y) (h • outer (i.row + j.row)) = h • outer (x+y) := by
    rw [pullW_smul, pullW_outer, add_vecMul, x_image ne, y_image ne]
  have eq : f.pull gp a0 (pa 0) = f.pull gp a (pa y) := by
    refine f.pull_congr _ _ _ _ _ (S := {i}) ?_ ?_
    · exact (In.outer (Axis.support_row_subset (by simp))).smul _
    intro k hk l
    rw [Finset.mem_singleton.mp hk]
    simp [push, rowAt_apply, ne]
  rw [eq]
  exact ⟨_, _, fact.pull gp gd gs a (pa y) da ja⟩

end MarkPair

end OAI.NumberTheory.BSD.C13
