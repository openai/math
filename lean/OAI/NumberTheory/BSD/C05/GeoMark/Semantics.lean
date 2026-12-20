module

public import OAI.NumberTheory.BSD.C05.GeoMark.Defs
public import OAI.NumberTheory.BSD.C05.Mark.Rich
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C05.GeoMark.PlacementOrder
import OAI.NumberTheory.BSD.C05.GeoMark.Rename

/-!
# Geometric marker semantics and richness

Identification of the generated marker algebra with all markers on
a uniform placement in placed widths. Its abstract pencil properties
follow from the geometric ones.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C05.GeoMark
open MarkPlace
open scoped Matrix ComplexOrder

-- Performance (Kalg)
attribute [-instance] IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem
  Subsemiring.instModuleSubtypeMem

variable {ι : Type} [Finite ι] {E : Geo} {c : Color}

theorem generated_mem [MarkAPI] {A : Herm ι ℚ} {x : MarkVal}
    (h : MarkAlg.Gen.Generated (marks E) c A x) :
    x ∈ marks E ((std ι c).put A) := by
  induction h with
  | gen _ _ h => exact h
  | zero => exact Submodule.zero_mem _
  | one => rw [put_zero]; exact one_mem_sections ..
  | add _ _ ih ih' => exact Submodule.add_mem _ ih ih'
  | smul s _ ih => exact Submodule.smul_mem _ s ih
  | mul _ _ ih ih' => rw [put_add]; exact mul_mem_sections ih ih'
  | @pull_mem ι κ _ _ A x m h ih =>
    have hp := uniform_std ι c
    have hq := uniform_std κ c
    have hm := pullM_mem_marks (hp.goodSubst_mat hq mᵀ) (hp.goodWidth_put _) ih
    rw [pullW_mat, Matrix.transpose_transpose] at hm
    exact hm

theorem generated_of_mem [MarkAPI] [MarkRR] {A : Herm ι ℚ} {x : MarkVal}
    (h : x ∈ marks E ((std ι c).put A)) :
    MarkAlg.Gen.Generated (marks E) c A x := by
  by_cases hx : x = 0
  · subst x; exact .zero _
  · have hw := nonneg_of_mem_sections h hx
    exact .gen (((std ι c).put_nonneg _).mp hw) (in_of_mem_sections h (in_put ..)) h

theorem rename_mem [MarkAPI] {p q : MarkPlace ι} (hp : p.Uniform c) (hq : q.Uniform c)
    {A : Herm ι ℚ} {x : MarkVal} (h : x ∈ marks E (p.put A)) :
    p.placeM q x ∈ marks E (q.put A) := by
  have hm := pullM_mem_marks (hp.goodSubst_placeW hq) (hp.goodWidth_put _) h
  rw [pullW_placeW] at hm
  exact hm

public theorem semantics [MarkAPI] [MarkRR] : GeoMarkAlg where
  iff := by
    intro E c ι _ p hp A x
    have hs := uniform_std ι c
    constructor
    · intro h
      let a : (geoMarkAlg E c).Lbl ι :=
        ⟨A, p.placeM (std ι c) x, generated_of_mem (rename_mem hp hs h)⟩
      exact ⟨a,rfl, hp.placeM_twice hs (in_of_mem_sections h (in_put ..))⟩
    · rintro ⟨a,rfl,rfl⟩
      have ha : geoRaw E c a.val ∈ marks E ((std ι c).put a.wt) := generated_mem a.mem
      exact rename_mem hs hp ha

variable [GeoMarkAlg]

theorem pencil [MarkAPI] (E : Geo) (c : Color) {A : Herm ι ℚ} (h : A.RankOne) :
    ∃ a b : (geoMarkAlg E c).Lbl ι, a.Pencil b ∧ a.wt = A := by
  have hp := uniform_std ι c
  obtain ⟨r,v,hr,_,hv⟩ := id h
  have ew : (std ι c).put A = r • FMat.outer ((std ι c).row v) := by
    rw [hv,put_smul,put_outer]
  have ex := exists_row_pencil E (hp.goodRow_row v) hr
  rw [← ew] at ex
  obtain ⟨f,hf,g,hg,hn⟩ := ex
  obtain ⟨a,ha,rfl⟩ := hp.exists_read hf
  obtain ⟨b,hb,rfl⟩ := hp.exists_read hg
  exact ⟨a,b,⟨⟨ha.trans hb.symm,(hp.noBase_read a b).mp hn⟩,ha.symm ▸ h⟩,ha⟩

theorem koszul [MarkRR] {a b : (geoMarkAlg E c).Lbl ι} (h : a.Pencil b)
    (u : (geoMarkAlg E c).Lbl ι) (hw : (u.wt - a.wt - b.wt).PD) :
    ∃ r s, (a*r).AddRel (b*s) u := by
  let p := std ι c
  have hp : p.Uniform c := uniform_std ..
  have raw (A) := (hp.goodWidth_put A).toAGWidth.toRawWidth
  have hd : (p.put u.wt - p.put a.wt - p.put b.wt).PD p.scope := by
    rwa [← put_sub, ← put_sub, put_pd]
  obtain ⟨f,hf,g,hg,e⟩ := NoBase_surj (raw _) (raw _) (raw _)
    ((hp.noBase_read _ _).mpr h.1.2) (hp.read_mem a) (hp.read_mem b)
    (in_put ..) (in_put ..) hd (hp.read_mem u)
  rw [← put_sub] at hf hg
  obtain ⟨r,hr,rfl⟩ := hp.exists_read hf
  obtain ⟨s,hs,rfl⟩ := hp.exists_read hg
  refine ⟨r,s,hp.addRel_iff.mpr ?_⟩
  simpa [hr,hs] using e.symm

public theorem rich [MarkAPI] [MarkRR] (E : Geo) (c : Color) : (geoMarkAlg E c).Rich where
  pencil := pencil E c
  koszul := koszul

end OAI.NumberTheory.BSD.C05.GeoMark
