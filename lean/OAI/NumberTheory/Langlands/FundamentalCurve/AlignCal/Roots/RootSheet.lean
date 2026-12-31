module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots
public import OAI.NumberTheory.Langlands.LeadingSubobject
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Booster
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
Roots give sheets on the direct sum with the correct sectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots

open Var Mirror
open scoped Ac

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {w : Ctx Noise} {σ : Type} [Fintype σ] {X : σ → C}

def sheet (r : Roots S w X) : Sheet S (bipro X) where
  w := w
  E := bipro r.tail
  ι := σ
  r := r.roster
  inc := r.map

omit [Tensor C] in
lemma rk_face [Measured C] (A : Set σ) :
    rk (Sb.face X A) = ∑ i, A.indicator (fun i => len C (X i)) i := by
  change (len C).sb _ = _
  rw [Sb.face, Length.sb_prodPi]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [h]

variable [TensorRightExact C] {r : Roots S w X}

lemma Valid.incl_map_range (h : r.Valid) (i) :
    (bipro.incl X i ≫ₐ r.map).range = S.sector r.roster i := by
  rw [show bipro.incl X i ≫ₐ r.map = r.enter i ≫ₐ S.move w (bipro.incl r.tail i) from r.incl i,
    Mor.range_seq,h.range]
  change (aid _ ⊗ₐ S.amp.map (bipro.incl r.tail i)).push _ = _
  rw [Sb.push_tensor,Mor.aid_push,Mor.push_top]
  rfl

lemma Valid.push_face (h : r.Valid) (A : Finset σ) :
    r.map.push (Sb.face X A) = A.sup (S.sector r.roster) := by
  apply eq_of_forall_ge_iff
  intro T
  rw [Mor.push_le_iff,Sb.face,Sb.prodPi_le_iff,Finset.sup_le_iff]
  apply forall_congr'
  intro i
  rw [← Mor.seq_pull,← Mor.push_le_iff]
  by_cases hi : i ∈ A
  · simp [hi,Mor.push_top,h.incl_map_range]
  simp [hi]

theorem Valid.sheet [Nonempty w.pos] (h : r.Valid) : r.sheet.Valid where
  inhabited := ‹_›
  monic := h.monic_map
  split := ⟨bipro.proj _, bipro.incl_proj _, fun hn => bipro.incl_proj_ne _ hn⟩
  range := by
    change r.map.range = Finset.univ.sup (S.sector r.roster)
    simpa [Mor.push_top] using h.push_face Finset.univ

lemma Valid.sheet_sector (h : r.Valid) (i : σ) :
    r.sheet.sector i = Sb.face X {i} := by
  have e : r.map.push (Sb.face X {i}) = S.sector r.roster i := by
    simpa using h.push_face {i}
  change r.map.pull (S.sector r.roster i) = _
  rw [← e,h.monic_map.pull_push]

set_option backward.isDefEq.respectTransparency.types false in
lemma Valid.rk_sector [Measured C] (h : r.Valid) (i : σ) :
    rk (r.sheet.sector i) = len C (X i) := by
  classical
  rw [h.sheet_sector,rk_face]
  simp [Set.indicator]

set_option backward.isDefEq.respectTransparency.types false in
lemma Valid.sup_sector (h : r.Valid) (A : Finset σ) :
    A.sup r.sheet.sector = Sb.face X A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A _ ih =>
    rw [Finset.sup_insert, ih,h.sheet_sector,← Sb.face_union]
    simp
