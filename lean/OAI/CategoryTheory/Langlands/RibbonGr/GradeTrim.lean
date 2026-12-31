module

public import OAI.CategoryTheory.Langlands.RibbonGr.GradeMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Size and trimming of graded arithmetic

A presentation of a generic piece as a subquotient transports to a
single grade; use biproducts for arbitrary objects. Since gradings have
finite support there is only a simple cardinal bound.
-/

public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

private def Present (X : R.G) :=
  ∃ (A : R.Bundle) (Y : R.G) (j : Mor Y A.gen) (p : Mor Y X), j.Monic ∧ p.Epic

private theorem generated_iff (X : R.G) : Generated X ↔ Present X := by
  constructor
  · rintro ⟨A,S,p,hp⟩
    exact ⟨A, _, _, p, S.incl_monic, hp⟩
  · rintro ⟨A,Y,j,p,hj,hp⟩
    let e := j.range.incl_monic.iso hj j.range.range_incl
    exact ⟨A, j.range, _, e.hom_epic.seq hp⟩

instance [Trimmed R] : Trimmed (extn R) where
  generated X := by
    rw [generated_iff]
    induction X using split_all with
    | @one A i ha =>
      obtain ⟨B, Y, j, p, hj, hp⟩ := (generated_iff _).mp (Trimmed.generated (U A))
      refine ⟨placeB i B, inc i Y, (inc i).map j, (inc i).map p ≫ₐ ha.incIso.hom,
        hj, (exact_inc i |>.map_epic hp).seq ha.incIso.hom_epic⟩
    | iso e ih =>
      obtain ⟨A, Y, j, p, hj, hp⟩ := ih
      exact ⟨A, Y, j, _, hj, hp.seq e.hom_epic⟩
    | plus _ _ ih ih' =>
      obtain ⟨A, Y, j, p, hj, hp⟩ := ih
      obtain ⟨B, Z, k, q, hk, hq⟩ := ih'
      exact ⟨A.bip B, bip Y Z, _, _, bip.monic_map hj hk, bip.epic_map hp hq⟩

open Cardinal

private theorem sizeGr {C : Ac.{0}} {Λ : Cardinal} (h : C.SizeLE Λ) (hc : 𝔠 ≤ Λ) :
    (Gr C).SizeLE Λ := by
  have hl := aleph0_le_continuum.trans hc
  have hd (X : C) : #(Decomp X) ≤ Λ := by
    let f (d : Decomp X) : ℝ →₀ Mor X X := ⟨d.supp, d.p, fun _ => d.mem_supp⟩
    have hf : Function.Injective f := by
      rintro ⟨p,_,_⟩ ⟨q,_,_⟩ he
      cases show p = q from congrArg Finsupp.toFun he
      rfl
    apply (mk_le_of_injective hf).trans
    cases subsingleton_or_nontrivial (Mor X X)
    · exact mk_lt_aleph0.le.trans hl
    · rw [mk_finsupp_of_infinite, mk_real]
      exact max_le hc (h.mor X X)
  constructor
  · change #(Σ X : C, Decomp X) ≤ _
    rw [mk_sigma]
    apply (Cardinal.sum_le_sum _ (fun _ => Λ) hd).trans
    rw [sum_const']
    exact (mul_le_mul' h.obj le_rfl).trans_eq (mul_eq_self hl)
  · intro X Y
    exact (mk_le_of_injective (f := U.map) (fun _ _ he => faithful he)).trans (h.mor ..)

theorem size {Λ : Cardinal} (h : R.SizeLE Λ) (hΛ : LargeCard Λ) : (extn R).SizeLE Λ :=
  let hc := hΛ.cof_gt.le.trans (Ordinal.cof_ord_le _)
  ⟨sizeGr h.c hc, sizeGr h.g hc⟩
