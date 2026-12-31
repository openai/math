module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Poly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Value of an upgrade program in a model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace World

open Assembly Assembly.Model

private lemma on_unit {A : Type*} [CommRing A] (P : CellCuts Plane A)
    {C : Cell Plane} (hc : C.IsCentral) : P.On C 1 := by
  obtain ⟨s,h,hC⟩ := Cell.exists_isSubdivision_mem (le_top (a := C))
  have k := P.sum_proj h 1
  rw [P.proj_top,Finset.sum_eq_single_of_mem C hC] at k
  · exact k
  · intro B hB hne
    refine P.proj_one fun hb => ?_
    have e : Disjoint B C := h.disjoint hB hC hne
    have h0 : (0 : Plane) ∈ B ⊓ C := ⟨hb,hc⟩
    simp [disjoint_iff.mp e] at h0

variable [Nontrivial N]
variable [RawLaw] [Assembly.Theorem]
variable {a : Apt N} {P : UpgradeProgram p M}

variable {D : Stage p N κ} {u v w : World D} {t : ℝ} {C : Cell Plane}

lemma cuts_qmul (a : Apt N) (C) (r : QpBar p) (x : D.model.A w t) :
    (D.model.cuts w t a).proj C (r • x) = r • (D.model.cuts w t a).proj C x := by
  rw [← algebraMap_smul (Cp p) r x, ← algebraMap_smul (Cp p) r ((D.model.cuts w t a).proj C x)]
  exact SpectrumLaw.proj_smul ..

lemma cuts_alg (a : Apt N) (C) (r : QpBar p) :
    (D.model.cuts w t a).proj C (algebraMap _ _ r) =
      r • (D.model.cuts w t a).proj C 1 := by
  rw [Algebra.algebraMap_eq_smul_one,cuts_qmul]

lemma on_qmul {x} (h : (D.model.cuts w t a).On C x) (r : QpBar p) :
    (D.model.cuts w t a).On C (r • x) := by
  rw [CellCuts.On,cuts_qmul,h.proj_eq]

lemma on_alg (hc : C.IsCentral) (r : QpBar p) :
    (D.model.cuts w t a).On C (algebraMap _ _ r) := by
  rw [CellCuts.On,cuts_alg,(on_unit _ hc).proj_eq,Algebra.smul_def,mul_one]

variable (w) (P : UpgradeProgram p M) (a : Apt N) (t : ℝ) (f : L → M)

/-- Evaluate a program in the model, parameter values specified there. -/
def evalProgram (r : P.R → D.model.A w t) : D.model.A w t :=
  MvPolynomial.aeval (Sum.elim
    (fun j => (D.model.cuts w t a).proj (P.cut j) (D.model.bit w t (f ⁻¹' P.bit j)))
    r) P.polynomial

/-- Value at fixed parameters. -/
def value (r : P.R → QpBar p) : D.model.A w t :=
  w.evalProgram P a t f (fun j => algebraMap _ _ (r j))

variable (r : P.R → QpBar p)

lemma on_value : (D.model.cuts w t a).On P.target (w.value P a t f r) :=
  P.supported _ _ _ (fun _ => CellCuts.on_proj ..)
    (fun _ hc _ => on_alg hc _) (fun _ => on_alg)
    (fun _ _ h _ => by rw [← Algebra.smul_def]; exact on_qmul h _)
    (fun _ _ => on_qmul)


lemma map_value (h : u ≤ v) (he : ∀ B, u.Holds (0,t) (f ⁻¹' B)) :
    D.model.map h (u.value P a t f r) = v.value P a t f r := by
  unfold value evalProgram
  rw [D.model.map_aeval]
  congr 2
  funext j
  cases j with
  | inl i =>
    simp only [Function.comp_apply,Sum.elim_inl,Good.map_cuts,Good.map_bit (M := D.model) h (he (P.bit i))]
  | inr i => exact D.model.map_algebraMap ..

lemma value_subsingleton [Subsingleton L] : w.value P a t f r = 0 := by
  let g := algebraMap (QpBar p) (D.model.A w t)
  have zero : (0 : D.model.A w t) ∈ g.range := g.range.zero_mem
  have hx (B : Set L) (C) :
      (D.model.cuts w t a).proj C (D.model.bit w t B) ∈ g.range := by
    rcases B.eq_empty_or_nonempty with h|h
    · rwa [h,SpectrumLaw.bit_empty,map_zero]
    have hb : B = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim h.some x ▸ h.some_mem
    rw [hb,SpectrumLaw.bit_univ]
    by_cases hc : C.IsCentral
    · rw [(on_unit _ hc).proj_eq]; exact g.range.one_mem
    · rwa [CellCuts.proj_one _ hc]

  have hw : w.value P a t f r ∈ g.range := by
    unfold value evalProgram
    induction P.polynomial using MvPolynomial.induction_on with
    | C _ => rw [MvPolynomial.aeval_C]; exact ⟨_,rfl⟩
    | add _ _ h k => rw [map_add]; exact g.range.add_mem h k
    | mul_X _ j h =>
      rw [map_mul,MvPolynomial.aeval_X]
      refine g.range.mul_mem h ?_
      cases j with
      | inl _ => exact hx ..
      | inr _ => exact ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := hw
  rw [← (on_value w P a t f r).proj_eq,← hx]
  unfold g
  rw [cuts_alg,CellCuts.proj_one _ P.noncentral,smul_zero]

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
