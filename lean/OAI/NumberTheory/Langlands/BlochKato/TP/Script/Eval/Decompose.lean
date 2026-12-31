module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Pairs

/-!
# Rectangle expansions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion
variable {d e : Type} [Fintype d] [Fintype e]

variable [Division] [TorsionData] [TorsionLaws] [Division.Laws]

lemma expand {U : Width d} {V : Width e} {h} (hh : h ∈ gamma (U.sum V)) :
    ∃ (I : Type) (_ : Fintype I) (f : I → Fun d) (g : I → Fun e),
      (∀ i, f i ∈ gamma U) ∧ (∀ i, g i ∈ gamma V) ∧ h = ∑ i, crossFn (f i) (g i) := by
  refine gamma_box_induction hh (motive := fun h => ∃ (I : Type) (_ : Fintype I)
    (f : I → Fun d) (g : I → Fun e), (∀ i, f i ∈ gamma U) ∧
    (∀ i, g i ∈ gamma V) ∧ h = ∑ i, crossFn (f i) (g i)) ?_ ?_
  · intro f hf g hg
    exact ⟨Unit, inferInstance, fun _ => f, fun _ => g, fun _ => hf, fun _ => hg, by simp; rfl⟩
  · intro _ _ ha hb
    obtain ⟨I,hI,f,g,hf,hg,rfl⟩ := ha
    obtain ⟨J,hJ,p,q,hp,hq,rfl⟩ := hb
    exact ⟨I⊕J, inferInstance, Sum.elim f p, Sum.elim g q, Sum.rec hf hp, Sum.rec hg hq,
      by simp [Fintype.sum_sum_type]⟩

omit [TorsionLaws] [Division.Laws] in
lemma unary_unit {q : ℚ} {f} (hf : f ∈ gamma (q • (1 : Width Unit))) :
    (fun z => f (fun _ => z)) ∈ unary q := hf

lemma expand_unary {q : ℚ} {f g} (hf : f ∈ unary q) (hg : g ∈ unary q) :
    ∃ (I : Type) (_ : Fintype I) (p r : I → P → K0),
      (∀ i, p i ∈ unary (q+q)) ∧ (∀ i, r i ∈ unary (q+q)) ∧
      ∀ x y, f (x+y)*g (x-y) = ∑ i, p i x * r i y := by
  let e : Vect Unit := 1
  have h := gamma_mul (gamma_of_unary hf (plusV e e)) (gamma_of_unary hg (minusV e e))
  have w : q • Width.sq (plusV e e) + q • Width.sq (minusV e e) =
      ((q+q) • (1 : Width Unit)).sum ((q+q) • 1) := by
    apply Subtype.ext
    ext (⟨⟩|⟨⟩) (⟨⟩|⟨⟩) : 1 <;>
      simp [minusV, plusV, e, Rat.smul_def]
  rw [w] at h
  obtain ⟨I,hI,p,r,hp,hr,he⟩ := expand h
  refine ⟨I,hI,_, _, fun i => unary_unit (hp i), fun i => unary_unit (hr i), fun x y => ?_⟩
  have h' := congrFun he (Sum.elim (fun _ => x) (fun _ => y))
  simpa [crossFn, plusV_dot, minusV_dot, e] using h'

omit [Division.Laws] in
lemma unary_rot (i) :
    (fun x => Pattern.col i ((1 + GaussRat.I) * x)) ∈ unary 4 := by
  have e : quad (1 : Vect Unit) = (4:ℚ) • 1 := by
    apply Subtype.ext
    ext ⟨⟩ ⟨⟩ : 1
    simp [quad]
  have h := rowPair_mem (rot (1 : Vect Unit)) i
  rw [twice_rot, e] at h
  simpa [rowPair, pull, rot_dot] using unary_unit h

lemma expand_pair (v : Vect d) (w : Vect e) (i j : Bool) :
    ∃ (I : Type) (_ : Fintype I) (p r : I → P → K0),
      (∀ i, p i ∈ unary 2) ∧ (∀ i, r i ∈ unary 2) ∧
      crossFn (rowPair (rot v) i) (rowPair (rot w) j) = ∑ k, mixFn v w (p k) (r k) := by
  have h (i) : (fun x => Pattern.col i ((1 + GaussRat.I) * ((2:P)⁻¹ * x))) ∈ unary 1 := by
    convert unary_scale (unary_rot i) (2⁻¹) using 1 <;> norm_num
  obtain ⟨I,hI,p,r,hp,hr,he⟩ := expand_unary (h i) (h j)
  rw [one_add_one_eq_two] at hp hr
  refine ⟨I,hI,p,r,hp,hr,?_⟩
  funext x
  simp only [crossFn, rowPair, pull, rot_dot, Finset.sum_apply, mixFn, Pi.mul_apply,
    plusV_dot, minusV_dot]
  rw [← he]
  congr 3 <;> ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
