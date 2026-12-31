module

public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
public import OAI.NumberTheory.Langlands.ED.Row

/-! # Künneth in coordinates; masking interface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED
open scoped Matrix
open Division

namespace Torsion

variable [Division] [TorsionData] [TorsionLaws] [Laws]
variable {d e : Type} [Fintype d] [Fintype e] {f : (d → P) → K0}

lemma gamma_constants (hf : f ∈ gamma 0) : ∃ c, f = fun _ => c := by
  obtain ⟨g, rfl⟩ := hf
  obtain ⟨c, rfl⟩ := (Laws.scalar_bijective _).2 g
  exact ⟨c, by ext; simp [TorsionLaws.eval_id]⟩

omit [Laws] in
lemma gamma_diag_reindex {r : d → ℚ} (hf : f ∈ gamma (Width.diag r))
    (σ : d ≃ e) : (fun x => f (x ∘ σ)) ∈ gamma (Width.diag (r ∘ σ.symm)) := by
  classical
  let T : Matrix d e P := Matrix.of fun i j => if i = σ.symm j then 1 else 0
  have hT (x) : T *ᵥ x = x ∘ σ := by
    funext i
    simp [Matrix.mulVec, dotProduct, T, Equiv.eq_symm_apply]
  have hw : (Width.diag r).pull T = Width.diag (r ∘ σ.symm) := by
    refine Width.ext fun i j => ?_
    rw [Width.pull_val, Width.diag_val, Width.diag_val]
    simp [Matrix.mul_apply, T, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simpa only [hw, hT] using gamma_pull hf T

private def DiagInduction (d : Type) [Fintype d] : Prop :=
  ∀ (r : d → ℚ) (motive : ((d → P) → K0) → Prop),
    (∀ g : d → P → K0, (∀ i, g i ∈ unary (r i)) →
      ∀ c : K0, motive (fun x => c * ∏ i, g i (x i))) →
    (∀ a b, motive a → motive b → motive (a + b)) →
    ∀ f ∈ gamma (Width.diag r), motive f

omit [Laws] in
private lemma diag_equiv (σ : d ≃ e) (he : DiagInduction e) : DiagInduction d := by
  intro r motive prod add f hf
  have h : motive (fun x => f ((x ∘ σ.symm) ∘ σ)) := by
    refine he _ (fun g => motive (fun x => g (x ∘ σ.symm))) ?_ ?_ _ (gamma_diag_reindex hf σ)
    · intro g hg c
      have h' := prod (g ∘ σ) (fun i => by simpa using hg (σ i)) c
      convert h' using 1
      funext x
      dsimp only
      rw [← Equiv.prod_comp σ (fun i => g i ((x ∘ σ.symm) i))]
      simp
    · intro a b ha hb
      exact add _ _ ha hb
  simpa [Function.comp_def] using h

private lemma diag_step (h : DiagInduction d) : DiagInduction (d ⊕ Unit) := by
  classical
  intro r motive prod add f hf
  let t := r (.inr ())
  have he : Width.diag r = (Width.diag (r ∘ Sum.inl)).sum (t • (1 : Width Unit)) := by
    apply Width.ext
    rintro (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [Width.diag_val, Matrix.diagonal_apply, t, Rat.smul_def]
  rw [he] at hf
  refine gamma_box_induction hf ?_ add
  intro u hu v hv
  let w (x : P) := v fun _ => x
  have hw : w ∈ unary t := hv
  refine h _ (fun g => motive (fun x => g (x ∘ Sum.inl) * v (x ∘ Sum.inr))) ?_ ?_ _ hu
  · intro g hg c
    have p := prod (Sum.elim g (fun _ => w))
      (by rintro (i | ⟨⟩); exact hg i; exact hw) c
    convert p using 1
    funext x
    simp [Fintype.prod_sum_type, mul_assoc, w, show x ∘ Sum.inr = fun _ => x (.inr ()) from rfl]
  · intro a b ha hb
    simp only [Pi.add_apply, add_mul]
    exact add _ _ ha hb

private lemma diag_all : DiagInduction d := by
  generalize hn : Fintype.card d = n
  induction n generalizing d with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    intro r motive prod add f hf
    rw [show Width.diag r = 0 from Width.ext fun i => isEmptyElim i] at hf
    obtain ⟨c, rfl⟩ := gamma_constants hf
    simpa using prod 0 (fun i => isEmptyElim i) c
  | succ n ih =>
    refine diag_equiv (e := Fin n ⊕ Unit)
      (Fintype.equivOfCardEq (by simp [hn])) (diag_step (ih (by simp)))

/-- Künneth after any change of coordinates. Every section is a sum
of scalar multiples of pure products. -/
lemma gamma_diag_induction [DecidableEq d] [DecidableEq e]
    (B : Matrix d e P) (C : Matrix e d P) (hBC : B * C = 1) (hCB : C * B = 1)
    (r : d → ℚ) {f} (hf : f ∈ gamma ((Width.diag r).pull B))
    {motive : ((e → P) → K0) → Prop}
    (prod : ∀ g : d → P → K0, (∀ i, g i ∈ unary (r i)) →
      ∀ c : K0, motive (fun x => c * ∏ i, g i ((B *ᵥ x) i)))
    (add : ∀ a b, motive a → motive b → motive (a + b)) :
    motive f := by
  have hc := gamma_pull hf C
  rw [← Width.pull_mul, hBC, Width.pull_one] at hc
  have h := diag_all r (fun g => motive (fun x => g (B *ᵥ x))) prod
    (fun _ _ ha hb => add _ _ ha hb) _ hc
  simpa only [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec] using h

omit [Laws] in
lemma gamma_prod {ι : Type*} (s : Finset ι) {W : ι → Width d} {u : ι → (d → P) → K0}
    (hu : ∀ i ∈ s, u i ∈ gamma (W i)) :
    (fun x => ∏ i ∈ s, u i x) ∈ gamma (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact gamma_one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact gamma_mul (hu i (by simp)) (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

omit [Laws] in
lemma gamma_diag (r : d → ℚ) {g : d → P → K0} (hg : ∀ i, g i ∈ unary (r i)) :
    (fun x => ∏ i, g i (x i)) ∈ gamma (Width.diag r) := by
  classical
  have e : Width.diag r = ∑ i, r i • Width.sq (Pi.single i 1) := by
    calc
      _ = Width.diagLinear (∑ i, r i • Pi.single i 1) := by
        rw [show ∑ i, r i • Pi.single i (1 : ℚ) = r by
          funext i; simp [Pi.single_apply]]
        rfl
      _ = _ := by simp [Width.sq_single_one]; rfl
  rw [e]
  exact gamma_prod (u := fun i x => g i (x i)) _ fun i _ => by
    simpa [dotProduct, Pi.single_apply] using gamma_of_unary (hg i) (Pi.single i 1)

end Torsion
open Torsion

/-- Every row pencil generates the unit ideal after inverting any section
of positive definite width. Quantified over all torsion evaluations so that
it is stable if the evaluation is adjusted. -/
class MaskLaw [Division] : Prop where
  power [TorsionData] [TorsionLaws] {d : Type} [Fintype d]
    {W : Width d} (hW : W.Positive) {f} (hf : f ∈ gamma W) (x : d → P) :
    ∃ k : ℕ, 0 < k ∧ ∃ a ∈ gamma (k • W - twice x), ∃ b ∈ gamma (k • W - twice x),
      ∀ y, f y ^ k = a y * thetaFn (x ⬝ᵥ y) ^ 2 + b y * thetaX (x ⬝ᵥ y)

end OAI.NumberTheory.Langlands.ED
