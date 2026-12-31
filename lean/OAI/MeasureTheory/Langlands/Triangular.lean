module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Triangular translations on product measures

On a finite product of additive groups, grade the indices by natural numbers. Translating
each coordinate by a measurable function of all strictly lower coordinates preserves the
product of σ-finite translation-invariant measures. This is the mechanism giving Haar
invariance for unipotent radicals with the entrywise product measure.
-/

public section

open MeasureTheory

namespace OAI.MeasureTheory.Langlands

variable {ι : Type*} [Fintype ι] {X : ι → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableAdd₂ (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, (μ i).IsAddLeftInvariant] [∀ i, SigmaFinite (μ i)]

lemma measurePreserving_layer (p : ι → Prop) [DecidablePred p]
    {T : (∀ i, X i) → ∀ i, X i} (hT : Measurable T)
    (dep : ∀ i, ¬ p i → ∀ x y, (∀ j, p j → x j = y j) → T x i = T y i) :
    MeasurePreserving (fun x i ↦ if p i then x i else T x i + x i)
      (Measure.pi μ) (Measure.pi μ) := by
  let A := ∀ i : Subtype p, X i
  let B := ∀ i : {i // ¬ p i}, X i
  let ν : Measure B := Measure.pi fun i ↦ μ i
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  have he := measurePreserving_piEquivPiSubtypeProd μ p
  let f (a : A) : B := (e (T (e.symm (a, 0)))).2
  have hf : Measurable f :=
    (e.measurable.comp (hT.comp
      (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))).snd
  let g (a : A) (b : B) := f a + b
  have hg : Measurable (Function.uncurry g) := (hf.comp measurable_fst).add measurable_snd
  have eq : (fun x i ↦ if p i then x i else T x i + x i) =
      e.symm ∘ (fun x ↦ (x.1, g x.1 x.2)) ∘ e := by
    funext x
    apply e.injective
    simp only [Function.comp_apply, e.apply_symm_apply]
    apply Prod.ext
    · funext i
      exact ite_eq_left i.prop

    · funext i
      change (if p i then _ else _) = T (e.symm ((e x).1, 0)) i + x i
      rw [ite_eq_right i.prop]
      refine congrArg (· + _) (dep i i.prop _ _ fun j hj ↦ ?_)
      exact (congrArg (fun z ↦ z.1 ⟨j, hj⟩) (e.apply_symm_apply ((e x).1, 0))).symm
  rw [eq]
  exact (he.symm e).comp (((MeasurePreserving.id _).skew_product hg
    (ae_of_all _ fun a ↦ (measurePreserving_add_left ν (f a)).map_eq)).comp he)

lemma measurePreserving_triangular (d : ι → ℕ)
    {T : (∀ i, X i) → ∀ i, X i} (hT : Measurable T)
    (dep : ∀ i x y, (∀ j, d j < d i → x j = y j) → T x i = T y i) :
    MeasurePreserving (fun x ↦ T x + x) (Measure.pi μ) (Measure.pi μ) := by
  let F (k : ℕ) (x : ∀ i, X i) (i : ι) := if d i < k then T x i + x i else x i
  suffices h : ∀ k, MeasurePreserving (F k) (Measure.pi μ) (Measure.pi μ) by
    have he : F (Finset.univ.sup d + 1) = fun x ↦ T x + x :=
      funext fun x ↦ funext fun i ↦ ite_eq_left
        (Nat.lt_succ_of_le (Finset.le_sup (f := d) (Finset.mem_univ i)))
    rw [← he]
    exact h _
  intro k
  induction k with
  | zero =>
    have : F 0 = id := by funext x i; simp [F]
    rw [this]; exact MeasurePreserving.id _
  | succ k ih =>
    let G (x : ∀ i, X i) (i : ι) := if d i ≠ k then x i else T x i + x i
    have hm : MeasurePreserving G (Measure.pi μ) (Measure.pi μ) := by
      refine measurePreserving_layer μ (fun i ↦ d i ≠ k) hT ?_
      intro i hi x y h
      exact dep i x y fun j hj ↦ h _ (by omega)
    have e : F (k+1) = F k ∘ G := by
      funext x i
      simp only [F, Function.comp_apply]

      rcases lt_trichotomy (d i) k with h|h|h
      · have : T (G x) i = T x i := dep i _ _ fun j hj ↦ ite_eq_left (hj.trans h).ne
        rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h, this]
        rw [show G x i = x i from ite_eq_left h.ne]
      · simp [G, h]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact (ite_eq_left h.ne').symm
    rw [e]; exact ih.comp hm

end OAI.MeasureTheory.Langlands
