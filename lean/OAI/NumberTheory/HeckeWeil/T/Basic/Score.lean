module
public import OAI.NumberTheory.HeckeWeil.T.Compare

/-!
# View scores

Building and splitting total scores; e.g., extension to full layout despite sparsity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View.Score

open scoped Classical

variable {S X Y : Type}
variable {V : View S X} {f g : X → ℝ}

lemma zero : V.Score 0 := .const 0

lemma plus (hf : V.Score f) (hg : V.Score g) : V.Score (f + g) := .add hf hg

lemma smul (hf : V.Score f) (a : ℝ) : V.Score (a • f) := by
  induction hf with
  | const => exact .const _
  | site t h => exact .site t fun _ _ e => congrArg (a * ·) (h e)
  | @add u v _ _ i j =>
      change V.Score (a • (u + v))
      rw [smul_add]
      exact i.plus j

lemma neg (hf : V.Score f) : V.Score (-f) := by simpa using hf.smul (-1)

lemma sub (hf : V.Score f) (hg : V.Score g) : V.Score (f - g) := by
  rw [sub_eq_add_neg]; exact hf.plus hg.neg

lemma sum {I : Type*} (s : Finset I) {u : I → X → ℝ} (h : ∀ i ∈ s, V.Score (u i)) :
    V.Score (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact .add (h i (by simp)) (ih fun j hj => h _ (by simp [hj]))

lemma mono (hf : V.Score f) {W : View S X} (h : V ≤ W) : W.Score f := hf.comap id h

lemma prod (hf : V.Score f) {W : View S Y} {w : Y → ℝ} (hw : W.Score w) :
    (V.prod W).Score (fun x => f x.1 + w x.2) :=
  .add (hf.comap Prod.fst (fun _ _ _ e => e.1)) (hw.comap Prod.snd (fun _ _ _ e => e.2))

lemma pi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {f : ∀ i, A i → ℝ} (hf : ∀ i, (V i).Score (f i)) :
    (View.pi V).Score (fun x => ∑ i, f i (x i)) :=
  sum (V := View.pi V) (u := fun i x => f i (x i)) _ fun i _ =>
    (hf i).comap (W := View.pi V) (· i) (fun _ _ _ e => e i)

lemma pow (hf : V.Score f) (n : ℕ) :
    (V.pow n).Score (fun x => ∑ i, f (x i)) := pi (fun _ => hf)

lemma extend (hf : V.Score f) {W : View S Y} (e : X → Y) (h : V ≤ W.comap e) :
    ∃ u, W.Score u ∧ u ∘ e = f := by
  induction hf with
  | const c => exact ⟨_, .const c, rfl⟩
  | @site a f ha =>
      let p (y : Y) (x : X) := W.rel a y (e x)
      let u (y : Y) := if hy : ∃ x, p y x then f hy.choose else 0
      have eqn (y x) (he : p y x) : u y = f x := by
        have hy : ∃ x, p y x := ⟨_, he⟩
        exact (dite_eq_left hy).trans (ha (h (W.trans (W.symm hy.choose_spec) he)))
      refine ⟨u, .site a ?_, funext fun x => eqn _ _ (W.refl _ _)⟩
      intro y z he
      by_cases hy : ∃ x, p y x
      · obtain ⟨x, hx⟩ := hy
        exact (eqn y x hx).trans (eqn z x (W.trans (W.symm he) hx)).symm
      · have hz : ¬∃ x, p z x := fun ⟨_, hx⟩ => hy ⟨_, W.trans he hx⟩
        simp [u, hy, hz]
  | add _ _ i j =>
      obtain ⟨u, hu, rfl⟩ := i; obtain ⟨v, hv, rfl⟩ := j
      exact ⟨_, .add hu hv, rfl⟩

lemma extend_layout [Finite X] (hf : V.Score f) :
    ∃ u, V.layout.view.Score u ∧ u ∘ V.encode = f :=
  hf.extend _ (fun _ _ _ e => Quotient.exact e)

lemma split (hf : V.Score f) {s : Finset S} (hs : s.Nonempty) (h : V.supp ⊆ (s : Set S)) :
    ∃ u : S → X → ℝ, (∀ a, V.Has a (u a)) ∧ ∀ x, ∑ a ∈ s, u a x = f x := by
  have one (f : X → ℝ) (a : S) (ha : a ∈ s) (hf : V.Has a f) :
      ∃ u : S → X → ℝ, (∀ a, V.Has a (u a)) ∧ ∀ x, ∑ a ∈ s, u a x = f x := by
    refine ⟨fun b x => if b = a then f x else 0, ?_, by simp [ha]⟩
    intro b x y e
    by_cases he : b = a
    · subst b; simp [hf e]
    · simp [he]
  obtain ⟨a, ha⟩ := hs
  induction hf with
  | const c => exact one _ _ ha (fun _ _ _ => rfl)
  | site b hb =>
      by_cases hs : b ∈ s
      · exact one _ _ hs hb
      · exact one _ _ ha (fun x y _ => hb (V.rel_of_notMem (mt (@h b) hs) x y))
  | add _ _ i j =>
      obtain ⟨u, hu, eu⟩ := i; obtain ⟨v, hv, ev⟩ := j
      exact ⟨fun a x => u a x + v a x,
        fun a _ _ e => congrArg₂ (· + ·) (hu a e) (hv a e),
        fun x => by rw [Finset.sum_add_distrib, eu, ev]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.View.Score

namespace OAI.NumberTheory.HeckeWeil.T

lemma Gen.exists_extends {K R : Type} (g : Gen K R) : ∃ s, g.Extends s := g.hs.extend_layout

end OAI.NumberTheory.HeckeWeil.T
