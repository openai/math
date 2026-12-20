module
public import OAI.NumberTheory.HeckeWeil.T.Score.Margin

/-!
# Reindexing scored tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y : Type} [Finite X] [Finite Y]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {U : Y → K}

private lemma sc_reindex (f : X → Y) (h : W.Score t ∨ Function.Injective f)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (e : ∀ x, T x ≠ 0 → s x = t (f x)) :
    P.score V s T = P.score W t (View.push f T) := by
  let F (n : ℕ) (x : Fin n → X) := f ∘ x
  have powV (n) : V.pow n = (W.pow n).comap (F n) := by ext; simp [r, F]
  have powT (n) : tpow (View.push f T) n = View.push (F n) (tpow T n) :=
    (View.push_tpi _ _).symm
  have score (n) (x : Fin n → X) (hx : tpow T n x ≠ 0) :
      tsumScore s n x = tsumScore t n (F n x) :=
    Finset.sum_congr rfl fun i _ => e _ (tpi_ne.mp hx i)
  have val (n) (B : Set (Fin n → Y)) :
      P.book.vval (W.pow n) (B.indicator (tpow (View.push f T) n)) =
        P.book.vval (V.pow n) (((F n) ⁻¹' B).indicator (tpow T n)) := by
    rw [powT, powV, P.rules.vval_comap, push_indicator]
  apply le_antisymm
  · refine P.sc_le fun n hn D hD b hm => ?_
    obtain ⟨B, hB, rfl⟩ := hD.extend (powV n).le
    rw [← val]
    refine P.sector hn hB (mono_indicator.mpr fun y hy hne => ?_)
    rw [powT] at hne
    obtain ⟨x, rfl, hx⟩ := View.push_apply_ne_zero hne
    rw [← score _ x hx]
    exact mono_indicator.mp hm x hy hx
  rcases h with ht | hf
  · refine P.le_of_cuts ht fun n hn m => ?_
    rw [Marginal.cut, val]
    refine P.sector hn (m.box.pull (powV n).ge) (mono_indicator.mpr fun x hx hne => ?_)
    rw [score _ x hne]
    exact Marginal.on ht hx
  · refine P.sc_le fun n hn B hB b hm => ?_
    rw [val]
    refine P.sector hn (hB.pull (powV n).ge) (mono_indicator.mpr fun x hx hne => ?_)
    rw [score _ x hne]
    refine mono_indicator.mp hm _ hx ?_
    rw [powT, View.push_injective]
    · exact hne
    · exact fun _ _ h => funext fun i => hf (congrFun h i)

lemma sc_comap (ht : W.Score t) (f : X → Y) (T : X → K) :
    P.score (W.comap f) (t ∘ f) T = P.score W t (View.push f T) :=
  P.sc_reindex f (.inl ht) (fun _ _ _ => Iff.rfl) (fun _ _ => rfl)

lemma sc_embed (f : X → Y) (hf : Function.Injective f)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (e : ∀ x, T x ≠ 0 → s x = t (f x))
    (m : ∀ x, T x = U (f x)) (cov : ∀ y, U y ≠ 0 → ∃ x, f x = y) :
    P.score V s T = P.score W t U := by
  rw [P.sc_reindex f (.inr hf) r e]
  congr 1; ext y
  by_cases h : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := h
    rw [View.push_injective _ hf, m]
  · rw [View.push_of_notMem _ _ h]
    by_contra hz; exact h (cov y (Ne.symm hz))

lemma sc_iso (f : X ≃ Y)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (e : ∀ x, s x = t (f x)) (m : ∀ x, T x = U (f x)) :
    P.score V s T = P.score W t U :=
  P.sc_embed f f.injective r (fun x _ => e x) m (fun y _ => f.surjective y)

lemma sc_match {Z : Sort*} (x : Z → X) (y : Z → Y)
    (inj : ∀ i j, x i = x j ↔ y i = y j)
    (r : ∀ i, T (x i) ≠ 0 → ∀ j, T (x j) ≠ 0 → ∀ a,
      V.rel a (x i) (x j) ↔ W.rel a (y i) (y j))
    (e : ∀ i, T (x i) ≠ 0 → s (x i) = t (y i))
    (m : ∀ i, T (x i) = U (y i))
    (l : ∀ i, T i ≠ 0 → ∃ z, x z = i) (u : ∀ i, U i ≠ 0 → ∃ z, y z = i) :
    P.score V s T = P.score W t U := by
  let D := Function.support T
  choose z hz using (show ∀ i : D, ∃ z, x z = i.val from fun i => l _ i.property)
  let f : D → X := x ∘ z
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext ((hz i).symm.trans (h.trans (hz j)))
  have hn (i : D) : T (x (z i)) ≠ 0 := (hz i).symm ▸ i.property
  trans P.score (V.comap f) (s ∘ f) (T ∘ f)
  · exact (P.sc_embed f hf (fun _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun i hi => ⟨⟨i, hi⟩, hz _⟩)).symm
  refine P.sc_embed (y ∘ z) (fun i j h => hf ((inj _ _).mpr h))
    (fun a i j => r _ (hn i) _ (hn j) a) (fun i _ => e _ (hn i)) (fun _ => m _) fun i hi => ?_
  obtain ⟨j, rfl⟩ := u i hi
  exact ⟨⟨x j, (m j).trans_ne hi⟩, (inj _ _).mp (hz _)⟩

lemma sc_match_sep (hv : V.Separates) (hw : W.Separates)
    {Z : Sort*} (x : Z → X) (y : Z → Y)
    (r : ∀ a i j, V.rel a (x i) (x j) ↔ W.rel a (y i) (y j))
    (l : ∀ i, T i ≠ 0 → ∃ z, x z = i) (u : ∀ i, U i ≠ 0 → ∃ z, y z = i)
    (e : ∀ i, s (x i) = t (y i)) (m : ∀ i, T (x i) = U (y i)) :
    P.score V s T = P.score W t U :=
  P.sc_match x y (fun i j => ⟨fun h => hw fun a => by rw [← r, h],
    fun h => hv fun a => by rw [r, h]⟩)
    (fun _ _ _ _ _ => r ..) (fun _ _ => e _) m l u

lemma sc_congr {W : View E X} {t}
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a x y)
    (e : ∀ x, T x ≠ 0 → s x = t x) :
    P.score V s T = P.score W t T :=
  P.sc_match id id (fun _ _ => Iff.rfl) r e (fun _ => rfl)
    (fun x _ => ⟨x, rfl⟩) (fun x _ => ⟨x, rfl⟩)

lemma sc_push (ht : W.Score t) (f : X → Y)
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a (f x) (f y))
    (e : ∀ x, T x ≠ 0 → s x = t (f x)) :
    P.score V s T = P.score W t (View.push f T) := by
  rw [← P.sc_comap ht]
  exact P.sc_congr r e

lemma sc_expand {s} (hs : V.layout.view.Score s) (T : X → K) :
    P.score V.layout.view s (V.expand T) = P.score V (s ∘ V.encode) T :=
  (P.sc_push hs V.encode (by simp) (fun _ _ => rfl)).symm

end Price

end OAI.NumberTheory.HeckeWeil.T
