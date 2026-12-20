module

public import OAI.NumberTheory.HeckeWeil.Prism.Feature

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

variable {S A : Type}

/-- Binary switch relation. -/
def sr {α β : Type} (r : α → α → Prop) (s : β → β → Prop) :
    α ⊕ β → α ⊕ β → Prop
  | .inl x, .inl y => r x y
  | .inr x, .inr y => s x y
  | _, _ => False

namespace Feature

/-- Sites to see switch. -/
def lamps (F G : Feature S A) (s : Finset S) : Set S :=
  F.v.supp ∪ G.v.supp ∪ s

/-- Switch observations. -/
def panels (F G : Feature S A) (s : Finset S) : View S (F.X ⊕ G.X) where
  rel a x y := a ∈ F.lamps G s → sr (F.v.rel a) (G.v.rel a) x y
  equivalence a := {
    refl := by
      rintro (x | x) _
      · exact F.v.refl ..
      · exact G.v.refl ..
    symm := by
      rintro (x | x) (y | y) h ha
      · exact F.v.symm (h ha)
      · exact h ha
      · exact h ha
      · exact G.v.symm (h ha)
    trans := by
      rintro (x | x) (y | y) (z | z) h k ha
      · exact F.v.trans (h ha) (k ha)
      all_goals try first | exact False.elim (h ha) | exact False.elim (k ha)
      exact G.v.trans (h ha) (k ha)
  }
  fin := by
    refine ((F.v.fin.union G.v.fin).union s.finite_toSet).subset ?_
    exact fun a ⟨_, _, h⟩ => (Classical.not_imp.mp h).1

variable {F G : Feature S A} {s : Finset S} {a : S}

lemma left_panel {x y : F.X} :
    (F.panels G s).rel a (.inl x) (.inl y) ↔ F.v.rel a x y := by
  refine ⟨fun h => ?_, fun h _ => h⟩
  by_contra h'
  exact h' (h (.inl (.inl ⟨_, _, h'⟩)))

lemma right_panel {x y : G.X} :
    (F.panels G s).rel a (.inr x) (.inr y) ↔ G.v.rel a x y := by
  refine ⟨fun h => ?_, fun h _ => h⟩
  by_contra h'
  exact h' (h (.inl (.inr ⟨_, _, h'⟩)))

lemma panels_sep (hs : s.Nonempty) : (F.panels G s).Separates := by
  obtain ⟨i, hi⟩ := hs
  rintro (x | x) (y | y) h
  · exact congrArg _ (F.sep fun a => left_panel.mp (h a))
  · exact False.elim (h i (.inr hi))
  · exact False.elim (h i (.inr hi))
  · exact congrArg _ (G.sep fun a => right_panel.mp (h a))

private lemma left_panel_score (hs : s.Nonempty) {u : F.X → ℝ} (hu : F.v.Score u) :
    (F.panels G s).Score (Sum.elim u 0) := by
  have l {a} (ha : a ∈ F.lamps G s) {f} (hf : F.v.Has a f) :
      (F.panels G s).Score (Sum.elim f 0) := by
    refine .site a ?_
    rintro (x | x) (y | y) h
    · exact hf (h ha)
    · exact False.elim (h ha)
    · exact False.elim (h ha)
    · rfl
  obtain ⟨i, hi⟩ := hs
  induction hu with
  | const => exact l (.inr hi) (fun _ _ _ => rfl)
  | site a hf =>
      by_cases ha : a ∈ F.lamps G s
      · exact l ha hf
      refine l (.inr hi) (fun x y _ => hf ?_)
      by_contra h
      exact ha (.inl (.inl ⟨_, _, h⟩))
  | add _ _ iu iv =>
      convert iu.add iv using 1
      ext (_ | _)
      · rfl
      · exact (zero_add 0).symm

lemma panel_score (hs : s.Nonempty) {u : F.X → ℝ} {v : G.X → ℝ}
    (hu : F.v.Score u) (hv : G.v.Score v) :
    (F.panels G s).Score (Sum.elim u v) := by
  have hu' := left_panel_score (G := G) hs hu
  have hv' : (F.panels G s).Score (Sum.elim 0 v) := by
    have e : (Sum.elim 0 v : F.X ⊕ G.X → ℝ) = Sum.elim v 0 ∘ Sum.swap := by
      funext i; cases i <;> rfl
    rw [e]
    refine (left_panel_score (G := F) hs hv).comap _ ?_
    rintro a (x | x) (y | y) h ha
    all_goals exact h (by simpa only [lamps, Set.union_comm G.v.supp F.v.supp] using ha)
  convert hu'.add hv' using 1
  ext (x | x)
  · exact (add_zero (u x)).symm
  · exact (zero_add (v x)).symm

open scoped Classical in
/-- Direct sum; always include site 0. -/
def mux [Zero S] (F G : Feature S A) (t : Finset S) : Feature S A where
  X := F.X ⊕ G.X
  v := F.panels G (insert 0 t)
  sep := panels_sep (Finset.insert_nonempty ..)
  s := Sum.elim F.s G.s
  hs := panel_score (Finset.insert_nonempty ..) F.hs G.hs
  val := Sum.elim F.val G.val

end Feature

end OAI.NumberTheory.HeckeWeil.Prism
