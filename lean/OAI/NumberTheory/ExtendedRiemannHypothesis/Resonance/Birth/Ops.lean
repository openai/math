module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Square

/-!
# Fresh labels and extra legs

Constructors and comparison lemmas for birth errors.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {b ε : ℝ}

/-! ### Extra legs -/

/-- Add any new legs to a state. -/
def State.more (S : State) (V : View Plane S.E) : State :=
  State.mk S.E (S.view ⊔ V)

/-- Extending by those legs. -/
def State.add (S : State) (V : View Plane S.E) : Hom S (S.more V) :=
  ⟨id, fun _ _ _ h => ⟨h.1.1, h.2⟩⟩

/-- Adding further legs before and after an extension. -/
def Hom.more (f : Hom S T) (V : View Plane S.E) :
    Hom (S.more V) (T.more (V.comap f)) := by
  refine ⟨f, ?_⟩
  intro s x y h
  have h' := f.rel (x := x) (y := y) (s := s) ⟨h.1.1, h.2⟩
  exact ⟨⟨h'.1, h.1.2⟩, h'.2⟩

theorem Square.more (f : Hom S T) (V : View Plane S.E) :
    Square f (S.add V) (T.add _) (f.more V) where
  comm _ := rfl
  pair x _ h := ⟨x, rfl, h⟩
  rel h₁ h₂ := ⟨⟨h₁.1, h₂.1.2⟩, h₁.2⟩

theorem Nominal.more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E) :
    Nominal (f.more V) b ε :=
  h.push (Square.more ..)

theorem Born.more {f : Hom S T} (h : Born f ε) (V : View Plane S.E) :
    Born (f.more V) ε :=
  h.push (Square.more ..)

theorem Nominal.interval_more {f : Hom S T} (h : Nominal f b ε) (V : View Plane S.E)
    {K : Type} [Field K] (p : ColdPrice K) :
    p.center (T.view ⊔ V.comap f) - p.center (S.view ⊔ V) ∈ Set.Icc b (b + ε) :=
  (h.more V).interval p

/-! ### Fresh labels -/

variable {X : Type} [Finite X] [Nonempty X]

/-- Extend by new labels in `X`, with additional legs using both the
old and new labels. -/
def State.fresh (S : State) (V : View Plane (S.E × X)) : State :=
  State.mk (S.E × X) (S.view.comap Prod.fst ⊔ V)

/-- Inclusion into this extension. -/
def Hom.fresh (S : State) (V : View Plane (S.E × X)) : Hom S (S.fresh V) :=
  ⟨Prod.fst, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Prod.fst (h.2 he)⟩⟩

theorem Hom.surjective_fresh (S : State) (V : View Plane (S.E × X)) :
    Function.Surjective (fresh S V) :=
  Prod.fst_surjective

/-- To check the birth bound, it suffices to check the presentation
reusing exactly the same fresh labels `X` in every extended context. -/
theorem Nominal.fresh {V : View Plane (S.E × X)}
    (h : ∀ (T) (f : Hom S T) ⦃K : Type⦄ [Field K] (p : ColdPrice K),
      p.center (T.view.comap Prod.fst ⊔ V.comap (fun x => (f x.1, x.2))) -
        p.center T.view ∈ Set.Icc b (b + ε)) :
    Nominal (.fresh S V) b ε := by
  refine .of_exists ?_
  intro T f
  let r (x : T.E × X) := (f x.1, x.2)
  let W := V.comap r
  let g := Hom.fresh T W
  let j : Hom (S.fresh V) (T.fresh W) := ⟨r, by
    intro s x y hxy
    exact ⟨⟨(f.rel (g.rel hxy)).1, hxy.1.2⟩, fun he => congrArg r (hxy.2 he)⟩⟩
  refine ⟨_, j, g, ⟨fun _ => rfl, ?_, ?_⟩, h T f⟩
  · intro x y hxy
    exact ⟨(y, x.2), Prod.ext hxy.symm rfl, rfl⟩
  · intro s x y hj hg
    refine ⟨⟨hg.1, hj.1.2⟩, fun he => ?_⟩
    exact Prod.ext (hg.2 he) (congrArg (Prod.snd : S.E × X → X) (hj.2 he))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
