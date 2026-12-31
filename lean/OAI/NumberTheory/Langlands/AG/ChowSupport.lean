module

public import OAI.NumberTheory.Langlands.AG.OpenDefs

/-!
# Support spaces and maps

We use the maximal subspace `X.onSet s` with points in `s`, i.e. the
subfunctor where the whole test lands in `s`. For a closed subset
this allows nilpotent thickenings. For rational Chow theory up to
perfection equivalence this will be harmless.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {s s' : Set X.Pt} {t : Set Y.Pt} {u : Set Z.Pt}

/-- Space of the support. -/
abbrev locus (s : Set X.Pt) : Space k := (X.onSet s).space

namespace locus

/-- Inclusion of support. -/
abbrev incl (s : Set X.Pt) : locus s ⟶ X := (X.onSet s).ι

/-- Lift to support. -/
def lift (f : X ⟶ Y) (h : ∀ x, ptMap f x ∈ t) : X ⟶ locus t :=
  (Y.onSet t).lift f (fun x p => h (point x p))

lemma lift_incl (f : X ⟶ Y) (h : ∀ x, ptMap f x ∈ t) :
    lift f h ≫ incl t = f := rfl

/-- Map of supports. -/
def map (f : X ⟶ Y) (h : Set.MapsTo (ptMap f) s t) : locus s ⟶ locus t :=
  (X.onSet s).restrict (Y.onSet t) f (fun r p => h (r p))

lemma map_incl (f : X ⟶ Y) (h : Set.MapsTo (ptMap f) s t) :
    map f h ≫ incl t = incl s ≫ f := rfl

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (h : Set.MapsTo (ptMap f) s t)
    (l : Set.MapsTo (ptMap g) t u) (e : Set.MapsTo (ptMap (f ≫ g)) s u) :
    map f h ≫ map g l = map (f ≫ g) e := rfl

/-- Inclusion into a larger support. -/
abbrev sub (h : s ⊆ s') : locus s ⟶ locus s' :=
  map (𝟙 X) (fun _ hx => by simpa using h hx)

lemma sub_incl (h : s ⊆ s') : sub h ≫ incl s' = incl s := rfl

lemma sub_sub {s'' : Set X.Pt} (h : s ⊆ s') (l : s' ⊆ s'') :
    sub h ≫ sub l = sub (h.trans l) := rfl

lemma sub_refl (s : Set X.Pt) : sub (show s ⊆ s from le_rfl) = 𝟙 _ := rfl

/-- Preimage support map. -/
abbrev preMap (f : X ⟶ Y) (t : Set Y.Pt) :
    locus (ptMap f ⁻¹' t) ⟶ locus t := map f (fun _ h => h)

lemma pb (f : X ⟶ Y) (t : Set Y.Pt) :
    IsPullback (incl (ptMap f ⁻¹' t)) (preMap f t) f (incl t) :=
  (Y.onSet t).isPullback_preimage f

lemma mem (x : (locus s).Pt) : ptMap (incl s) x ∈ s := by
  cases x with
  | point A x p => exact x.prop p

instance (X : Space k) : IsIso (incl (X := X) Set.univ) := by
  exact ⟨lift (𝟙 X) (fun _ => trivial), rfl, rfl⟩

lemma maps_closure (f : X ⟶ Y) (x : X.Pt) :
    Set.MapsTo (ptMap f) (closure {x}) (closure {ptMap f x}) :=
  Set.MapsTo.closure (fun _ h => h ▸ rfl) (continuous_ptMap _)

/-- Map of point closures. -/
abbrev ofPt (f : X ⟶ Y) (x : X.Pt) :
    locus (closure {x}) ⟶ locus (closure {ptMap f x}) :=
  map f (maps_closure f x)

end locus

end OAI.NumberTheory.Langlands.AG
