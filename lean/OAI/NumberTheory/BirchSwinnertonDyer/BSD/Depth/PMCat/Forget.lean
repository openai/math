module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Assemble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MomentStatic

/-!
# Forgetting moment bounds

The faithful functor `PMCat.forget C` to formal series in static
propagators. Use `PMCat.series f` for the formal arrow
and `PMCat.series_ext` to check equality on formal arrows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol

namespace BSD.Depth.PMCat

variable (C : Type*) [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C]

abbrev forget : PMCat C ⥤ Formal (PropCat C) :=
  entire C ⋙ EntCat.forget C

variable {C} {X Y Z : PMCat C}

/-- Forget the convergence. -/
def series (f : X ⟶ Y) : Formal.of X.seq.base.prop ⟶ Formal.of Y.seq.base.prop :=
  (forget C).map f

lemma series_ext {f g : X ⟶ Y} (h : series f = series g) : f = g :=
  (forget C).map_injective h

@[simp]
lemma assemble_series (f : X ⟶ Y) : assemble (series f) = f.mat := rfl

@[simp]
lemma series_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    series (f ≫ g) = series f ≫ series g :=
  (forget C).map_comp f g

@[simp]
lemma series_id : series (𝟙 X) = 𝟙 _ :=
  (forget C).map_id X

@[simp]
lemma series_zero : series (0 : X ⟶ Y) = 0 := rfl

@[simp]
lemma series_add (f g : X ⟶ Y) : series (f+g) = series f + series g := rfl

@[simp]
lemma series_sub (f g : X ⟶ Y) : series (f-g) = series f - series g := rfl

@[simp]
lemma series_neg (f : X ⟶ Y) : series (-f) = -series f := rfl

@[simp]
lemma series_smul {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    (a : 𝕜) (f : X ⟶ Y) : series (a • f) = a • series f := rfl

@[simp]
lemma series_sum {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    series (∑ i ∈ s, f i) = ∑ i ∈ s, series (f i) :=
  (forget C).map_sum f s

variable {A B : PropCat C}

lemma series_static (f : A ⟶ B) : series ((static C).map f) = Formal.const f :=
  EntCat.forget_static f

/-- Alias for `(static C).map`, convenient to avoid projection reduction
in simp. -/
def const (f : A ⟶ B) :
    (static C).obj A ⟶ (static C).obj B :=
  (static C).map f

@[simp]
lemma series_const (f : A ⟶ B) : series (const f) = Formal.const f :=
  series_static f

@[simp]
lemma mat_const (f : A ⟶ B) : (const f).mat = f.mat.formal := rfl

def ofSeries (f : Series A B) (hf : IsPropagator (pmSys.{0} C) (assemble f)) :
    (static C).obj A ⟶ (static C).obj B :=
  ⟨_,hf⟩

@[simp]
lemma series_ofSeries (f : Series A B) (hf) : series (ofSeries f hf) = f := rfl

@[simp]
lemma mat_ofSeries (f : Series A B) (hf) : (ofSeries f hf).mat = assemble f := rfl

end BSD.Depth.PMCat

end OAI.NumberTheory.BirchSwinnertonDyer
