module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag.Absolute
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Relative comparison
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag

open CategoryTheory NumberTheory.Langlands.AG DR

variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
  (d : ℕ) (X : Over (spec S))

abbrev restrict : Over (spec R) := ⟨X.left, X.right, X.hom ≫ sp σ⟩

def rel (i) : DR.H (head d) (restrict σ X) i →+ DR.H (head d) X i :=
  ((Raw.basis (head d) σ).app X.hom).H i

lemma rel_eq (i z) :
    rel σ d X i z = DR.map _ σ (𝟙 _) rfl i z := by
  have e : Raw.pull (u := (restrict σ X).hom) (head d) σ (𝟙 _) (v := X.hom) rfl =
      (Raw.basis _ σ).app X.hom := by
    ext j y
    exact congrArg _ ((solved _ R).res_id ..)
  exact congrArg (fun f => Cx.Hom.H f i z) e.symm

variable [Concrete]

lemma rel_bijective [IsScheme X.left] (h : σ.FormallyUnramified) (i) :
    Function.Bijective (rel σ d X i) :=
  aff_qi X (change (head d) σ)
    (fun _ _ x _ ↦ Cx.Hom.qi_of_bijective _ (change_bijective h x)) i

local instance sch [IsScheme X.left] : IsScheme (restrict σ X).left :=
  (inferInstance : IsScheme X.left)

open scoped Classical in
def cmp (i) : Inf.H 0 d (restrict σ X).hom i →+ DR.H (head d) X i :=
  if _ : IsScheme X.left then
    (rel σ d X i).comp (abs d (restrict σ X) i)
  else 0

lemma cmp_eq [h : IsScheme X.left] (i z) :
    cmp σ d X i z = rel σ d X i (abs d (restrict σ X) i z) := by
  rw [cmp,dite_eq_left h]
  rfl

lemma cmp_bijective [h : IsScheme X.left] (hσ : σ.FormallyUnramified)
    (hx : (lhsMap d (restrict σ X)).QI) (i) :
    Function.Bijective (cmp σ d X i) := by
  rw [cmp,dite_eq_left h]
  exact (rel_bijective σ d X hσ i).comp (abs_bijective _ _ hx i)

lemma cmp_drop {a b} (h : a ≤ b) (i z) :
    cmp σ a X i (dropH dvd_rfl h _ i z) =
      DR.lower (head_le h) X i (cmp σ b X i z) := by
  by_cases hx : IsScheme X.left
  · rw [cmp_eq,cmp_eq,abs_drop (restrict σ X) h i z,rel_eq,rel_eq]
    exact DR.map_lower ..
  · simp [cmp,hx]

lemma cmp_cup {i j k} (e : i+j=k) (x y) :
    cmp σ d X k (cupH _ _ _ e x y) =
      DR.cup (self _) X e (cmp σ d X i x) (cmp σ d X j y) := by
  by_cases hx : IsScheme X.left
  · rw [cmp_eq,cmp_eq,cmp_eq,abs_cup d (restrict σ X) e x y,rel_eq,rel_eq,rel_eq]
    exact DR.map_cup ..
  · simp [cmp,hx]

omit [Concrete] in
lemma map_congr (Y : Over (spec R)) (f : X.left ⟶ Y.left) (τ : R →+* S)
    (w : f ≫ Y.hom = X.hom ≫ sp σ) (w' : f ≫ Y.hom = X.hom ≫ sp τ)
    (eq : σ = τ) (i z) :
    DR.map (head d) σ f w i z = DR.map (head d) τ f w' i z := by subst τ; rfl

lemma cmp_map (Y : Over (spec S)) (τ : S →+* S) (f : Y.left ⟶ X.left)
    (w : f ≫ X.hom = Y.hom ≫ sp τ) (eq : τ.comp σ = σ)
    (e : f ≫ (restrict σ X).hom = (restrict σ Y).hom)
    (hx : IsScheme X.left) (hy : IsScheme Y.left) (i z) :
    cmp σ d Y i (mapH _ _ f e i z) =
      DR.map _ τ f w i (cmp σ d X i z) := by
  erw [cmp_eq,cmp_eq,abs_map d (restrict σ X) (restrict σ Y) f e,
    rel_eq,rel_eq,DR.map_comp,DR.map_comp]
  exact map_congr σ d Y (restrict σ X) f _ _ _ eq.symm _ _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag



