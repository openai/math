module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TintCells
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange

/-!
# Colored contraction from absolute exactness
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Preadditive
open CochainComplex HomComplex

namespace BSD.SharedCat

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

namespace Palette

variable {B : Type*} {T : B → C} {X : CochainComplex C ℤ}

/-- An absolute exactness witness that respects colors on its backward map
(from the successor term). -/
def WeakAt (x : Palette T X) (n : ℤ) : Prop :=
  ∃ (s : X.X n ⟶ X.X (n-1)) (t : X.X (n+1) ⟶ X.X n),
    𝟙 _ = s ≫ X.d (n-1) n + X.d n (n+1) ≫ t ∧
    Color.Good (x.app (n+1)) (x.app n) t

variable {x : Palette T X} {n k : ℤ}

lemma WeakAt.absolute (h : x.WeakAt n) : AbsoluteExactAt X n := by
  obtain ⟨s,t,e,_⟩ := h
  exact .mk _ _ e

lemma contracts_iff (hx : x.Valid) :
    Contracts k x x (𝟙 _) ↔ ∀ n ≤ k, x.WeakAt n := by
  constructor
  · rintro ⟨h,t⟩ n hn
    exact ⟨h.h.v n (n-1) (by omega), h.h.v (n+1) n (by omega),
      by simpa using (h.comm n (n-1) (n+1) _ _ hn).symm, t ..⟩

  · intro h
    have lift (i j : ℤ) (e : i + -1 = j) :
        ∃ t : X.X i ⟶ X.X j, Color.Good (x.app i) (x.app j) t ∧
          (j ≤ k → ∃ s : X.X j ⟶ X.X (j-1),
            𝟙 _ = s ≫ X.d (j-1) j + X.d j i ≫ t) := by
      by_cases hj : j ≤ k
      · obtain rfl : i = j + 1 := by omega
        obtain ⟨s,t,eqn,ht⟩ := h j hj
        exact ⟨t,ht,fun _ => ⟨s,eqn⟩⟩
      · exact ⟨0, .zero, fun hk => (hj hk).elim⟩
    choose t ht ht' using lift
    let r (n) := 𝟙 _ - X.d n (n+1) ≫ t (n+1) n (by omega)
    have hr (n) : Color.Good (x.app n) (x.app n) (r n) :=
      Color.Good.id.sub ((hx ..).comp (ht ..))
    have dr (m n) : X.d m n ≫ r n = X.d m n := by simp [r, comp_sub]
    let H : Cochain X X (-1) := .mk (fun i j e => r i ≫ t i j e)
    have hg : x.Good x H := fun i _ _ => (hr i).comp (ht ..)
    refine PMor.Same.mk (homotopy_eqn_iff.mpr ?_) hg
    intro i j l p q d
    obtain rfl : j = i - 1 := by omega
    obtain rfl : l = i + 1 := by omega
    obtain ⟨s,he⟩ := ht' _ _ q d

    obtain ⟨s',he'⟩ := ht' _ _ p (by omega)
    have dtd : X.d (i-1) i ≫ t _ _ p ≫ X.d (i-1) i = X.d (i-1) i := by
      have := congrArg (· ≫ X.d (i-1) i) he'
      simpa [add_comp] using this.symm
    have rs : r i = s ≫ X.d (i-1) i := sub_eq_iff_eq_add.mpr he
    simp only [H, Cochain.mk_v, PMor.ofHom_f, HomologicalComplex.id_f,
      PMor.zero_f, sub_zero]
    rw [← Category.assoc (X.d i (i+1)), dr, rs, Category.assoc, Category.assoc, dtd]
    exact he.symm

lemma contracts_of_absolute (good : ∀ i j (f : X.X i ⟶ X.X j),
      Color.Good (x.app i) (x.app j) f)
    (h : ∀ n ≤ k, AbsoluteExactAt X n) :
    Contracts k x x (𝟙 _) := by
  rw [contracts_iff (fun _ _ => good ..)]
  intro n hn
  obtain ⟨_,s,t,e⟩ := h n hn
  exact ⟨s,t,e,good ..⟩

end Palette

lemma contracts_of_retract_absolute
    {B : Type*} {T : B → D} (F : C ⥤ D) [F.Additive]
    {X : CochainComplex C ℤ} {Y : CochainComplex D ℤ}
    {y : Palette T Y} (hy : y.Valid) {k : ℤ}
    (i : Y ⟶ (F.mapHomologicalComplex _).obj X)
    (p : (F.mapHomologicalComplex _).obj X ⟶ Y)
    (e : i ≫ p = 𝟙 _)
    (good : ∀ n (f : X.X (n+1) ⟶ X.X n),
      Color.Good (y.app (n+1)) (y.app n) (i.f _ ≫ F.map f ≫ p.f _))
    (h : ∀ n ≤ k, AbsoluteExactAt X n) :
    Contracts k y y (𝟙 _) := by
  rw [Palette.contracts_iff hy]
  intro n hn
  obtain ⟨_,s,t,he⟩ := h n hn
  refine ⟨i.f _ ≫ F.map s ≫ p.f _, _, ?_, good n t⟩
  have E := congrArg F.map he
  rw [F.map_id, F.map_add, F.map_comp, F.map_comp] at E
  have h₁ := p.comm (n-1) n
  have h₂ := i.comm n (n+1)
  have k' := congrArg (fun z => i.f n ≫ z ≫ p.f n) E
  erw [Category.id_comp, ← HomologicalComplex.comp_f, e, add_comp, comp_add, Category.assoc, Category.assoc (F.map (X.d n _))] at k'
  erw [Category.assoc, Category.assoc, h₁, ← Category.assoc (Y.d _ _), ← h₂, Category.assoc]
  exact k'


namespace Cell

variable {ι : Type*} [Preorder ι] [Finite ι] (c : Cell ι)
  [c.HasCochain C] [c.HasCochain D]
  {B : Type*} {T : B → D}
  (F : C ⥤ D) [F.Additive] (X : ι ⥤ C)

lemma contractible_of_absolute {k : ℤ} (x : Tint T (X ⋙ F))
    (good : ∀ i j (f : X.obj i ⟶ X.obj j),
      Color.Good (x.app i) (x.app j) (F.map f))
    (h : ∀ n ≤ k, AbsoluteExactAt (c.cochain X) n) :
    c.Contractible k x := by
  refine contracts_of_retract_absolute F (c.valid_palette x)
    (c.cochainIso F X).inv (c.cochainIso F X).hom (Iso.inv_hom_id _) ?_ h
  intro n f
  rw [good_iff_entry]
  intro i hi j _
  have e : c.ι _ _ i ≫ (c.cochainIso F X).inv.f (n+1) =
      F.map (c.ι _ (n+1) i) := by
    apply map_π_ext
    intro l hl
    erw [Category.assoc, cochainIso_inv_π, ← F.map_comp]
    by_cases r : i = l
    · subst l; erw [ι_π _ _ hi, ι_π _ _ hi, F.map_id]; rfl
    · erw [ι_π_ne _ _ _ r, ι_π_ne _ _ _ r, F.map_zero]
  erw [Category.assoc, Category.assoc, cochainIso_hom_π,
    ← Category.assoc, e, ← F.map_comp, ← F.map_comp]
  exact good ..

omit [Finite ι] [c.HasCochain D] in
lemma absolute_of_contractible {B' : Type*} {T' : B' → C} {x : Tint T' X} {k n : ℤ}
    (h : c.Contractible k x) (le : n ≤ k) :
    AbsoluteExactAt (c.cochain X) n :=
  ((Palette.contracts_iff (c.valid_palette x)).mp h n le).absolute

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
