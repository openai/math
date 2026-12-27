module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Coords

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide.Band

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {X Y Z : Band C} {U U' : C} {i j k l m n : ℤ}



namespace Hom

variable (f : X ⟶ Y) (c : X.Coords) (d : Y.Coords)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma int_low [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : Band C} (f : X ⟶ Y) (k : ℤ) : ∃ m : ℤ, f.Allows k m :=
  let ⟨_,a⟩ := f.low k
  ⟨_,a.mono le_rfl (Int.floor_le _)⟩

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma int_high [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : Band C} (f : X ⟶ Y) (n : ℤ) : ∃ l : ℤ, f.Allows l n :=
  let ⟨_,a⟩ := f.high n
  ⟨_,a.mono (Int.le_ceil _) le_rfl⟩

private def cl (ξ : core U ⟶ X.LA) : core U ⟶ Y.LA :=
  d.col ((c.col.symm ξ).map f)

private lemma cl_allows (a : f.Allows k m)
    {ξ : core U ⟶ X.LA} (h : ξ.Allows 0 k) : (cl f c d ξ).Allows 0 m :=
  d.col_allows.mpr ((c.col_symm_depth.mpr h).map a)

private lemma cl_proj (a : f.Allows k m) (b : f.Allows l n)
    {ξ : core U ⟶ X.LA} (h : ξ.Allows 0 k) :
    cl f c d ξ ≫ d.proj m n = ξ ≫ c.proj k l ≫ coreMap (f.app a b) := by
  have hx := c.col_symm_depth.mpr h
  rw [cl, d.col_proj (hx.map a), Local.map_app hx a b, ← coreMap_comp, c.col_symm_app h,
      Category.assoc]

/-- Matrix of a band map in Laurent coordinates. -/
@[no_expose] def laurent : X.LA ⟶ Y.LA :=
  fromCols (fun i => cl f c d (X.LA.ιCore i)) fun n =>
    let ⟨_,a⟩ := f.int_high n
    ⟨_,fun i h => cl_allows f c d a ((ιCore_allows i).mono le_rfl h)⟩

lemma Allows.laurent {f : X ⟶ Y} (a : f.Allows k m) :
    (f.laurent c d).Allows k m := by
  rw [allows_iff]
  intro i h
  rw [Hom.laurent,ιCore_fromCols]
  exact cl_allows f c d a ((ιCore_allows i).mono le_rfl h)

@[reassoc] lemma laurent_proj (a : f.Allows k m) (b : f.Allows l n) :
    X.LA.mask (X.LA.ge k) ≫ f.laurent c d ≫ d.proj m n =
    c.proj k l ≫ coreMap (f.app a b) := by
  conv => rhs; rw [← c.mask_proj_of_le (X.LA.ge k) (fun _ h _ => h),Category.assoc]
  apply ιCore_ext
  intro i
  by_cases h : X.LA.ge k i
  · rw [ιCore_mask_assoc _ _ h,ιCore_mask_assoc _ _ h, laurent, ιCore_fromCols_assoc]
    exact cl_proj f c d a b ((ιCore_allows i).mono le_rfl h)
  · rw [ιCore_mask_zero_assoc _ _ h,ιCore_mask_zero_assoc _ _ h]
    simp

@[reassoc] lemma col_laurent_proj (a : f.Allows k m) (b : f.Allows l n)
    {ξ : core U ⟶ X.LA} (h : ξ.Allows 0 k) :
    ξ ≫ f.laurent c d ≫ d.proj m n = ξ ≫ c.proj k l ≫ coreMap (f.app a b) := by
  rw [← laurent_proj, ← Category.assoc ξ (X.LA.mask _), (col_allows_iff _).mp h]

@[reassoc] lemma laurent_app (a : f.Allows k m) (b : f.Allows l n) :
    c.incl k l ≫ f.laurent c d ≫ d.proj m n = coreMap (f.app a b) := by
  rw [f.col_laurent_proj c d a b (c.incl_allows k l), c.incl_proj_assoc]

lemma laurent_allows : (f.laurent c d).Allows k n ↔ f.Allows k n := by
  refine ⟨fun h => ?_, Allows.laurent c d⟩
  obtain ⟨m,a⟩ := f.int_low k
  obtain ⟨l,b⟩ := f.int_high n
  rw [← f.app_eq_zero a b]
  apply coreMap_injective
  rw [← f.laurent_app c d,coreMap_zero,← Category.assoc]
  exact (d.proj_zero ((c.incl_allows k l).comp (a.laurent c d))).mpr ((c.incl_allows k l).comp h)

@[reassoc] lemma col_laurent (x : X.Local U) :
    c.col x ≫ f.laurent c d = d.col (x.map f) := by
  obtain ⟨k,hx⟩ := x.int_depth
  have h := c.col_allows.mpr hx
  obtain ⟨m,a⟩ := f.int_low k
  symm
  apply d.col_eq (hx.map a) (h.comp (a.laurent c d))
  intro n
  obtain ⟨l,b⟩ := f.int_high n
  rw [Category.assoc,f.col_laurent_proj c d a b h,c.col_proj_assoc hx,coreMap_comp,
      Local.map_app hx a b]

lemma col_symm_laurent (ξ : core U ⟶ X.LA) :
    d.col.symm (ξ ≫ f.laurent c d) = (c.col.symm ξ).map f :=
  d.col.injective (by rw [AddEquiv.apply_symm_apply, ← f.col_laurent c d, AddEquiv.apply_symm_apply])

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Coords.col_ext
    {D : DSeq C} {f g : X.LA ⟶ D}
    (h : ∀ {U : C} (x : X.Local U), c.col x ≫ f = c.col x ≫ g) : f = g :=
  ιCore_ext fun i => by
    rw [← c.col.apply_symm_apply (X.LA.ιCore i)]
    exact h _

@[simp] lemma laurent_id : laurent (𝟙 X) c c = 𝟙 _ :=
  c.col_ext (by simp [col_laurent])

@[reassoc (attr := simp)]
lemma laurent_comp (g : Y ⟶ Z) (e : Z.Coords) :
    f.laurent c d ≫ g.laurent d e = laurent (f ≫ g) c e :=
  c.col_ext (by simp [col_laurent_assoc,col_laurent,Local.map_map])

@[simp] lemma laurent_zero : laurent 0 c d = 0 :=
  c.col_ext (by simp [col_laurent])

lemma laurent_add (f g : X ⟶ Y) :
    laurent (f+g) c d = f.laurent c d + g.laurent c d :=
  c.col_ext (by simp [col_laurent,Preadditive.comp_add])

def laurentAddHom : (X ⟶ Y) →+ (X.LA ⟶ Y.LA) where
  toFun g := g.laurent c d
  map_zero' := laurent_zero ..
  map_add' := laurent_add c d

lemma laurent_neg : laurent (-f) c d = -(f.laurent c d) :=
  (laurentAddHom c d).map_neg _

lemma laurent_sub (f g : X ⟶ Y) :
    laurent (f-g) c d = f.laurent c d - g.laurent c d :=
  (laurentAddHom c d).map_sub _ _

lemma laurent_sum {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    laurent (∑ i ∈ s, f i) c d = ∑ i ∈ s, (f i).laurent c d :=
  map_sum (laurentAddHom c d) _ _

@[simp] lemma laurent_eq_zero : f.laurent c d = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  refine ext _ _ fun i j => ?_
  have a : f.Allows i j := by
    apply Allows.mono _ (Int.floor_le _) (Int.le_ceil _)
    rw [← f.laurent_allows c d,h]
    exact .zero ..
  refine ⟨_,_,a,a,.zero ..,.zero ..,?_⟩
  rw [app_zero,app_eq_zero]
  exact a

lemma laurent_injective : Function.Injective (fun f : X ⟶ Y => f.laurent c d) := by
  intro f g h
  rw [← sub_eq_zero, ← laurent_eq_zero _ c d, laurent_sub, sub_eq_zero]
  exact h

/-- Entry formula via any admissible integer rectangle containing the indices. -/
lemma laurent_apply (a : f.Allows k m) (b : f.Allows l n)
    (hi : k ≤ i) (hj : j < n) :
    f.laurent c d j i = c.proj k l () i ≫ f.app a b ≫ d.incl m n j () := by
  have e := f.laurent_proj_assoc c d a b (d.incl m n)
  have q := ent_congr e j i
  rw [mask_comp_apply _ _ _ _ hi, Coords.proj_incl,
      comp_core_apply, coreMap_comp_apply] at q
  rw [← q]
  rcases le_or_gt m j with r|r
  · rw [comp_mask_apply _ _ _ _ ⟨r,hj⟩]
  · rw [comp_mask_apply_zero _ _ _ _ (fun g => r.not_ge g.1)]
    exact (a.laurent c d).eq_zero hi r

lemma laurent_unit (a : f.Allows i j)
    (b : f.Allows (↑(i+1 : ℤ)) (↑(j+1 : ℤ))) :
    f.laurent c d j i = f.app a b := by
  apply coreMap_injective
  rw [← f.laurent_app c d, c.incl_unit, d.proj_unit, sandwich]

lemma Fits.laurent_drop {f : X ⟶ Y} (a : f.Fits 1) :
    (f.laurent c d).Drop 0 := by
  intro j i e
  have : X.LA.d i ≤ Y.LA.d j := by
    exact ((a.refl _).laurent c d) e le_rfl
  simpa using this

lemma laurent_bound {y : ℝ} (a : f.Allows i (y : ℝ)) (e : f.laurent c d j i ≠ 0) : y < j + (1:ℝ) := by
  have b := (a.mono le_rfl (Int.floor_le y)).laurent c d
  exact (Int.lt_floor_add_one _).trans_le (add_le_add_left (Int.cast_le.mpr (b e le_rfl)) _)

end Hom

namespace Coords

variable (c c' c'' : X.Coords)

/-- Change of coordinates. -/
def changeIso : X.LA ≅ X.LA where
  hom := Hom.laurent (𝟙 X) c c'
  inv := Hom.laurent (𝟙 X) c' c
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp] lemma changeIso_refl : changeIso c c = Iso.refl _ := by
  ext : 1
  exact Hom.laurent_id c

@[simp] lemma changeIso_trans : c.changeIso c' ≪≫ c'.changeIso c'' = c.changeIso c'' := by
  ext : 1
  simp [changeIso]

@[simp] lemma changeIso_symm : (c.changeIso c').symm = c'.changeIso c := rfl

lemma changeIso_drop : (c.changeIso c').hom.Drop 0 :=
  (Hom.Fits.id _).laurent_drop c c'

@[reassoc (attr := simp)] lemma col_changeIso (x : X.Local U) :
    c.col x ≫ (c.changeIso c').hom = c'.col x := by
  simp [changeIso, Hom.col_laurent]

@[reassoc (attr := simp)] lemma changeIso_laurent (f : X ⟶ Y) (d : Y.Coords) :
    (c.changeIso c').hom ≫ f.laurent c' d = f.laurent c d := by
  simp [changeIso]

@[reassoc (attr := simp)] lemma laurent_changeIso (f : Y ⟶ X) (d : Y.Coords) :
    f.laurent d c ≫ (c.changeIso c').hom = f.laurent d c' := by
  simp [changeIso]

end Coords
end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
