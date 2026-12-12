import OAI.CategoryTheory.BigradedDG.SquareZero.Extensions
import OAI.CategoryTheory.FilteredDG.TensorProduct

/-!
The homology of the tensor quotient on labeled cells splits into weights zero and one.
-/

/-! ## The tensor quotient, on labelled cells -/

namespace OAI.CategoryTheory.BigradedDG.SquareZero

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG _root_.CategoryTheory MonoidalCategory
open BigradedDG
universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

open FilteredDG
variable {c : GradingBounds}

section
variable {X Y Z : DG.DGCat}

/-- A functor's image of a named cell. -/
structure HomTransport (f : X ⟶ Y) (i j i' j') (a : X.homComplex i j ⟶ Y.homComplex i' j') :
    Prop where
  fst : f.obj i = i'
  snd : f.obj j = j'
  cell : homAt f fst snd = a

namespace HomTransport

variable {f : X ⟶ Y} {i j : X.Obj} {i' j' : Y.Obj} {a : X.homComplex i j ⟶ Y.homComplex i' j'}

lemma hit (f : X ⟶ Y) (h : f.obj i = i') (k : f.obj j = j') :
    HomTransport f i j i' j' (homAt f h k) := ⟨h, k, rfl⟩

lemma refl (f : X ⟶ Y) (i j) :
    HomTransport f i j (f.obj i) (f.obj j) (f.map i j) := ⟨rfl, rfl, rfl⟩

lemma same (t : HomTransport f i j i' j' a)
    {g : X ⟶ Y} {b} (u : HomTransport g i j i' j' b)
    (h : f = g) : a = b := by
  cases h
  exact t.cell.symm.trans u.cell

lemma one (X : DG.DGCat) (i j) : HomTransport (𝟙 X) i j i j (𝟙 _) := ⟨rfl, rfl, rfl⟩

lemma comp (t : HomTransport f i j i' j' a)
    {g : Y ⟶ Z} {i'' j'' b} (u : HomTransport g i' j' i'' j'' b) :
    HomTransport (f ≫ g) i j i'' j'' (a ≫ b) := by
  obtain ⟨rfl, rfl, rfl⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := u
  exact ⟨rfl, rfl, rfl⟩

lemma tensor (t : HomTransport f i j i' j' a)
    {X' Y' : DG.DGCat} {g : X' ⟶ Y'} {k l k' l' b} (u : HomTransport g k l k' l' b) :
    HomTransport (f ⊗ₘ g) (i, k) (j, l) (i', k') (j', l') (a ⊗ₘ b) := by
  obtain ⟨rfl, rfl, rfl⟩ := t
  obtain ⟨rfl, rfl, rfl⟩ := u
  exact ⟨rfl, rfl, rfl⟩

lemma right (t : HomTransport f i j i' j' a) (Z : DG.DGCat) (k l) :
    HomTransport (f ▷ Z) (i, k) (j, l) (i', k) (j', l) (a ▷ Z.homComplex k l) := by
  simpa using t.tensor (one Z k l)

lemma left (t : HomTransport f i j i' j' a) (Z : DG.DGCat) (k l) :
    HomTransport (Z ◁ f) (k, i) (l, j) (k, i') (l, j') (Z.homComplex k l ◁ a) := by
  simpa using (one Z k l).tensor t

/-- To identify functors, sufficient to identify cell maps at common labels. -/
lemma ext {g : X ⟶ Y}
    (e : ∀ i j, ∃ i' j' a, HomTransport f i j i' j' a ∧ HomTransport g i j i' j' a) :
    f = g := by
  have h : f.obj = g.obj := by
    funext i; obtain ⟨_, _, _, t, u⟩ := e i i; exact t.fst.trans u.fst.symm
  change OAI.CategoryTheory.DGCat.DGFunctor X Y at f g
  cases f; cases g; cases h
  congr
  funext i j
  obtain ⟨_, _, _, ⟨rfl, rfl, rfl⟩, u⟩ := e i j
  exact u.cell.symm

lemma pair (t : HomTransport f i j i' j' a) {k k' b c}
    (u : HomTransport f j k j' k' b) (v : HomTransport f i k i' k' c) (x y) :
    c ((X.comp i j k).e x y) = (Y.comp i' j' k').e (b x) (a y) := by
  obtain ⟨rfl, rfl, rfl⟩ := t
  obtain ⟨_, rfl, rfl⟩ := u
  obtain ⟨_, _, rfl⟩ := v
  exact f.map_comp x y

lemma iso {f : X ≅ Y} (t : HomTransport f.hom i j i' j' a) :
    IsIso a := by
  have k (s : X.Obj) (p : Y.Obj) (h : f.hom.obj s = p) : f.inv.obj p = s := by
    rw [← h]
    change (f.hom ≫ f.inv).obj s = s
    rw [f.hom_inv_id]; rfl
  have u := hit f.inv (k _ _ t.fst) (k _ _ t.snd)

  exact ⟨_, (t.comp u).same (one ..) f.hom_inv_id,
    (u.comp t).same (one ..) f.inv_hom_id⟩

end HomTransport
end

variable {X Y Z : FilteredCat c}

abbrev totalHom (X : FilteredCat c) (i j : X.Obj) : Cochain := X.underlying.homComplex i j

abbrev homFiltration (X : FilteredCat c) (i j) : WeightFiltration (totalHom X i j) :=
  X.filtration i j

def pack (X Y : FilteredCat c) (i j k l) :
    (totalHom X i j ⊗ totalHom Y k l) ⟶ totalHom (X ⊗ Y) (i, k) (j, l) :=
  (FilteredCat.tensorComparison X Y).map (i, k) (j, l)

lemma packHomTransport (X Y : FilteredCat c) (i j k l) :
    HomTransport (FilteredCat.tensorComparison X Y) (i, k) (j, l) (i, k) (j, l)
      (pack X Y i j k l) :=
  .refl _ _ _

lemma packPass (X Y : FilteredCat c) (i j k l) :
    PreservesFiltration ((homFiltration X i j).convolution (homFiltration Y k l))
      (homFiltration (X ⊗ Y) (i, k) (j, l)) (pack X Y i j k l) :=
  (FilteredCat.tensorTruncation X Y (i, k) (j, l)).filteredMap

lemma HomTransport.pass {f : X ⟶ Y} {i j i' j' a} (t : HomTransport f.underlying i j i' j' a) :
    PreservesFiltration (homFiltration X i j) (homFiltration Y i' j') a := by
  obtain ⟨rfl, rfl, rfl⟩ := t
  exact f.filteredMap i j

lemma packSurj (X Y : FilteredCat c) (i j k l) :
    Function.Surjective (pack X Y i j k l) :=
  (FilteredCat.tensorTruncation X Y (i, k) (j, l)).onto

lemma pack_natural {X' Y' : FilteredCat c} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {i j i' j' k l k' l' a b t}
    (hf : HomTransport f.underlying i j i' j' a)
    (hg : HomTransport g.underlying k l k' l' b)
    (h : HomTransport (f ⊗ₘ g).underlying (i, k) (j, l) (i', k') (j', l') t) :
    (a ⊗ₘ b) ≫ pack X' Y' i' j' k' l' = pack X Y i j k l ≫ t :=
  ((hf.tensor hg).comp (packHomTransport ..)).same
    ((packHomTransport X Y i j k l).comp h) (FilteredCat.tensorComparison_natural X Y f g)

section
open Functor

lemma pack_assoc {i j k l m n t}
    (h : HomTransport (α_ X Y Z).hom.underlying ((i, k), m) ((j, l), n) (i, (k, m)) (j, (l, n)) t) :
    (pack X Y i j k l ▷ totalHom Z m n) ≫ pack (X ⊗ Y) Z (i, k) (j, l) m n ≫ t =
    (α_ _ _ _).hom ≫ (totalHom X i j ◁ pack Y Z k l m n) ≫ pack X (Y ⊗ Z) i j (k, m) (l, n) :=
  (((packHomTransport X Y i j k l).right Z.underlying m n).comp
    ((packHomTransport (X ⊗ Y) Z (i, k) (j, l) m n).comp h)).same
    ((HomTransport.refl (α_ X.underlying Y.underlying Z.underlying).hom ((i, k), m)
          ((j, l), n)).comp
      (((packHomTransport Y Z k l m n).left X.underlying i j).comp
      (packHomTransport X (Y ⊗ Z) i j (k, m) (l, n))))
    (LaxMonoidal.associativity (FilteredCat.total c) _ _ _)

lemma pack_braid {i j k l t}
    (h : HomTransport (β_ X Y).hom.underlying (i, k) (j, l) (k, i) (l, j) t) :
    pack X Y i j k l ≫ t = (β_ _ _).hom ≫ pack Y X k l i j :=
  ((packHomTransport X Y i j k l).comp h).same
    ((HomTransport.refl (β_ X.underlying Y.underlying).hom (i, k) (j, l)).comp
        (packHomTransport Y X k l i j))
    (LaxBraided.braided (F := FilteredCat.total c) X Y)

lemma pack_unitor {i j e t}
    (h : HomTransport (λ_ X).inv.underlying i j (e, i) (e, j) t) :
    (λ_ (totalHom X i j)).inv ≫ pack (𝟙_ (FilteredCat c)) X e e i j = t := by
  cases e
  refine ((HomTransport.refl (λ_ X.underlying).inv i j).comp
    (packHomTransport (𝟙_ (FilteredCat c)) X _ _ i j)).same h ?_
  have k := LaxMonoidal.left_unitality_inv (FilteredCat.total c) X
  change (λ_ X.underlying).inv ≫ (𝟙 _) ▷ X.underlying ≫ FilteredCat.tensorComparison
    (𝟙_ (FilteredCat c)) X = _ at k
  rw [id_whiskerRight, Category.id_comp] at k
  exact k

lemma pack_right {X' : FilteredCat c} {f : X ⟶ X'} {i j i' j' a}
    (hf : HomTransport f.underlying i j i' j' a) {k l t}
    (h : HomTransport (f ▷ Y).underlying (i, k) (j, l) (i', k) (j', l) t) :
    pack X Y i j k l ≫ t = (a ▷ totalHom Y k l) ≫ pack X' Y i' j' k l :=
  ((packHomTransport X Y i j k l).comp h).same
    ((hf.right Y.underlying k l).comp (packHomTransport X' Y i' j' k l))
    (LaxMonoidal.μ_natural_left (FilteredCat.total c) f Y).symm

lemma pack_left {Y' : FilteredCat c} {g : Y ⟶ Y'} {k l k' l' b}
    (hg : HomTransport g.underlying k l k' l' b) {i j t}
    (h : HomTransport (X ◁ g).underlying (i, k) (j, l) (i, k') (j, l') t) :
    pack X Y i j k l ≫ t = (totalHom X i j ◁ b) ≫ pack X Y' i j k' l' :=
  ((packHomTransport X Y i j k l).comp h).same
    ((hg.left X.underlying i j).comp (packHomTransport X Y' i j k' l'))
    (LaxMonoidal.μ_natural_right (FilteredCat.total c) X g).symm

end

variable {V V' : Cochain} {u v w : Weight}

abbrev weightSpace (P : WeightFiltration V) (w : Weight) := (P.weight w).S

def includeWeight (P : WeightFiltration V) (w : Weight) : weightSpace P w ⟶ V :=
  (P.weight w).inclusion

def proj (P : WeightFiltration V) (w : Weight) : V ⟶ weightSpace P w :=
  DGCat.Subcomplexes.into _ (P.projector w) (P.component_mem w)

lemma includeWeight_proj (P : WeightFiltration V) (w : Weight) :
    includeWeight P w ≫ proj P w = 𝟙 _ :=
  DFunLike.ext _ _ fun x => Subtype.ext ((P).component_of x.2)

lemma proj_epi (P : WeightFiltration V) (w : Weight) : Epi (proj P w) :=
  (Chains.epi_iff _).mpr fun x =>
    ⟨includeWeight P w x, Chains.app_eq x (includeWeight_proj P w)⟩

lemma proj_zero (P : WeightFiltration V) {x} (hx : x ∈ P.weightSpace w) {v} (h : w ≠ v) :
    proj P v x = 0 :=
  Subtype.ext (P.component_complementWeight hx h)

lemma proj_pass {P : WeightFiltration V} {Q : WeightFiltration V'} {f : V ⟶ V'}
    (h : PreservesFiltration P Q f) (w) :
    proj P w ≫ h.weight w = f ≫ proj Q w :=
  DFunLike.ext _ _ fun x => Subtype.ext (h.component w x).symm

lemma includeWeight_pass {P : WeightFiltration V} {Q : WeightFiltration V'} {f : V ⟶ V'}
    (h : PreservesFiltration P Q f) (w) :
    h.weight w ≫ includeWeight Q w = includeWeight P w ≫ f :=
  DFunLike.ext _ _ fun _ => rfl

lemma weightSpace_tensor (P : WeightFiltration V) (Q : WeightFiltration V') (v w : Weight) (z) :
    (includeWeight P v ⊗ₘ includeWeight Q w) z ∈ (P.convolution Q).weightSpace (v + w) := by
  induction z using Tensor.induction with
  | _zero => rw [map_zero]; exact zero_mem _
  | _add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | _prod x y => exact P.product_mem_eigenspace Q x.2 y.2

lemma forgot_tensor (P : WeightFiltration V) (Q : WeightFiltration V') (v w : Weight)
    {u z} (hz : z ∈ (P.convolution Q).weightSpace u) (e : u ≠ v + w) :
    (proj P v ⊗ₘ proj Q w) z = 0 := by
  refine P.convolution_eigenspace_induction Q u (motive := fun z => (proj P v ⊗ₘ proj Q w) z = 0)
    (map_zero _) (fun _ _ a b => by rw [map_add, a, b, add_zero]) ?_ z hz
  intro v' w' eq x y hx hy
  change (product _ _).e (proj P v x) (proj Q w y) = 0
  by_cases h : v' = v
  · have h' : w' ≠ w := by rintro rfl; cases h; exact e eq.symm
    rw [proj_zero _ hy h', map_zero]
  · rw [proj_zero _ hx h, map_zero]; rfl

abbrev gradedHom (X : FilteredCat c) (i j) := weightSpace (homFiltration X i j)

variable (X Y) (i j : X.Obj) (k l : Y.Obj)

local notation "P" => homFiltration X i j
local notation "Q" => homFiltration Y k l
local notation "R" => homFiltration (X ⊗ Y) (i,k) (j,l)

lemma tensor_ext {W : Cochain} {f g : V ⊗ V' ⟶ W}
    (e : ∀ x y, f ((product V V').e x y) = g ((product V V').e x y)) : f = g := by
  apply DFunLike.ext
  intro z
  induction z using Tensor.induction with
  | _zero => simp
  | _add _ _ a b => rw [map_add,map_add,a,b]
  | _prod x y => exact e x y

lemma tensor_apply {W W' : Cochain} (f : V ⟶ W) (g : V' ⟶ W') (x y) :
    (f ⊗ₘ g) ((product V V').e x y) = (product W W').e (f x) (g y) := rfl

lemma tensor_zero_left {W W' : Cochain} (g : V' ⟶ W') :
    ((0 : V ⟶ W) ⊗ₘ g) = 0 := by
  apply tensor_ext; intros; rw [tensor_apply, Chains.zero_apply, map_zero]; rfl

lemma tensor_add_left {W W' : Cochain} (f g : V ⟶ W) (h : V' ⟶ W') :
    ((f+g) ⊗ₘ h) = (f ⊗ₘ h) + (g ⊗ₘ h) := by
  apply tensor_ext; intros; rw [tensor_apply, Chains.add_apply, map_add]; rfl

lemma tensor_add_right {W W' : Cochain} (f : V ⟶ W) (g h : V' ⟶ W') :
    (f ⊗ₘ (g+h)) = (f ⊗ₘ g) + (f ⊗ₘ h) := by
  apply tensor_ext; intros; rw [tensor_apply, Chains.add_apply, map_add]; rfl

lemma orthogonal (S : WeightFiltration V) (h : u ≠ v) :
    includeWeight S u ≫ proj S v = 0 :=
  DFunLike.ext _ _ fun x => proj_zero S x.2 h

def projectTensor (v w : Weight) :
    totalHom (X ⊗ Y) (i, k) (j, l) ⟶ gradedHom X i j v ⊗ gradedHom Y k l w :=
  (FilteredCat.tensorTruncation X Y (i, k) (j, l)).sectionMap ≫ (proj P v ⊗ₘ proj Q w)

lemma projectTensor_forgot {u z} (hz : z ∈ (R).weightSpace u) (e : u ≠ v + w) :
    projectTensor X Y i j k l v w z = 0 :=
  forgot_tensor P Q v w ((FilteredCat.tensorTruncation X Y (i, k) (j,
          l)).preservesWeights.eigenspace hz) e

lemma projectTensor_pack (h : v + w ∈ c.weights) :
    pack X Y i j k l ≫ projectTensor X Y i j k l v w = (proj P v ⊗ₘ proj Q w) := by
  apply DFunLike.ext
  intro z
  induction z using ((P).convolution Q).induction with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b]
  | weight u z hz =>
    by_cases e : u = v+w
    · cases e
      exact congrArg (proj P v ⊗ₘ proj Q w) ((FilteredCat.tensorTruncation X Y (i, k)
            (j, l)).leftInvOnWeights h hz)
    rw [forgot_tensor _ _ v w hz e]
    exact projectTensor_forgot X Y i j k l ((packPass X Y i j k l).eigenspace hz) e

def includeTensor (e : v + w = u) :
    gradedHom X i j v ⊗ gradedHom Y k l w ⟶ gradedHom (X ⊗ Y) (i, k) (j, l) u :=
  DGCat.Subcomplexes.into _
    ((includeWeight P v ⊗ₘ includeWeight Q w) ≫ pack X Y i j k l)
    (fun z => e ▸ (packPass X Y i j k l).eigenspace (weightSpace_tensor P Q v w z))

lemma includeTensor_includeWeight (e : v + w = u) :
    includeTensor X Y i j k l e ≫ includeWeight R u =
    (includeWeight P v ⊗ₘ includeWeight Q w) ≫ pack X Y i j k l :=
  DFunLike.ext _ _ fun _ => rfl

def gradedProjection (u v w : Weight) :
    gradedHom (X ⊗ Y) (i, k) (j, l) u ⟶ gradedHom X i j v ⊗ gradedHom Y k l w :=
  includeWeight R u ≫ projectTensor X Y i j k l v w

lemma gradedProjection_proj (e : v + w = u) :
    proj R u ≫ gradedProjection X Y i j k l u v w = projectTensor X Y i j k l v w := by
  apply DFunLike.ext
  intro z
  induction z using (R).induction with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b]
  | weight u' z hz =>
    by_cases h : u' = u
    · cases h
      exact congrArg (projectTensor X Y i j k l v w) ((R).component_of hz)
    rw [app_comp, proj_zero _ hz h, map_zero, projectTensor_forgot _ _ _ _ _ _ hz (e.symm ▸ h)]

lemma includeTensor_gradedProjection (e : v + w = u) (h : u ∈ c.weights) :
    includeTensor X Y i j k l e ≫ gradedProjection X Y i j k l u v w = 𝟙 _ := by
  rw [gradedProjection, ← Category.assoc, includeTensor_includeWeight, Category.assoc,
    projectTensor_pack _ _ _ _ _ _ (e.symm ▸ h),
    tensorHom_comp_tensorHom, includeWeight_proj, includeWeight_proj]
  simp

lemma includeTensor_other (e : v + w = u) {v' w' : Weight} (h : v' + w' ∈ c.weights) (ne : v ≠ v') :
    includeTensor X Y i j k l e ≫ gradedProjection X Y i j k l u v' w' = 0 := by
  rw [gradedProjection, ← Category.assoc, includeTensor_includeWeight, Category.assoc,
    projectTensor_pack _ _ _ _ _ _ h,
    tensorHom_comp_tensorHom, orthogonal _ ne, tensor_zero_left]

lemma includeTensor_segalCondition
    {f g : gradedHom (X ⊗ Y) (i, k) (j, l) u ⟶ V}
    (h : ∀ v w (e : v+w = u), includeTensor X Y i j k l e ≫ f = includeTensor X Y i j k l e ≫ g) :
    f = g := by
  let := proj_epi R u
  let := (Chains.epi_iff _).mpr (packSurj X Y i j k l)
  rw [← cancel_epi (proj R u), ← cancel_epi (pack X Y i j k l)]
  apply DFunLike.ext
  intro z
  induction z using (P).convolution_weight_induction Q with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b]
  | pair v w x y hx hy =>
    rw [app_comp, app_comp, app_comp, app_comp]
    have hw := (packPass X Y i j k l).eigenspace ((P).product_mem_eigenspace Q hx hy)
    by_cases e : v+w = u
    · have hz : proj R u (pack X Y i j k l ((product (totalHom X i j) (totalHom Y k l)).e x y)) =
          includeTensor X Y i j k l e ((product (weightSpace P v) (weightSpace Q w)).e ⟨x, hx⟩ ⟨y, hy⟩) :=
        Subtype.ext ((R).component_of (e ▸ hw))
      erw [hz]; rw [← app_comp, h v w e]; rfl
    · erw [proj_zero _ hw e]
      simp

lemma gradedProjection_zero :
    gradedProjection X Y i j k l 0 0 0 ≫ includeTensor X Y i j k l (zero_add _) = 𝟙 _ := by
  apply includeTensor_segalCondition
  rintro ⟨a, b⟩ ⟨d, f⟩ e
  change (a+d, b+f) = (0, 0) at e
  simp only [Prod.mk.injEq, Nat.add_eq_zero_iff] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
  rw [Category.comp_id, ← Category.assoc]
  erw [includeTensor_gradedProjection]
  · exact Category.id_comp _
  exact c.zero_mem

/-- No motion of base across positive second weights. -/
def Concentrated (S : WeightFiltration V) : Prop :=
  ∀ (w : Weight), w.1 = 0 → w ≠ 0 → S.weightSpace w = ⊥

lemma leadingTerm_choice {v w : Weight} (one : (v+w).1 = 1) :
    v.1 = 0 ∨ w.1 = 0 := by
  change v.1 + w.1 = 1 at one
  omega

lemma gradedProjection_one (one : u.1 = 1) (hu : u ∈ c.weights)
    (hx : Concentrated P) (hy : Concentrated Q) :
    (gradedProjection X Y i j k l u u 0 ≫ includeTensor X Y i j k l (add_zero _)) +
    (gradedProjection X Y i j k l u 0 u ≫ includeTensor X Y i j k l (zero_add _)) = 𝟙 _ := by
  have ne : u ≠ 0 := fun h => by cases h; contradiction
  apply includeTensor_segalCondition
  intro v w e
  rw [Category.comp_id]
  by_cases hv : v = 0
  · subst v
    obtain rfl : w = u := (zero_add w).symm.trans e
    rw [Preadditive.comp_add, ← Category.assoc,
      includeTensor_other _ _ _ _ _ _ e (w' := 0) (by simpa using hu) ne.symm,
      Limits.zero_comp, zero_add, ← Category.assoc,
      includeTensor_gradedProjection _ _ _ _ _ _ e hu, Category.id_comp]
  by_cases hw : w = 0
  · subst w
    obtain rfl : v = u := (add_zero v).symm.trans e
    rw [Preadditive.comp_add, ← Category.assoc,
      includeTensor_gradedProjection _ _ _ _ _ _ e hu, Category.id_comp,
      ← Category.assoc, includeTensor_other _ _ _ _ _ _ e (w' := v) (by simpa using hu) ne,
      Limits.zero_comp, add_zero]
  apply tensor_ext
  intro x y
  have hz : (product (gradedHom X i j v) (gradedHom Y k l w)).e x y = 0 := by
    rcases leadingTerm_choice (v := v) (w := w) (e.symm ▸ one) with h|h
    · have t : x.val ∈ (P).weightSpace v := x.property
      rw [hx v h hv] at t
      rw [show x = 0 from Subtype.ext t, map_zero]; rfl
    · have t : y.val ∈ (Q).weightSpace w := y.property
      rw [hy w h hw] at t
      rw [show y = 0 from Subtype.ext t, map_zero]
  rw [hz, map_zero, map_zero]

lemma iso_zero : IsIso (gradedProjection X Y i j k l 0 0 0) :=
  ⟨_, gradedProjection_zero X Y i j k l, includeTensor_gradedProjection X Y i j k l
      (zero_add _) c.zero_mem⟩

lemma homologyProduct_one (one : u.1 = 1) (hu : u ∈ c.weights)
    (hx : Concentrated P) (hy : Concentrated Q) :
    HomologyProduct (gradedProjection X Y i j k l u u 0) (gradedProjection X Y i j k l u 0 u) := by
  have ne : u ≠ 0 := fun h => by cases h; contradiction
  apply HomologyProduct.ofInverse _ _ _ _ (gradedProjection_one _ _ _ _ _ _ one hu hx hy)
  · apply includeTensor_gradedProjection; exact hu
  · apply includeTensor_gradedProjection; exact hu
  · apply includeTensor_other
    · simpa using hu
    exact ne.symm
  · apply includeTensor_other
    · simpa using hu
    exact ne

end

end OAI.CategoryTheory.BigradedDG.SquareZero
