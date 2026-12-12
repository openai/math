import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
The lifting test against Kan complexes passes to diagonals under suitable latching conditions.
-/

namespace OAI.AlgebraicTopology.SimplicialSet.Lifting

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialObject Opposite Limits HomotopicalAlgebra
noncomputable section
universe u

open MorphismProperty SSet.modelCategoryQuillen
open scoped Simplicial
variable {A B C X Y Z : SSet.{u}}

abbrev MonoRLP {X Y : SSet.{u}} (f : X ⟶ Y) := (monomorphisms _).rlp f

lemma exists_lift (p : X ⟶ Y) (h : MonoRLP p) (i : A ⟶ B) [Mono i]
    {f g} (sq : CommSq f i p g) : ∃ l, i ≫ l = f ∧ l ≫ p = g := by
 have := h i inferInstance
 exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

abbrev Interval : SSet.{u} := Δ[1]

abbrev vertexHorn (j : Fin 2) : (Interval.{u}).Subcomplex := horn _ j

abbrev sourceVertex := vertexHorn.{u} 0

abbrev targetVertex := vertexHorn.{u} 1

abbrev endpoints : (Interval.{u}).Subcomplex := sourceVertex ⊔ targetVertex

lemma disjoint_vertices (m : SimplexCategoryᵒᵖ) (x : Interval.{u}.obj m) :
    ¬ (x ∈ sourceVertex.obj m ∧ x ∈ targetVertex.obj m) := by
  intro ⟨hx, hy⟩
  obtain ⟨n⟩ := m
  obtain ⟨n⟩ := n
  obtain ⟨j, hj, w⟩ := mem_horn_iff_notMem_range x _ |>.mp hx
  obtain ⟨k, hk, z⟩ := mem_horn_iff_notMem_range x _ |>.mp hy
  let y : Fin 2 := x (0 : Fin (n+1))
  change j ≠ (0 : Fin 2) at hj
  change k ≠ (1 : Fin 2) at hk
  have e : ∀ i j k : Fin 2, j ≠ 0 → k ≠ 1 → i ≠ k → i ≠ j → False := by decide
  exact e y j k hj hk (by intro v; exact z ⟨0, v⟩) (by intro v; exact w ⟨0, v⟩)

lemma mem_endpoints {m : SimplexCategoryᵒᵖ} (t : endpoints.{u}.obj m) :
    ((t : Interval.obj m) ∈ sourceVertex.obj m) ∨ ((t : Interval.obj m) ∈ targetVertex.obj m) :=
      t.property

@[simp] lemma comp_apply {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) {n} (x : A.obj n) :
    (f ≫ g).app n x = g.app n (f.app n x) := rfl

lemma naturality_apply {A X : SSet.{u}} (f : A ⟶ X) {m m'} (θ : m ⟶ m') (z : A.obj m) :
    f.app m' (A.map θ z) = X.map θ (f.app _ z) := ConcreteCategory.congr_hom (f.naturality θ) z

open Classical in
def endpointMap (a b : A ⟶ X) : A ⊗ (endpoints : SSet) ⟶ X where
  app n := ↾fun ⟨x, t⟩ => if (t : Interval.obj n) ∈ sourceVertex.obj n then a.app n x else b.app n x
  naturality := by
    intro m m' θ
    apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
    change (if (Interval.map θ t.val) ∈ sourceVertex.obj m' then _ else _) =
      X.map θ (if (t : Interval.obj m) ∈ sourceVertex.obj m then _ else _)
    rcases mem_endpoints t with h|h
    · rw [ite_eq_left (show Interval.map θ t.val ∈ sourceVertex.obj m' from sourceVertex.map θ h),
          ite_eq_left h]
      exact naturality_apply ..
    rw [ite_eq_right (fun e => disjoint_vertices m' _ ⟨e, targetVertex.map θ h⟩),
        ite_eq_right (fun e => disjoint_vertices m _ ⟨e, h⟩)]
    exact naturality_apply ..

section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
@[simp] lemma endpointMap_apply {m} (a b : A ⟶ X) (x : A.obj m) (t : endpoints.obj m) :
    (endpointMap a b).app m (⟨x, t⟩ : (A ⊗ (endpoints : SSet)).obj m) =
      if (t : Interval.obj m) ∈ sourceVertex.obj m then a.app m x else b.app m x := rfl

lemma endpointMap_comp {Y : SSet.{u}} (f : X ⟶ Y) (a b : A ⟶ X) :
    endpointMap a b ≫ f = endpointMap (a ≫ f) (b ≫ f) := by
  ext1 m; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
  repeat rw [comp_apply]
  rw [endpointMap_apply, endpointMap_apply]
  split <;> rfl

lemma whisker_endpointMap {B : SSet.{u}} (f : A ⟶ B) (a b : B ⟶ X) :
    f ▷ (endpoints : SSet) ≫ endpointMap a b = endpointMap (f ≫ a) (f ≫ b) := by
  ext1 m; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
  rw [comp_apply]
  change (endpointMap a b).app _ (_, t) = _
  rw [endpointMap_apply, endpointMap_apply]
  split <;> rfl

lemma endpointMap_self (a : A ⟶ X) : endpointMap a a = fst _ _ ≫ a := by
  ext1 m; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩; rw [endpointMap_apply]; split <;> rfl

/-- Extend a homotopy relative to the included subobject. -/
lemma lift_relative_cylinder {U : SSet.{u}} {S : U.Subcomplex} (f : (S : SSet) ⊗ Interval ⟶ X)
    (g : U ⊗ (endpoints : SSet) ⟶ X) (w : S.ι ▷ (endpoints : SSet) ≫ g =
        ((S : SSet) ◁ endpoints.ι) ≫ f)
    {p : X ⟶ Y} (h : MonoRLP p)
    (β : U ⊗ Interval ⟶ Y)
    (eqg : g ≫ p = U ◁ endpoints.ι ≫ β)
    (eqf : f ≫ p = S.ι ▷ Interval ≫ β) :
    ∃ a, U ◁ endpoints.ι ≫ a = g ∧ S.ι ▷ Interval ≫ a = f ∧ a ≫ p = β := by
  let Q := Subcomplex.unionProd.isPushout S endpoints
  let v := Q.desc g f w
  have sq : CommSq v (S.unionProd endpoints).ι p β := by
    constructor
    apply Q.hom_ext
    · simp only [← Category.assoc, v, Q.inl_desc g f w, eqg, Subcomplex.unionProd.ι₁_ι]
    simp only [← Category.assoc, v, Q.inr_desc g f w, eqf, Subcomplex.unionProd.ι₂_ι]
  obtain ⟨l, hl, hl'⟩ := exists_lift _ h _ sq
  refine ⟨l, ?_, ?_, hl'⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hl]
    exact Q.inl_desc g f w
  rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hl]
  exact Q.inr_desc g f w

lemma lift_relative_endpoint {U : SSet.{u}} {S : U.Subcomplex} (j : Fin 2)
    (f : (S : SSet) ⊗ Interval ⟶ X)
    (g : U ⊗ (vertexHorn j : SSet) ⟶ X) (w : S.ι ▷ (vertexHorn j : SSet) ≫ g =
        ((S : SSet) ◁ (vertexHorn j).ι) ≫ f)
    {p : X ⟶ Y} [Fibration p]
    (β : U ⊗ Interval ⟶ Y)
    (eqg : g ≫ p = U ◁ (vertexHorn j).ι ≫ β)
    (eqf : f ≫ p = S.ι ▷ Interval ≫ β) :
    ∃ a, U ◁ (vertexHorn j).ι ≫ a = g ∧ S.ι ▷ Interval ≫ a = f ∧ a ≫ p = β := by
  let Q := Subcomplex.unionProd.isPushout S (vertexHorn j)
  let v := Q.desc g f w
  have sq : CommSq v (S.unionProd (vertexHorn j)).ι p β := by
    constructor
    apply Q.hom_ext
    · simp only [← Category.assoc, v, Q.inl_desc g f w, eqg, Subcomplex.unionProd.ι₁_ι]
    simp only [← Category.assoc, v, Q.inr_desc g f w, eqf, Subcomplex.unionProd.ι₂_ι]
  have := anodyneExtensions_unionProd_ι S (vertexHorn j) (anodyneExtensions.horn_ι j)
  have := this p ((HomotopicalAlgebra.fibration_iff p).mp inferInstance)
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, sq.fac_left]
    exact Q.inl_desc g f w
  rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, sq.fac_left]
  exact Q.inr_desc g f w

def vertexSimplex (j : Fin 2) : (vertexHorn.{u} j : SSet).obj (op ⦋0⦌) :=
    SSet.yonedaEquiv (horn.ι j j.rev (by revert j; decide))

def endpoint (X : SSet.{u}) (j : Fin 2) : X ⟶ X ⊗ Interval :=
    CartesianMonoidalCategory.lift (𝟙 X) (SSet.const (vertexSimplex j) ≫ (vertexHorn j).ι)

lemma endpointMap_source (a b : A ⟶ B) :
    A ◁ (Subcomplex.homOfLE (show sourceVertex ≤ endpoints from le_sup_left)) ≫ endpointMap a b =
      fst _ _ ≫ a := by
 ext1 m; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
 change (if ((t : Interval.obj m) ∈ sourceVertex.obj m) then a.app m x else b.app m x) = _
 rw [ite_eq_left (show (t : Interval.obj m) ∈ sourceVertex.obj m from t.2)]
 rfl

lemma endpointMap_target (a b : A ⟶ B) :
    A ◁ (Subcomplex.homOfLE (show targetVertex ≤ endpoints from le_sup_right)) ≫ endpointMap a b =
      fst _ _ ≫ b := by
 ext1 m; apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
 change (if ((t : Interval.obj m) ∈ sourceVertex.obj m) then a.app m x else b.app m x) = _
 rw [ite_eq_right (fun h => disjoint_vertices m _ ⟨h, t.2⟩)]
 rfl

lemma endpoint_natural (f : X ⟶ Y) (j : Fin 2) :
    f ≫ endpoint Y j = endpoint X j ≫ f ▷ Interval := rfl

lemma endpoint_factors {U : SSet.{u}} (j : Fin 2) :
    endpoint U j = (CartesianMonoidalCategory.lift (𝟙 U) (SSet.const (vertexSimplex j))) ≫
      U ◁ (vertexHorn j).ι := rfl

lemma monoRLP_cancel (f : X ⟶ Y) (g : Y ⟶ Z) [Fibration f] (hfg : MonoRLP (f ≫ g))
    (hg : MonoRLP g) :
    MonoRLP f := by
 unfold MonoRLP; rw [rlp_monomorphisms]
 rintro A' B' i ⟨n⟩
 constructor
 intro f₁ f₂ sq
 obtain ⟨ψ, hψ, h⟩ := exists_lift (f ≫ g) hfg (boundary n).ι (f := f₁) (g := f₂ ≫ g)
    ⟨by rw [←Category.assoc, sq.w, Category.assoc]⟩
 have u : ∂Δ[n].ι ≫ ψ ≫ f = f₁ ≫ f := by rw [←Category.assoc,hψ]
 let φ := endpointMap (ψ ≫ f) f₂
 obtain ⟨β, e, r, m⟩ := lift_relative_cylinder (S := boundary n) (fst _ _ ≫ f₁ ≫ f) φ
    (by dsimp only [φ]; rw [whisker_endpointMap, ← sq.w, u, endpointMap_self]; rfl) hg (fst _ _ ≫ f₂ ≫ g)
    (by dsimp only [φ]; rw [endpointMap_comp, Category.assoc, h, endpointMap_self]; rfl)
    (by rw [show ((fst _ _ ≫ f₁ ≫ f) ≫ g) = fst _ _ ≫ f₁ ≫ f ≫ g from by simp];
        rw [← Category.assoc f₁, sq.w]; rfl)
 have es : Δ[n] ◁ sourceVertex.ι ≫ β = fst _ _ ≫ ψ ≫ f := by
    calc _ = Δ[n] ◁ Subcomplex.homOfLE (show sourceVertex ≤ endpoints from le_sup_left) ≫ φ := by rw [←e]; rfl
         _ = _ := endpointMap_source (ψ ≫ f) f₂
 obtain ⟨L, L₁, L₂, L₃⟩ :=
   lift_relative_endpoint (p := f) (S := boundary n) 0 (fst _ _ ≫ f₁) (fst _ _ ≫ ψ)
    (by
      rw [← hψ]
      rfl) β
    (by rw [es]; simp)
    (by rw [r]; simp)
 refine CommSq.HasLift.mk' ⟨endpoint (Δ[n]) 1 ≫ L, ?_, ?_⟩
 · rw [← Category.assoc, endpoint_natural, Category.assoc, L₂]; rfl
 rw [Category.assoc, L₃, endpoint_factors, Category.assoc]
 have es' : Δ[n] ◁ targetVertex.ι ≫ β = fst _ _ ≫ f₂ := by
    calc _ = Δ[n] ◁ Subcomplex.homOfLE (show targetVertex ≤ endpoints from le_sup_right) ≫ φ := by rw [←e]; rfl
         _ = _ := endpointMap_target (ψ ≫ f) f₂
 change _ ≫ Δ[n] ◁ targetVertex.ι ≫ β = _; rw [es']; rfl

end
open MonoidalClosed

inductive KanRestriction : ∀ {X Y : SSet.{u}}, (X ⟶ Y) → Prop
  | boundary (n : ℕ) (Z : SSet.{u}) (h : KanComplex Z) : KanRestriction ((MonoidalClosed.pre (boundary n).ι).app Z)

abbrev kanRestrictions : MorphismProperty SSet.{u} := fun _ _ => KanRestriction

abbrev KanLLP : MorphismProperty SSet.{u} := kanRestrictions.llp

open MonoidalCategory.Arrow.PushoutProduct in
lemma lifting_pre_iff {i : A ⟶ B} {j : X ⟶ Y} (Z : SSet.{u}) :
    HasLiftingProperty i ((MonoidalClosed.pre j).app Z) ↔
    HasLiftingProperty j ((MonoidalClosed.pre i).app Z) := by
  rw [← hasLiftingProperty_mk_isTerminal_iff (X := Z) terminalIsTerminal,
    ← hasLiftingProperty_mk_isTerminal_iff (X := Z) terminalIsTerminal]
  exact HasLiftingProperty.iff_of_arrow_iso_left (show Arrow.mk _ ≅ Arrow.mk _ from (braiding _ _))
    _

lemma kanLLP_iff {i : A ⟶ B} :
    KanLLP i ↔ ∀ Z : SSet.{u}, (KanComplex Z) → MonoRLP ((MonoidalClosed.pre i).app Z) := by
 constructor
 · intro h Z hz
   unfold MonoRLP
   rw [rlp_monomorphisms]
   rintro _ _ _ ⟨n⟩
   exact (lifting_pre_iff Z).mp (h ((MonoidalClosed.pre (boundary n).ι).app Z)
       (KanRestriction.boundary n Z hz))
 intro h U V q hq
 obtain ⟨n, Z, hZ⟩ := hq
 rw [lifting_pre_iff]
 exact h Z hZ (boundary n).ι inferInstance

open MonoidalClosed

lemma kanLLP_cancel (f : A ⟶ B) (g : B ⟶ C) [Mono g] (hf : KanLLP f) (hfg : KanLLP (f ≫ g)) :
    KanLLP g := by
 apply kanLLP_iff.mpr
 intro Z hz
 have := hz
 apply monoRLP_cancel ((MonoidalClosed.pre g).app Z) ((MonoidalClosed.pre f).app Z) _
   ((kanLLP_iff.mp hf) Z hz)
 convert (kanLLP_iff.mp hfg Z hz) using 1
 rw [MonoidalClosed.pre_map]
 rfl

end

end OAI.AlgebraicTopology.SimplicialSet.Lifting

namespace OAI.AlgebraicTopology.SimplicialSet.Lifting

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialObject Opposite Limits HomotopicalAlgebra MonoidalClosed
noncomputable section
universe u

open MorphismProperty SSet.modelCategoryQuillen
open scoped Simplicial
variable {A B C X Y Z : SSet.{u}}
set_option backward.isDefEq.respectTransparency false
lemma curry_natural (f : A ⟶ B) (Z T : SSet.{u}) :
    (MonoidalClosed.pre (Z ◁ f)).app T ≫ ihomCurry Z A T = ihomCurry Z B T ≫
      (MonoidalClosed.pre f).app ((ihom Z).obj T) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_pre_app _ _ f]
  simp only [uncurry_natural_left, uncurry_uncurry_ihomCurry]
  erw [associator_inv_naturality_right_assoc]

lemma kanLLP_whiskerLeft {f : X ⟶ Y} (h : KanLLP f) (T : SSet.{u}) : KanLLP (T ◁ f) := by
 apply kanLLP_iff.mpr; intro Z hz
 unfold MonoRLP
 refine ((monomorphisms _).rlp.arrow_mk_iso_iff (g := (MonoidalClosed.pre f).app ((ihom T).obj Z))
     (Arrow.isoMk (ihomCurryIso T Y Z) (ihomCurryIso T X Z) ?_)).mpr ?_
 · exact (curry_natural f T Z).symm
 exact kanLLP_iff.mp h ((ihom T).obj Z) inferInstance

lemma kanLLP_whiskerRight {f : X ⟶ Y} (h : KanLLP f) (T : SSet.{u}) : KanLLP (f ▷ T) := by
 refine (KanLLP.arrow_mk_iso_iff (Arrow.isoMk (β_ X T) (β_ Y T))).mpr (kanLLP_whiskerLeft h T)

lemma kanLLP_unionProd {U : X.Subcomplex} (V : Y.Subcomplex) (h : KanLLP U.ι) :
    KanLLP (U.unionProd V).ι := by
 refine kanLLP_cancel (Subcomplex.unionProd.ι₂ U V) _ ?_ ?_
 · apply KanLLP.of_isPushout (Subcomplex.unionProd.isPushout U V).flip
   exact kanLLP_whiskerRight h _
 rw [Subcomplex.unionProd.ι₂_ι]
 exact kanLLP_whiskerRight h _

end

end OAI.AlgebraicTopology.SimplicialSet.Lifting

namespace OAI.AlgebraicTopology.SimplicialSet.Lifting

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  Opposite Limits HomotopicalAlgebra
noncomputable section
universe u

open MorphismProperty SSet.modelCategoryQuillen
open scoped Simplicial
variable {A B C X Y Z : SSet.{u}}

variable {X : SimplicialObject SSet.{u}} (c : (Functor.const _).obj A ⟶ X)

private def degeneracyImage (n : ℕ) (j : Fin (n+1)) := Subcomplex.range (X.σ j)

/-- Union of the image of the comparison map with the vertical degeneracies. -/
def latchingObject (X : SimplicialObject SSet.{u}) (n : ℕ) : (X.obj (op ⦋n+1⦌)).Subcomplex :=
    ⨆ j : Fin (n+1), degeneracyImage n j

lemma mem_latching_iff_exists {m} {i} (y : (X.obj (op ⦋m+1⦌)).obj i) :
    y ∈ (latchingObject X m).obj i ↔ ∃ (j : Fin (m+1)) (x : (X.obj (op ⦋m⦌)).obj i),
      (X.σ j).app i x = y := by
 simp only [latchingObject, Subfunctor.iSup_obj, Set.mem_iUnion, degeneracyImage]
 rfl

end

end OAI.AlgebraicTopology.SimplicialSet.Lifting

namespace OAI.AlgebraicTopology.SimplicialSet.Lifting

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialObject Opposite Limits HomotopicalAlgebra MonoidalClosed SimplexCategory
noncomputable section
universe u

open MorphismProperty SSet.modelCategoryQuillen
open scoped Simplicial
variable {A B X Y Z : SSet.{u}}

variable (X : SimplicialObject SSet.{u})

def column (m : SimplexCategoryᵒᵖ) : SSet := X ⋙ ((evaluation _ _).obj m)

def diagonal : SSet.{u} where
  obj m := (X.obj m).obj m
  map {m m'} θ := ((X.obj m).map θ) ≫ ((X.map θ).app m')
  map_id m := by simp
  map_comp {m m' m''} f g := by
    rw [Functor.map_comp, Functor.map_comp, NatTrans.comp_app]
    simp only [Category.assoc]
    rw [← NatTrans.naturality_assoc]

def simplexMap (m : SimplexCategory) : X.obj (op m) ⊗ stdSimplex.obj m ⟶ diagonal X where
  app n := ↾fun x => ((X.map (stdSimplex.objEquiv x.2).op).app n) x.1
  naturality {n n'} θ := by
    apply ConcreteCategory.ext_apply; rintro ⟨x, t⟩
    have can :
        stdSimplex.objEquiv ((stdSimplex.obj m).map θ t) = θ.unop ≫ stdSimplex.objEquiv t := rfl
    let f := stdSimplex.objEquiv t
    change (X.map _).app n' ((X.obj _).map θ x) = (diagonal X).map θ (((X.map f.op).app n) x)
    change (X.map ((θ.unop ≫ f).op)).app n' _ = _
    rw [op_comp, Functor.map_comp]
    change (X.map θ).app _ ((X.map f.op).app n' ((X.obj (op m)).map θ x)) =
      (X.map θ).app _ ((X.obj n).map θ ((X.map f.op).app n x))
    congr 1
    exact ConcreteCategory.congr_hom ((X.map f.op).naturality θ) x

def filtration (k : ℕ) : (diagonal X).Subcomplex where
  obj m := {x | ∃ t < k, ∃ (θ : m.unop ⟶ ⦋t⦌) (w : (X.obj (op ⦋t⦌)).obj m), (X.map θ.op).app m w = x}
  map θ x := by
    intro h
    obtain ⟨t, ht, f, w, rfl⟩ := h
    rename_i m m'
    refine ⟨t, ht, θ.unop ≫ f, (X.obj _).map θ w, ?_⟩
    rw [op_comp, Functor.map_comp]
    change (X.map θ).app m' ((X.map f.op).app m' ((X.obj (op ⦋t⦌)).map θ w)) =
      (X.map θ).app m' ((X.obj _).map θ ((X.map f.op).app m w))
    congr 1
    exact ConcreteCategory.congr_hom ((X.map f.op).naturality θ) w

set_option backward.isDefEq.respectTransparency false in
lemma mem_filtration_iff {k : ℕ} {m} (x : (diagonal X).obj m) :
    x ∈ (filtration X k).obj m ↔ x ∈ ((column X m).skeleton k).obj m := by
 rcases m with ⟨⟨n⟩⟩
 refine ⟨?_, ?_⟩
 · rintro ⟨t, ht, θ, w, rfl⟩
   exact ((column X (op ⦋n⦌)).skeleton k).map θ.op ((column X _).mem_skeleton w ht)
 intro h
 let Y := column X (op ⦋n⦌)
 change (show Y.obj _ from x) ∈ (⨆ (i : Fin k) (y : Y.nonDegenerate i),
     Subcomplex.ofSimplex y.1).obj _ at h
 simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
 obtain ⟨⟨i, hi⟩, y, m⟩ := h
 obtain ⟨θ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp m
 exact ⟨i, hi, θ, y.1, rfl⟩

lemma range_simplexMap_le {k n : ℕ} (hk : n < k) :
    Subcomplex.range (simplexMap X ⦋n⦌) ≤ filtration X k := by
 rintro m _ ⟨y, rfl⟩
 exact ⟨n, hk, stdSimplex.objEquiv y.2, y.1, rfl⟩

lemma filtration_mono {k n} (h : k ≤ n) : filtration X k ≤ filtration X n := by
 intro m x hx
 rw [mem_filtration_iff] at *
 exact (column X m).skeleton.monotone h m hx

abbrev attachingBoundary (n) := Subcomplex.unionProd (latchingObject X n) (boundary (n+1))

private lemma mem_skeleton_of_epi (Z : SSet.{u}) {m t i : ℕ} (w : Z _⦋t⦌) (f : ⦋m⦌ ⟶ ⦋t⦌) [Epi f] :
    Z.map f.op w ∈ (Z.skeleton i).obj (op ⦋m⦌) ↔ w ∈ (Z.skeleton i).obj (op ⦋t⦌) := by
 refine ⟨fun h => ?_, fun h => (Z.skeleton i).map f.op h⟩
 have := isSplitEpi_of_epi f
 have : Z.map (section_ f).op (Z.map f.op w) = w := by
   rw [←Functor.map_comp_apply, ←op_comp]; simp
 rw [←this]
 exact (Z.skeleton i).map (section_ f).op h

private lemma mem_latching_iff (m) (n) (x : (X.obj (op ⦋n+1⦌)).obj m) :
    x ∈ (latchingObject X n).obj m ↔ x ∈ (column X m).degenerate (n+1) := by
 rw [mem_latching_iff_exists x, SSet.degenerate_eq_iUnion_range_σ]
 constructor
 · rintro ⟨j, w, hw⟩
   exact Set.mem_iUnion.mpr ⟨j, w, hw⟩
 intro e
 obtain ⟨i, w, hw⟩ :=
   Set.mem_iUnion.mp (show (show (column X m).obj _ from x) ∈ ⋃ i : Fin (n+1),
       Set.range ((column X m).σ i) from e)
 exact ⟨i, w, hw⟩

private lemma mem_skeleton_iff_degenerate (Z : SSet.{u}) (k) (x : Z _⦋k+1⦌) :
    x ∈ (Z.skeleton (k+1)).obj _ ↔ x ∈ Z.degenerate (k+1) := by
 constructor
 · intro h
   by_contra hn
   exact lt_irrefl _ ((Z.mem_skeleton_obj_iff_of_nonDegenerate ⟨x, hn⟩ _).mp h)
 intro h
 obtain ⟨m, hm, f, w, rfl⟩ := h
 exact (Z.skeleton _).map f.op (Z.mem_skeleton _ hm)

private lemma not_mem_boundary_iff_epi (n) (m) (y : Δ[n].obj m) :
    y ∉ (boundary n).obj m ↔ Epi (stdSimplex.objEquiv y) := by
 rw [SimplexCategory.epi_iff_surjective]
 change ¬¬ _ ↔ _
 exact not_not

lemma preimage_filtration (n) :
    (filtration X (n+1)).preimage (simplexMap X ⦋n+1⦌) = attachingBoundary X n := by
 ext m x
 rcases m with ⟨⟨m⟩⟩
 rcases x with ⟨x, y⟩
 change ((simplexMap X _).app (op ⦋m⦌) _) ∈ (filtration X (n+1)).obj _ ↔ _
 erw [Subcomplex.mem_unionProd_iff]
 change ((X.map (stdSimplex.objEquiv y).op).app (op ⦋m⦌) x) ∈ _ ↔
    y ∈ (boundary (n+1)).obj (op ⦋m⦌) ∨ x ∈ (latchingObject X n).obj (op ⦋m⦌)
 by_cases e : y ∈ (boundary (n+1)).obj (op ⦋m⦌)
 · have ee : ¬ Epi (stdSimplex.objEquiv y) := fun h => (not_mem_boundary_iff_epi _ _ _).mpr h e
   obtain ⟨i, θ, he⟩ :=
     SimplexCategory.eq_comp_δ_of_not_surjective (stdSimplex.objEquiv y)
       (fun h => ee (SimplexCategory.epi_iff_surjective.mpr h))
   simp only [e, true_or, iff_true];
   rw [he]
   exact ⟨n, by omega, θ, (X.δ i).app _ x, by simp; rfl⟩
 rw [or_iff_right e]
 have := (not_mem_boundary_iff_epi _ _ _).mp e
 refine (mem_filtration_iff X _).trans ?_
 exact (mem_skeleton_of_epi (column X _) x (stdSimplex.objEquiv y)).trans
   ((mem_skeleton_iff_degenerate _ _ _).trans (mem_latching_iff X _ _ _).symm)

abbrev cellMap (n : ℕ) : X.obj (op ⦋n+1⦌) ⊗ Δ[n+1] ⟶ filtration X (n+2) :=
    Subcomplex.lift (simplexMap X ⦋n+1⦌) (range_simplexMap_le X ((n+1).lt_succ_self))

lemma injOn_cellInterior (n m : ℕ) (x y : ((X.obj (op ⦋n+1⦌)) ⊗ Δ[n+1]).obj (op ⦋m⦌))
    (hx : x ∉ (attachingBoundary X n).obj (op ⦋m⦌)) (hy : y ∉ (attachingBoundary X n).obj (op ⦋m⦌))
    (h : (cellMap X n).app (op ⦋m⦌) x = (cellMap X n).app (op ⦋m⦌) y) : x = y := by
 obtain ⟨u, θ⟩ := x; obtain ⟨v, ψ⟩ := y
 erw [Subcomplex.mem_unionProd_iff] at hx hy
 change ¬ (_ ∈ ∂Δ[n+1].obj _ ∨ _ ∈ (latchingObject X n).obj _) at hx hy
 simp only [not_or] at hx hy
 rw [not_mem_boundary_iff_epi] at hx hy
 let Z := column X (op ⦋m⦌)
 let x : Z.nonDegenerate (n+1) := ⟨u, (fun e => hx.2 ((mem_latching_iff X _ _ _).mpr e))⟩
 let y : Z.nonDegenerate (n+1) := ⟨v, (fun e => hy.2 ((mem_latching_iff X _ _ _).mpr e))⟩
 have hu := hx.1
 have hk := hy.1
 have e : x = y := Z.unique_nonDegenerate_simplex _ _ x rfl _ y (Subtype.ext_iff.mp h)
 have map := Z.unique_nonDegenerate_map _ _ x rfl _ y (Subtype.ext_iff.mp h)
 exact Prod.ext_iff.mpr ⟨Subtype.ext_iff.mp e, stdSimplex.objEquiv.injective map⟩

lemma epi_to_zero (m : SimplexCategory) (θ : m ⟶ ⦋0⦌) : Epi θ := by
 rw [SimplexCategory.epi_iff_surjective]
 exact fun y => ⟨0, (@Subsingleton.elim (Fin 1) inferInstance _ _)⟩

lemma isIso_cell_zero :
    IsIso (Subcomplex.lift (simplexMap X ⦋0⦌) (range_simplexMap_le X Nat.zero_lt_one)) := by
 rw [NatTrans.isIso_iff_isIso_app]; rintro ⟨⟨m⟩⟩
 rw [isIso_iff_bijective]
 constructor
 · rintro ⟨x, f⟩ ⟨y, g⟩ e
   have et : f = g := stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
   subst et
   let θ := stdSimplex.objEquiv f
   have := epi_to_zero (θ := θ)
   have := isSplitEpi_of_epi θ
   refine Prod.ext_iff.mpr ⟨?_, rfl⟩
   have e' : (column X (op ⦋m⦌)).map θ.op x = (column X (op ⦋m⦌)).map θ.op y := Subtype.ext_iff.mp e
   have E := congrArg ((column X (op ⦋m⦌)).map (section_ θ).op ·) e'
   erw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp] at E
   set_option backward.isDefEq.respectTransparency false in simpa using E
 rintro ⟨x, t, ht, θ, y, rfl⟩
 obtain rfl : t = 0 := by omega
 refine ⟨⟨y, (stdSimplex.objEquiv.{u}).symm θ⟩, ?_⟩
 apply Subtype.ext
 change (X.map ((stdSimplex.objEquiv ((stdSimplex.objEquiv.{u}).symm θ)).op)).app _ y = _
 erw [Equiv.apply_symm_apply]

end

end OAI.AlgebraicTopology.SimplicialSet.Lifting
