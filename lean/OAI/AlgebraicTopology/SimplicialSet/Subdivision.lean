import OAI.AlgebraicTopology.SimplicialSet.WeakEquivalence

/-!
Nonempty faces of simplices index the subdivision used to construct horn fillers after iteration of
Ex.
-/

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest

open _root_.CategoryTheory SSet CartesianMonoidalCategory MonoidalCategory MonoidalClosed
  SimplicialObject Opposite Limits HomotopicalAlgebra
open scoped Simplicial
universe u
noncomputable section

open Lifting SSet.modelCategoryQuillen
variable {X Y A B W Z : SSet.{u}}
namespace DeformationRetract

variable (e : Fin 2)
include e
omit e in
private lemma endpoint_zero : endpoint X 0 = ι₀ := by rw [← KanHomotopy.endpoint_zero]

omit e in
private lemma endpoint_one : endpoint X 1 = ι₁ := by rw [← KanHomotopy.endpoint_one]

omit e in
private lemma endpoint_eq {Z : SSet.{u}} (e : Fin 2) :
    Z ◁ (vertexHorn e).ι = fst _ _ ≫ endpoint Z e := by
 rcases (show ∀ z:Fin 2,z=0∨z=1 from by decide) e with rfl|rfl
 · rw [endpoint_zero]; exact whisker_vertexZero Z
 rw [endpoint_one]; exact KanHomotopy.whisker_vertexOne Z

private theorem lift_homotopy (p : X⟶Y) [Fibration p] (H : Z⊗ Δ[1]⟶Y) (v : Z⟶X)
    (h : v ≫ p = endpoint Z e≫H) :
    ∃ V : Z⊗Δ[1]⟶X, endpoint Z e≫V = v ∧ V≫p = H := by
 have r : CommSq (fst Z (vertexHorn e : SSet) ≫ v) (Z ◁ (vertexHorn e).ι) p H := ⟨by rw [endpoint_eq]; simp [h] ⟩
 have :=
   ((anodyneExtensions.horn_ι e).whiskerLeft Z) p ((HomotopicalAlgebra.fibration_iff p).mp
       inferInstance)
 exact ⟨r.lift, by rw [endpoint_factors, Category.assoc, r.fac_left]; simp, r.fac_right⟩

structure StrongRetract {A Y : SSet.{u}} (e : Fin 2) (i : A⟶Y) where
 r : Y⟶A
 homotopy : Y⊗Δ[1]⟶Y
 src : endpoint Y e≫ homotopy=𝟙 Y
 tgt : endpoint Y e.rev ≫ homotopy = r≫i
 fixed : i ▷ Δ[1] ≫ homotopy = fst _ _ ≫ i
 retracts : i ≫ r=𝟙 _

omit e in
private lemma emptyCylinder_ext {X : SSet} {Y} {f g : ((⊥ : X.Subcomplex) : SSet) ⊗ (Δ[1]) ⟶ Y} :
    f = g := by
 apply NatTrans.ext; funext i; apply ConcreteCategory.ext_apply; rintro ⟨⟨x, h⟩, s⟩; cases h

private lemma sameClass_of_cylinder {f g : X⟶Y} (H : X⊗Δ[1]⟶Y) (m : endpoint X e≫H = f)
    (n : endpoint X e.rev≫ H = g) :
    SameClass f g := by
 fin_cases e
 · refine Quot.sound ⟨?_⟩; exact ⟨H, (KanHomotopy.endpoint_zero _).symm ▸ m, (KanHomotopy.endpoint_one _).symm ▸ n, DeformationRetract.emptyCylinder_ext⟩
 refine Eq.symm (Quot.sound ⟨?_⟩); exact ⟨H, (KanHomotopy.endpoint_zero _).symm ▸ n, (KanHomotopy.endpoint_one _).symm ▸ m, DeformationRetract.emptyCylinder_ext⟩

private theorem homotopyEquiv_pullback_of_strongRetract (p : X⟶Y) [Fibration p] (i : A⟶Y)
    (u : StrongRetract e i) :
    IsHomotopyEquiv (pullback.fst p i) := by
 let q := pullback.fst p i
 let r := pullback.snd p i
 let h := p ▷ Δ[1]≫u.homotopy
 obtain ⟨V, γ, w⟩ := lift_homotopy e p h (𝟙 X) (by
    simp [h, ←Category.assoc]
    rw [← endpoint_natural, Category.assoc, u.src, Category.comp_id]
    )
 let τ := endpoint X e.rev≫ V
 let k := p≫u.r
 let T : X⟶pullback p i := pullback.lift τ k (by unfold τ k; rw[Category.assoc, w, show h = p ▷ Δ[1]≫u.homotopy from rfl, ← Category.assoc, ← endpoint_natural, Category.assoc, u.tgt, Category.assoc])
 have W : (q ▷ Δ[1] ≫ V) ≫ p = (fst _ _ ≫ r) ≫ i := by
    rw[Category.assoc, w, ← Category.assoc (q ▷ Δ[1]), ← comp_whiskerRight]
    rw[show q ≫ p = r≫i from pullback.condition, comp_whiskerRight, Category.assoc, u.fixed]
    simp
 let Φ : (pullback p i) ⊗ Δ[1]⟶ pullback p i := pullback.lift (q ▷ Δ[1] ≫ V) (fst _ _ ≫ r) W
 refine ⟨T, (sameClass_of_cylinder e Φ ?_ ?_).symm, (sameClass_of_cylinder e V γ (?_)).symm⟩
 · apply pullback.hom_ext
   · rw [Category.assoc, pullback.lift_fst]; rw [← Category.assoc, ← endpoint_natural, Category.assoc, γ]
     simp [q]
   rw [Category.assoc, pullback.lift_snd]; simp [r, Lifting.endpoint, ← Category.assoc]
 · apply pullback.hom_ext
   · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]; unfold τ; rw [← Category.assoc, ← endpoint_natural, Category.assoc]
   rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]; unfold k; rw [← Category.assoc (pullback.fst p i), pullback.condition, Category.assoc, u.retracts]; simp [r, Lifting.endpoint, ←Category.assoc]
 exact (pullback.lift_fst ..).symm
omit e
private abbrev I : SSet.{u} := Δ[1]

private def minTime {n} (u v : I.{u}.obj n) :=
  stdSimplex.objMk ((stdSimplex.asOrderHom u) ⊓ stdSimplex.asOrderHom v)

private def maxTime {n} (u v : I.{u}.obj n) :=
  stdSimplex.objMk ((stdSimplex.asOrderHom u) ⊔ stdSimplex.asOrderHom v)

private def lowerContraction (X : SSet.{u}) : (X⊗I)⊗I⟶X⊗I where
 app _n:=↾fun s => (s.1.1, minTime s.1.2 s.2)
 naturality _ _ _ := rfl

private def upperContraction (X : SSet.{u}) : (X⊗I)⊗I⟶ X⊗I where
 app _n:=↾fun s => (s.1.1, maxTime s.1.2 s.2)
 naturality _ _ _ := rfl

private def retractToZero (A : SSet.{u}) : StrongRetract 1 (ι₀ (X := A)) := by
 refine ⟨fst _ _, lowerContraction _, ?_, ?_, ?_, rfl⟩
 · rw [endpoint_one]; apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩; rcases n with ⟨⟨n⟩⟩
   refine Prod.ext ?_ ?_ <;> try rfl
   refine stdSimplex.ext _ _ fun j => ?_
   change (t j ⊓ 1) = t j; exact inf_top_eq _
 · rw [show Fin.rev 1 = (0 : Fin 2) from rfl, endpoint_zero]
   apply NatTrans.ext; funext n;apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩
   rcases n with ⟨⟨n⟩⟩; refine Prod.ext ?_ ?_ <;> try rfl
   refine stdSimplex.ext _ _ fun j => ?_
   change (t j⊓0) = (0 : Fin 2); exact inf_bot_eq _
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩; rcases n with ⟨⟨n⟩⟩; refine Prod.ext ?_ ?_ <;> try rfl

private def retractToOne (A : SSet.{u}) : StrongRetract 0 (ι₁ (X := A)) := by
 refine ⟨fst _ _, upperContraction _, ?_, ?_, ?_, rfl⟩
 · rw [endpoint_zero]
   apply NatTrans.ext; funext n;apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩; rcases n with ⟨⟨n⟩⟩; refine Prod.ext ?_ ?_ <;> try rfl
   refine stdSimplex.ext _ _ fun j => ?_
   change (t j⊔0) = t j; exact sup_bot_eq _
 · rw [show Fin.rev 0 = (1 : Fin 2) from rfl, endpoint_one]
   apply NatTrans.ext; funext n;apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩
   rcases n with ⟨⟨n⟩⟩; refine Prod.ext ?_ ?_ <;> try rfl
   refine stdSimplex.ext _ _ fun j => ?_
   change (t j⊔1) = (1 : Fin 2); exact sup_top_eq _
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩; rcases n with ⟨⟨n⟩⟩; refine Prod.ext ?_ ?_ <;> try rfl
 refine stdSimplex.ext _ _ fun j => ?_; change (1⊔ t j) = (1 : Fin 2); exact top_sup_eq _

private theorem fibration_pullback (p : X⟶Y) [Fibration p] (i : A⟶Y) :
    Fibration (pullback.snd p i) :=
 (SSet.modelCategoryQuillen.fibration_iff _).mpr (J.rlp.pullback_snd p i
     ((SSet.modelCategoryQuillen.fibration_iff p).mp inferInstance))
attribute [local instance] fibration_pullback

private theorem homotopyEquiv_of_bijective_postcompose {i : X⟶Y}
    (h : ∀ W, Function.Bijective (postcompose (X := W) i)) :
    IsHomotopyEquiv i := by
 obtain ⟨q, k⟩ := (h Y).2 (Quot.mk _ (𝟙 Y)); obtain ⟨r, rfl⟩ := Quot.exists_rep q
 refine ⟨r, (h X).1 ?_, k⟩
 change Quot.mk _ ((i ≫ r) ≫ i) = Quot.mk _ ((𝟙 X)≫i)
 have w := congrArg (precompose i) k
 change Quot.mk _ (i≫r ≫ i) = Quot.mk _ (i≫𝟙 Y) at w
 simpa [Category.assoc] using w

open Function

private lemma postcompose_comp_eq (f : X⟶Y) (g : Y⟶Z) :
    (postcompose (X := W) (f≫g)) = (postcompose g ∘ postcompose f) :=
  funext fun x => (postcompose_comp f g x).symm

private lemma homotopyEquiv_comp {f : X⟶Y} {g : Y⟶Z} (h : IsHomotopyEquiv f)
    (k : IsHomotopyEquiv g) :
    IsHomotopyEquiv (f≫g) :=
  homotopyEquiv_of_bijective_postcompose
    (fun
      W => by rw[postcompose_comp_eq]; exact (k.bijective_postcompose W).comp (h.bijective_postcompose W))

private lemma homotopyEquiv_cancel {f : X⟶Y} {g : Y⟶Z} (h : IsHomotopyEquiv f) :
    IsHomotopyEquiv (f≫g) ↔ IsHomotopyEquiv g := by
 refine ⟨fun k => homotopyEquiv_of_bijective_postcompose (fun W => ?_), (homotopyEquiv_comp h ·)⟩
 have b : Bijective (postcompose (X := W) g ∘ postcompose f) :=
   (postcompose_comp_eq f g) ▸ k.bijective_postcompose W
 refine ⟨?_, Surjective.of_comp b.2⟩
 intro x y k; obtain ⟨x, rfl⟩ := (h.bijective_postcompose W).2 x; obtain ⟨y, rfl⟩ := (h.bijective_postcompose W).2 y; exact congrArg _ (b.1 k)

private lemma homotopyEquiv_of_isIso (f : X ⟶Y) [IsIso f] : IsHomotopyEquiv f :=
  ⟨inv f, congrArg (Quot.mk _) (by simp), congrArg (Quot.mk _) (by simp)⟩

private lemma homotopyEquiv_iterated_pullback (p : X⟶Y) (i : A⟶Y) (j : B⟶A) :
    IsHomotopyEquiv (pullback.fst (pullback.snd p i) j ≫ pullback.fst p i) ↔
      IsHomotopyEquiv (pullback.fst p (j≫i)) := by
 rw [← pullbackLeftPullbackSndIso_hom_fst, homotopyEquiv_cancel (homotopyEquiv_of_isIso _)]

private theorem pullback_iff_of_homotopy (p : X⟶Y) [Fibration p] {i j : A⟶Y}
    (h : SSet.Homotopy i j) :
    IsHomotopyEquiv (pullback.fst p i) ↔ IsHomotopyEquiv (pullback.fst p j) := by
 let r := pullback.snd p h.h
 have a : IsHomotopyEquiv (pullback.fst p i) ↔ IsHomotopyEquiv (pullback.fst p h.h) := by
   conv => lhs; rw [← h.h₀]
   exact (homotopyEquiv_iterated_pullback p h.h ι₀).symm.trans (homotopyEquiv_cancel
       (homotopyEquiv_pullback_of_strongRetract 1 (pullback.snd p _) _ (retractToZero A)))
 have b : IsHomotopyEquiv (pullback.fst p j) ↔ IsHomotopyEquiv (pullback.fst p h.h) := by
   conv => lhs; rw [← h.h₁]
   exact (homotopyEquiv_iterated_pullback p h.h ι₁).symm.trans (homotopyEquiv_cancel
       (homotopyEquiv_pullback_of_strongRetract 0 (pullback.snd p _) _ (retractToOne A)))
 exact a.trans b.symm

private theorem pullback_iff_of_sameClass (p : X⟶Y) [Fibration p] {i j : A⟶Y} (h : SameClass i j) :
    IsHomotopyEquiv (pullback.fst p i) ↔ IsHomotopyEquiv (pullback.fst p j) := by
 replace g := Quot.eqvGen_exact h; clear h; induction g using Relation.EqvGen.rec with
 | rel _ _ v=> exact pullback_iff_of_homotopy p v.some
 | refl i=> rfl
 | symm _ _ _ t=> exact t.symm
 | trans _ _ _ _ _ t u=> exact t.trans u

private theorem homotopyEquiv_of_two_composites {m : X⟶Y} {n : Y⟶Z} {i : Z⟶A}
    (b : IsHomotopyEquiv (n≫i)) (c : IsHomotopyEquiv (m≫n)) :
    IsHomotopyEquiv i := by
 have u : IsHomotopyEquiv n :=
   homotopyEquiv_of_bijective_postcompose fun Z => ⟨Injective.of_comp
       (postcompose_comp_eq _ _ ▸ (b.bijective_postcompose Z)).1, Surjective.of_comp
       (postcompose_comp_eq _ _ ▸ (c.bijective_postcompose Z)).2⟩
 exact (homotopyEquiv_cancel u).mp b

end DeformationRetract
open DeformationRetract

theorem homotopyEquiv_pullback_fst (p : X⟶Y)[Fibration p] (i : A⟶Y) (h : IsHomotopyEquiv i) :
    IsHomotopyEquiv (pullback.fst p i) := by
 obtain ⟨j, u, v⟩ := h
 let a := pullback.snd p i; let : Fibration a := fibration_pullback p i
 exact homotopyEquiv_of_two_composites ((homotopyEquiv_iterated_pullback p i j).mpr
     ((pullback_iff_of_sameClass p v).mpr (homotopyEquiv_of_isIso _)))
   ((homotopyEquiv_iterated_pullback a j i).mpr ((pullback_iff_of_sameClass a u).mpr (homotopyEquiv_of_isIso _)))

theorem weakEquiv_pullback_fst (p : X⟶Y)[Fibration p] (i : A⟶Y) (h : IsHomotopyEquiv i) :
    IsWeakEquiv (pullback.fst p i) :=
 weakEquiv_of_homotopyEquiv (homotopyEquiv_pullback_fst p i h)

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest

/-! ## Barycentric subdivision -/

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

open _root_.CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed SimplicialObject
  Function
open scoped Simplicial
noncomputable section
universe u

variable {A B C : Type} [Preorder A] [Preorder B] [Preorder C]

abbrev Vertex (i : SimplexCategory) := Fin (i.len+1)

variable {i j k : SimplexCategory}

def orderNerve (A : Type) [Preorder A] : SSet.{u} where
 obj n := ULift.{u} (Vertex n.unop →o A)
 map f:=↾fun x => ⟨x.down.comp f.unop.toOrderHom⟩
 map_id _ := rfl
 map_comp _ _ := rfl

def orderNerveMap (f : A→o B) : orderNerve.{u} A⟶ orderNerve B where
 app _i:=↾fun x => ⟨f.comp x.down⟩
 naturality _ _ _ := rfl

lemma orderNerveMap_comp (f : A→o B) (g : B→o C) :
    orderNerveMap.{u} f ≫ orderNerveMap g = orderNerveMap (g.comp f) := rfl

abbrev Face (n : SimplexCategory) := {Q : Finset (Vertex n) // Q.Nonempty}

namespace Face

def map {i j : SimplexCategory} (σ : Vertex i→Vertex j) : Face i →o Face j where
 toFun p := ⟨p.val.image σ, p.prop.image _⟩
 monotone' _ _ e := Finset.image_mono σ e

lemma mem_map (σ : Vertex i→Vertex j) (p : Face i) (z : Vertex j) :
    z ∈ (map σ p).1 ↔ ∃ a ∈ p.val, σ a = z :=
  Finset.mem_image

@[simp] lemma id : map (i := i) _root_.id = OrderHom.id := by
 ext; simp [map]

lemma comp (f : Vertex i→Vertex j) (g : Vertex j →Vertex k) :
    map (g ∘ f) = (map g).comp (map f) := by
 refine DFunLike.ext _ _ fun x => Subtype.ext ?_
 change (x.val.image (g ∘ f)) = Finset.image g (Finset.image f x.val); rw [Finset.image_image]

lemma max_mem (p : Face i) : p.val.max' p.prop ∈ p.val := Finset.max'_mem _ _

def max : Face i→o Vertex i where
 toFun p := p.val.max' p.prop
 monotone' p q h := Finset.max'_le _ _ _ (fun _x v => Finset.le_max' _ _ ((show p.val ⊆ q.val from h) v))

lemma le_max {p : Face i} {x : Vertex i} (h : x ∈ p.val) : x ≤ max p := Finset.le_max' _ _ h

@[simp] lemma max_map (σ : i⟶j) (p : Face i) : max (map σ.toOrderHom p) = σ.toOrderHom (max p) := by
 refine le_antisymm ?_ (le_max ?_)
 · obtain ⟨a, b, c⟩ := (mem_map σ.toOrderHom p _).1 (max_mem (map σ.toOrderHom p)); rw [← show σ.toOrderHom a = max _ from c]; exact σ.toOrderHom.mono (le_max b)
 exact ((mem_map σ.toOrderHom p _).2 ⟨_, max_mem _, rfl⟩)

def singleton (x : Vertex i) : Face i := ⟨{x}, Finset.singleton_nonempty _⟩

end Face

abbrev sdSimplex (i : SimplexCategory) : SSet.{u} := orderNerve (Face i)

def sdMap (f : i⟶j) : sdSimplex.{u} i⟶sdSimplex j := orderNerveMap (Face.map f.toOrderHom)

@[simp] lemma sdMap_id (i) : sdMap.{u} (𝟙 i)=𝟙 _ := by
  unfold sdMap; change orderNerveMap.{u} (Face.map (i := i) _root_.id) = _; rw [Face.id];rfl

@[simp] lemma sdMap_comp (f : i⟶j) (g : j⟶k) : sdMap.{u} (f≫g) = sdMap f≫sdMap g := by
  unfold sdMap; rw[orderNerveMap_comp]; exact congrArg orderNerveMap (Face.comp f.toOrderHom g.toOrderHom)

def lastVertex (i : SimplexCategory) : sdSimplex.{u} i ⟶ stdSimplex.obj i where
 app _n:=↾fun t => stdSimplex.objEquiv.symm (.mk (Face.max.comp t.down))
 naturality _ _ _ := rfl

lemma lastVertex_natural (f : i⟶j) : sdMap.{u} f≫lastVertex j = lastVertex i≫ stdSimplex.map f := by
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro t
 apply stdSimplex.objEquiv.injective
 change SimplexCategory.Hom.mk (Face.max.comp ((Face.map f.toOrderHom).comp t.down)) = _
 apply SimplexCategory.Hom.ext
 apply DFunLike.ext
 intros z
 exact Face.max_map f _

abbrev exSimplex (X : SSet.{u}) n := sdSimplex n ⟶ X

variable {X Y Z : SSet.{u}}

def ex (X : SSet.{u}) : SSet.{u} where
 obj k := exSimplex X k.unop
 map f:=↾fun p => sdMap f.unop≫ p
 map_id n:=by apply ConcreteCategory.ext_apply; intro p; change sdMap (𝟙 _) ≫ p=p; simp only [sdMap_id,Category.id_comp]
 map_comp f g:=by apply ConcreteCategory.ext_apply; intro p; change sdMap (_≫_) ≫ p= sdMap g.unop≫ sdMap f.unop≫ p; rw [sdMap_comp,Category.assoc]

def exMap (f : X⟶Y) : ex X ⟶ ex Y where
 app k:=↾fun p => p ≫ f
 naturality _ _ _:= by rfl

@[simp] lemma exMap_comp (f : X⟶Y) (g : Y⟶Z) : exMap (f≫g) = exMap f≫ exMap g := rfl

def exUnit (X : SSet.{u}) : X ⟶ ex X where
 app k := ↾fun p => lastVertex k.unop ≫ yonedaEquiv.symm p
 naturality i j f := by
    apply ConcreteCategory.ext_apply; intro p
    change lastVertex j.unop ≫ yonedaEquiv.symm (X.map f.unop.op p) = sdMap f.unop ≫
      lastVertex i.unop ≫ yonedaEquiv.symm p
    rw [← yonedaEquiv_symm_naturality_left, ← Category.assoc, ←lastVertex_natural f.unop,
        Category.assoc]

lemma exUnit_natural (f : X⟶Y) : f ≫ exUnit Y = exUnit X ≫exMap f := by
 apply NatTrans.ext;funext i; apply ConcreteCategory.ext_apply; intro p
 change lastVertex _≫ yonedaEquiv.symm (f.app _ _) = (lastVertex _ ≫ yonedaEquiv.symm p) ≫f
 rw [Category.assoc]; congr 1
 rw [yonedaEquiv_symm_comp]

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

open _root_.CategoryTheory Limits SSet MonoidalCategory SimplicialObject Function
open scoped Simplicial
noncomputable section
universe u

variable {i j k m : SimplexCategory} {n d : ℕ}
namespace Face
variable (P : Face i)
/-- Simplex shape of a labelled face. -/
def simplex := SimplexCategory.mk (P.val.card-1)

theorem card_eq : P.val.card = P.simplex.len+1 :=
  Nat.sub_add_cancel (Finset.card_pos.mpr P.prop) |>.symm

def vertexIso : Vertex P.simplex ≃o P.val := Finset.orderIsoOfFin P.val P.card_eq

def FactorsThrough (σ : k⟶ i) : Prop := Set.range σ.toOrderHom ⊆ P.val

def inclusion : P.simplex⟶ i := SimplexCategory.Hom.mk {
 toFun := fun i => (P.vertexIso i).val,
 monotone' := fun _i _j h => (P.vertexIso.monotone h) }

lemma inclusion_mem (z : Vertex P.simplex) : P.inclusion.toOrderHom z ∈ P.val :=
  (P.vertexIso z).prop

def factor (σ : k⟶i) (u : P.FactorsThrough σ) : k⟶P.simplex := SimplexCategory.Hom.mk {
 toFun := fun i => P.vertexIso.symm ⟨_, u (Set.mem_range_self i)⟩
 monotone' := fun i j h => P.vertexIso.symm.monotone (show (⟨_, u (Set.mem_range_self i)⟩:↥P.val) ≤ ⟨_, u (Set.mem_range_self j)⟩ from σ.toOrderHom.mono h)}

@[simp] lemma factor_inclusion (σ : k⟶i) (d : P.FactorsThrough σ) :
    P.factor σ d≫ P.inclusion = σ := by
 apply SimplexCategory.Hom.ext; apply DFunLike.ext; intro z; exact congrArg Subtype.val (P.vertexIso.apply_symm_apply ⟨_, d (Set.mem_range_self z)⟩)

lemma image_le (a : Face P.simplex) : Face.map P.inclusion.toOrderHom a ≤ P := by
 intro y h
 obtain ⟨x, g, rfl⟩ := (Face.mem_map _ a y).mp h; exact P.inclusion_mem x

variable {P}

def subfaceInclusion {Q : Face i} (h : P ≤ Q) : P.simplex ⟶ Q.simplex :=
  Q.factor P.inclusion (fun _ ⟨i, d⟩ => d ▸ ((show P.val ⊆ Q.val from h) (P.inclusion_mem i)))

lemma subfaceInclusion_comp {Q : Face i} (h : P ≤ Q) :
    subfaceInclusion h≫ Q.inclusion = P.inclusion :=
  factor_inclusion ..

lemma map_injective {f : j⟶k} (h : Injective f.toOrderHom) : Injective (Face.map f.toOrderHom) := by
 intro x y g; apply Subtype.ext
 apply (Finset.image_injective h); exact congrArg Subtype.val g

lemma injective_inclusion (P : Face i) : Injective P.inclusion.toOrderHom := by
  intro i j h; exact P.vertexIso.injective (Subtype.ext h)

variable (P)

def restrictFace {x : Face i} (h : x ≤ P) : Face P.simplex :=
 ⟨Finset.univ.filter (fun i => P.inclusion.toOrderHom i ∈ x.val), by
   obtain ⟨t, d⟩ := x.prop
   let a : P.val := ⟨_, (show x.val ⊆ P.val from h) d⟩
   refine ⟨P.vertexIso.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
   change ((P.vertexIso (P.vertexIso.symm a)).val) ∈ _
   rw [OrderIso.apply_symm_apply]; exact d⟩

theorem map_restrictFace {x : Face i} (h : x ≤ P) :
    Face.map P.inclusion.toOrderHom (P.restrictFace h) = x := by
 classical
 apply Subtype.ext; ext t
 constructor
 · intro a; obtain ⟨c, p, rfl⟩ := (Face.mem_map _ _ t).mp a
   exact (Finset.mem_filter.mp p).2
 intro d
 let a : P.val := ⟨_, (show x.val ⊆ P.val from h) d⟩
 have k : P.inclusion.toOrderHom (P.vertexIso.symm a) = t :=
   congrArg Subtype.val (P.vertexIso.apply_symm_apply a)
 exact (Face.mem_map _ _ t).mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ (P.vertexIso.symm a),
       k.symm ▸ d⟩, k⟩

lemma restrictFace_mono {p q : Face i} (k : p ≤ q) {u : p ≤ P} {d : q ≤ P} :
    P.restrictFace u ≤ P.restrictFace d := by
 change (P.restrictFace u).val ⊆ (P.restrictFace d).val
 exact fun _ l => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (show p.val ⊆ q.val from k)
     ((Finset.mem_filter.mp l).2) ⟩

end Face

-- Proper horn subset.
def IsHornFace (e : Vertex i) (P : Face i) : Prop := ∃ x : Vertex i, x ≠ e ∧ x ∉ P.val

abbrev HornFace {n : SimplexCategory} (e : Vertex n) := {x : Face n // IsHornFace e x}

namespace HornFace
variable {e : Vertex i}

lemma isHornFace_of_le {P Q : Face i} (h : IsHornFace e Q) (d : P ≤ Q) : IsHornFace e P := by
  obtain ⟨i, u, h⟩ := h; exact ⟨i, u, fun w => h ((show P.val ⊆ Q.val from d) w)⟩

def forget (e : Vertex i) : HornFace e→o Face i := ⟨Subtype.val, fun _ _ h => h⟩

def sdHornInclusion (e : Vertex i) : orderNerve.{u} (HornFace e)⟶ sdSimplex i :=
  orderNerveMap (forget e)

instance (e : Vertex i) : Mono (sdHornInclusion.{u} e) := by
 rw [NatTrans.mono_iff_mono_app]; intro j
 rw [mono_iff_injective]; rintro ⟨x⟩ ⟨y⟩ r; apply ULift.ext; apply DFunLike.ext; intro i; apply Subtype.ext
 exact congrArg (fun q : (sdSimplex _).obj j => q.down i) r

def subfaceMap (P : HornFace e) : Face P.val.simplex→o HornFace e := {
 toFun a := ⟨Face.map P.val.inclusion.toOrderHom a, isHornFace_of_le P.prop (P.val.image_le a)⟩
 monotone' := fun _a _b d => (Face.map P.val.inclusion.toOrderHom).monotone d }

def faceInclusion (P : HornFace e) : sdSimplex.{u} P.val.simplex ⟶ orderNerve (HornFace e) :=
  orderNerveMap (subfaceMap P)

theorem faceInclusion_comp (P : HornFace e) :
    faceInclusion.{u} P≫ sdHornInclusion e = sdMap P.val.inclusion := rfl

instance (P : HornFace e) : Mono (sdMap.{u} P.val.inclusion) := by
 rw[NatTrans.mono_iff_mono_app]; intro j
 rw[mono_iff_injective]; intro x y h
 apply ULift.ext; apply DFunLike.ext; intro i
 apply Face.map_injective P.val.injective_inclusion
 exact congrArg (fun v : (sdSimplex.{u} _).obj j => v.down i) h

instance (P : HornFace e) : Mono (faceInclusion.{u} P) := mono_of_mono_fac (faceInclusion_comp P)

lemma sdMap_faceInclusion (P Q : HornFace e) (h : P ≤ Q) :
    sdMap.{u} (Face.subfaceInclusion (P := P.val) (Q := Q.val) h) ≫ faceInclusion Q =
      faceInclusion P := by
 apply (cancel_mono (sdHornInclusion e)).mp
 rw[Category.assoc, faceInclusion_comp, faceInclusion_comp, ←sdMap_comp, Face.subfaceInclusion_comp]

lemma injective_faceInclusion (P : HornFace e) (s : SimplexCategoryᵒᵖ) :
    Injective ((faceInclusion.{u} P).app s) :=
  (mono_iff_injective _).mp inferInstance

def LiesIn (P : HornFace e) (v : (orderNerve (HornFace e)).obj (Opposite.op k)) :=
  ∀ z : Vertex k, v.down z ≤ P

lemma restrict_mem (P : HornFace e) {v : (orderNerve.{u} (HornFace e)).obj (Opposite.op k)}
    (h : LiesIn P v) (σ : j⟶k) :
    LiesIn P ((orderNerve _).map σ.op v) := fun _ => h _

lemma liesIn_image (P : HornFace e) (v : (sdSimplex.{u} P.val.simplex).obj (Opposite.op k)) :
    LiesIn P ((faceInclusion P).app _ v) :=
  fun _z => P.val.image_le _

def liftSimplex (P : HornFace e) {v : (orderNerve.{u} (HornFace e)).obj (Opposite.op k)}
    (d : LiesIn P v) :
    (sdSimplex.{u} P.val.simplex).obj (Opposite.op k) :=
 ULift.up {toFun a := P.val.restrictFace (x := (v.down a).val) (d a), monotone' := fun _a b h => P.val.restrictFace_mono (show _ ≤ (v.down b).val from v.down.mono h)}

lemma inclusion_liftSimplex {P : HornFace e} {v : (orderNerve.{u} (HornFace e)).obj (Opposite.op k)}
    (d : LiesIn P v) :
    (faceInclusion P).app _ (P.liftSimplex d) = v := by
 apply ULift.ext; apply DFunLike.ext; intro i; apply Subtype.ext
 exact (P.val.map_restrictFace (x := (v.down i).val) (d i))

lemma exists_preimage {P : HornFace e} {v : (orderNerve.{u} (HornFace e)).obj (Opposite.op k)}
    (d : LiesIn P v) :
    ∃ j, (faceInclusion P).app _ j = v :=
  ⟨_, inclusion_liftSimplex d⟩

def lastFace (v : (orderNerve.{u} (HornFace e)).obj (Opposite.op k)) : HornFace e :=
  v.down ⟨k.len, Nat.lt_succ_self _⟩

lemma liesIn_lastFace {v : (orderNerve.{u} (HornFace e)).obj (Opposite.op k)} :
    LiesIn (lastFace v) v :=
  fun _ => v.down.monotone (Fin.le_last ..)

lemma lastFace_le {P : HornFace e} {v : (orderNerve.{u} (HornFace e)).obj (Opposite.op k)}
    (d : LiesIn P v) :
    lastFace v ≤ P := d _

end HornFace

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

open _root_.CategoryTheory Limits SSet MonoidalCategory SimplicialObject Function
open scoped Simplicial
noncomputable section
universe u

namespace HornFace
open Lifting
variable {X Y : SSet.{u}}
section
variable {k i : SimplexCategory} {e : Vertex i}
variable (p : ∀ P : HornFace e, exSimplex X P.val.simplex)

variable (u : ∀ (P Q : HornFace e)(h : P ≤ Q), sdMap (Face.subfaceInclusion (P := Subtype.val P)
      (Q := Subtype.val Q) h) ≫ p Q = p P)

def glueApp {m : SimplexCategoryᵒᵖ} (v : (orderNerve (HornFace e)).obj m) :=
  (p (lastFace v)).app m (liftSimplex _ (v := v) liesIn_lastFace)
include u
private lemma glueApp_eq (v : (orderNerve.{u} (HornFace e)).obj (Opposite.op k)) (P : HornFace e)
    (d : LiesIn P v) :
    glueApp p v = (p P).app _ (liftSimplex P d) := by
 unfold glueApp; rw [← u (lastFace v) P (lastFace_le d), Lifting.comp_apply]
 congr 1
 apply injective_faceInclusion P _
 have w :=
   ConcreteCategory.congr_hom (congrArg (fun f : (sdSimplex _)⟶orderNerve.{u} (_) => f.app
         (Opposite.op k)) (sdMap_faceInclusion (lastFace v) P (lastFace_le d)))
     (liftSimplex _ liesIn_lastFace)
 exact (show _ = _ from Eq.trans (Eq.trans w (inclusion_liftSimplex (v := v) liesIn_lastFace))
     (inclusion_liftSimplex d).symm)

def glue : orderNerve (HornFace e) ⟶ X where
 app m := ↾fun v => glueApp p v
 naturality i j f := by
   apply ConcreteCategory.ext_apply; intro v
   let v' := (orderNerve (HornFace e)).map f v
   change glueApp p v' = X.map f (glueApp p v)
   obtain ⟨t, w⟩ := exists_preimage (v := v) liesIn_lastFace
   let P := lastFace v
   have d : LiesIn P v' := restrict_mem P liesIn_lastFace f.unop
   rw[glueApp_eq p u v' P d, glueApp_eq p u v P liesIn_lastFace]
   have a : (sdSimplex _).map f (liftSimplex P (v := v) liesIn_lastFace) = liftSimplex P d := by
     apply injective_faceInclusion P _; rw [naturality_apply, inclusion_liftSimplex, inclusion_liftSimplex]
   rw[← a]; exact ConcreteCategory.congr_hom ((p P).naturality f) _

lemma inclusion_glue (P : HornFace e) : faceInclusion P ≫ glue p u = p P := by
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; intro t
 let v := (faceInclusion P).app n t
 have d : LiesIn P v := liesIn_image P t
 change glueApp p v = _
 rw[glueApp_eq p u v P d]; rw [injective_faceInclusion P n (inclusion_liftSimplex d)]

end

lemma hom_ext {k : SimplexCategory} {e : Vertex k} (F G : orderNerve (HornFace e) ⟶ X)
    (K : ∀ P : HornFace e, faceInclusion P≫F = faceInclusion P≫G) :
    F = G := by
 apply NatTrans.ext;funext i;apply ConcreteCategory.ext_apply; intro x
 obtain ⟨p, h⟩ := exists_preimage (v := x) liesIn_lastFace
 rw [← h]; exact ConcreteCategory.congr_hom (congrArg (fun f => (f : sdSimplex (lastFace x).val.simplex ⟶ _).app i) (K (lastFace x))) p

end HornFace
open Lifting
namespace HornFace
variable {k : SimplexCategory} {n : ℕ} {X Y : SSet.{u}}

variable {e : Fin (n+1)} (P : HornFace (n:=⦋n⦌) e)

abbrev hornSet := (horn n e).toSSet

def simplex : (hornSet (e := e)).obj (Opposite.op P.val.simplex) := by
 refine ⟨stdSimplex.objEquiv.symm P.val.inclusion, (mem_horn_iff_notMem_range _ _).mpr ?_⟩
 obtain ⟨i, h, v⟩ := P.prop
 exact ⟨i, h, fun ⟨x, k⟩ => v (k ▸ (show P.val.inclusion.toOrderHom x ∈
         P.val.val from P.val.inclusion_mem x))⟩

lemma simplex_restrict {Q : HornFace (n:=⦋n⦌) e} (h : P ≤ Q) : simplex.{u} P = (hornSet (e := e)).map (Face.subfaceInclusion (P := P.val) (Q := Q.val) h).op (simplex Q) := by
 apply Subtype.ext; apply stdSimplex.objEquiv.injective; exact (Face.subfaceInclusion_comp (P := P.val) (Q := Q.val) h).symm

variable (g : hornSet (e := e)⟶ ex X)

def faceMap : exSimplex X P.val.simplex := g.app _ (simplex P)

lemma faceMap_compatible (u : HornFace (n:=⦋n⦌) e) (h : P ≤ u) :
    sdMap (Face.subfaceInclusion (P := P.val) (Q := u.val) h)≫ faceMap u g = faceMap P g := by
 rw[faceMap, faceMap, simplex_restrict P h (Q := u)]; exact (naturality_apply g (Face.subfaceInclusion (P := P.val) (Q := u.val) h).op (simplex u)).symm

def ofExHorn := glue (e := e) (fun P => faceMap P g) (fun P Q h => faceMap_compatible P g Q h)

lemma ofExHorn_restrict : faceInclusion P≫ofExHorn g = faceMap P g := inclusion_glue ..

lemma ofExHorn_natural {G : hornSet (e := e)⟶ex Y} (p : X⟶Y) (m : g≫ exMap p = G) : ofExHorn g≫ p = ofExHorn G := by
 subst G; refine hom_ext _ _ fun P => ?_
 rw[← Category.assoc, ofExHorn_restrict, ofExHorn_restrict];rfl

lemma ofExHorn_ofSimplex (s : exSimplex X ⦋n⦌) :
    ofExHorn (X := X) ((horn.{u} n e).ι ≫ yonedaEquiv.symm s) = sdHornInclusion (i:=⦋n⦌) e ≫ s := by
 refine hom_ext _ _ fun P => ?_
 rw[ofExHorn_restrict, ← Category.assoc, faceInclusion_comp]
 rfl

private lemma exists_face (t : (hornSet (e := e)).obj (Opposite.op k)) :
    ∃ P : HornFace (n:=⦋n⦌) e, ∃ f : k⟶P.val.simplex, (hornSet (e := e)).map f.op (simplex P) =
      t := by
 let x := stdSimplex.objEquiv t.val
 let R : Face ⦋n⦌:= ⟨Finset.univ.image x.toOrderHom, Finset.univ_nonempty.image _⟩
 have w:R.FactorsThrough x:= by intro y; rintro ⟨d,rfl⟩; exact Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩
 obtain ⟨j, h, z⟩ := (mem_horn_iff_notMem_range t.val e).mp t.prop
 have a : j ∉ R.val := by
    intro i
    obtain ⟨t, p, f⟩ := Finset.mem_image.mp i
    exact z ⟨t, f⟩
 refine ⟨⟨R, j, h, a⟩, R.factor x w, Subtype.ext ?_⟩
 apply stdSimplex.objEquiv.injective
 exact Face.factor_inclusion R x w

lemma extends_iff (s : exSimplex X ⦋n⦌) :
    g = (horn.{u} n e).ι ≫ yonedaEquiv.symm s ↔ ofExHorn g = sdHornInclusion (i:=⦋n⦌) e ≫ s := by
 constructor; · rintro rfl;exact ofExHorn_ofSimplex ..
 intro u; apply NatTrans.ext;funext k;apply ConcreteCategory.ext_apply; intro x
 have b(P : HornFace (n:=⦋n⦌) e) :
     g.app _ (simplex P) = (((horn n e).ι≫ ((SSet.yonedaEquiv (X := ex X)).symm s)).app _
         (simplex P)) := by
     exact (ofExHorn_restrict P g).symm.trans (by rw[u, ← Category.assoc, faceInclusion_comp];rfl)
 obtain ⟨P, σ, h⟩ := exists_face x
 rw[← h, naturality_apply g _ _, b, ← naturality_apply _ σ.op]

end HornFace

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

open _root_.CategoryTheory Limits SSet HomotopicalAlgebra MonoidalCategory SimplicialObject Function
open SSet.modelCategoryQuillen CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u

open Lifting
namespace HornFace
variable {A B X Y : SSet.{u}}
variable (i : A⟶ B) [Mono i] {p : X⟶Y}[Fibration p] {f : A⟶X} {g : B⟶Y}

private lemma endpoint_eq (k : Fin 2) (p : SSet.{u}) :
    p ◁ (vertexHorn k).ι = fst _ _ ≫ endpoint p k := by
 rcases (show ∀ z:Fin 2,z=0∨z=1 from by decide) k with rfl|rfl
 · rw[← KanHomotopy.endpoint_zero]; exact whisker_vertexZero _
 rw[←KanHomotopy.endpoint_one]; exact KanHomotopy.whisker_vertexOne _

lemma lift_cylinder (k : Fin 2) (u : A⊗Interval⟶X) (v : B⊗Interval⟶Y)
 (s : u≫p = i▷Interval ≫v) (h : B⟶X)(d : i≫h = endpoint _ k≫u)(t : h≫p = endpoint _ k≫v) :
    ∃ l : B⊗Interval⟶X, i▷Interval≫l = u ∧ l≫p = v := by
 let F := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i (vertexHorn k).ι
 let L := fst B (vertexHorn k : SSet)≫h
 have r : i ▷ (vertexHorn k:SSet) ≫ L=A ◁ (vertexHorn k).ι≫u:= by unfold L; rw[endpoint_eq]; simp [d]
 let q := F.isPushout.desc L u r
 have a : CommSq q F.ι p v := by
   constructor; apply F.isPushout.hom_ext
   · simp only [q, ← Category.assoc, F.isPushout.inl_desc, F.inl_ι]
     change L ≫ p = (B ◁ (vertexHorn k).ι) ≫ v
     unfold L; rw[endpoint_eq]; simp [t]
   simp only [q, ← Category.assoc, F.isPushout.inr_desc, F.inr_ι]
   exact s
 have :=
   anodyneExtensions_pushoutObjObjι F (anodyneExtensions.horn_ι k) p
     ((HomotopicalAlgebra.fibration_iff p).mp inferInstance)
 refine ⟨a.lift, ?_, a.fac_right⟩
 change (curriedTensor SSet|>.map i|>.app _)≫ _ = _
 rw [←F.inr_ι, Category.assoc, a.fac_left]; exact F.isPushout.inr_desc ..

abbrev HasEndpointLift (k : Fin 2) (u : A⊗Interval⟶X) (v : B⊗Interval⟶Y) (p : X⟶Y) :=
  ∃g : B⟶X, i≫g = endpoint _ k ≫u ∧ g≫p = endpoint _ k≫v

private lemma hasEndpointLift_of_other (k k' : Fin 2) (u : A⊗Interval⟶X) (v : B⊗Interval⟶Y)
    (s : u≫p = i▷Interval≫v) :
    HasEndpointLift i k u v p→HasEndpointLift i k' u v p := by
 rintro ⟨g, d, t⟩
 obtain ⟨l, a, b⟩ := lift_cylinder i k u v s g d t
 refine ⟨endpoint _
     k'≫l, by rw [←Category.assoc, endpoint_natural, Category.assoc, a], by rw[Category.assoc, b]⟩

lemma hasEndpointLift_iff (k k' : Fin 2) (u : A⊗Interval⟶X) (v : B⊗Interval⟶Y)
    (s : u≫p = i▷Interval≫v) :
    HasEndpointLift i k u v p ↔ HasEndpointLift i k' u v p :=
  ⟨hasEndpointLift_of_other i k k' u v s, hasEndpointLift_of_other i k' k u v s⟩

end HornFace

namespace orderNerve
open Classical
variable {A B C D : Type} [Preorder A] [Preorder B] [Preorder C] [Preorder D]

def interpolate {n : SimplexCategoryᵒᵖ} (f g : A→o B) (h : f ≤ g) (s : (orderNerve.{u} A).obj n)
    (t : Interval.obj n) :
    Vertex n.unop →o B := {
 toFun i := if (stdSimplex.objEquiv t).toOrderHom i = 0 then f (s.down i) else g (s.down i)
 monotone' := by
   intro i j m
   dsimp only; split_ifs with e w w
   · exact f.mono (s.down.mono m)
   · exact le_trans (h _) (g.mono (s.down.mono m))
   · exact False.elim (e (bot_unique (le_trans ((stdSimplex.objEquiv t).toOrderHom.mono m) w.le)))
   exact g.mono (s.down.mono m) }

def cylinderMap (f g : A→o B) (h : f ≤ g) : orderNerve.{u} A⊗ Interval ⟶orderNerve B where
 app _i:=↾fun s => ULift.up (interpolate f g h s.1 s.2)
 naturality _n _m _p := rfl

lemma cylinderMap_zero (f g : A→o B) (h : f ≤ g) :
    endpoint (orderNerve A) 0≫ cylinderMap.{u} f g h = orderNerveMap f := by
 rw[← KanHomotopy.endpoint_zero]; apply NatTrans.ext;funext i; apply ConcreteCategory.ext_apply; intro s
 apply ULift.ext; apply DFunLike.ext; intro t; change (if (0 : Fin 2) = 0 then f (s.down t) else g (s.down t)) = f (s.down t); exact ite_eq_left rfl

lemma cylinderMap_one (f g : A→o B) (h : f ≤ g) :
    endpoint (orderNerve A) 1≫ cylinderMap.{u} f g h = orderNerveMap g := by
 rw[← KanHomotopy.endpoint_one]; apply NatTrans.ext;funext i; apply ConcreteCategory.ext_apply; intro s
 apply ULift.ext; apply DFunLike.ext; intro t; change (if (1 : Fin 2) = 0 then f (s.down t) else g (s.down t)) = g (s.down t); exact ite_eq_right (by decide)

private lemma cylinderMap_natural (f g : A→o B) (x y : C→o D) (u : A→o C) (v : B→o D)
    (a : x.comp u = v.comp f) (d : y.comp u = v.comp g) (h : f ≤ g) (k : x ≤ y) :
    cylinderMap.{u} f g h≫ orderNerveMap v = orderNerveMap u ▷ Interval≫cylinderMap x y k := by
 apply NatTrans.ext; funext n; apply ConcreteCategory.ext_apply; rintro ⟨s, t⟩
 apply ULift.ext;apply DFunLike.ext; intro m
 change v (if (stdSimplex.objEquiv t).toOrderHom _ = 0 then _ else _) =
   (if (stdSimplex.objEquiv t).toOrderHom _ = 0 then _ else _)
 split_ifs with p
 · exact DFunLike.congr_fun a.symm _
 exact DFunLike.congr_fun d.symm _

end orderNerve

namespace HornFace
variable {X Y : SSet.{u}} {m : ℕ} {n : SimplexCategory}
variable (p : X⟶Y) [Fibration p]

variable (e : Fin (m+2))
local notation "Cn" => HornFace (n:=⦋m+1⦌) e
private def insertVertex : Face ⦋m+1⦌ →o Face ⦋m+1⦌ where
 toFun a := ⟨insert e a.val, Finset.insert_nonempty _ _⟩
 monotone' := fun _ _ d => Finset.insert_subset_insert _ d

private def constVertex : Face ⦋m+1⦌→o Cn := {
 toFun p := ⟨Face.singleton (i:=⦋m+1⦌) e, by
  obtain ⟨x, h⟩ := exists_ne e; exact ⟨x, h, fun z => h (Finset.mem_singleton.mp z)⟩⟩
 monotone' := fun _ _ _ => le_rfl }

private def insertHornVertex : Cn→o Cn := {
 toFun z := ⟨insertVertex e z.val, by obtain ⟨x, h, v⟩ := z.prop; exact ⟨x, h, fun x => (Finset.mem_insert.mp x).elim h v⟩⟩
 monotone' := fun _ _ d => (insertVertex e).monotone d }

open orderNerve
include e

private abbrev HasTwistedLift (a : Cn→o Cn) (b : Face ⦋m+1⦌→o Face ⦋m+1⦌) (f : orderNerve.{u} Cn⟶X)
    (g : sdSimplex.{u} ⦋m+1⦌⟶Y) :=
  ∃l : sdSimplex.{u} ⦋m+1⦌⟶X, sdHornInclusion (i:=⦋m+1⦌) e≫l = orderNerveMap a≫f ∧ l≫p =
    orderNerveMap b≫g

private lemma hasTwistedLift_iff_of_le (a a' : Cn→o Cn) (b b' : Face ⦋m+1⦌→o Face ⦋m+1⦌)
    (h : a ≤ a') (r : b ≤ b')
 (f : orderNerve Cn⟶X)(g : sdSimplex ⦋m+1⦌ ⟶Y)(c : f≫p = sdHornInclusion (i:=⦋m+1⦌) e≫g)(w :
     b.comp (forget e) = (forget e).comp a)(u : b'.comp (forget e) = (forget e).comp a') :
   HasTwistedLift p e a b f g ↔ HasTwistedLift p e a' b' f g := by
 let t :=
   hasEndpointLift_iff (sdHornInclusion (i:=⦋m+1⦌) e) (p := p) 0 1 (cylinderMap a a' h≫f)
     (cylinderMap b b' r ≫ g)
 have q :
     (cylinderMap a a' h ≫ f)≫p = sdHornInclusion (i:=⦋m+1⦌) e ▷ Interval≫cylinderMap b b' r≫g := by
   rw [Category.assoc, c, ← Category.assoc, sdHornInclusion, cylinderMap_natural a a' b b' (forget e) (forget e) w u h r]; exact Category.assoc ..
 specialize t q
 unfold HasEndpointLift at t; simpa only [← Category.assoc, cylinderMap_zero, cylinderMap_one, HasTwistedLift] using t

private theorem lift_subdivided_horn (f : orderNerve Cn⟶X) (g : sdSimplex ⦋m+1⦌⟶Y)
    (u : f≫p = sdHornInclusion (i:=⦋m+1⦌) e≫g) :
 ∃ l : sdSimplex ⦋m+1⦌⟶X, sdHornInclusion (i:=⦋m+1⦌) e≫l = f ∧ l≫p = g := by
 let v := constVertex e; let a := forget (i:=⦋m+1⦌) e
 have h : HasTwistedLift p e (v.comp a) (a.comp v) f g :=
   ⟨orderNerveMap v ≫ f, by rw [←Category.assoc]; rfl, by rw [Category.assoc, u]; rfl⟩
 have k : a.comp v ≤ insertVertex e :=
   fun _ => Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
 have d : OrderHom.id ≤ insertVertex e := fun _ => Finset.subset_insert ..
 have q :=
   (hasTwistedLift_iff_of_le p e (v.comp a) (insertHornVertex e) (a.comp v) (insertVertex e)
       (fun x => k (a x)) k f g u rfl rfl).mp h
 obtain ⟨l, hl, hr⟩ :=
   (hasTwistedLift_iff_of_le p e OrderHom.id (insertHornVertex e) OrderHom.id (insertVertex e)
       (fun x => d (a x)) d f g u rfl rfl).mpr q
 exact ⟨l, hl, hr⟩

end HornFace
open HornFace
variable {X Y : SSet.{u}}

theorem fibration_exMap (p : X⟶Y) [Fibration p] : Fibration (exMap p) := by
 rw[modelCategoryQuillen.fibration_iff]; intro A B i h; rw[J, MorphismProperty.iSup_iff] at h
 obtain ⟨n, ⟨e⟩⟩ := h
 constructor; intro f g sq
 rename_i S Ttarget
 let T : exSimplex S ⦋n+1⦌:= SSet.yonedaEquiv (X := ex S) g
 have r : (horn.{u} (n+1) e).ι≫g = f≫ exMap p := sq.w.symm
 have K := ofExHorn_natural f p r.symm
 rw[show g = SSet.yonedaEquiv.symm T from (SSet.yonedaEquiv.symm_apply_apply g).symm,
     ofExHorn_ofSimplex] at K
 obtain ⟨l, w₁, w₂⟩ := HornFace.lift_subdivided_horn p e _ _ K
 refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm l, (extends_iff f l).mpr w₁.symm|>.symm, ?_⟩
 apply SSet.yonedaEquiv.injective
 erw[yonedaEquiv_comp, yonedaEquiv.apply_symm_apply]; exact w₂

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

namespace OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision

open _root_.CategoryTheory Limits SSet HomotopicalAlgebra MonoidalCategory SimplicialObject Function
open SSet.modelCategoryQuillen CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u

open HornFace Classical

variable {n : ℕ}
variable (e : Fin (n+2)) {k : SimplexCategory}
local notation "En" => ⦋n+1⦌
local notation "Cn" => HornFace (n:=En) e

def maxOrHornVertex (p : Face En) : Vertex En :=
  @ite _ (IsHornFace (i := En) e p) (Classical.propDecidable _) (Face.max p) e

def retractFace (c : Vertex k→o Face En) : Face k→o Face En :=
  Face.map (j := En) (i := k) (maxOrHornVertex e ∘ c)

def retractToHorn (c : Vertex k→o Face En) : Face k→o Cn := {
 toFun p := ⟨retractFace e c p, by
   by_contra h
   apply not_not_intro ?_ h

   obtain ⟨d, δ⟩ := exists_ne e
   let R : Finset (Vertex k) := p.val.filter (fun i => IsHornFace e (c i))
   have μ (x) (q : x ≠ e)(g : x ∈ (retractFace e c p).val) : ∃ j ∈ R, x ∈ (c j).val := by
      obtain ⟨i, w, v⟩ := (Face.mem_map _ p x).mp g
      change maxOrHornVertex e _ = x at v
      unfold maxOrHornVertex at v
      split at v
      case isTrue r=> exact ⟨i,Finset.mem_filter.mpr ⟨w,r⟩, v ▸ Face.max_mem (c i)⟩
      case isFalse => exact (q v.symm).elim
   by_cases S : R.Nonempty; swap
   · refine ⟨d, δ, fun m => ?_⟩; obtain ⟨i, h, _⟩ := μ d δ m; exact S ⟨i, h⟩
   let j := R.max' S
   obtain ⟨t, b, v⟩ := (Finset.mem_filter.mp (R.max'_mem S)).2
   refine ⟨t, b, fun s => ?_⟩
   obtain ⟨i, w, a⟩ := μ t b s; exact v ((show (c i).val ⊆ (c j).val from c.mono (Finset.le_max' _ _ w)) a)⟩
 monotone' := fun _ _ h => (retractFace e _).monotone h }

variable {X : SSet.{u}}
variable {m : SimplexCategoryᵒᵖ}

def hornFiller (g : hornSet (e := e)⟶ex X) : sdSimplex En ⟶ ex X where
 app m := ↾fun c => (orderNerveMap (retractToHorn e c.down)≫ ofExHorn g)
 naturality i j f := by
   apply ConcreteCategory.ext_apply; intro c
   change orderNerveMap (retractToHorn e (c.down.comp f.unop.toOrderHom)) ≫ ofExHorn g =
     sdMap f.unop≫ orderNerveMap (retractToHorn e c.down)≫ofExHorn g
   rw [← Category.assoc]; congr 1; rw [sdMap, orderNerveMap_comp]; congr 1
   apply DFunLike.ext; intro p; apply Subtype.ext; exact DFunLike.congr_fun (Face.comp f.unop.toOrderHom (maxOrHornVertex e ∘ c.down)) p

lemma hornFiller_restrict (g : hornSet (e := e)⟶ex X) :
   g≫ exUnit _ = (horn (n+1) e).ι≫ (SSet.yonedaEquiv (X := ex (ex X))).symm (hornFiller e g) := by
 refine (extends_iff _ _).mpr ?_
 apply HornFace.hom_ext; intro P
 rw [ofExHorn_restrict, ← Category.assoc, faceInclusion_comp]

 have := ofExHorn_restrict P g
 apply NatTrans.ext; funext k; apply ConcreteCategory.ext_apply; intro t

 let d := t.down
 let s : k.unop ⟶ P.val.simplex := SimplexCategory.Hom.mk (Face.max.comp t.down)
 let f : Vertex k.unop →o Face En := (Face.map P.val.inclusion.toOrderHom).comp t.down
 change sdMap s ≫ faceMap P g = orderNerveMap (retractToHorn e f)≫ ofExHorn g
 rw [← ofExHorn_restrict P g, ← Category.assoc]; congr 1
 rw[sdMap, faceInclusion, orderNerveMap_comp]; congr 1
 apply DFunLike.ext; intro m; apply Subtype.ext
 change Face.map P.val.inclusion.toOrderHom (Face.map s.toOrderHom m) = retractFace e f m
 have w(x : Vertex k.unop) :
     maxOrHornVertex e (f x) = P.val.inclusion.toOrderHom (Face.max (d x)) := by
   unfold maxOrHornVertex
   rw [ite_eq_left (show IsHornFace e (f x) from isHornFace_of_le P.prop (P.val.image_le _))]
   exact Face.max_map P.val.inclusion _
 rw [show retractFace e f = (Face.map P.val.inclusion.toOrderHom).comp (Face.map s.toOrderHom) from ?_]; rfl
 calc
  retractFace e f = Face.map (P.val.inclusion.toOrderHom ∘ s.toOrderHom) := congrArg Face.map (funext w)
  _ = _ := Face.comp _ _

end

end OAI.AlgebraicTopology.SimplicialSet.KanTest.Subdivision
