import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.CategoryTheory.DG.SimplicialTotal.AlgebraRealization
import OAI.Geometry.ExoticSphere.JetCharts.JetPolynomials
import OAI.Geometry.ExoticSphere.RestorationSquare.Denominators
import OAI.RepresentationTheory.Algebraic.ReductiveProducts

/-!
The telescope of an endomorphism is acyclic precisely when it acts locally nilpotently on
cohomology. Torus characters reduce graded adjoint nilpotence to degree zero.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Limits
open OAI.CategoryTheory.DGCat
open OAI.CategoryTheory.DG.SimplicialTotal

namespace AdNilpotence
variable {X Y Z : Cochain}

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    mapH (f ≫ g) x = mapH g (mapH f x) := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  rfl

lemma eventually_zero {I : Type} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ Cochain} {c : Cocone D} (hc : IsColimit c) :
    Chains.Acyclic c.pt ↔
      ∀ i (x : (D.obj i).coh), ∃ (j : I) (p : i ⟶ j), mapH (D.map p) x = 0 := by
  let h := isColimitOfPreserves (Chains.vectors ⋙ forget _) hc
  rw [Chains.acyclic_iff, subsingleton_iff_forall_eq 0]
  constructor
  · intro hz i x
    obtain ⟨x, hx, rfl⟩ := (D.obj i).surj x
    obtain ⟨y, hy⟩ := (c.pt.cl_eq0 (map_closed (c.ι.app i) hx)).mp (hz _)
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit h y
    replace hy := ((c.ι.app j).comm y).trans hy
    obtain ⟨k, p, q, eq⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff _ h (i := i) (j := j) (xi := x)
        (xj := (D.obj j).d y)).mp hy.symm
    refine ⟨k, p, ( (D.obj k).cl_eq0 (map_closed _ hx)).mpr ?_⟩
    exact ⟨D.map q y, ((D.map q).comm y).symm.trans eq.symm⟩

  · intro kill x
    obtain ⟨x, hx, rfl⟩ := c.pt.surj x
    obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit h x
    have eq : c.ι.app i ((D.obj i).d x) = c.ι.app i 0 :=
      ((c.ι.app i).comm x).trans (hx.trans (map_zero _).symm)
    obtain ⟨j, p, eq⟩ :=
      (Types.FilteredColimit.isColimit_eq_iff' h (i := i) ((D.obj i).d x) (0 : D.obj i)).mp eq
    have hy : (D.obj j).d (D.map p x) = 0 :=
      ((D.map p).comm x).symm.trans (eq.trans (map_zero (D.map p)))
    obtain ⟨k, q, hq⟩ := kill j ((D.obj j).cl _ hy)
    have a : mapH (c.ι.app j) ((D.obj j).cl _ hy) = 0 := by
      rw [← c.w q, map_comp, hq]
      exact map_zero (mapH (c.ι.app k)).map
    exact (c.pt.cl_congr (Chains.app_eq x (c.w p).symm)).trans a

def LocallyNilpotent (f : X ⟶ X) : Prop := ∀ x, ∃ n : ℕ, (mapH f)^[n] x = 0

variable {C : Type*} [Category* C]

abbrev sequence {Y : C} (f : Y ⟶ Y) : ℕ ⥤ C :=
  Functor.ofSequence (X := fun _ => Y) (fun _ => f)

lemma acyclic_iff_locallyNilpotent {Y : C} (f : Y ⟶ Y) (F : C ⥤ Cochain)
    {c : Cocone (sequence f ⋙ F)} (hc : IsColimit c) :
    Chains.Acyclic c.pt ↔ AdNilpotence.LocallyNilpotent (F.map f) := by

  have a i n p x :
      mapH ((sequence f ⋙ F).map (p : i ⟶ i+n)) x = (mapH (F.map f))^[n] x := by
    induction n with
    | zero =>
      rw [show p = 𝟙 _ from Subsingleton.elim .., (sequence f ⋙ F).map_id]
      obtain ⟨_, _, rfl⟩ := ((sequence f ⋙ F).obj i).surj x
      rfl
    | succ n ih =>
      rw [show p = homOfLE (Nat.le_add_right i n) ≫ homOfLE (Nat.le_add_right (i+n) 1)
            from Subsingleton.elim ..,
        Functor.map_comp, map_comp, ih, Function.iterate_succ_apply',
        Functor.comp_map,
        show (sequence f).map (homOfLE (Nat.le_add_right (i+n) 1)) = f from
          CategoryTheory.Functor.ofSequence_map_homOfLE_succ _ _]
      rfl
  rw [eventually_zero hc]
  constructor
  · intro h x
    obtain ⟨n, p, hp⟩ := h 0 x
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.zero_le n)
    exact ⟨n, (a _ _ p x).symm.trans hp⟩
  · intro h i x
    obtain ⟨n, hn⟩ := h x
    exact ⟨_, homOfLE (Nat.le_add_right i n), (a ..).trans hn⟩

lemma locallyNilpotent_tot {D : SimplexOp ⥤ Cochain} (f : D ⟶ D)
    (h : ∀ i, AdNilpotence.LocallyNilpotent (f.app i)) : AdNilpotence.LocallyNilpotent
      (realize.map f) := by
  let hc := colimit.isColimit (sequence f)
  refine (acyclic_iff_locallyNilpotent f realize (isColimitOfPreserves realize hc)).mp
    (SimplicialTotal.acyclic fun i => ?_)
  exact (acyclic_iff_locallyNilpotent f ((evaluation _ _).obj i)
    (isColimitOfPreserves ((evaluation _ _).obj i) hc)).mpr (h i)

end AdNilpotence
end RestorationSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace AdNilpotence

section
open OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic JetCharts

lemma regular : RegularGroup torusCoords := puncturedLine_regular.prod puncturedLine_regular

def regularGrading : AlgebraGrading torusCoords :=
  .ofAct regular.right ⟨fun _ => rfl, fun _ _ _ => rfl⟩

def torusAlgebra : Morita.DGAlgebra := underlyingAlgebra regularGrading

lemma torusAlgebra_nonzero : (1 : Morita.AlgebraCohomology torusAlgebra) ≠ 0 := by
  rw [← map_one (ofGraded regularGrading), ← map_zero (ofGraded regularGrading)]
  exact fun h => one_ne_zero
    ((map_one (ev 1)).symm.trans
      ((congrArg (ev 1) ((ofGraded_bijective regularGrading).1 h)).trans (map_zero _)))

def character (d : Degree) : Morita.AlgebraCohomology torusAlgebra :=
  ofGraded regularGrading ⟨fun z => RepresentationTheory.Graded.character z d,
      (character_poly d).coord⟩

lemma character_cancel (d) : AdNilpotence.character (-d) * AdNilpotence.character d = 1 := by
  rw [AdNilpotence.character, AdNilpotence.character, ← map_mul (ofGraded regularGrading),
      ← map_one (ofGraded regularGrading)]
  apply congrArg (ofGraded regularGrading)
  exact ev_ext (fun z =>
    show RepresentationTheory.Graded.character z (-d) * RepresentationTheory.Graded.character z d = 1 by rw [← character_add,neg_add_cancel,character_zero])

lemma character_gr (d) : Morita.Homogeneous d (AdNilpotence.character d).val :=
  ofGraded_gr.mpr ((mem_install regular.right).mpr fun z => ev_ext fun w =>
    show RepresentationTheory.Graded.character (w*z) d = RepresentationTheory.Graded.character z d * RepresentationTheory.Graded.character w d by rw [character_mul,mul_comm])

lemma torusAlgebra_comm (x y : Morita.AlgebraCohomology torusAlgebra) : Commute x y := by
  obtain ⟨x, rfl⟩ := (ofGraded_bijective regularGrading).2 x
  obtain ⟨y, rfl⟩ := (ofGraded_bijective regularGrading).2 y
  exact (Commute.all x y).map _

end

open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
variable {A B : Morita.DGAlgebra}

lemma character_adNilpotentDiagonal (n) :
    AdNilpotentDiagonal (character (Morita.CentralFractions.antidiagonal n)) :=
  (evenDiagonal_iff.mpr ⟨n, character_gr _⟩).adNilpotentDiagonal (torusAlgebra_comm _)

lemma adNilpotentDiagonal_of_inj {x : Morita.AlgebraCohomology A} (h : EvenDiagonal x)
    (f : Morita.AlgebraCohomology A →ₐ[ℂ] Morita.AlgebraCohomology B) (hf : Function.Injective f)
      (k : AdNilpotentDiagonal (f x)) :
    AdNilpotentDiagonal x := by
  have sem : Function.Semiconj f (fun y => x*y-y*x) (fun y => f x*y-y*f x) :=
    fun _ => by rw [map_sub,map_mul,map_mul]
  refine ⟨h, fun y => ?_⟩
  obtain ⟨n, hn⟩ := k.2 (f y)
  exact ⟨n, hf (((sem.iterate_right n) y).trans (hn.trans (map_zero _).symm))⟩

open scoped TensorProduct

private lemma outer_inj {X Y : Cochain} (y : Morita.Cohomology Y) (ne : y ≠ 0)
    (x z : Morita.Cohomology X) (e : Morita.crossProduct x y = Morita.crossProduct z y) : x =
      z := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ ne
  have h : x ⊗ₜ[ℂ] y = z ⊗ₜ[ℂ] y := Morita.Kunneth.tensorComparison_bijective.injective e

  let r : Morita.Cohomology Y →ₗ[ℂ] Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology X :=
    φ.smulRight LinearMap.id
  have := congrArg (TensorProduct.lift r.flip) h
  rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul] at this
  change φ y • x = φ y • z at this
  simpa [hφ] using this

lemma adNilpotentDiagonal_of_character (x : Morita.AlgebraCohomology A) (h : EvenDiagonal x) (n)
    (k : AdNilpotentDiagonal (Morita.tensorClass x
          (character (Morita.CentralFractions.antidiagonal n)))) : AdNilpotentDiagonal x := by
  have inj : Function.Injective (Morita.includeLeft A torusAlgebra).ring := by
    intro a b e
    rw [Morita.includeLeft_apply, Morita.includeLeft_apply] at e
    exact outer_inj _ torusAlgebra_nonzero a b e
  refine adNilpotentDiagonal_of_inj h _ inj ?_
  rw [Morita.includeLeft_apply]
  have b := character_adNilpotentDiagonal (-n)
  rw [show Morita.CentralFractions.antidiagonal (-n) = -Morita.CentralFractions.antidiagonal n by ext <;> simp [Morita.CentralFractions.antidiagonal]] at b
  have m := (adNilpotentDiagonal_one A).pair b
  have e :=
    pureTensor_mul (1 : Morita.AlgebraCohomology A) _ x
      (character (Morita.CentralFractions.antidiagonal n))
    (.inl (evenDiagonal_iff.mp b.1))
  rw [one_mul, character_cancel] at e
  rw [← e]
  refine m.mul k ?_
  unfold Commute SemiconjBy
  rw [pureTensor_mul _ _ _ _ (.inl (evenDiagonal_iff.mp b.1)),
    pureTensor_mul x _ 1 _ (.inr pure_one), (torusAlgebra_comm _ _).eq, one_mul, mul_one]

end AdNilpotence
end RestorationSquare

end

end OAI.Geometry.ExoticSphere

/-! Using telescope for a commutator, which passes through additive lax monoidal functors. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Limits
open OAI.CategoryTheory.DGCat
open OAI.CategoryTheory.DG.SimplicialTotal

namespace AdNilpotence
open MonoidalCategory
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable [MonoidalCategory C] [MonoidalCategory D]
variable {X : C}

def adjoint (m : X ⊗ X ⟶ X) (x : 𝟙_ C ⟶ X) : X ⟶ X :=
  ((λ_ _).inv ≫ x ▷ₘ X ≫ m) - ((ρ_ _).inv ≫ X ◁ₘ x ≫ m)

open Functor.LaxMonoidal

lemma map_adjoint (F : C ⥤ D) [F.Additive] [F.LaxMonoidal] (m : X ⊗ X ⟶ X) (x : 𝟙_ C ⟶ X) :
    F.map (adjoint m x) = adjoint (μ F X X ≫ F.map m) (Functor.LaxMonoidal.ε F ≫ F.map x) := by
  unfold adjoint
  simp only [F.map_sub, F.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, assoc,
    μ_natural_left_assoc, μ_natural_right_assoc, left_unitality_inv_assoc, right_unitality_inv_assoc]

end

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra
  OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra.MonoidObject

variable {A B : Morita.DGAlgebra}

def classOfCycle (A : Morita.DGAlgebra) (x : 𝟙_ Cochain ⟶ A.complex) : Morita.AlgebraCohomology A :=
  A.complex.cl (x (1 : ℂ)) (map_closed x rfl)

lemma classOfCycle_surj (a : Morita.AlgebraCohomology A) (h : Morita.Homogeneous 0 a.val) :
    ∃ x, classOfCycle A x = a := by
  obtain ⟨x, hx, k, e⟩ := A.complex.surj_G h
  let f : 𝟙_ Cochain ⟶ A.complex := {
    map := LinearMap.toSpanSingleton ℂ _ x
    preservesDegree i z hz := by
      change ℂ at z
      change z • x ∈ _
      by_cases g : i = 0
      · subst i; exact Submodule.smul_mem _ _ hx
      have : (z : ℂ) = 0 := TensorUnit.eq_zero_of_degree_ne_zero g hz
      rw [this, zero_smul]; exact Submodule.zero_mem _
    comm z := by
      change ℂ at z
      change LinearMap.toSpanSingleton ℂ _ x (0 : ℂ) = A.complex.d ((z : ℂ) • x)
      rw [map_smul, k, smul_zero, map_zero] }
  exact ⟨f, (A.complex.cl_congr (one_smul ℂ x)).trans e⟩

lemma classOfCycle_map (x : 𝟙_ Cochain ⟶ A.complex) (g : A ⟶ B) :
    (DerivedBimodule.quasiFunctorClass (ho g)).algebraMap (classOfCycle A x) =
      classOfCycle B (x ≫ asChain.map g) := by
  change (DerivedBimodule.quasiFunctorClass (ho g)).onCohomology _ = _
  rw [DerivedBimodule.quasiFunctorClass_ho, Morita.AlgebraMorphismClass.ofFunctor_onCohomology]
  rfl

private lemma cl_sub (X : Cochain) {u v w : X}
    (hu : X.d u = 0) (hv : X.d v = 0) (hw : X.d w = 0) (e : w = u-v) :
    X.cl w hw = X.cl u hu - X.cl v hv := by
  subst w
  exact map_sub X.onto ⟨u, hu⟩ ⟨v, hv⟩

lemma adjoint_locallyNilpotent (x : 𝟙_ Cochain ⟶ A.complex) :
    AdNilpotence.LocallyNilpotent (adjoint (productMap A) x) ↔ A.LocallyNilpotentCommutator
      (classOfCycle A x).val (classOfCycle A x).val := by
  let p := A.compPair () () ()
  let m := (classOfCycle A x).val
  have e : (mapH (adjoint (productMap A) x) : A.complex.coh → A.complex.coh) =
      fun y => p.H.e m y - p.H.e y m := by
    funext y
    obtain ⟨y, hy, rfl⟩ := A.complex.surj y
    refine cl_sub A.complex (p.deriv_closed (map_closed x (x := (1 : ℂ)) rfl) hy)
      (p.deriv_closed hy (map_closed x (x := (1 : ℂ)) rfl))
      (map_closed (adjoint _ x) hy) ?_
    change MonoidObject.chainMap (adjoint (productMap A) x) y = _
    have sub (f g : A.complex ⟶ A.complex) :
        MonoidObject.chainMap (f-g) y = MonoidObject.chainMap f y - MonoidObject.chainMap g y := rfl
    rw [adjoint, sub]
    simp only [chainMap_comp, chainMap_linv, chainMap_rinv, chainMap_right, chainMap_left,
        product_pureTensor]
    rfl
  rw [AdNilpotence.LocallyNilpotent, e]
  rfl

local instance : realize.Additive := Functor.additive_of_preserves_binary_products _

variable {X : SimplexOp ⥤ Morita.DGAlgebra}

/-- Realize a pointing of a simplicial DG algebra. -/
abbrev totalMap (f : (Functor.const SimplexOp).obj A ⟶ X) : A ⟶ realizeAlg.obj X :=
  inv (constantAugAlg.app A) ≫ realizeAlg.map f

lemma totalMap_chain (f : (Functor.const SimplexOp).obj A ⟶ X) (x : 𝟙_ Cochain ⟶ A.complex) :
    x ≫ asChain.map (totalMap f) =
      Functor.LaxMonoidal.ε realize ≫
        realize.map (constDiagram.map x ≫ Functor.whiskerRight f asChain) := by

  have e : asChain.map (inv (constantAugAlg.app A)) = inv (constAug.app A.complex) :=
    (IsIso.eq_inv_of_inv_hom_id (by
      change _ ≫ asChain.map (constantAugAlg.app A) = _
      rw [← asChain.map_comp, IsIso.inv_hom_id, asChain.map_id]))
  have q : x ≫ inv (constAug.app A.complex) =
      Functor.LaxMonoidal.ε realize ≫ realize.map (constDiagram.map x) := by
    rw [← cancel_mono (constAug.app A.complex), assoc, IsIso.inv_hom_id, assoc]
    change _ = inv (constAug.app _) ≫ (constDiagram ⋙ realize).map x ≫ _
    rw [constAug.naturality, IsIso.inv_hom_id_assoc, comp_id]; rfl
  rw [totalMap, asChain.map_comp, e, ← assoc, q, assoc, realize.map_comp]
  rfl

lemma adNilpotentDiagonal_zero (f : (Functor.const SimplexOp).obj A ⟶ X)
    (a : Morita.AlgebraCohomology A) (h : Morita.Homogeneous 0 a.val)
    (g : ∀ i, AdNilpotentDiagonal ((DerivedBimodule.quasiFunctorClass (ho (f.app i))).algebraMap
          a)) :
    AdNilpotentDiagonal ((DerivedBimodule.quasiFunctorClass (ho (totalMap f))).algebraMap a) := by
  refine ⟨(evenDiagonal_of _ h).map _, ?_⟩
  obtain ⟨x, rfl⟩ := classOfCycle_surj a h
  rw [classOfCycle_map, ← adjoint_locallyNilpotent, realizeAlg.product_obj, totalMap_chain,
      ← map_adjoint]
  apply locallyNilpotent_tot
  intro i
  have t := (g i).2
  erw [classOfCycle_map x (f.app i)] at t
  exact (adjoint_locallyNilpotent _).mpr t

end AdNilpotence
end RestorationSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Limits
open OAI.CategoryTheory.DGCat
open OAI.CategoryTheory.DG.SimplicialTotal

open MonoidalCategory
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight
local notation "K" => Functor.const SimplexOp
open Functor.LaxMonoidal

variable {A B C : Morita.DGAlgebra} {X : SimplexOp ⥤ Morita.DGAlgebra}

lemma algebraMap_whiskerRight_tensorClass (f : A ⟶ B) (x : Morita.AlgebraCohomology A) (y : Morita.AlgebraCohomology C) :
    (DerivedBimodule.quasiFunctorClass (ho (f ▷ₘ C))).algebraMap (Morita.tensorClass x y) =
      Morita.tensorClass ((DerivedBimodule.quasiFunctorClass (ho f)).algebraMap x) y := by

  change (DerivedBimodule.quasiFunctorClass (ho (f ▷ₘ C))).onCohomology
    (Morita.crossProduct x.val y.val) = Morita.crossProduct
    ((DerivedBimodule.quasiFunctorClass (ho f)).onCohomology x.val) y.val
  rw [DerivedBimodule.quasiFunctorClass_ho, Morita.AlgebraMorphismClass.ofFunctor_onCohomology,
      DerivedBimodule.quasiFunctorClass_ho, Morita.AlgebraMorphismClass.ofFunctor_onCohomology]

  obtain ⟨a, ha, ea⟩ := A.complex.surj x.val
  obtain ⟨b, hb, eb⟩ := C.complex.surj y.val
  rw [← ea, ← eb]
  let g := Morita.DGAlgebra.chainMap f
  exact (B.complex ⊗ C.complex).cl_congr (Tensor.map_prod g C.complex.id a b)

namespace AdNilpotence

def tensorMap (f : (K).obj A ⟶ X) (B) :
    (K).obj (A ⊗ B) ⟶ X ⊗ (K).obj B :=
  Functor.OplaxMonoidal.δ K A B ≫ f ▷ₘ (K).obj B

lemma tensorMap_app (f : (K).obj A ⟶ X) (B i) :
    (tensorMap f B).app i = (f.app i ▷ₘ B) :=
  id_comp _

def tensorComparison (X : SimplexOp ⥤ Morita.DGAlgebra) (B : Morita.DGAlgebra) :
    realizeAlg.obj X ⊗ B ⟶ realizeAlg.obj (X ⊗ (K).obj B) :=
  _ ◁ₘ inv (constantAugAlg.app B) ≫ μ realizeAlg X ((K).obj B)

instance (X : SimplexOp ⥤ Morita.DGAlgebra) (B : Morita.DGAlgebra) :
    IsIso (tensorComparison X B) := by
  unfold tensorComparison; infer_instance

private lemma tensorComparison_aux
    {I J : Type*} [Category* I] [Category* J] [MonoidalCategory I] [MonoidalCategory J]
    (G : I ⥤ J) [G.Monoidal] (F : J ⥤ I) [F.LaxMonoidal]
    (p : G ⋙ F ⟶ 𝟭 I) [IsIso p] [p.IsMonoidal] {A : I} {X : J} (f : G.obj A ⟶ X) (B : I) :
    (inv (p.app A) ≫ F.map f) ▷ₘ B ≫
        _ ◁ₘ inv (p.app B) ≫ μ F X (G.obj B)
      = inv (p.app _) ≫
        F.map (Functor.OplaxMonoidal.δ G A B ≫ f ▷ₘ G.obj B) := by
  have e : (inv (p.app A) ⊗ₘ inv (p.app B)) ≫
      μ F _ _ =
      inv (p.app _) ≫ F.map (Functor.OplaxMonoidal.δ G A B) := by
    erw [← cancel_mono (F.map (μ G A B)), assoc, assoc,
      Functor.Monoidal.map_δ_μ]
    erw [comp_id (inv (p.app _))]

    change _ ≫ μ (G ⋙ F) A B = _
    erw [← cancel_mono (p.app (A ⊗ B)), IsIso.inv_hom_id, assoc,
      NatTrans.IsMonoidal.tensor, tensorHom_comp_tensorHom_assoc,
      IsIso.inv_hom_id, IsIso.inv_hom_id, id_tensorHom,
      MonoidalCategory.whiskerLeft_id, id_comp]
    rfl
  erw [← tensorHom_def_assoc,
    ← tensorHom_comp_whiskerRight_assoc]
  erw [μ_natural_left F f ((G).obj B), ← assoc, e,
    F.map_comp, assoc]

lemma totalMap_tensorMap (f : (K).obj A ⟶ X) (B) :
    totalMap f ▷ₘ B ≫ tensorComparison X B = totalMap (tensorMap f B) :=
  tensorComparison_aux K realizeAlg constantAugAlg f B

lemma adNilpotentDiagonal_shift (f : (K).obj A ⟶ X) {x : Morita.AlgebraCohomology A}
    {y : Morita.AlgebraCohomology B}
    (h : Morita.Homogeneous 0 (Morita.tensorClass x y).val)
    (g : ∀ i, AdNilpotentDiagonal ((DerivedBimodule.quasiFunctorClass (ho (f.app i))).algebraMap x))
      (t : AdNilpotentDiagonal y) :
    AdNilpotentDiagonal (Morita.tensorClass ((DerivedBimodule.quasiFunctorClass
            (ho (totalMap f))).algebraMap x) y) := by
  rw [← algebraMap_whiskerRight_tensorClass]
  have := (WeakEq.iso (tensorComparison X B)).isIso
  apply adNilpotentDiagonal_of_inj ((evenDiagonal_of _ h).map _)
    (DerivedBimodule.quasiFunctorClass (ho (tensorComparison X B))).algebraMap (DerivedBimodule.quasiFunctorClass_iso _).algebraMap_bijective.1
  rw [← Morita.AlgebraMorphismClass.comp_algebraMap, ← DerivedBimodule.quasiFunctorClass_comp,
      ← ho_comp, totalMap_tensorMap]
  apply adNilpotentDiagonal_zero _ _ h
  intro i
  rw [tensorMap_app]
  erw [algebraMap_whiskerRight_tensorClass (f.app i)]
  exact (g i).pair t

end AdNilpotence
open AdNilpotence

lemma adNilpotentDiagonal_tot (f : (K).obj A ⟶ X) (x : Morita.AlgebraCohomology A)
    (h : EvenDiagonal x)
    (g : ∀ i, AdNilpotentDiagonal ((DerivedBimodule.quasiFunctorClass (ho (f.app i))).algebraMap
          x)) :
    AdNilpotentDiagonal ((DerivedBimodule.quasiFunctorClass (ho (inv (constantAugAlg.app A) ≫
            realizeAlg.map f))).algebraMap x) := by

  obtain ⟨n, gn⟩ := evenDiagonal_iff.mp h
  refine adNilpotentDiagonal_of_character _ (h.map _) (-n)
    (adNilpotentDiagonal_shift f ?_ g (character_adNilpotentDiagonal (-n)))
  rw [show (0 : Degree) = Morita.CentralFractions.antidiagonal n + Morita.CentralFractions.antidiagonal (-n) by rw [← Morita.CentralFractions.antidiagonal_add, add_neg_cancel]; rfl]
  exact gn.crossProduct (character_gr _)

end RestorationSquare

end

end OAI.Geometry.ExoticSphere
