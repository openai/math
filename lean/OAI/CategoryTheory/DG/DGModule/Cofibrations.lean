import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import OAI.CategoryTheory.DG.DGModule.Yoneda
import OAI.CategoryTheory.DG.ProjectiveCofibrations

/-!
Limits and colimits of DG modules are computed pointwise. Cokernels characterize cofibrations in the
projective structure.
-/

/-! Limits of dg modules are pointwise. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace DGModule
variable {A B : DG.DGCat} {M N P : DGModule A}

set_option backward.isDefEq.respectTransparency false

noncomputable def action (a b : A.Obj) :
    ev a ⋙ tensorLeft (A.homComplex a b) ⟶ ev b where
  app M := Tensor.lift (M.act a b)
  naturality _ _ f := by
    refine Chains.tensor_ext fun x y => ?_
    exact (f.linear x y).symm

variable {J : Type} [SmallCategory J] {X : J ⥤ DGModule A}

noncomputable def isLimitOfPointwise {c : Cone X}
    (h : ∀ a, IsLimit ((ev a).mapCone c)) : IsLimit c where
  lift s :=
    { app := fun a => (h a).lift ((ev a).mapCone s)
      linear := by
        intro a b x m
        apply Chains.limit_ext (h b)
        intro j
        have l (a) (m) :
            (c.π.app j).app a (((h a).lift ((ev a).mapCone s)) m) = (s.π.app j).app a m :=
          DFunLike.congr_fun ((h a).fac _ j) _
        refine (l b _).trans ?_
        erw [(s.π.app j).linear, ← l]
        exact ((c.π.app j).linear _ _).symm }
  fac s j := Hom.ext fun a => (h a).fac _ j
  uniq s f w := Hom.ext fun a =>
    (h a).uniq ((ev a).mapCone s) ((ev a).map f) fun j => congrArg (ev a).map (w j)

namespace Limit
variable (c : ∀ a, Cone (X ⋙ ev a))
    (hc : ∀ a, IsLimit (c a))

noncomputable def mapped (a b : A.Obj) : Cone (X ⋙ ev b) :=
  (Cone.postcompose (Functor.whiskerLeft X (action a b))).obj
    ((tensorLeft _).mapCone (c a))

noncomputable def act (a b : A.Obj) : Pairing (A.homComplex a b) (c a).pt (c b).pt :=
  (product _ _).post ((hc b).lift (mapped c a b))

lemma linear (a b : A.Obj) (j : J) (x y) :
    (c b).π.app j ((act c hc a b).e x y) =
      ((X.obj j).act a b).e x ((c a).π.app j y) :=
  DFunLike.congr_fun ((hc b).fac (mapped c a b) j) (Chains.tmul x y)

noncomputable def pt : DGModule A where
  C a := (c a).pt
  act := act c hc
  assoc' := by
    intros
    apply Chains.limit_ext (hc _)
    intro j
    rw [linear, linear, linear]
    exact (X.obj j).assoc' _ _ _
  unit := fun a x => Chains.limit_ext (hc _) fun j =>
    (linear c hc a a j _ x).trans ((X.obj j).unit _ _)

noncomputable def cone : Cone X where
  pt := pt c hc
  π := {
    app j := {
      app a := (c a).π.app j
      linear {a b} := linear c hc a b j }
    naturality _ _ f := Hom.ext fun a => ((c a).w f).symm }

noncomputable def isLimit : IsLimit (cone c hc) := isLimitOfPointwise hc

end Limit

instance : HasLimits (DGModule A) :=
  ⟨@fun _ _ => ⟨@fun _ =>
    ⟨⟨⟨_, Limit.isLimit _ (fun _ => limit.isLimit _)⟩⟩⟩⟩⟩

instance (a : A.Obj) : PreservesLimits (ev a) :=
  ⟨@fun _ _ => ⟨@fun X => preservesLimit_of_preserves_limit_cone
    (Limit.isLimit _ (fun _ => limit.isLimit _)) (limit.isLimit (X ⋙ ev a))⟩⟩

instance (f : A ⟶ B) : PreservesLimits (pull f) :=
  ⟨@fun _ _ => ⟨@fun _ => ⟨fun h => ⟨isLimitOfPointwise fun a =>
    isLimitOfPreserves (ev (f.obj a)) h⟩⟩⟩⟩

end DGModule

end

end OAI.CategoryTheory.DG

/-! Colimits of dg modules are pointwise. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace DGModule
variable {A B : DG.DGCat} {M N P : DGModule A}

set_option backward.isDefEq.respectTransparency false

variable {J : Type} [SmallCategory J] {X : J ⥤ DGModule A}

noncomputable def isColimitOfPointwise {c : Cocone X}
    (h : ∀ a, IsColimit ((ev a).mapCocone c)) : IsColimit c where
  desc s :=
    { app := fun a => (h a).desc ((ev a).mapCocone s)
      linear := by
        intro a b x m
        change (h b).desc ((ev b).mapCocone s) ((c.pt.act a b).e x m) =
          (s.pt.act a b).e x ((h a).desc ((ev a).mapCocone s) m)
        induction m using Chains.colimit_induction (h a) with
        | zero => erw [map_zero,map_zero,map_zero,map_zero]
        | add _ _ i k => erw [map_add,map_add,map_add,map_add,i,k]
        | leg j m =>
          have l (a) (m : (X.obj j).C a) :
              (h a).desc ((ev a).mapCocone s) ((c.ι.app j).app a m) = (s.ι.app j).app a m :=
            DFunLike.congr_fun ((h a).fac _ j) _
          change (h b).desc ((ev b).mapCocone s) ((c.pt.act a b).e x ((c.ι.app j).app a m)) =
            (s.pt.act a b).e x ((h a).desc ((ev a).mapCocone s) ((c.ι.app j).app a m))
          erw [← (c.ι.app j).linear, l, l]
          exact (s.ι.app j).linear x m }
  fac s j := Hom.ext fun a => (h a).fac _ j
  uniq s f w := Hom.ext fun a =>
    (h a).uniq ((ev a).mapCocone s) ((ev a).map f)
      fun j => congrArg (ev a).map (w j)

namespace Colimit
variable (c : ∀ a, Cocone (X ⋙ ev a))
    (hc : ∀ a, IsColimit (c a))

def act (a b : A.Obj) : Pairing (A.homComplex a b) (c a).pt (c b).pt :=
  (product _ _).post ((isColimitOfPreserves (tensorLeft _) (hc a)).desc
    ((Cocone.precompose (Functor.whiskerLeft X (action a b))).obj (c b)))

lemma linear (a b : A.Obj) (j : J) (x y) :
    (act c hc a b).e x ((c a).ι.app j y) =
      (c b).ι.app j (((X.obj j).act a b).e x y) :=
  DFunLike.congr_fun ((isColimitOfPreserves (tensorLeft _) (hc a)).fac
    ((Cocone.precompose (Functor.whiskerLeft X (action a b))).obj (c b)) j)
    (Chains.tmul x y)

def pt : DGModule A where
  C a := (c a).pt
  act := act c hc
  assoc' := by
    intro a b d x y m
    induction m using Chains.colimit_induction (hc a) with
    | zero => rw [map_zero,map_zero,map_zero]
    | add _ _ h k => rw [map_add,map_add,map_add,h,k]
    | leg j m =>
      rw [linear, linear, linear, (X.obj j).assoc']
  unit := fun a m => by
    change (act c hc a a).e _ m = m
    induction m using Chains.colimit_induction (hc a) with
    | zero => rw [map_zero]
    | add _ _ h k => rw [map_add,h,k]
    | leg j m => rw [linear,(X.obj j).unit]

noncomputable def cocone : Cocone X where
  pt := pt c hc
  ι := {
    app j := {
      app a := (c a).ι.app j
      linear {a b} x m := (linear c hc a b j x m).symm }
    naturality _ _ f := Hom.ext fun a => (c a).w f }

noncomputable def isColimit : IsColimit (cocone c hc) := isColimitOfPointwise hc

end Colimit

instance : HasColimits (DGModule A) :=
  ⟨@fun _ _ => ⟨@fun _ =>
    ⟨⟨⟨_, Colimit.isColimit _ (fun _ => colimit.isColimit _)⟩⟩⟩⟩⟩

instance (a : A.Obj) : PreservesColimits (ev a) :=
  ⟨@fun _ _ => ⟨@fun X => preservesColimit_of_preserves_colimit_cocone
    (Colimit.isColimit _ (fun _ => colimit.isColimit _)) (colimit.isColimit (X ⋙ ev a))⟩⟩

instance (f : A ⟶ B) : PreservesColimits (pull f) :=
  ⟨@fun _ _ => ⟨@fun _ => ⟨fun h => ⟨isColimitOfPointwise fun a =>
    isColimitOfPreserves (ev (f.obj a)) h⟩⟩⟩⟩

end DGModule

end

end OAI.CategoryTheory.DG

/-! The abelian category structure on dg modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace DGModule
variable {A B : DG.DGCat} {M N P : DGModule A}

set_option backward.isDefEq.respectTransparency false

lemma iso_iff (f : M ⟶ N) :
    IsIso f ↔ ∀ a, IsIso ((ev a).map f) := by
  refine ⟨fun _ _ => inferInstance, fun h => ?_⟩
  have fq (a) : Function.Injective (f.app a) :=
    ((Chains.iso_iff _).mp (h a)).injective
  refine ⟨⟨⟨fun a => inv ((ev a).map f), ?_⟩,
    Hom.ext fun a => IsIso.hom_inv_id ((ev a).map f), Hom.ext fun a => IsIso.inv_hom_id ((ev a).map f)⟩⟩
  intro a b x m
  have e (a) (n) : f.app a (inv ((ev a).map f) n) = n :=
    DFunLike.congr_fun (IsIso.inv_hom_id ((ev a).map f)) _
  apply fq
  erw [e, f.linear, e]

section
local instance : Zero (M ⟶ N) := ⟨⟨fun _ => 0,fun _ _ => (map_zero _).symm⟩⟩
local instance : Add (M ⟶ N) :=
  ⟨fun f g => ⟨fun a => (ev a).map f + (ev a).map g, by
    intro a b x m
    change f.app b _ + g.app b _ = (N.act a b).e x (f.app a m + g.app a m)
    rw [f.linear, g.linear, map_add]⟩⟩
local instance : Neg (M ⟶ N) :=
  ⟨fun f => ⟨fun a => -(ev a).map f, by
    intro a b x m
    change -(f.app b _) = (N.act a b).e x (-f.app a m)
    rw [f.linear, map_neg]⟩⟩

private abbrev homAdd (M N : DGModule A) : AddCommGroup (M ⟶ N) where
  zero := 0
  add := (· + ·)
  neg := (-·)
  add_assoc f g h := Hom.ext fun a => add_assoc ((ev a).map f) ((ev a).map g) ((ev a).map h)
  zero_add f := Hom.ext fun a => zero_add ((ev a).map f)
  add_zero f := Hom.ext fun a => add_zero ((ev a).map f)
  neg_add_cancel f := Hom.ext fun a => neg_add_cancel ((ev a).map f)
  add_comm f g := Hom.ext fun a => add_comm ((ev a).map f) ((ev a).map g)
  nsmul := nsmulRec
  zsmul := zsmulRec

end

instance : Preadditive (DGModule A) where
  homGroup := homAdd
  add_comp _ _ _ f g h := Hom.ext fun a =>
    Preadditive.add_comp _ _ _ ((ev a).map f) ((ev a).map g) ((ev a).map h)
  comp_add _ _ _ _ _ _ := Hom.ext fun _ => rfl

instance (a : A.Obj) : (ev a).Additive := ⟨by intros; rfl⟩

instance (f : A ⟶ B) : (pull f).Additive := ⟨by intros; rfl⟩

instance : Abelian (DGModule A) := by
  have : ∀ {M N : DGModule A} (f : M ⟶ N),
      IsIso (Abelian.coimageImageComparison f) := by
    intro M N f
    rw [iso_iff]
    intro a
    rw [Arrow.isIso_iff_isIso_of_isIso
      (Abelian.PreservesCoimageImageComparison.iso (ev a) f).hom]
    infer_instance
  apply Abelian.ofCoimageImageComparisonIsIso

def components (A : DG.DGCat) : DGModule A ⥤ Discrete A.Obj ⥤ Cochain :=
  (Discrete.functor ev).flip

instance : (components A).Faithful where
  map_injective h := Hom.ext fun a => NatTrans.congr_app h ⟨a⟩

instance : PreservesLimits (components A) :=
  preservesLimits_of_evaluation _ fun a =>
    inferInstanceAs (PreservesLimits (ev a.as))

instance : PreservesColimits (components A) :=
  preservesColimits_of_evaluation _ fun a =>
    inferInstanceAs (PreservesColimits (ev a.as))

instance : ReflectsLimits (components A) :=
  ⟨@fun _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms⟩

instance : ReflectsColimits (components A) :=
  ⟨@fun _ _ => reflectsColimitsOfShape_of_reflectsIsomorphisms⟩

instance : AB4 (DGModule A) where
  ofShape _ := HasExactColimitsOfShape.domain_of_functor _ (components A)

instance : AB5 (DGModule A) where
  ofShape _ _ _ := HasExactColimitsOfShape.domain_of_functor _ (components A)

lemma mono_iff (f : M ⟶ N) : Mono f ↔ ∀ a, Function.Injective (f.app a) :=
  ⟨fun _ a => (Chains.mono_iff ((ev a).map f)).mp inferInstance, fun h =>
    (components A).mono_of_mono_map (by
      have (_a : Discrete A.Obj) : Mono (((components A).map f).app _a) :=
        (Chains.mono_iff _).mpr (h _a.as)
      exact NatTrans.mono_of_mono_app _)⟩

lemma epi_iff (f : M ⟶ N) : Epi f ↔ ∀ a, Function.Surjective (f.app a) :=
  ⟨fun _ a => (Chains.epi_iff ((ev a).map f)).mp inferInstance, fun h =>
    (components A).epi_of_epi_map (by
      have (_a : Discrete A.Obj) : Epi (((components A).map f).app _a) :=
        (Chains.epi_iff _).mpr (h _a.as)
      exact NatTrans.epi_of_epi_app _)⟩

lemma trivialFib_iff_epi (f : M ⟶ N) : TrivialFibration f ↔ Epi f ∧ WeakEq f := by
  rw [TrivialFibration, epi_iff, weakEq_iff, forall_and]

end DGModule

end

end OAI.CategoryTheory.DG

/-! The projective homotopy theory of dg modules. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace DGModule
variable {A B : DG.DGCat} {M N P : DGModule A}

open MorphismProperty
set_option backward.isDefEq.respectTransparency false

@[implicit_reducible]
def freeFamily (A : DG.DGCat) : AdjunctionFamily (DGModule A) (fun _ : A.Obj => Cochain) where
  R := ev
  L := free
  adj := freeAdj

local instance (a : A.Obj) : PreservesColimitsOfShape ℕ ((freeFamily A).R a) :=
  inferInstanceAs (PreservesColimitsOfShape ℕ (ev a))

instance : HasCofFactorization (DGModule A) := (freeFamily A).projective

lemma trivialFib_iff (f : M ⟶ N) :
    trivialFib (DGModule A) f ↔ TrivialFibration f := by
  change (∀ a, trivialFib Cochain ((ev a).map f)) ↔ _
  simp only [Chains.trivialFib_iff, Chains.epi_iff]
  rfl

lemma generated {U : MorphismProperty (DGModule A)} (h : Cellular U)
    (g : ∀ a, cof Cochain ≤ U.inverseImage (free a)) :
    cof _ ≤ U := (freeFamily A).generated h g

lemma preservesCof_free (a : A.Obj) : PreservesCof (free a) :=
  (freeFamily A).preserves_leftClass a

lemma preservesCof_ev (a : A.Obj) : PreservesCof (ev a) := by
  apply generated (cellular_cof.pull (PreservesConnectedColimits.of_preserves (ev a)))
  intro b _ _ f hf
  have := (Chains.cof_iff _).mp hf
  exact (Chains.cof_iff ((tensorLeft (A.homComplex b a)).map f)).mpr (by infer_instance)

lemma mono_cof {f : M ⟶ N} (h : cof _ f) : Mono f :=
  (mono_iff _).mpr fun a =>
    (Chains.mono_iff _).mp ((Chains.cof_iff _).mp ((preservesCof_ev a).map h))

instance : CofCategory (DGModule A) :=
  cofCategory_detect ev (fun _ => PreservesConnectedColimits.of_preserves _) (fun _ _ _ => Iff.rfl)
    (fun _ _ _ h a => trivialFib_weakEq (h a)) preservesCof_ev

instance : LeftProper (DGModule A) where
  cobase p h w a :=
    LeftProper.cobase (p.map (ev a)) ((preservesCof_ev a).map h) (w a)

lemma free_iff (M : DGModule A) : Cofibrant M ↔ ProjectivelyCofibrant M := by
  constructor
  · intro h X Y p hp f
    have := h p ((trivialFib_iff _).mpr hp)
    let s : CommSq (initial.to X) (initial.to M) p f := ⟨initial.hom_ext ..⟩
    exact ⟨s.lift, s.fac_right⟩
  · intro h X Y p hp
    constructor
    intro _ f _
    obtain ⟨g, e⟩ := h p ((trivialFib_iff _).mp hp) f
    exact ⟨⟨⟨g, initial.hom_ext .., e⟩⟩⟩

lemma preservesTrivialCof_free (a : A.Obj) : PreservesTrivialCof (free a) :=
  ⟨DGModule.preservesCof_free a, fun _ _ _ h => ⟨(DGModule.preservesCof_free a).map h.1,
        homotopical_free a h.2⟩⟩

lemma trivial_generated {U : MorphismProperty (DGModule A)} (h : Cellular U)
    (g : ∀ a, cof Cochain ⊓ equivs Cochain ≤ U.inverseImage (free a)) :
    cof _ ⊓ equivs _ ≤ U :=

  le_trans ((freeFamily A).trivial_generated (fun a _ _ _ h => (weakEq_iff _).mp h a)
    (h.inf cellular_trivial) (fun _ _ _ t => t.2.2)
    (fun a _ _ _ k => ⟨g a _ k, (DGModule.preservesTrivialCof_free a).trivial _ k⟩))
    inf_le_left

universe v u
variable {D : Type u} [Category.{v} D] [HasColimitsOfSize.{0, 0} D] [HasCofFactorization D]
  {T : DGModule A ⥤ D}

lemma preservesCof_of_free (h : PreservesConnectedColimits T)
    (g : ∀ a, PreservesCof (free a ⋙ T)) : PreservesCof T :=
  generated (cellular_cof.pull h) g

lemma preservesTrivialCof_of_free [Relative D] [CofCategory D] (h : PreservesConnectedColimits T)
    (g : ∀ a, PreservesTrivialCof (free a ⋙ T)) : PreservesTrivialCof T where
  preservesCof := preservesCof_of_free h (fun a => (g a).preservesCof)
  trivial := trivial_generated (cellular_trivial.pull h) (fun a => (g a).trivial)

end DGModule

end

end OAI.CategoryTheory.DG

/-! Free module on a family. -/

namespace OAI.CategoryTheory.DG.DGModule

noncomputable section

open _root_.CategoryTheory Limits Category BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {A : DG.DGCat} (X : A.Obj → Cochain) {M : DGModule A}

def freeSum : DGModule A :=
  ∐ fun a => (free a).obj (X a)

def insertFreeSum (a) : X a ⟶ (freeSum X).C a :=
  (freeAdj a).unit.app (X a) ≫
    (ev a).map (Sigma.ι (fun b => (free b).obj (X b)) a)

def descFreeSum (v : ∀ a, X a ⟶ M.C a) : freeSum X ⟶ M :=
  Sigma.desc fun a => ((freeAdj a).homEquiv (X a) M).symm (v a)

lemma descFreeSum_fac (v : ∀ a, X a ⟶ M.C a) (a) :
    insertFreeSum X a ≫ (ev a).map (descFreeSum X v) = v a := by
  unfold insertFreeSum descFreeSum
  rw [assoc, ← Functor.map_comp, Sigma.ι_comp_desc]
  exact ((freeAdj a).homEquiv _ _).apply_symm_apply _

lemma freeSum_ext {f g : freeSum X ⟶ M}
    (h : ∀ a, insertFreeSum X a ≫ (ev a).map f = insertFreeSum X a ≫ (ev a).map g) :
    f = g := by
  refine Sigma.hom_ext _ _ fun a => ((freeAdj a).homEquiv _ _).injective ?_
  specialize h a
  unfold insertFreeSum at h
  simp only [assoc, ← Functor.map_comp] at h
  exact h

lemma projCof_freeSum : ProjectivelyCofibrant (freeSum X) := by
  intro P Q p hp f
  have h (a) :
      ∃ g, g ≫ (ev a).map p = insertFreeSum X a ≫ (ev a).map f := by
    have := Chains.cofibrant (X a) ((ev a).map p) (((trivialFib_iff _).mpr hp) a)
    let s : CommSq (initial.to _) (initial.to _) ((ev a).map p)
        (insertFreeSum X a ≫ (ev a).map f) := ⟨initial.hom_ext ..⟩
    exact ⟨s.lift, s.fac_right⟩
  choose g hg using h
  exact ⟨descFreeSum X g, freeSum_ext _ fun a => by
    rw [Functor.map_comp, ← assoc, descFreeSum_fac, hg]⟩

open MonoidalCategory
variable {P Q : DGModule (𝟙_ DG.DGCat)}

lemma act_for_scalar (x : ℂ) (m) : (P.act () ()).e x m = x • m := by
  conv_lhs =>
    rw [show x = x • ((𝟙_ DG.DGCat).unit ()) from (mul_one x).symm]
  rw [map_smul, LinearMap.smul_apply, P.unit]

def scalarMap (f : P.C () ⟶ Q.C ()) : P ⟶ Q where
  app _ := f
  linear x m := let z : ℂ := x; (congrArg f (act_for_scalar (P := P) x m)).trans
    ((map_smul f z m).trans (act_for_scalar (P := Q) x _).symm)

lemma iso_scalar_insertFreeSum (P : DGModule (𝟙_ DG.DGCat)) :
    IsIso (insertFreeSum P.C ()) := by
  let d := descFreeSum P.C (M := P) (fun _ => 𝟙 _)
  have e := descFreeSum_fac P.C (M := P) (fun _ => 𝟙 _) ()
  refine ⟨(ev (A := 𝟙_ DG.DGCat) ()).map d, e, ?_⟩
  let g : P ⟶ freeSum P.C := scalarMap (insertFreeSum P.C ())

  have h : d ≫ g = 𝟙 _ := by
    apply freeSum_ext
    rintro ⟨⟩
    rw [Functor.map_comp, ← assoc, e, id_comp]
    rfl
  exact congrArg (ev (A := 𝟙_ DG.DGCat) ()).map h

end

end OAI.CategoryTheory.DG.DGModule

/-! Cofibrations of dg modules, via cokernels. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex _root_.CategoryTheory MonoidalCategory
open scoped symmDiff

set_option backward.isDefEq.respectTransparency false

open DGModule _root_.CategoryTheory.Limits

namespace DGModule
open Category

namespace QuotientSquare

section
variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

lemma factor (i : X ⟶ Y) [Mono i] (f : Z ⟶ Y) (w : f ≫ cokernel.π i = 0) :
    ∃ g, g ≫ i = f :=
  let r := KernelFork.IsLimit.lift'
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i)) f w
  ⟨r.val, r.property⟩

lemma cartesian (j : X ⟶ Z) (i : X ⟶ Y) (p : Z ⟶ Y)
    (hj : j ≫ p = i) [Mono i]
    (q : cokernel j ⟶ cokernel i)
    (h : p ≫ cokernel.π i = cokernel.π j ≫ q) :
    IsPullback p (cokernel.π j) (cokernel.π i) q := by
  have : Mono j := mono_of_mono_fac hj
  let g := pullback.lift _ _ h
  have fst : g ≫ pullback.fst _ _ = p := pullback.lift_fst ..
  have snd : g ≫ pullback.snd _ _ = cokernel.π j := pullback.lift_snd ..
  have : Mono g := Preadditive.mono_of_cancel_zero g (by
    intro W z w
    obtain ⟨x, rfl⟩ := factor j z (by rw [← snd, ← assoc, w, zero_comp])
    have : x = 0 := by
      rw [← cancel_mono i, zero_comp, ← hj, ← assoc, ← fst, ← assoc, w]
      exact zero_comp
    rw [this, zero_comp])

  have : Epi g := by
    let a := pullback.fst (cokernel.π i) q
    let b := pullback.snd (cokernel.π i) q
    let e := pullback.fst b (cokernel.π j)
    let z := pullback.snd b (cokernel.π j)
    have hz : e ≫ b = z ≫ cokernel.π j := pullback.condition
    obtain ⟨x, hx⟩ := factor i (e ≫ a - z ≫ p) (by
      have ha : a ≫ cokernel.π i = b ≫ q := pullback.condition
      rw [Preadditive.sub_comp, assoc, ha, ← assoc, hz, assoc, assoc, h, sub_self])
    have hz' : (x ≫ j + z) ≫ g = e := by
      apply pullback.hom_ext
      · rw [assoc, fst, Preadditive.add_comp, assoc, hj, hx, sub_add_cancel]
      · rw [assoc, snd, Preadditive.add_comp, assoc, cokernel.condition, comp_zero,
          zero_add]
        exact hz.symm
    exact epi_of_epi_fac hz'
  have := isIso_of_mono_of_epi g
  exact IsPullback.of_iso_pullback ⟨h⟩ (asIso g) fst snd

end

variable {A : DG.DGCat} {X Y Z : DGModule A}

lemma cokernel_short (i : X ⟶ Y) [Mono i] :
    (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
  { exact := ShortComplex.exact_cokernel i }

lemma trivialFib_map (j : X ⟶ Z) (i : X ⟶ Y) (p : Z ⟶ Y) (tp : TrivialFibration p)
    (hj : j ≫ p = i) [Mono i]
    (q : cokernel j ⟶ cokernel i)
    (h : p ≫ cokernel.π i = cokernel.π j ≫ q) :
    TrivialFibration q := by
  obtain ⟨ep, wp⟩ := (trivialFib_iff_epi p).mp tp
  refine (trivialFib_iff_epi _).mpr ⟨epi_of_epi_fac h.symm, ?_⟩
  have : Mono j := mono_of_mono_fac hj
  let φ : ShortComplex.mk _ _ (cokernel.condition j) ⟶
      ShortComplex.mk _ _ (cokernel.condition i) :=
    ShortComplex.homMk (𝟙 X) p q ((id_comp i).trans hj.symm) h
  exact fun a => Chains.weakEq_right ((ev a).mapShortComplex.map φ)
    ((cokernel_short _).map_of_exact _) ((cokernel_short _).map_of_exact _)
    (WeakEq.id _) (wp a)

lemma cof_of_cokernel (i : X ⟶ Y) [Mono i] (hp : ProjectivelyCofibrant (cokernel i)) :
    cof _ i := by
  obtain ⟨Z, j, p, hj, cj, tp⟩ := MorphismProperty.factorizationData (cof _) (trivialFib _) i
  let q := cokernel.map j i (𝟙 _) p (by rw [hj, id_comp])
  have h : p ≫ cokernel.π i = cokernel.π j ≫ q := by simp [q]
  obtain ⟨s, hs⟩ := hp q (trivialFib_map j i p ((trivialFib_iff p).mp tp) hj q h) (𝟙 _)
  have sq := cartesian j i p hj q h
  let f := sq.lift (𝟙 _) (cokernel.π i ≫ s) (by rw [assoc, hs, id_comp, comp_id])
  have hf : f ≫ p = 𝟙 _ := sq.lift_fst ..
  have hd : f ≫ cokernel.π j = cokernel.π i ≫ s := sq.lift_snd ..
  have hi : i ≫ f = j := sq.hom_ext
    (by rw [assoc, hf, comp_id, hj])
    (by rw [assoc, hd, ← assoc, cokernel.condition, cokernel.condition, zero_comp])
  have r : RetractArrow i j :=
    ⟨Arrow.homMk (𝟙 _) f ((id_comp j).trans hi.symm),
      Arrow.homMk (𝟙 _) p ((id_comp i).trans hj.symm),
      Arrow.hom_ext _ _ (id_comp _) hf⟩
  exact MorphismProperty.of_retract r cj

end QuotientSquare

variable {A : DG.DGCat} {X Y : DGModule A}

lemma cof_iff_cokernel (i : X ⟶ Y) :
    cof _ i ↔ Mono i ∧ ProjectivelyCofibrant (cokernel i) := by
  refine ⟨fun ci => ⟨mono_cof ci, ?_⟩, fun ⟨_, h⟩ => QuotientSquare.cof_of_cokernel i h⟩
  intro M N p tp f
  have := ci p ((trivialFib_iff _).mpr tp)
  have s : CommSq 0 i p (cokernel.π i ≫ f) :=
    ⟨by rw [← assoc, cokernel.condition, zero_comp, zero_comp]⟩
  exact ⟨cokernel.desc _ s.lift s.fac_left, by
    rw [← cancel_epi (cokernel.π i), ← assoc, cokernel.π_desc, s.fac_right]⟩

lemma ProjectivelyCofibrant.transfer (e : X ≅ Y) (h : ProjectivelyCofibrant X) :
    ProjectivelyCofibrant Y := by
  intro M N p tp f
  obtain ⟨g, hg⟩ := h p tp (e.hom ≫ f)
  exact ⟨e.inv ≫ g, by rw [assoc, hg, e.inv_hom_id_assoc]⟩

lemma pushes_if_projCof (T : Cochain ⥤ DGModule A) [PreservesColimits T]
    (m : ∀ ⦃U V⦄ (f : U ⟶ V), Mono f → Mono (T.map f))
    (h : ∀ X, ProjectivelyCofibrant (T.obj X)) :
    PreservesCof T :=
  fun _ _ f i => (cof_iff_cokernel (T.map f)).mpr
    ⟨m f ((Chains.cof_iff f).mp i),
     ProjectivelyCofibrant.transfer (PreservesCokernel.iso T f) (h _)⟩

variable {B : DG.DGCat}

lemma pushes_if_free_projCof (T : DGModule B ⥤ DGModule A) [PreservesColimits T]
    (m : ∀ ⦃U V⦄ (f : U ⟶ V), Mono f → Mono (T.map f))
    (h : ∀ b X, ProjectivelyCofibrant (T.obj ((free b).obj X))) : PreservesCof T := by
  have (b : B.Obj) : (free b).IsLeftAdjoint := (freeAdj b).isLeftAdjoint
  refine preservesCof_of_free (PreservesConnectedColimits.of_preserves T) (fun b =>
    pushes_if_projCof _ ?_ (h b))
  intro U V f i
  exact m _ (mono_cof ((DGModule.preservesCof_free b).map ((Chains.cof_iff f).mpr i)))

lemma ProjectivelyCofibrant.map (T : DGModule B ⥤ DGModule A) [PreservesColimits T]
    (p : PreservesCof T)
    {M : DGModule B} (m : ProjectivelyCofibrant M) : ProjectivelyCofibrant (T.obj M) :=
  (free_iff _).mp (p.cofibrant ((free_iff _).mpr m))

end DGModule

end

end OAI.CategoryTheory.DG
