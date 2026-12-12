import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import OAI.CategoryTheory.BigradedDG.Morita.GradedLines
import OAI.CategoryTheory.DG.Chains.Exactness
import OAI.CategoryTheory.DG.StableAbelian

/-!
Disk complexes give the factorization and lifting tests for cofibrations and trivial fibrations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace Chains

open MorphismProperty

/-- Cone on the identity. -/
@[implicit_reducible]
def identityCone : Cochain ⥤ Cochain where
  obj X := Cochain.bundle (X.id.cone)
  map f := Algebra.Graded.ExactComparison.coneMap f f (fun _ => rfl)
  map_id _ := CochainMap.eq_of_apply_eq fun _ => rfl
  map_comp _ _ := CochainMap.eq_of_apply_eq fun _ => rfl

lemma identityCone_acyclic (X : Cochain) : Acyclic (identityCone.obj X) :=
  X.id.quasiIso_iff_acyclic_cone.mp (CochainMap.quasiIso_id _)

def identityConeIncl : 𝟭 Cochain ⟶ identityCone where
  app X := X.id.coneInclusion
  naturality _ _ f := CochainMap.eq_of_apply_eq fun _ =>
    Prod.ext (by exact (map_zero f).symm) rfl

instance (X : Cochain) : Mono (identityConeIncl.app X) :=
  (mono_iff _).mpr fun _ _ h => congrArg Prod.snd h

open scoped ZeroObject

lemma mono_of_llp {X Y : Cochain} (f : X ⟶ Y) (h : tf.llp f) : Mono f := by
  let p : identityCone.obj X ⟶ 0 := 0
  have e : Epi p := inferInstanceAs (Epi (0 : identityCone.obj X ⟶ 0))
  have liftH :=
    h p ⟨e, weakEq_of_acyclic p (identityCone_acyclic _) (acyclic_of_zero (isZero_zero _))⟩
  have sq : CommSq (identityConeIncl.app X) f p 0 := ⟨(isZero_zero Cochain).eq_of_tgt ..⟩
  have lift : sq.HasLift := liftH.sq_hasLift sq
  have : Mono (f ≫ sq.lift) := by
    erw [sq.fac_left]
    exact inferInstanceAs (Mono (identityConeIncl.app X))
  exact mono_of_mono _ sq.lift

lemma tf_snd {X : Cochain} (w : Acyclic X) (Y : Cochain) :
    tf (biprod.snd : X ⊞ Y ⟶ Y) :=
  (tf_iff _).mpr ⟨inferInstance,
    (weakEq_g_iff (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact).mpr w⟩

set_option backward.isDefEq.respectTransparency false
open Category

def factor :
    FunctorialFactorizationData tf.llp tf where
  Z := {
    obj a := identityCone.obj a.left ⊞ a.right
    map φ := biprod.map (identityCone.map φ.left) φ.right
    map_id a := by apply biprod.hom_ext <;> simp
    map_comp φ ψ := by apply biprod.hom_ext <;> simp
    }

  i := {
    app a := biprod.lift (identityConeIncl.app a.left) a.hom
    naturality a b φ := by
      change φ.left ≫ _ = _ ≫ biprod.map _ _
      have e : φ.left ≫ identityConeIncl.app _ = _ := identityConeIncl.naturality φ.left
      apply biprod.hom_ext
      · simp [e]
      · simp
    }
  p := {
    app _ := biprod.snd
    naturality _ _ _ := biprod.map_snd _ _
    }
  fac := by ext; exact biprod.lift_snd _ _
  hi a := by
    change tf.llp (biprod.lift (identityConeIncl.app a.left) a.hom)
    have : Mono (biprod.lift (identityConeIncl.app a.left) a.hom ≫ biprod.fst) := by
      rw [biprod.lift_fst]
      infer_instance
    have := mono_of_mono (biprod.lift (identityConeIncl.app a.left) a.hom) biprod.fst
    exact mono_llp _
  hp a := tf_snd (identityCone_acyclic _) _

end Chains

end

end OAI.CategoryTheory.DG

/-! Exact colimits preserve quasi-isomorphisms. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace Chains

set_option backward.isDefEq.respectTransparency false

def d : vectors ⟶ vectors where
  app X := ModuleCat.ofHom X.d
  naturality _ _ f := by ext x; exact (f.comm x).symm

lemma d_sq (X : Cochain) : d.app X ≫ d.app X = 0 := by ext x; exact X.dd x

lemma acyclic_iff_exact (X : Cochain) :
    Acyclic X ↔ (ShortComplex.mk _ _ (d_sq X)).Exact := by
  rw [Acyclic, Cochain.acyclic_zero, ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  constructor
  · intro h x
    exact ⟨fun e => (X.cl_eq0 e).mp (h _), by rintro ⟨y, rfl⟩; exact X.dd _⟩
  · intro h a
    obtain ⟨x, e, rfl⟩ := X.surj a
    exact (X.cl_eq0 e).mpr ((h x).mp e)

variable {J : Type} [SmallCategory J]

private lemma exact_pointwise (S : ShortComplex (J ⥤ Vect))
    (h : ∀ j, (S.map ((evaluation J Vect).obj j)).Exact) :
    S.Exact := by
  simp only [ShortComplex.exact_iff_isZero_homology] at h ⊢
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext; funext j
  exact (IsZero.of_iso (h j) (S.mapHomologyIso ((evaluation J Vect).obj j)).symm).eq_of_src ..

variable [HasExactColimitsOfShape J Vect]

lemma acyclic_colimit {X : J ⥤ Cochain} {c : Cocone X} (hc : IsColimit c)
    (h : ∀ j, Acyclic (X.obj j)) : Acyclic c.pt := by
  rw [acyclic_iff_exact]
  let D := Functor.whiskerLeft X d
  let S := ShortComplex.mk D D (by
    apply NatTrans.ext; funext j; exact d_sq _)
  have s : S.Exact := exact_pointwise S fun j => (acyclic_iff_exact _).mp (h j)
  let hc' := isColimitOfPreserves vectors hc
  exact colim.exact_mapShortComplex s hc' hc' hc' (d.app _) (d.app _)
    (fun j => d.naturality _) (fun j => d.naturality _)

variable {X Y : J ⥤ Cochain}

open ShortComplex

private lemma stable_mono (f : X ⟶ Y) [Mono f] (w : ∀ j, WeakEq (f.app j)) :
    WeakEq (colim.map f) := by
  let := HasExactColimitsOfShape.domain_of_functor J vectors
  let S := ShortComplex.mk _ _ (cokernel.condition f)
  have s : S.ShortExact := by
    unfold S
    exact { exact := ShortComplex.exact_cokernel f }
  change WeakEq (S.map colim).f
  rw [weakEq_f_iff (s.map_of_exact colim)]
  refine acyclic_colimit (colimit.isColimit S.X₃) fun j => ?_
  exact (weakEq_f_iff (s.map_of_exact ((evaluation J Cochain).obj j))).mp (w j)

private lemma stable_epi (f : X ⟶ Y) [Epi f] (w : ∀ j, WeakEq (f.app j)) :
    WeakEq (colim.map f) := by
  let := HasExactColimitsOfShape.domain_of_functor J vectors
  let S := ShortComplex.mk _ _ (kernel.condition f)
  have s : S.ShortExact := by
    unfold S
    exact { exact := ShortComplex.exact_kernel f }
  change WeakEq (S.map colim).g
  rw [weakEq_g_iff (s.map_of_exact colim)]
  refine acyclic_colimit (colimit.isColimit S.X₁) fun j => ?_
  exact (weakEq_g_iff (s.map_of_exact ((evaluation J Cochain).obj j))).mp (w j)

open MorphismProperty

lemma weakEq_colim_map (f : X ⟶ Y) (w : ∀ j, WeakEq (f.app j)) :
    WeakEq (colim.map f) := by
  obtain ⟨Z, i, p, rfl, hi, hp⟩ := (factor.functorCategory J).factorizationData f
  have mi (j : J) : Mono (i.app j) := mono_of_llp _ (hi j)
  have ep (j : J) : Epi (p.app j) := ((tf_iff _).mp (hp j)).1
  have := NatTrans.mono_of_mono_app i
  have := NatTrans.epi_of_epi_app p
  have wp j := ((tf_iff _).mp (hp j)).2
  rw [colim.map_comp]
  exact WeakEq.comp (stable_mono _ (fun j => (WeakEq.left (wp j)).mp (w j)))
    (stable_epi _ wp)

instance : (equivs Cochain).IsStableUnderColimitsOfShape J where
  condition X Y c e h k f w g hg := by
    let i := h.coconePointUniqueUpToIso (colimit.isColimit X)
    let p := k.coconePointUniqueUpToIso (colimit.isColimit Y)
    have h' : g ≫ p.hom = i.hom ≫ colim.map f := by
      apply h.hom_ext
      intro j
      dsimp [p, i]
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc,
        ← Category.assoc, hg, Category.assoc,
        IsColimit.comp_coconePointUniqueUpToIso_hom]
      simp
    apply (WeakEq.left (WeakEq.iso p.hom)).mp
    rw [h']
    exact WeakEq.comp (WeakEq.iso _) (weakEq_colim_map f w)

instance : tf.IsStableUnderColimitsOfShape J where
  condition X Y c e h k f w g hg := by
    have (j : J) : Epi (f.app j) := ((tf_iff _).mp (w j)).1
    refine (tf_iff _).mpr ⟨colim.map_epi' f c k g hg, ?_⟩
    exact IsStableUnderColimitsOfShape.condition (W := equivs Cochain)
      X Y c e h k f (fun j => ((tf_iff _).mp (w j)).2) g hg

end Chains

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace Chains

open MorphismProperty

lemma equivs_eq :
    equivs Cochain = (isomorphisms _).inverseImage homologySet := by
  ext
  exact quasi_iff_map_iso _

instance : (equivs Cochain).IsStableUnderRetracts := by
  rw [equivs_eq]; infer_instance

instance : HasCofFactorization Cochain where
  tf := tf
  factor := ⟨⟨Chains.factor⟩⟩
  retract := by unfold tf; infer_instance

lemma trivialFib_iff {X Y : Cochain} (f : X ⟶ Y) :
    trivialFib Cochain f ↔ Epi f ∧ WeakEq f :=
  tf_iff _

lemma cof_iff {X Y : Cochain} (f : X ⟶ Y) :
    cof Cochain f ↔ Mono f :=
  ⟨mono_of_llp _, fun _ => mono_llp _⟩

lemma cof_eq : cof Cochain = monomorphisms Cochain := by
  ext; exact cof_iff _

lemma cofibrant (X : Cochain) : Cofibrant X := by
  unfold Cofibrant
  rw [cof_iff]
  constructor; intros; exact (IsZero.iff_id_eq_zero _ |>.mpr (initial.hom_ext _ _)).eq_of_tgt ..

instance : CofibrantUnit Cochain := ⟨cofibrant _⟩

instance : CofCategory Cochain where
  trivial _ _ _ h := ((trivialFib_iff _).mp h).2
  sat f _ := weakEq_of_ho_isIso f
  coprod := by
    rw [cof_eq]
    constructor
    intro J
    exact {
      condition X Y c e h k f w g hg :=
        ⟨IsStableUnderColimitsOfShape.condition (W := monomorphisms Cochain)
            X Y c e h k f (fun j => (w j).1) g hg,
          IsStableUnderColimitsOfShape.condition (W := equivs Cochain)
            X Y c e h k f (fun j => (w j).2) g hg⟩
    }
  push := by
    constructor
    intro _ _ _ _ i _ _ _ p h
    have := (cof_iff _).mp h.1
    exact ⟨(cof_iff _).mpr (push_mono p.flip), (push_weakEq_mono p.flip).mp h.2⟩

instance : LeftProper Cochain where
  cobase p h := by
    have := (cof_iff _).mp h
    exact (push_weakEq p).mp

end Chains

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits Preadditive
open scoped ZeroObject

universe v v' u u'

open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat MonoidalCategory
  BigradedDG.Morita.ShiftedRepresentable

namespace Chains

variable {i j k : Degree} {X : Cochain}

/-- The canonical tensor identification. -/
def tensorSingle (h : i + j = k) : lineComplex i ⊗ lineComplex j ≅ lineComplex k :=
  let f : lineComplex i ⊗ lineComplex j ⟶ lineComplex k := Tensor.lift (lineMul i j k h)
  have : IsIso f := (iso_iff f).mpr (TensorProduct.lid ℂ ℂ).bijective
  asIso f

theorem single_ext {f g : lineComplex i ⟶ X}
    (h : f (1 : ℂ) = g (1 : ℂ)) : f = g :=
  CochainMap.eq_of_apply_eq fun (x : ℂ) => by
    rw [← mul_one x, ← smul_eq_mul, CochainMap.map_smul, CochainMap.map_smul, h]

def ofCycle (x : X) (hx : x ∈ X.cx.cycles i) : lineComplex i ⟶ X where
  map := LinearMap.toSpanSingleton ℂ _ x
  preservesDegree j y hy := by
    by_cases h : j = i
    · subst j; exact Submodule.smul_mem _ _ hx.1
    rw [eq_zero_of_ne h hy, map_zero]
    exact Submodule.zero_mem _
  comm y := by
    change (0 : ℂ) • x = X.d ((y : ℂ) • x)
    rw [zero_smul, map_smul, show X.d x = 0 from hx.2, smul_zero]

theorem ofCycle_one (x : X) (hx : x ∈ X.cx.cycles i) :
    ofCycle x hx (1 : ℂ) = x := one_smul ℂ x

theorem oneCycle (i : Degree) : (1 : ℂ) ∈ (lineComplex i).cx.cycles i :=
  ⟨homogeneous_line _ _, rfl⟩

/-- Disk with upper component in degree i. -/
abbrev disk (i : Degree) : Cochain := identityCone.obj (lineComplex i)

theorem acyclic_disk (i : Degree) : Acyclic (disk i) := identityCone_acyclic _

namespace disk

abbrev incl (i : Degree) : lineComplex i ⟶ disk i := identityConeIncl.app _

theorem loc_iff (x : disk i) :
    x ∈ (disk i).G j ↔ x.1 ∈ (lineComplex i).G (j + step) ∧ x.2 ∈ (lineComplex i).G j :=
  (lineComplex i).id.mem_cone_component

theorem diff_eq (x : disk i) : (disk i).d x = (0, x.1) :=
  Prod.ext (neg_zero) (add_zero _)

/-- Elements one degree lower. -/
def of (x : X) (hx : x ∈ X.G (i - step)) : disk i ⟶ X where
  map := (LinearMap.toSpanSingleton ℂ _ x).coprod
    (LinearMap.toSpanSingleton ℂ _ (X.d x))
  preservesDegree j y hy := by
    change (y.1 : ℂ) • x + (y.2 : ℂ) • X.d x ∈ X.G j
    obtain ⟨h₁, h₂⟩ := (loc_iff y).mp hy
    apply Submodule.add_mem
    · by_cases h : j + step = i
      · exact Submodule.smul_mem _ _ (by rwa [← h, add_sub_cancel_right] at hx)
      rw [eq_zero_of_ne h h₁, zero_smul]
      exact Submodule.zero_mem _
    · by_cases h : j = i
      · exact Submodule.smul_mem _ _ (X.cx.d_mem_component (by rw [h, sub_add_cancel]) hx)
      rw [eq_zero_of_ne h h₂, zero_smul]
      exact Submodule.zero_mem _
  comm y := by
    rw [diff_eq]
    change (0 : ℂ) • x + (y.1 : ℂ) • X.d x = X.d ((y.1 : ℂ) • x + (y.2 : ℂ) • X.d x)
    rw [zero_smul, zero_add, map_add, map_smul, map_smul, X.dd, smul_zero, add_zero]

theorem incl_of_one (x : X) (hx : x ∈ X.G (i - step)) :
    of x hx (incl i (1 : ℂ)) = X.d x := by
  change (0 : ℂ) • x + (1 : ℂ) • X.d x = _
  rw [zero_smul, one_smul, zero_add]

def proj (h : j = i - step) : disk i ⟶ lineComplex j where
  map := LinearMap.fst ..
  preservesDegree k x hx := by
    change x.1 ∈ (lineComplex j).G k
    by_cases e : k = j
    · rw [e]; exact homogeneous_line _ _
    rw [eq_zero_of_ne (fun p => e ((eq_sub_iff_add_eq.mpr p).trans h.symm)) ((loc_iff x).mp hx).1]
    exact Submodule.zero_mem _
  comm x := by rw [diff_eq]; rfl

open StableAbelian

theorem ses (h : j = i - step) : ShortExact (incl i) (proj h) := by
  have : Epi (proj h) := (epi_iff _).mpr fun x => ⟨(x, 0), rfl⟩
  refine ⟨CochainMap.eq_of_apply_eq fun _ => rfl, { exact := ?_ }⟩
  rw [← ShortComplex.exact_map_iff_of_faithful _ vectors,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro (x : disk i)
  exact ⟨fun hx => ⟨x.2, Prod.ext hx.symm rfl⟩, by rintro ⟨_, rfl⟩; rfl⟩

end disk
end Chains

end

end OAI.CategoryTheory.DG
