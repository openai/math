import Mathlib.CategoryTheory.Abelian.CommSq
import OAI.CategoryTheory.DG.TensorInterval
import OAI.CategoryTheory.FilteredDG.ComplexLimits
import OAI.CategoryTheory.FilteredDG.SplitTruncation

/-!
Compatible lifts at successive stages can be projected onto equal weights to give a filtered lift
against a trivial fibration.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredComplex

variable {A B C D : FilteredComplex} (f : A.underlying ⟶ B.underlying)

private lemma exists_diagonal (x : A.underlying) :
    ∃ y, ∀ w, B.filtration.component w y =
      B.filtration.component w (f (A.filtration.component w x)) := by
  induction x using A.filtration.induction with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, by intro w; rw [map_add, map_add, map_add, map_add, ha, hb]⟩
  | weight v x hx =>
    refine ⟨B.filtration.component v (f x), fun w => ?_⟩
    by_cases e : v = w
    · subst w; rw [B.filtration.component_of (B.filtration.component_mem ..), A.filtration.component_of hx]
    · rw [B.filtration.component_complementWeight (B.filtration.component_mem ..) e,
        A.filtration.component_complementWeight hx e, map_zero, map_zero]

variable (A B)

private def diagonalMap : A.underlying →ₗ[ℂ] B.underlying where
  toFun x := (exists_diagonal f x).choose
  map_add' x y := by
    refine B.filtration.eq_of_component (fun w => ?_)
    rw [map_add, (exists_diagonal f x).choose_spec, (exists_diagonal f y).choose_spec,
      (exists_diagonal f _).choose_spec, map_add, map_add, map_add]
  map_smul' r x := by
    refine B.filtration.eq_of_component (fun w => ?_)
    rw [map_smul, (exists_diagonal f x).choose_spec, (exists_diagonal f _).choose_spec,
      map_smul, map_smul, map_smul]
    rfl

private lemma diagonalMap_eq (x) (w) :
    B.filtration.component w (diagonalMap A B f x) =
      B.filtration.component w (f (A.filtration.component w x)) :=
  (exists_diagonal f x).choose_spec w

lemma mem_components (S : Submodule ℂ A.underlying) {x}
    (h : ∀ w, A.filtration.component w x ∈ S) : x ∈ S := by
  obtain ⟨s, hs⟩ := A.filtration.component_total x
  rw [← hs s le_rfl]
  exact S.sum_mem (fun w _ => h w)

def average : A.underlying ⟶ B.underlying where
  map := diagonalMap A B f
  preservesDegree i x hx := by
    refine mem_components B _ fun w => ?_
    rw [diagonalMap_eq]
    exact (B.filtration.projector w).preservesDegree (f.preservesDegree
        ((A.filtration.projector w).preservesDegree hx))
  comm x := by
    refine B.filtration.eq_of_component (fun w => ?_)
    have d (C : FilteredComplex) y :
        C.filtration.component w (C.underlying.d y) = C.underlying.d (C.filtration.component w y) :=
      (C.filtration.projector w).comm y
    change B.filtration.component w (diagonalMap A B f (A.underlying.d x)) =
      B.filtration.component w (B.underlying.d (diagonalMap A B f x))
    rw [d B, diagonalMap_eq, diagonalMap_eq, d A,
      show f (A.underlying.d _) = B.underlying.d _ from f.comm _, d B]
    rfl

lemma average_eq (x) (w) :
    B.filtration.component w (average A B f x) =
      B.filtration.component w (f (A.filtration.component w x)) :=
  diagonalMap_eq ..

lemma average_filteredMap (h : ∀ n x, x ∈ A.filtration.F n → f x ∈ B.filtration.F n) :
    PreservesFiltration A.filtration B.filtration (average A B f) where
  weightOperator x := by
    refine B.filtration.eq_of_component (fun w => ?_)
    have d (C : FilteredComplex) y :
        C.filtration.component w (C.filtration.weightOperator y) = eigenvalue w • C.filtration.component w y := by
      have t : PreservesFiltration C.filtration C.filtration C.filtration.weightOperator :=
        ⟨fun _ => rfl, C.filtration.weightOperator_mem⟩
      rw [t.component]
      exact mem_eigenspace.mp (C.filtration.component_mem ..)
    rw [d B, average_eq, average_eq, d A, map_smul, map_smul]
  mem := fun n x hx => mem_components B _ fun w => by
    rw [average_eq]
    exact B.filtration.component_stage _ (h n _ (A.filtration.component_stage _ hx))

variable {A B}

lemma pre_average (g : C ⟶ A) (k : C ⟶ B)
    (e : ∀ x, f (g.underlying x) = k.underlying x) (x) : average A B f (g.underlying x) =
      k.underlying x := by
  refine B.filtration.eq_of_component (fun w => ?_)
  rw [average_eq, g.filteredMap.component, e, k.filteredMap.component,
    k.filteredMap.component, C.filtration.component_of (C.filtration.component_mem ..)]

lemma post_average (g : B ⟶ C) (k : A ⟶ C)
    (e : ∀ x, g.underlying (f x) = k.underlying x) (x) : g.underlying (average A B f x) =
      k.underlying x := by
  refine C.filtration.eq_of_component (fun w => ?_)
  rw [g.filteredMap.component, average_eq, ← g.filteredMap.component, e, k.filteredMap.component,
    k.filteredMap.component, A.filtration.component_of (A.filtration.component_mem ..)]

end FilteredComplex

end

end OAI.CategoryTheory.FilteredDG

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredComplex

variable {A B C D : FilteredComplex}

def trivialFib : MorphismProperty FilteredComplex :=
  fun _ _ p => ∀ n, DG.trivialFib Cochain ((stage n).map p)

instance : FilteredComplex.trivialFib.RespectsIso := by
  have e : FilteredComplex.trivialFib = ⨅ n, (DG.trivialFib Cochain).inverseImage (stage n) := by
    ext; rw [MorphismProperty.iInf_iff]; rfl
  rw [e]
  infer_instance

/-- Strict injection. -/
structure StrictMono (i : A ⟶ B) : Prop where
  injective : Function.Injective i.underlying
  reflects {n x} : i.underlying x ∈ B.filtration.F n → x ∈ A.filtration.F n

lemma StrictMono.mono {i : A ⟶ B} (h : StrictMono i) (n) :
    Mono ((stage n).map i) :=
  (Chains.mono_iff _).mpr fun _ _ e => Subtype.ext
    (h.injective (congrArg (fun y : (stage n).obj B => y.val) e))

namespace FilteredLifting

abbrev stageSucc (A : FilteredComplex) (n : ℕ) : (stage n).obj A ⟶ (stage (n+1)).obj A :=
  A.filtration.sequence.map (homOfLE (Nat.le_succ n))

lemma pull {i : A ⟶ B} (hi : StrictMono i) (n) :
    IsPullback (stageSucc A n) ((stage n).map i) ((stage (n+1)).map i) (stageSucc B n) := by
  have := hi.mono n
  refine IsPullback.mk' rfl (fun _ _ _ _ => (cancel_mono ((stage n).map i)).mp) ?_
  intro T a b e
  have q (x) : i.underlying (a x).val = (b x).val :=
    congrArg (fun y : (stage (n+1)).obj B => y.val) (DFunLike.congr_fun e x)
  let g : T ⟶ A.underlying := a ≫ (show _ ⟶ A.underlying from (A.filtration.stage (n+1)).inclusion)
  exact ⟨DGCat.Subcomplexes.into (A.filtration.stage n) g (fun x =>
    hi.reflects (show i.underlying (a x).val ∈ _ from (q x).symm ▸ (b x).property)),
    rfl, DFunLike.ext _ _ (fun x => Subtype.ext (q x))⟩

lemma lift_of_pullback {P Q U V X Y : Cochain} {t : P ⟶ U} {l : P ⟶ V} {r : U ⟶ Q} {b : V ⟶ Q}
    (s : IsPullback t l r b) [Mono r]
    {p : X ⟶ Y} (hp : DG.trivialFib Cochain p)
    (g : Q ⟶ Y) (u : U ⟶ X) (v : V ⟶ X)
    (hu : u ≫ p = r ≫ g) (hv : v ≫ p = b ≫ g)
    (w : t ≫ u = l ≫ v) :
    ∃ h, h ≫ p = g ∧ r ≫ h = u ∧ b ≫ h = v := by
  have : Mono (pushout.desc r b s.w) :=
    (IsPushout.of_hasPushout _ _).mono_of_isPullback_of_mono s _
      (pushout.inl_desc ..) (pushout.inr_desc ..)
  have : HasLiftingProperty (pushout.desc r b s.w) p :=
    (Chains.cof_iff _).mpr inferInstance p hp
  have sq : CommSq (pushout.desc u v w) (pushout.desc r b s.w) p g := by
    constructor
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, hu]
    · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, hv]
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · exact (pushout.inl_desc_assoc r b s.w sq.lift).symm.trans
      (by rw [sq.fac_left, pushout.inl_desc])
  · exact (pushout.inr_desc_assoc r b s.w sq.lift).symm.trans
      (by rw [sq.fac_left, pushout.inr_desc])

variable {f : A ⟶ C} {i : A ⟶ B} {p : C ⟶ D} {g : B ⟶ D}

abbrev StageLift (s : CommSq f i p g) (n) := (s.map (stage n)).LiftStruct

lemma extendLift (hi : StrictMono i) (hp : FilteredComplex.trivialFib p) (s : CommSq f i p g) (n)
    (a : StageLift s n) :
    ∃ b : StageLift s (n+1), stageSucc B n ≫ b.l = a.l ≫ stageSucc C n := by
  have := hi.mono (n+1)
  obtain ⟨l, q, k, e⟩ := lift_of_pullback (pull hi n) (hp (n+1)) ((stage (n+1)).map g)
    ((stage (n+1)).map f) (a.l ≫ stageSucc C n) (s.map (stage (n+1))).w
    (congrArg (fun x => x ≫ stageSucc D n) a.fac_right)
    (congrArg (fun x => x ≫ stageSucc C n) a.fac_left.symm)
  exact ⟨⟨l, k, q⟩, e⟩

lemma compatibleStageLifts (hi : StrictMono i) (hp : FilteredComplex.trivialFib p)
    (s : CommSq f i p g) :
    ∃ a : ∀ n, StageLift s n, ∀ n, stageSucc B n ≫ (a (n+1)).l = (a n).l ≫ stageSucc C n := by
  have : HasLiftingProperty ((stage 0).map i) ((stage 0).map p) :=
    (Chains.cof_iff _).mpr (hi.mono 0) _ (hp 0)
  have sq := s.map (stage 0)
  let a : ∀ n, StageLift s n :=
    Nat.rec ⟨sq.lift, sq.fac_left, sq.fac_right⟩ (fun n b => (extendLift hi hp s n b).choose)
  exact ⟨a, fun n => (extendLift hi hp s n (a n)).choose_spec⟩

lemma hasLift (hi : StrictMono i) (hp : FilteredComplex.trivialFib p) (s : CommSq f i p g) :
    s.HasLift := by
  obtain ⟨a, e⟩ := compatibleStageLifts hi hp s
  let k (n) : B.filtration.sequence.obj n ⟶ C.underlying :=
    (a n).l ≫ C.filtration.tower.ι.app n
  have q (n) : stageSucc B n ≫ k (n+1) = k n :=
    congrArg (fun x => x ≫ C.filtration.tower.ι.app (n+1)) (e n)
  have w (n m) (h : n ≤ m) :
      B.filtration.sequence.map (homOfLE h) ≫ k m = k n := by
    induction h with
    | refl => rfl
    | @step m h ih =>
      exact (congrArg (fun x => B.filtration.sequence.map (homOfLE h) ≫ x) (q m)).trans ih
  let t : Cocone B.filtration.sequence :=
    ⟨C.underlying, ⟨k, fun _ _ d => w _ _ d.le⟩⟩
  let l := B.filtration.towerColimit.desc t
  have r (n) (x : B.filtration.sequence.obj n) : l x.val = ((a n).l x).val :=
    DFunLike.congr_fun (B.filtration.towerColimit.fac t n) x
  refine ⟨⟨⟨⟨_, average_filteredMap B C l ?_⟩, ?_, ?_⟩⟩⟩
  · intro n x hx
    exact r n ⟨x, hx⟩ ▸ ((a n).l ⟨x, hx⟩).property

  · refine val_ext (pre_average l i f ?_)
    intro x
    obtain ⟨n, hx⟩ := A.filtration.exhaustive x
    exact (r n ((stage n).map i ⟨x, hx⟩)).trans
      (congrArg (fun y : (stage n).obj C => y.val)
        (DFunLike.congr_fun (a n).fac_left ⟨x, hx⟩))
  · refine val_ext (post_average l p g ?_)
    intro x
    obtain ⟨n, hx⟩ := B.filtration.exhaustive x
    exact (congrArg p.underlying (r n ⟨x, hx⟩)).trans
      (congrArg (fun y : (stage n).obj D => y.val)
        (DFunLike.congr_fun (a n).fac_right (⟨x, hx⟩ : (stage n).obj B)))

end FilteredLifting

lemma StrictMono.lifts {i : A ⟶ B} (h : StrictMono i) : FilteredComplex.trivialFib.llp i :=
  fun _ _ _ hp => ⟨FilteredLifting.hasLift h hp⟩

open scoped ZeroObject

lemma trivialFib_split (p : A ⟶ B) (hp : FilteredComplex.trivialFib p) : ∃ f, f ≫ p = 𝟙 _ := by
  let O : FilteredComplex := ⟨_, WeightFiltration.plain 0⟩
  let j (X : FilteredComplex) : O ⟶ X :=
    ⟨0, ⟨fun _ => (map_zero _).symm, fun _ _ _ => Submodule.zero_mem _⟩⟩
  have z (x : O.underlying) : x = 0 :=
    DFunLike.congr_fun (show 𝟙 O.underlying = 0 from (isZero_zero Cochain).eq_of_src ..) x
  have h : StrictMono (j B) := ⟨fun x y _ => (z x).trans (z y).symm, fun _ => trivial⟩
  have := h.lifts p hp
  have sq : CommSq (j A) (j B) p (𝟙 _) :=
    ⟨hom_ext ((isZero_zero Cochain).eq_of_src ..)⟩
  exact ⟨sq.lift, sq.fac_right⟩

end FilteredComplex

end

end OAI.CategoryTheory.FilteredDG

/-!
## Tensoring with plain complexes

As a functor of a plain left factor, tensor preserves colimits and sends monos to tight
injections.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredComplex

open MonoidalCategory

variable (A : FilteredComplex)

def tensorPlain : Cochain ⥤ FilteredComplex := plain ⋙ tensorRight A

lemma tensorPlain_prod (x : X) {y} {n} (hy : y ∈ A.filtration.F n) :
    (product X A.underlying).e x y ∈ ((tensorPlain A).obj X).filtration.F n :=
  (WeightFiltration.plain X).product_mem_tensorStage A.filtration (Nat.zero_add n).le trivial hy

@[elab_as_elim]
lemma tensorPlain_ind {n} {z : (X ⊗ A.underlying).V}
    (h : z ∈ ((tensorPlain A).obj X).filtration.F n) {P : (X ⊗ A.underlying).V → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (pair : ∀ x y, y ∈ A.filtration.F n → P ((product X A.underlying).e x y)) : P z :=
  (WeightFiltration.plain X).tensorStage_ind A.filtration n zero add (fun i j e x y _ hy =>
    pair x y (A.filtration.F_mono (show j ≤ n by omega) hy)) z h

lemma tensorPlain_strictMono (f : X ⟶ Y) [Mono f] : StrictMono ((tensorPlain A).map f) := by
  obtain ⟨a, ha⟩ := f.map.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((Chains.mono_iff _).mp inferInstance))
  let r : (Y ⊗ A.underlying).V →ₗ[ℂ] (X ⊗ A.underlying).V := TensorProduct.map a LinearMap.id
  have inv : Function.LeftInverse r ((tensorPlain A).map f).underlying := by
    intro x
    change ((TensorProduct.map a LinearMap.id).comp (TensorProduct.map f.map LinearMap.id)) x = x
    rw [← TensorProduct.map_comp, ha, LinearMap.id_comp, TensorProduct.map_id]
    rfl
  refine ⟨inv.injective, ?_⟩
  have m {n} (z : (Y ⊗ A.underlying).V) (hz : z ∈ ((tensorPlain A).obj Y).filtration.F n) :
      r z ∈ ((tensorPlain A).obj X).filtration.F n := by
    refine tensorPlain_ind A hz ?_ ?_ (fun x _ h => tensorPlain_prod A (a x) h)
    · rw [map_zero]
      exact zero_mem _
    · intro _ _ hx hy; rw [map_add]; exact add_mem hx hy
  intro n x h
  exact inv x ▸ m _ h

lemma tensorPlain_colimit_filteredMap {F : J ⥤ Cochain} {s : Cocone F} (hs : IsColimit s)
    {B : FilteredComplex} (f : (((tensorPlain A).obj s.pt).underlying ⟶ B.underlying))
    (h : ∀ j, PreservesFiltration ((tensorPlain A).obj (F.obj j)).filtration B.filtration
      (((tensorPlain A).map (s.ι.app j)).underlying ≫ f)) :
    PreservesFiltration ((tensorPlain A).obj s.pt).filtration B.filtration f where
  weightOperator := by
    have hc := isColimitOfPreserves (tensorRight A.underlying) hs
    have e :
        ((tensorPlain A).obj s.pt).filtration.weightOperator ≫ f = f ≫
          B.filtration.weightOperator := by
      refine hc.hom_ext fun j => DFunLike.ext _ _ fun x => ?_
      exact (congrArg f (((tensorPlain A).map (s.ι.app j)).filteredMap.weightOperator x)).symm.trans
        ((h j).weightOperator x)
    exact DFunLike.congr_fun e
  mem := by
    intro n z hz
    refine tensorPlain_ind A hz ?_ ?_ ?_
    · rw [map_zero]; exact zero_mem _
    · intro _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro x y hy
      induction x using Chains.colimit_induction hs with
      | zero =>
        rw [map_zero, LinearMap.zero_apply, map_zero]
        exact zero_mem _
      | add x z hx hz =>
        rw [map_add, LinearMap.add_apply, map_add]
        exact add_mem hx hz
      | leg j u =>
        exact (h j).mem (tensorPlain_prod A u hy)

instance : PreservesColimitsOfSize.{0, 0} (tensorPlain A) := by
  refine ⟨fun {_} _ => ⟨fun {_} => ⟨fun {s} hs => ?_⟩⟩⟩
  have hc : IsColimit (total.mapCocone ((tensorPlain A).mapCocone s)) :=
    isColimitOfPreserves (tensorRight A.underlying) hs
  refine ⟨⟨fun t => ⟨hc.desc (total.mapCocone t), ?_⟩,
    fun t j => hom_ext (hc.fac (total.mapCocone t) j),
    fun t m hm => hom_ext (hc.uniq (total.mapCocone t) m.underlying
      (fun j => congrArg Map.underlying (hm j)))⟩⟩
  refine tensorPlain_colimit_filteredMap A hs _ fun j => ?_
  exact (hc.fac (total.mapCocone t) j).symm ▸ (t.ι.app j).filteredMap

variable (n : ℕ)

abbrev tensorStageIncl (X : Cochain) :
    X ⊗ (stage n).obj A ⟶ ((tensorPlain A).obj X).underlying :=
  (tensorLeft X).map ((stageNaturalPiece n).inc.app A)

abbrev tensorStageMap : tensorRight ((stage n).obj A) ⟶ tensorPlain A ⋙ stage n where
  app X := DGCat.Subcomplexes.into (((tensorPlain A).obj X).filtration.stage n)
    (tensorStageIncl A n X) (fun z => by
      induction z using Tensor.induction with
      | _zero => rw [map_zero]; exact zero_mem _
      | _add a b ha hb => rw [map_add]; exact add_mem ha hb
      | _prod x y => exact tensorPlain_prod A x y.property)
  naturality X Y f := Chains.tensor_ext fun _ _ => Subtype.ext rfl

lemma tensorStageMap_iso (X : Cochain) : IsIso ((tensorStageMap A n).app X) := by
  have : Mono ((stageNaturalPiece n).inc.app A) :=
    (Chains.mono_iff _).mpr Subtype.val_injective
  have inj := (Chains.mono_iff (tensorStageIncl A n X)).mp
    (inferInstanceAs (Mono ((tensorLeft X).map ((stageNaturalPiece n).inc.app A))))
  refine (Chains.iso_iff _).mpr ⟨fun _ _ e => inj (congrArg
    (fun y : (stage n).obj ((tensorPlain A).obj X) => y.val) e), ?_⟩
  rintro ⟨z, hz⟩
  have : z ∈ LinearMap.range (tensorStageIncl A n X).map :=
    tensorPlain_ind A hz (zero_mem _) (fun _ _ => add_mem)
      (fun x y h => ⟨(product X ((stage n).obj A)).e x ⟨y, h⟩, rfl⟩)
  obtain ⟨v, e⟩ := this
  exact ⟨v, Subtype.ext e⟩

lemma tensorPlain_homotopical : Homotopical (tensorPlain A ⋙ stage n) := by
  intro x y f wf
  have w (X) : WeakEq ((tensorStageMap A n).app X) := by
    have := tensorStageMap_iso A n X
    exact (equivs Cochain).of_isIso _
  rw [← (w x).right, ← (tensorStageMap A n).naturality, (w y).left]
  exact homotopical_right _ wf

end FilteredComplex

end

end OAI.CategoryTheory.FilteredDG

/-! By a plain interval. Joint endpoint extension reduces to lifting against a tight map
tensored in from plain complexes. -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredComplex.IntervalLifting

open Category MonoidalCategory

abbrev ends (_ : Bool) := 𝟙_ Cochain

abbrev cylinderFactorization :=
  (cof Cochain).factorizationData (DG.trivialFib Cochain) (Sigma.desc (fun i => 𝟙 (ends i)))

lemma mono_cylinderFactorization : Mono cylinderFactorization.i :=
  (Chains.cof_iff _).mp cylinderFactorization.hi

abbrev intervalObj : TensorInterval FilteredComplex where
  obj := plain.obj cylinderFactorization.Z
  pt i := plain.map (Sigma.ι ends i ≫ cylinderFactorization.i)
  drop := plain.map cylinderFactorization.p
  fac i := by
    change plain.map _ ≫ plain.map _ = _
    rw [← plain.map_comp, assoc, cylinderFactorization.fac, Sigma.ι_comp_desc]
    rfl

lemma extendsAlong : intervalObj.ExtendsAlong trivialFib := by
  intro X Y Z q hq f g e
  let t : Cofan (fun _ : Bool => 𝟙_ FilteredComplex ⊗ X) :=
    Cofan.mk _ (fun i => (tensorPlain X).map (Sigma.ι ends i))
  have h : IsColimit t :=
    Cofan.isColimitMapCoconeEquiv (tensorPlain X) ends _
      (isColimitOfPreserves _ (colimit.isColimit _))
  let k := Cofan.IsColimit.desc h (fun i => (λ_ X).hom ≫ f i)
  have kfac (i) : t.inj i ≫ k = (λ_ X).hom ≫ f i :=
    Cofan.IsColimit.fac ..
  have hit (i) :
      intervalObj.endpoint i X = (λ_ X).inv ≫ t.inj i ≫
        (tensorPlain X).map cylinderFactorization.i := by
    change (λ_ X).inv ≫ (tensorPlain X).map (_ ≫ cylinderFactorization.i) = _
    rw [(tensorPlain X).map_comp]; rfl
  have := mono_cylinderFactorization
  have : HasLiftingProperty ((tensorPlain X).map cylinderFactorization.i) q :=
    (tensorPlain_strictMono X cylinderFactorization.i).lifts q hq
  have sq : CommSq k ((tensorPlain X).map cylinderFactorization.i) q g := by
    constructor
    apply Cofan.IsColimit.hom_ext h
    intro i
    erw [← assoc, kfac, assoc, e, hit, assoc, Iso.hom_inv_id_assoc, assoc]
  refine ⟨sq.lift, fun i => ?_, sq.fac_right⟩
  erw [hit, assoc, assoc, sq.fac_left, kfac, Iso.inv_hom_id_assoc]

lemma eq_of_homotopy {A B : FilteredComplex} {f g : A ⟶ B}
    (p : intervalObj.HomotopyChain f g) (n : ℕ) :
    ho ((stage n).map f) = ho ((stage n).map g) := by
  have hits : ho ((stage n).map (intervalObj.endpoint false A)) =
      ho ((stage n).map (intervalObj.endpoint true A)) := by
    have w : WeakEq ((stage n).map (intervalObj.drop ▷ A)) :=
      tensorPlain_homotopical A n (trivialFib_weakEq cylinderFactorization.hp)
    have := w.isIso
    rw [← cancel_mono (ho ((stage n).map (intervalObj.drop ▷ A))),
      ← ho_comp, ← ho_comp, ← Functor.map_comp, ← Functor.map_comp]
    simp only [TensorInterval.endpoint, assoc, ← comp_whiskerRight, intervalObj.fac]
  induction p with
  | refl => rfl
  | tail _ q ih =>
    obtain ⟨h, e, e'⟩ := q
    rw [ih, ← e, ← e', Functor.map_comp, Functor.map_comp, ho_comp, ho_comp, hits]

lemma trivialFib_matchingLiftingCriterion : intervalObj.MatchingLiftingCriterion trivialFib := by
  refine ⟨fun _ _ => trivialFib_split, extendsAlong, ?_⟩
  intro A B f g hg p n
  have e : (stage n).map g ≫ (stage n).map f = 𝟙 _ := by
    rw [← Functor.map_comp, hg, (stage n).map_id]
  refine (Chains.trivialFib_iff _).mpr
    ⟨epi_of_epi_fac e, CofCategory.sat _ ⟨ho ((stage n).map g), ?_, ?_⟩⟩
  · rw [← ho_comp, ← Functor.map_comp, ← eq_of_homotopy p, (stage n).map_id, ho_id]
  · rw [← ho_comp, e, ho_id]

end FilteredComplex.IntervalLifting

lemma FilteredComplex.detectsFromMatching : DetectsFromMatching FilteredComplex.trivialFib :=
  FilteredComplex.IntervalLifting.trivialFib_matchingLiftingCriterion.detectsTrivialFib

end

end OAI.CategoryTheory.FilteredDG
