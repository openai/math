module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Recognize
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Inclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.See

/-!
Calculus for the inclusion of bounded sheaves into full sheaves:
between any categories identified as such, this is a fully faithful
left adjoint matching the realized tests. Also some joint epimorphism,
compactness and orthogonality lemmas used for affine recognition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite Ambient Function Limits

variable {k : Type} [Field k] {s : Size} {D : Display k}
variable {C E : Type 2} [Category.{1} C] [Category.{1} E]
variable [IsSite D] (L : Lens (small s D) C) (M : Lens D E)

open Functor

/-- Inclusion between categories equipped with realizations. -/
def widen : C ⥤ E :=
  L.observe ⋙ includeSheaf s D ⋙ M.observe.inv

def widenObs :
    widen L M ⋙ M.observe ≅ L.observe ⋙ includeSheaf s D :=
  associator _ _ _ ≪≫ isoWhiskerLeft _ (associator _ _ _ ≪≫
    isoWhiskerLeft _ M.observe.asEquivalence.counitIso ≪≫ rightUnitor _)

def shrink : E ⥤ C :=
  M.observe ⋙ restrict s D ⋙ L.observe.inv

def shrinkObs :
    shrink L M ⋙ L.observe ≅ M.observe ⋙ restrict s D :=
  associator _ _ _ ≪≫ isoWhiskerLeft _ (associator _ _ _ ≪≫
    isoWhiskerLeft _ L.observe.asEquivalence.counitIso ≪≫ rightUnitor _)

def widenAdj : widen L M ⊣ shrink L M :=
  L.observe.asEquivalence.toAdjunction.comp
    ((adj s D).comp M.observe.asEquivalence.symm.toAdjunction)

instance : (widen L M).Full := by unfold widen; infer_instance
instance : (widen L M).Faithful := by unfold widen; infer_instance
instance : (widen L M).IsLeftAdjoint := (widenAdj L M).isLeftAdjoint
instance : (shrink L M).IsLeftAdjoint := by unfold shrink; infer_instance
instance [Refines s D] : PreservesFiniteLimits (widen L M) := by
  have := comp_preservesFiniteLimits (includeSheaf s D) M.observe.inv
  exact comp_preservesFiniteLimits _ _

variable {X Y : (small s D).Test} {A B : E}

def realizeEval (f : (widen L M).obj (L.obj X) ⟶ A) : M.obj (val X) ⟶ A :=
  ((shrinkObs L M).hom.app A).hom.app (op X) ((widenAdj L M).homEquiv (L.obj X) A f)

lemma realizeBij : Bijective (realizeEval L M (X := X) (A := A)) :=
  have : IsIso (((shrinkObs L M).hom.app A).hom.app (op X)) := by
    let F := sheafToPresheaf (small s D).J (Type 1) ⋙ (evaluation _ _).obj (op X)
    exact F.map_isIso ((shrinkObs L M).hom.app A)
  ((isIso_iff_bijective _).mp this).comp ((widenAdj L M).homEquiv _ _).bijective

lemma realizeRight (f : (widen L M).obj (L.obj X) ⟶ A) (g : A ⟶ B) :
    realizeEval L M (f ≫ g) = realizeEval L M f ≫ g := by
  unfold realizeEval
  rw [Adjunction.homEquiv_naturality_right]
  exact ConcreteCategory.congr_hom (congr_app (congrArg (fun t => t.hom)
    ((shrinkObs L M).hom.naturality g)) (op X)) ((widenAdj L M).homEquiv _ _ f)

lemma realizeLeft (a : X ⟶ Y) (f : (widen L M).obj (L.obj Y) ⟶ A) :
    realizeEval L M ((widen L M).map (L.map a) ≫ f) =
      M.map (valMap a) ≫ realizeEval L M f := by
  unfold realizeEval
  rw [Adjunction.homEquiv_naturality_left]
  exact NatTrans.naturality_apply ((shrinkObs L M).hom.app A).hom a.op ((widenAdj L M).homEquiv (L.obj Y) A f)

def realize :
    (send s D).functor ⋙ M.toFunctor ≅ L.toFunctor ⋙ widen L M := by
  let u (X) := realizeEval L M (X := X) (𝟙 _)
  have r {X A} (f : (widen L M).obj (L.obj X) ⟶ A) :
      realizeEval L M f = u X ≫ f :=
    (congrArg (realizeEval L M) (Category.id_comp f)).symm.trans (realizeRight ..)
  have this (X) : IsIso (u X) := by
    obtain ⟨b,h⟩ := (realizeBij L M (X := X)).2 (𝟙 _)
    exact ⟨b,(r b).symm.trans h,(realizeBij L M).1 (by
      rw [realizeRight,h,Category.id_comp])⟩
  refine NatIso.ofComponents (fun X => @asIso _ _ _ _ (u X) (this X)) ?_
  intro X Y a
  have h := realizeLeft L M a (𝟙 _)
  rw [Category.comp_id,r] at h
  exact h.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Ambient Limits

variable {C E : Type 2} [Category.{1} C] [Category.{1} E] {X Y : C}
variable (I : C ⥤ E)

def roofAlong (r : Roof X) (e : X ≅ Y) : Roof Y where
  I := r.I
  obj := r.obj
  p i := r.p i ≫ e.hom
  ext h := (cancel_epi e.hom).mp (r.ext (fun i => by simpa using h i))

lemma joint [I.IsLeftAdjoint] {ι : Type*} {X : ι → C} (p : ∀ i, X i ⟶ Y)
    (h : ∀ {Z} {f g : Y ⟶ Z}, (∀ i, p i ≫ f = p i ≫ g) → f = g)
    {Z} {f g : I.obj Y ⟶ Z} (e : ∀ i, I.map (p i) ≫ f = I.map (p i) ≫ g) : f = g := by
  let a := Adjunction.ofIsLeftAdjoint I
  exact (a.homEquiv _ _).injective (h (fun i => by
    rw [← a.homEquiv_naturality_left, ← a.homEquiv_naturality_left,e]))

def roofMap [I.IsLeftAdjoint] (r : Roof X) : Roof (I.obj X) where
  I := r.I
  obj i := I.obj (r.obj i)
  p i := I.map (r.p i)
  ext h := joint I r.p r.ext h

variable [I.Full] [I.Faithful]

lemma tight_iff {R : E ⥤ C} [R.IsLeftAdjoint] (a : I ⊣ R) :
    Tight (I.obj X) ↔ Tight X := by
  have := a.isLeftAdjoint
  constructor
  · intro h r
    obtain ⟨s,w⟩ := h (roofMap I r)
    exact ⟨s,fun e => I.map_injective (w fun i hi =>
      show I.map (r.p i) ≫ _ = I.map (r.p i) ≫ _ by
        rw [← I.map_comp,← I.map_comp,e i hi])⟩
  · intro h r
    let u₀ := asIso (a.unit.app X)
    let u : X ≅ R.obj (I.obj X) := u₀
    obtain ⟨s,w⟩ := h (roofAlong (roofMap R r) u.symm)
    exact ⟨s,fun {Z f g} e => (a.homEquiv _ _).injective (w fun i hi => by
      change (R.map (r.p i) ≫ u.inv) ≫ u.hom ≫ R.map f =
        (R.map (r.p i) ≫ u.inv) ≫ u.hom ≫ R.map g
      simp only [Category.assoc,Iso.inv_hom_id_assoc, ← R.map_comp, e i hi])⟩

lemma orth_iff (f : X ⟶ Y) (Z) :
    Orth (I.map f) (I.obj Z) ↔ Orth f Z := by
  have m {T} : Function.Bijective (I.map (X := T) (Y := Z)) :=
    ⟨I.map_injective,I.map_surjective⟩
  unfold Orth
  rw [← Function.Bijective.of_comp_iff _ (m (T := Y)),
    ← (m (T := X)).of_comp_iff']
  have : (I.map f ≫ ·) ∘ I.map = I.map (Y := Z) ∘ (f ≫ ·) :=
    funext fun _ => (I.map_comp _ _).symm
  rw [this]

omit [I.Faithful] in
lemma point_small (h : Point (I.obj X)) : Point X :=
  fun _ => (h _).map I.preimage

lemma button_small [I.IsLeftAdjoint] {Z} (e : I.obj X ≅ Z)
    (h : Button Z) : Button X := by
  refine ⟨point_small I fun _ => (h.1 _).map (· ≫ e.inv),fun r f => ?_⟩
  obtain ⟨i,v,w⟩ := h.2 (roofMap I r) (e.inv ≫ I.map f)
  obtain ⟨g,t⟩ := I.map_surjective (e.hom ≫ v)
  exact ⟨i,g,I.map_injective (by
    erw [I.map_comp,t,Category.assoc]
    exact (congrArg (e.hom ≫ ·) w).trans (e.hom_inv_id_assoc _))⟩

variable [HasFiniteLimits C] [HasFiniteLimits E] [PreservesFiniteLimits I]

omit [I.Full] [I.Faithful] in
lemma point_big (h : Point X) : Point (I.obj X) :=
  fun Y => ⟨terminal.from Y ≫ (PreservesTerminal.iso I).inv ≫ I.map (h (⊤_ C)).some⟩

omit [HasFiniteLimits C] [HasFiniteLimits E] [PreservesFiniteLimits I] in
lemma orth_square {U V : E} {f : X ⟶ Y} {g : U ⟶ V} {Z : C} {W : E}
    (x : I.obj X ≅ U) (y : I.obj Y ≅ V) (z : I.obj Z ≅ W)
    (h : I.map f ≫ y.hom = x.hom ≫ g) : Orth g W ↔ Orth f Z := by
  rw [← orth_iff I]
  constructor
  · intro w
    apply (Orth.iso y.hom _).comp_iff.mp
    rw [h]
    exact (Orth.iso _ _).comp (w.retract _ _ z.hom_inv_id)
  · intro w
    rw [← x.inv_hom_id_assoc g, ← h]
    exact (Orth.iso _ _).comp ((w.retract _ _ z.inv_hom_id).comp (Orth.iso _ _))

omit [HasFiniteLimits E] in
lemma orth_prod (f : X ⟶ Y) (Z : C) {U : C} {V : E} (z : I.obj U ≅ V) :
    Orth (prod.map (I.map f) (𝟙 (I.obj Z))) V ↔ Orth (prod.map f (𝟙 Z)) U :=
  orth_square I (PreservesLimitPair.iso I X Z) (PreservesLimitPair.iso I Y Z) z
    (by simpa using prodComparison_natural I f (𝟙 Z))

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
