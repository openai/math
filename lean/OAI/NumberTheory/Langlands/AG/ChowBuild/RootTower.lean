module

public import OAI.NumberTheory.Langlands.AG.BuildModel
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI
public import OAI.NumberTheory.Langlands.AG.FrRoot
public import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Lifting along the root tower
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

variable (k) in
/-- Inputs from scheme theory. -/
class OrdinaryAPI : Prop where
  pt : QP (pt k)
  qcqs (X : Space k) [QP X] : QcqsScheme X
  pullback {X Y S T : Space k} [QP X] [QP Y] [QP S]
    {f : X ⟶ Y} {u : S ⟶ Y} {v : T ⟶ X} {g : T ⟶ S} : IsPullback v g f u → QP T
  lfp {X Y : Space k} [QP X] [QP Y] (f : X ⟶ Y) : LocallyFinitePresentation f
  proper {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} :
    UniversallyClosed f → Proper f
  root_pe (q : ℕ) [Fact q.Prime] [ZeroCast k q] [PerfectRing k q] (X : Space k) :
    PerfectEquiv q (X.rootProjHom q)

namespace RT

lemma rootMap_pe [OrdinaryAPI k] (X : Space k) {i j} (h : i ≤ j) :
    PerfectEquiv p (X.rootMap p h) := by
  induction h with
  | refl => rw [rootMap_refl]; exact .of_isIso p _
  | step h ih =>
    rw [rootMap_step _ _ h]
    exact (OrdinaryAPI.root_pe p _).comp ih

variable [RootGeoAPI k]

lemma stage (X : Space k) [QP X] (i : ℕ) : QP (X.rootStage p i) := by
  induction i with
  | zero => exact ‹QP X›
  | succ i ih => exact RootGeoAPI.qp p _

attribute [local instance] stage

lemma rootMap_affine (X : Space k) [QP X] {i j} (h : i ≤ j) :
    Affine (X.rootMap p h) := by
  induction h with
  | refl => rw [rootMap_refl]; exact .of_isIso _
  | step h ih =>
    rw [rootMap_step _ _ h]
    exact (RootGeoAPI.affine p (X.rootStage p _)).comp ih

variable [OrdinaryAPI k]

lemma limit (X : Space k) [QP X] :
    (X.rootSystem p).IsAffineLimit (perfection.π p X) where
  toIsLimit := perfection.isLimit p X
  stage i := OrdinaryAPI.qcqs (X.rootStage p i)
  transition h := rootMap_affine X h

variable [AffineLimitLaw]

lemma approx (X : Space k) [QP X] [QP Y] [QP Z] (f : Y ⟶ Z) :
    (X.rootSystem p).Approx (perfection.π p X) f :=
  (limit X).law.approx_lfp (OrdinaryAPI.lfp f)

lemma factors {f : X ⟶ Y} [QP X] [QP Y] (hf : PerfectEquiv p f) :
    ∃ (i : ℕ) (g : Y.rootStage p i ⟶ X),
      g ≫ f = (Y.rootMap p (Nat.zero_le i) : _ ⟶ Y) := by
  obtain ⟨x,h⟩ := (hf.hom _).2 (perfection.proj p Y)
  obtain ⟨i,_,g,-,e⟩ := (approx Y f).lift (i := 0) x (𝟙 Y)
    (h.trans (Category.comp_id _).symm)
  exact ⟨i,g,e.trans (Category.comp_id _)⟩

lemma refinement : Refinement k where
  pt := OrdinaryAPI.pt
  prod X Y _ _ := by
    have := OrdinaryAPI.pt (k := k)
    exact OrdinaryAPI.pullback (Space.prod.isPullback X Y)
  pullback := OrdinaryAPI.pullback
  factor := by
    intro X Y _ _ f
    have := OrdinaryAPI.pt (k := k)
    obtain ⟨i,h,b,rfl,-⟩ :=
      (approx X (toPt Y)).lift (i := 0) f (toPt X) rfl
    let a : X.rootStage p i ⟶ X := X.rootMap p h
    have ha : PerfectEquiv p a := rootMap_pe X h
    refine ⟨X.rootStage p i,inferInstance,a,b,ha,?_⟩
    have e : perfection.π p X i ≫ a = perfection.proj p X := (limit X).comm h
    erw [← Category.assoc]
    refine congrArg (· ≫ b) (ha.hom_injective _ ?_)
    change (_ ≫ _) ≫ a = _ ≫ a
    rw [Category.assoc, e]
    rfl
  equalize := by
    intro X Y _ _ f g e
    have := OrdinaryAPI.pt (k := k)
    obtain ⟨i,h,t⟩ := (approx X (toPt Y)).uniq (i := 0) f g rfl e
    exact ⟨X.rootStage p i,inferInstance,_,rootMap_pe X h,t⟩

end RT
end ChowBuild
end OAI.NumberTheory.Langlands.AG
