module

public import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Play
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Corresponds
public import OAI.NumberTheory.Langlands.FRep.Weights

/-! # The curve-side play input -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

open GlobalLanglandsGroup
variable [PeriodRings]

/-- Adjoin a commuting circle *before* dividing out common kernels. -/
abbrev withCircle (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] :
    GalCompact (K × Circle) where
  projection := (GalCompact.gal K).comp (.fst _ _)
  projection_surjective := by
    intro x
    obtain ⟨k,rfl⟩ := GalCompact.gal_surjective K x
    exact ⟨(k,1), rfl⟩

attribute [local instance] withCircle

variable (K) in
abbrev fieldIn (e : ClosureHom ℚ F) : KF K e →* KF (K × Circle) e :=
  ((MonoidHom.inl K Circle).comp (KF.subtype K e).toMonoidHom).codRestrict _
    (fun x => (mem_KF _ _ _).mpr ((mem_KF K e x).mp x.prop))

variable (K) in
def Supply [HasLoc K] (ι : QpBar p ≃+* ℂ) : Prop :=
  ∃ A : Label p (K × Circle), Accurate ι A ∧
    (∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
      (X : FRep (QpBar p) (AbsGal F)), Eligible X →
      ((A.row e X).comp (fieldIn K e)).Iso (curveType K ι e X)) ∧
    (∀ (X : FRep (QpBar p) (AbsGal ℚ)), Eligible X → ∀ w, X.HasWeight ι w →
      ∀ z : Circle, (A.atQ X).ρ (1,z) = ((z : ℂ) ^ (-w)) • 1) ∧
    (∀ k : K, (A.atQ (.tateLine ℚ p 1)).ρ (k,1) = 1) ∧
    ∃ k : K, ∀ (X : FRep (QpBar p) (AbsGal ℚ)), Eligible X →
      (A.atQ X).ρ (k,-1) = 1
