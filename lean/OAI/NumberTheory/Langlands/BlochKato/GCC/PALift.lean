module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Play

/-! # Transfer problem for projective lifting -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

def EndFixed {k : Type} [Field k] {M : Type} [Group M] {V : Type}
    [AddCommGroup V] [Module k V] (α : Representation k M (Module.End k V)) : Prop :=
  (∀ g f f', α g (f * f') = (α g f) * (α g f')) ∧
  (∀ f, (∀ g, α g f = f) → ∃ c : k, f = c • 1)

variable (p) in
def ArithProjective [PeriodRings] : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {V : Type} [AddCommGroup V] [Module (QpBar p) V] [FiniteDimensional (QpBar p) V]
    (α : Representation (QpBar p) (AbsGal F) (Module.End (QpBar p) V)),
    Eligible (.of α) → EndFixed α →
    (∀ {E : Type} [Field E] [NumberField E] (f : ClosureHom F E),
      EndFixed (α.comp f.galMap.toMonoidHom)) →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (f : ClosureHom F E) (ρ : Representation (QpBar p) (AbsGal E) V),
      Eligible (.of ρ) ∧ ρ.linHom ρ = α.comp f.galMap.toMonoidHom

variable (G) in
def TabProjective : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (α : Representation ℂ (KF G e) (Module.End ℂ V)),
    (FRep.of α).IsContinuous → EndFixed α →
    (∀ {E : Type} [Field E] [NumberField E] (f : ClosureHom F E),
      EndFixed (α.comp (MotionArc.incl (ι := e) G f rfl).mapK.toMonoidHom)) →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (f : ClosureHom F E) (ρ : Representation ℂ (KF G (f.comp e)) V),
      (FRep.of ρ).IsContinuous ∧ ρ.linHom ρ =
        α.comp (MotionArc.incl G f rfl).mapK.toMonoidHom
