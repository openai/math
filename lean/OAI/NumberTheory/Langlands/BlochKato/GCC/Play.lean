module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Label
public import OAI.NumberTheory.Langlands.FRep.OpenKer
public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs
public import OAI.NumberTheory.Langlands.FRep.Res

/-! # A faithful λ-semiring match -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]
variable {K G : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Group G] [TopologicalSpace G] [GalCompact G]
variable {F : Type} [Field F] [NumberField F]

variable [PeriodRings]

def Eligible (X : FRep (QpBar p) (AbsGal F)) : Prop :=
  X.Geometric ∧ X.Semisimple

structure Accurate (ι : QpBar p ≃+* ℂ) (A : Label p G) : Prop where
  dim : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)}, Eligible X →
    (A.row e X).dim = X.dim
  continuous : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)}, Eligible X →
    (A.row e X).IsContinuous
  simple : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)}, Eligible X →
    X.Simple → (A.row e X).Simple
  iso_iff : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X Y : FRep (QpBar p) (AbsGal F)}, Eligible X → Eligible Y →
    ((A.row e X).Iso (A.row e Y) ↔ X.Iso Y)
  prod : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X Y : FRep (QpBar p) (AbsGal F)}, Eligible X → Eligible Y →
    (A.row e (X.prod Y)).Iso ((A.row e X).prod (A.row e Y))
  tensor : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X Y : FRep (QpBar p) (AbsGal F)}, Eligible X → Eligible Y →
    (A.row e (X.tensor Y)).Iso ((A.row e X).tensor (A.row e Y))
  dual : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)}, Eligible X →
    (A.row e X.dual).Iso (A.row e X).dual
  exterior : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)}, Eligible X →
    ∀ n, (A.row e (X.exterior n)).Iso ((A.row e X).exterior n)
  mark : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {X : FRep (QpBar p) (AbsGal F)}, Eligible X →
    X.OpenKer → (A.row e X).Iso ((X.map ι.toRingHom).comp (KF.gal G e).toMonoidHom)
  arc : ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {X : FRep (QpBar p) (AbsGal F)}, Eligible X →
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc G e e'),
    (A.row e' (X.galRes a.f)).Iso ((A.row e X).comp a.mapK.toMonoidHom)


structure Separates (A : Label p G) : Prop where
  inj : ∀ g, (∀ (X : FRep (QpBar p) (AbsGal ℚ)), Eligible X → (A.atQ X).ρ g = 1) → g = 1

structure Play (ι : QpBar p ≃+* ℂ) (A : Label p G) : Prop extends Accurate ι A,
    Separates A
