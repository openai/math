module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Dual
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Tests
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.MatrixApprox.Factor


@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

open Function (Injective Surjective)
open MatrixApprox (basisMap)

structure FlagCategory (K : Type) [Field K] where
  Obj (I : Type) [DecidableEq I] [Fintype I] : Type u
  unit : Obj Unit
  sum {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] :
    Obj I → Obj J → Obj (I ⊕ J)
  tensor {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] :
    Obj I → Obj J → Obj (I × J)
  dual {I : Type} [DecidableEq I] [Fintype I] : Obj I → Obj I
  Map {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] :
    Obj I → Obj J → Matrix J I K → Prop
  LR {I : Type} [DecidableEq I] [Fintype I] : Obj I → ModuleFlag K⸨X⸩ I → Prop
  CR {I : Type} [DecidableEq I] [Fintype I] : Obj I → ModuleFlag K I → Prop
  map_id {I : Type} [DecidableEq I] [Fintype I] (X : Obj I) : Map X X 1
  map_comp {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {L : Type} [DecidableEq L] [Fintype L] {X : Obj I} {Y : Obj J}
      {Z : Obj L} {f g} :
    Map Y Z g → Map X Y f → Map X Z (g * f)
  map_sub {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Obj I} {Y : Obj J} {f g} :
    Map X Y f → Map X Y g → Map X Y (f - g)
  map_fst {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      (X : Obj I) (Y : Obj J) :
    Map (sum X Y) X (matFst I J K)
  map_snd {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      (X : Obj I) (Y : Obj J) :
    Map (sum X Y) Y (matSnd I J K)
  map_inl {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      (X : Obj I) (Y : Obj J) :
    Map X (sum X Y) (matInl I J K)
  map_inr {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      (X : Obj I) (Y : Obj J) :
    Map Y (sum X Y) (matInr I J K)
  map_tens {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {L : Type} [DecidableEq L] [Fintype L] {X : Obj I} {Y : Obj J}
      {f} (Z : Obj L) :
    Map X Y f → Map (tensor X Z) (tensor Y Z) (f ⊗ₖ 1)
  map_unitor {I : Type} [DecidableEq I] [Fintype I] (X : Obj I) :
    Map (tensor unit X) X (basisMap K (Equiv.punitProd I))
  map_ev {I : Type} [DecidableEq I] [Fintype I] (X : Obj I) :
    Map (tensor X (dual X)) unit (matEv I K)
  lr_unit : LR unit (ModuleFlag.jump 0)
  lr_tensor {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Obj I} {Y : Obj J} {F G} :
    LR X F → LR Y G → LR (tensor X Y) (F.tensor G)
  lr_dual {I : Type} [DecidableEq I] [Fintype I] {X : Obj I} {F} :
    LR X F → LR (dual X) (dualF F)
  lr_good {I : Type} [DecidableEq I] [Fintype I] {X : Obj I} {F} :
    LR X F → F.Good
  lr_plus {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Obj I} {Y : Obj J} {F G} :
    LR X F → LR Y G → LR (sum X Y) (F.plus G)
  lr_map {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Obj I} {Y : Obj J} {f F} :
    Map X Y f → Surjective f.mulVec → LR X F → LR Y (F.map (castL f))
  lr_comap {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Obj I} {Y : Obj J} {f G} :
    Map X Y f → Injective f.mulVec → LR Y G → LR X (G.comap (castL f))
  cr_good {I : Type} [DecidableEq I] [Fintype I] {X : Obj I} {F} :
    CR X F → F.Good
  cr_plus {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Obj I} {Y : Obj J} {F G} :
    CR X F → CR Y G → CR (sum X Y) (F.plus G)
  cr_map {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Obj I} {Y : Obj J} {f F} :
    Map X Y f → Surjective f.mulVec → CR X F → CR Y (F.map f)
  cr_comap {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Obj I} {Y : Obj J} {f G} :
    Map X Y f → Injective f.mulVec → CR Y G → CR X (G.comap f)
  cr_sp {I : Type} [DecidableEq I] [Fintype I] {X : Obj I} {F} :
    LR X F → CR X F.sp

namespace FlagCategory

variable {K : Type} [Field K] (C : FlagCategory K)

/-- Enough graphs (cf. §G6 log ratios). -/
def Rich : Prop :=
  PeriodBounds.MarkedSystems.FormalFlags.Rich {a | C.LR (C.sum C.unit C.unit) (ModuleFlag.graph a)}

variable [CharZero K]

/-- Objects with connections, with at least one transverse test each.
We test on *all* transverse realized Laurent flags. -/
structure FlagObject (I : Type) [DecidableEq I] [Fintype I] where
  obj : C.Obj I
  conn : Coeff K I
  playable : ∃ F, C.LR obj F ∧ ∀ d, F.Griff (covL conn d)

def one : C.FlagObject Unit :=
  ⟨C.unit, 0, ModuleFlag.jump 0, C.lr_unit, fun _ i v hv => by
    simp only [ModuleFlag.jump] at hv ⊢
    by_cases h : i - 1 ≤ 0
    · simp [h]
    · rw [ite_eq_right (by omega), Submodule.mem_bot] at hv
      simp [hv]⟩

variable {C}
  {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

def FlagObject.Test (X : C.FlagObject I) (F : ModuleFlag K⸨X⸩ I) : Prop :=
  C.LR X.obj F ∧ ∀ d, F.Griff (covL X.conn d)

def FlagObject.Hom (X : C.FlagObject I) (Y : C.FlagObject J) (f : Matrix J I K) : Prop :=
  C.Map X.obj Y.obj f ∧ Horizontal X.conn Y.conn f

variable (C)

/-- Natural Laurent-linear operator of bounded loss (on tests). -/
structure CompatibleOperator (m : ℤ) where
  mat {I : Type} [DecidableEq I] [Fintype I] : C.FlagObject I → Matrix I I K⸨X⸩
  natural {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : C.FlagObject I} {Y : C.FlagObject J} {f} :
    X.Hom Y f → mat Y * castL f = castL f * mat X
  loss {I : Type} [DecidableEq I] [Fintype I] {X : C.FlagObject I} {F} :
    X.Test F → ∀ i, ∀ v ∈ F i, mat X *ᵥ v ∈ F (i-m)

variable {C}

def CompatibleOperator.scalar {m} (D : C.CompatibleOperator m) : K⸨X⸩ := D.mat C.one () ()

/-- Detection property required on an object: any natural Laurent-linear
operator of bounded loss acts there by the same scalar as on the unit. -/
def FlagObject.HasScalarAction (X : C.FlagObject I) : Prop :=
  ∀ m, ∀ D : C.CompatibleOperator m, D.mat X = D.scalar • (1 : Matrix I I _)

variable (C)

/-- §G6 generation target. -/
def Generates : Prop :=
  C.Rich → Algebra.trdeg ℚ K < Cardinal.aleph0 →
    ∀ {I : Type} [DecidableEq I] [Fintype I] (X : C.FlagObject I), X.HasScalarAction →
      ∀ F : ModuleFlag K I, F.Good → (∀ d, F.Griff (covK X.conn d)) → C.CR X.obj F

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
