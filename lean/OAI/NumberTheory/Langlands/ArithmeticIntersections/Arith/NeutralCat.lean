module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.FullSub.FullRestrict
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Neutral categories

* `R.N`, `R.NG` neutral bundles with integral, resp. generic arrows.
  Both have `Tensor` under `NeutralTensor`. The first is abelian.
* `R.ofN`, `R.ofNG` underlying bundles. If `h : A.Neutral`, use `h.inN`, `h.inNG`.
* `R.nIncl`, `R.nObj`, `R.nGen`, `R.nWeak` forget from `N` to `B`, `C`, `G`, `NG`.
  `R.ngIncl`, `R.ng` forget from `NG` to `GB`, `G`. Also suffix `T` (tensor).
* Rank `len R.N` is generic rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

open scoped Ac

variable (R : Arith)

@[instance_reducible]
def nSub : FullSub R.B where
  mem := Bundle.Neutral
  zero := Bundle.Neutral.zero R
  add := fun {_ _} => Bundle.Neutral.bip

@[instance_reducible]
def ngSub : FullSub R.GB where
  mem := Bundle.Neutral
  zero := Bundle.Neutral.zero R
  add := fun {_ _} => Bundle.Neutral.bip

/-- Neutral abelian category. -/
@[instance_reducible]
def N := R.nSub.cat

/-- Neutral bundles and generic arrows. -/
@[instance_reducible]
def NG := R.ngSub.cat

@[instance_reducible]
def ofN (X : R.N) : R.Bundle := X.1
@[instance_reducible]
def ofNG (X : R.NG) : R.Bundle := X.1

theorem neutral_ofN (X : R.N) : (R.ofN X).Neutral := X.2
theorem neutral_ofNG (X : R.NG) : (R.ofNG X).Neutral := X.2

@[instance_reducible]
def nIncl : AF R.N R.B := R.nSub.incl
@[instance_reducible]
def ngIncl : AF R.NG R.GB := R.ngSub.incl

@[instance_reducible]
def nObj : AF R.N R.C := R.nIncl.seq R.obj
@[instance_reducible]
def nGen : AF R.N R.G := R.nIncl.seq R.gen
@[instance_reducible]
def ng : AF R.NG R.G := R.ngIncl.seq R.gb
@[instance_reducible]
def nWeak : AF R.N R.NG where
  obj X := ⟨R.ofN X, R.neutral_ofN X⟩
  map f := R.gen.map (R.nIncl.map f)
  map_add f g := R.gen.map_add (R.nIncl.map f) (R.nIncl.map g)
  map_aid X := R.gen.map_aid (R.nIncl X)
  map_seq f g := R.gen.map_seq (R.nIncl.map f) (R.nIncl.map g)

instance : QLinear R.N := inferInstanceAs (QLinear R.nSub.cat)
instance : QLinear R.NG := inferInstanceAs (QLinear R.ngSub.cat)

theorem faithful_nObj : R.nObj.Faithful := fun _ _ _ _ h => h
theorem full_nObj : R.nObj.Full := fun _ _ f => ⟨f, rfl⟩
theorem faithful_ng : R.ng.Faithful := fun _ _ _ _ h => h
theorem full_ng : R.ng.Full := fun _ _ f => ⟨f, rfl⟩

theorem faithful_nGen : R.nGen.Faithful :=
  fun X Y _ _ h => Bundle.map_injective (R.ofN X) (R.ofN Y) h

theorem faithful_nWeak : R.nWeak.Faithful := fun _ _ _ _ h => R.faithful_nGen h

instance (X : R.N) : IsBundle (R.nObj X) := (R.ofN X).isBundle

theorem neutralObj_nObj (X : R.N) : NeutralObj (R.nObj X) :=
  (R.neutral_ofN X).obj

variable {R} {A : R.Bundle}

@[instance_reducible]
def Bundle.Neutral.inN (h : A.Neutral) : R.N := ⟨A, h⟩
@[instance_reducible]
def Bundle.Neutral.inNG (h : A.Neutral) : R.NG := ⟨A, h⟩

def NeutralObj.inN {X : R.C} (h : NeutralObj X) : R.N :=
  letI := h.isBundle
  ⟨Bundle.of X, (Bundle.neutral_iff (A := Bundle.of X)).mpr h⟩

variable (R)

def nModel : ModelA R.N where
  El X := El (R.nObj X)
  act f := Abel.model.act (R.nObj.map f)
  act_aid {X} := Abel.model.act_aid (X := R.nObj X)
  act_seq f g := Abel.model.act_seq (R.nObj.map f) (R.nObj.map g)
  act_add f g := Abel.model.act_add (R.nObj.map f) (R.nObj.map g)

instance : Abel R.N where
  model := R.nModel
  good := {
    faithful := fun f g => Abel.good.faithful (R.nObj.map f) (R.nObj.map g)
    hasKer := fun {X Y} f =>
      let g := R.nObj.map f
      have h := (R.neutralObj_nObj X).ker (R.neutralObj_nObj Y) g
      ⟨h.inN, g.ker.incl, g.ker.incl_monic, g.exact_ker⟩
    hasCoker := fun {X Y} f =>
      let g := R.nObj.map f
      have h := (R.neutralObj_nObj X).coker (R.neutralObj_nObj Y) g
      ⟨h.inN, g.range.proj, g.range.proj_epic, g.exact_range⟩
    reflects := fun f => Abel.good.reflects (R.nObj.map f)
  }

theorem exact_nObj : R.nObj.Exact := fun _ _ _ _ _ h => ⟨h.monic, h.exact, h.epic⟩

def nGenericIso : AI (R.nObj.seq R.η) R.nGen where
  app X := R.genericIso.app (R.nIncl X)
  natural f := R.genericIso.natural (R.nIncl.map f)

theorem exact_nGen : R.nGen.Exact :=
  (R.exact_nObj.seq R.exact).of_iso R.nGenericIso

instance : Measured R.N where
  len := {
    toFun X := R.rank (R.nGen X)
    zero := R.rank_zero
    nonneg _ := R.rank_nonneg _
    add h := R.rank_exact (R.exact_nGen h)
  }
  faithful _ h := R.faithful_nGen.of_map_isZero (R.rank_eq_zero.mp h)

variable [NeutralTensor R]

instance : R.nSub.MulClosed := ⟨Bundle.Neutral.tensor⟩
instance : R.ngSub.MulClosed := ⟨Bundle.Neutral.tensor⟩
instance : R.nSub.UnitClosed := ⟨NeutralTensor.unit⟩
instance : R.ngSub.UnitClosed := ⟨NeutralTensor.unit⟩

instance : Tensor R.N := (inferInstance : Tensor R.nSub.cat)
instance : Tensor R.NG := (inferInstance : Tensor R.ngSub.cat)

@[instance_reducible]
def nInclT : TFun R.N R.B :=
  { R.nSub.inclT with toAF := R.nIncl }
@[instance_reducible]
def ngInclT : TFun R.NG R.GB :=
  { R.ngSub.inclT with toAF := R.ngIncl }
@[instance_reducible]
def nObjT : TFun R.N R.C :=
  { R.nSub.restrictT R.objT with toAF := R.nObj }
@[instance_reducible]
def nGenT : TFun R.N R.G :=
  { R.nSub.restrictT R.genT with toAF := R.nGen }
@[instance_reducible]
def ngT : TFun R.NG R.G :=
  { R.ngSub.restrictT R.gbT with toAF := R.ng }
@[instance_reducible]
def nWeakT : TFun R.N R.NG :=
  { R.ngSub.liftT (R.nSub.restrictT R.weakenT) R.neutral_ofN with toAF := R.nWeak }

instance : TensorMeasured R.N where
  len_tObj X Y := R.rank_tensor (R.nGen X) (R.nGen Y)
  len_tUnit' := R.rank_unit
  tLeft_exact X :=
    AF.Exact.of_seq (R.exact_nObj.seq (R.exact_left (R.nObj X))) R.faithful_nObj
  tRight_exact X :=
    AF.Exact.of_seq (R.exact_nObj.seq (R.exact_right (R.nObj X))) R.faithful_nObj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
