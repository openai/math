module

public import OAI.NumberTheory.BSD.C03.Realize.Chart
public import OAI.NumberTheory.BSD.C03.Realize.Dist
public import OAI.NumberTheory.BSD.Cat.Env.ChartSeed
public import OAI.NumberTheory.BSD.Cat.SeedWhisker
public import OAI.NumberTheory.BSD.C03.ExtD.Spec
public import OAI.NumberTheory.BSD.C03.Realize.Rebid
import OAI.NumberTheory.BSD.C03.ExtD.Restrict

/-!
# Feeding the extension theorem

1. Tensor legality of the chart of expressions.
2. Additive seed of expressions with integral maps.
3. Horizontal variation is stable.
4. Input for degree extension.
5. Rigidity applied to any extension.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped OAI.NumberTheory.ShaFiniteness.AddSeed

namespace OAI.NumberTheory.BSD.Realize.Raw

open C03.ExtD

variable {V : Type} {ν : V → ℝ} (R : Raw ν) [hR : R.Laws]

@[implicit_reducible] def loom : R.palette.TensorData where
  unit := R.plain R.P.unit
  unitIso := R.F.unitIso
  mul := {
    obj (x y : R.Expr) := ⟨_, R.refTens x.refs y.refs⟩
    iso _ _ := R.F.tensIso _ _ }

theorem isom_carries {x y : R.P.Obj} {Z : R.Ref x} {W : R.Ref y}
    (e : x ≅ₚ y) (h : ∀ v, R.Carries e (Z v) (W v)) :
    R.chart.Isom ⟨x,Z⟩ ⟨y,W⟩ (R.F.mapIso e) := by
  obtain ⟨hg, ht⟩ := R.integral_carries e h
  exact hg.isom_of_le ht.ge

theorem loom_coherent : R.loom.Coherent R.chart where
  assoc (a b c : R.Expr) := by
    rw [show R.loom.assocIso a b c = _ from
      (R.F.mapIso_associator a.root b.root c.root).symm]
    exact R.isom_carries _ fun v => hR.associator (a.refs v) (b.refs v) (c.refs v)
  braid (a b : R.Expr) := by
    rw [show R.loom.braidIso a b = _ from (R.F.mapIso_braid a.root b.root).symm]
    exact R.isom_carries _ fun v => hR.braid (a.refs v) (b.refs v)
  unitLeft (a : R.Expr) := by
    rw [show R.loom.unitLeftIso a = _ from (R.F.mapIso_unitLeft a.root).symm]
    exact R.isom_carries _ fun v => hR.unitLeft (a.refs v)
  unitRight (a : R.Expr) := by
    rw [show R.loom.unitRightIso a = _ from (R.F.mapIso_unitRight a.root).symm]
    exact R.isom_carries _ fun v => hR.unitRight (a.refs v)

theorem distL (a b c : R.Expr) :
    R.loom.mul.distL a b c = R.F.mapIso (R.P.distR a.root b.root c.root) :=
  (R.F.mapIso_distR ..).symm

theorem distR (a b c : R.Expr) :
    R.loom.mul.distR a b c = R.F.mapIso (R.P.distL a.root b.root c.root) := by
  rw [Palette.Warp.distR_eq, R.F.mapIso_distL]
  rfl

theorem loom_valid : R.loom.mul.Valid R.chart R.chart R.chart where
  grid _ _ := {
    reg_box := R.reg_box
    d_box := R.d_box
    d_cross := R.d_cross }
  distL (a b c : R.Expr) U := by
    rw [R.distL]
    apply R.iso_of_carries
    exact fun v => hR.distR (a.refs v) (b.refs v) (c.refs v)
  distR (a b c : R.Expr) U := by
    rw [R.distR]
    apply R.iso_of_carries
    exact fun v => hR.distL (a.refs v) (b.refs v) (c.refs v)

theorem loom_legal : R.loom.Legal R.chart where
  toCoherent := R.loom_coherent
  map := R.loom_valid.integral

@[implicit_reducible] def seed := R.chart.seed

@[implicit_reducible] def model : R.seed.Model R.G := R.chart.model

instance : R.seed.Tensor := R.loom_legal.tensor

instance : R.model.Monoidal := R.loom_legal.monoidal

instance : Small.{1} R.seed.Obj := inferInstanceAs (Small.{1} R.Expr)

@[implicit_reducible] def costs : Costs R.model := R.chart.costs R.chart_closed

theorem costs_grid : R.costs.Grid := R.loom_valid.grid

open Stage Obj

theorem var_of_room {x} {Z W : R.Ref x} {b} (h : (R.con x).Room W Z b) :
    R.costs.Var ⟨x,Z⟩ ⟨x,W⟩ (.refl _) (Console.budget ν b) where
  nonneg := h.budget_nonneg
  reg U := by rw [Iso.refl_hom, Hom.id_map]; rfl
  lip U V hU hV := by
    rw [Iso.refl_hom, Hom.id_map, Hom.id_map]
    change |((R.deg x W).d U - (R.deg x Z).d U) -
      ((R.deg x W).d V - (R.deg x Z).d V)| ≤ _
    rw [R.d_diff W Z hU, R.d_diff W Z hV]
    exact h.variation U V

theorem horizontal {x} (Z W : R.Ref x) :
    ∃ L, R.costs.StableVar ⟨x,Z⟩ ⟨x,W⟩ (.refl _) L := by
  obtain ⟨b,h⟩ := (R.con x).exists_room W Z
  refine ⟨_, R.var_of_room h, ?_⟩
  intro (a : R.Expr)
  have eq : R.model.tensMapIso (x := a) (y := ⟨x,Z⟩) (y' := ⟨x,W⟩)
      (.refl _) (.refl _) = .refl _ := R.F.tensMapIso_refl a.root x
  rw [eq]
  exact R.var_of_room (R.refTens_room a.refs h)

@[implicit_reducible] def input : Input where
  S := R.seed
  G := R.G
  m := R.model
  cost := R.costs
  gen Y := by
    obtain ⟨x,h⟩ := hR.generates Y
    exact ⟨R.plain x,h⟩
  dense (a : R.Expr) := R.dense a.root a.refs
  top_tens a b := (R.costs_grid a b).d_top
  good (a : R.Expr) := a.refs = 0
  good_unit := rfl
  good_tens {a b : R.Expr} ha hb := by
    change R.refTens a.refs b.refs = 0
    rw [ha, hb, refTens_zero]
  good_top := by rintro ⟨x,Z⟩ (h : Z = 0); subst Z; exact R.d_top_zero x
  good_d := by
    rintro ⟨x,Z⟩ (h : Z = 0)
    subst Z
    intro U hU
    rw [← WithBot.coe_le_coe, ← Degree.extd_eq _ hU]
    exact R.extd_nonpos x U
  exists_var (a : R.Expr) := ⟨R.plain a.root, rfl, .refl _, R.horizontal a.refs 0⟩
  inv r hr := by
    obtain ⟨x,y,hx,⟨e⟩,-⟩ := hR.scaler r hr
    exact ⟨R.F.obj x, R.F.obj y, hx, ⟨(R.F.tensIso x y).symm.trans <|
      (R.F.mapIso e).trans R.F.unitIso⟩⟩

theorem input_grid : R.input.cost.Grid := R.costs_grid

/-! ## Rigidity applies to any extension -/

variable {R}

private theorem plain_prod (c : Costs R.input.m) {x y} (X : R.Cut x) (Y : R.Cut y) :
    (c.d (R.plain (R.P.prod x y))).extd (R.prodCut X Y) =
      (c.d (R.plain x)).extd X + (c.d (R.plain y)).extd Y := by
  have aux : ∀ Z : R.Ref (R.P.prod x y), Z = R.refProd 0 0 →
      (c.d ⟨_,Z⟩).extd (R.prodCut X Y) =
        (c.d (R.plain x)).extd X + (c.d (R.plain y)).extd Y := by
    rintro Z rfl
    exact c.prod (x := R.plain x) (y := R.plain y) X Y
  exact aux 0 R.refProd_zero.symm

private theorem plain_grid {c : Costs R.input.m} (g : c.Grid) (x y) :
    (R.F.rect x y).Grid (c.d (R.plain x)) (c.d (R.plain y)) (c.d (R.plain (x ⊗ₚ y))) := by
  have aux : ∀ Z : R.Ref (x ⊗ₚ y), Z = R.refTens 0 0 →
      (R.F.rect x y).Grid (c.d (R.plain x)) (c.d (R.plain y)) (c.d ⟨_,Z⟩) := by
    rintro Z rfl
    exact g (R.plain x) (R.plain y)
  exact aux 0 R.refTens_zero.symm

private def rebid (B : Extension R.input) : R.Rebid where
  D x Z := (B.cost.restrict B.J).d ⟨x,Z⟩
  closed _ := (B.cost.restrict B.J).closed _
  nonpos x X := by
    rw [Costs.restrict_reg, Costs.restrict_d]
    exact B.good_d (x := R.plain x) rfl _
  le x X h := by
    rw [Costs.restrict_reg, Costs.restrict_d]
    exact ⟨B.reg_cut h, B.d_cut (x := R.plain x) h⟩
  prod := plain_prod _
  grid x y := ⟨_,rfl,plain_grid (B.cost.restrict_grid B.J B.grid) x y⟩
  reg x Z X := by
    obtain ⟨L,v⟩ := R.horizontal 0 Z
    have h := (B.cost.restrict_var B.J (B.var v).toVar).reg X
    erw [Iso.refl_hom, Hom.id_map] at h
    exact h
  lip x Z := by
    obtain ⟨L,v⟩ := R.horizontal 0 Z
    refine ⟨L, fun X Y hX hY => ?_⟩
    have h := (B.cost.restrict_var B.J (B.var v).toVar).lip X Y hX hY
    erw [Iso.refl_hom, Hom.id_map, Hom.id_map] at h
    exact h
  diff x Z X hX := by
    obtain ⟨L,v⟩ := R.horizontal 0 Z
    have h := B.diff_cut v hX
    erw [Iso.refl_hom, Hom.id_map] at h
    rw [Costs.restrict_d, Costs.restrict_d]
    exact h

theorem unchanged (hr : R.Rigid) (B : Extension R.input) (x Z X) :
    (B.cost.d ⟨x,Z⟩).extd (B.J.cut X) = (R.deg x Z).extd X := by
  rw [← (rebid B).eq_of_rigid hr]
  change _ = ((B.cost.restrict B.J).d ⟨x,Z⟩).extd X
  by_cases h : ((B.cost.restrict B.J).d ⟨x,Z⟩).reg X
  · rw [Degree.extd_eq _ h, Degree.extd_eq _ ((B.cost.restrict_reg ..).mp h),
      Costs.restrict_d]
  · rw [Degree.extd_not _ h, Degree.extd_not _ ((B.cost.restrict_reg ..).not.mp h)]

end OAI.NumberTheory.BSD.Realize.Raw
