module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Defs
public import OAI.NumberTheory.BSD.C03.ExtD.CostTens
import OAI.NumberTheory.BSD.Cat.Cyl.AmbientBasic
import OAI.NumberTheory.BSD.C03.ExtD.Pull
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Initial trial

Given exact grid, the unit background in the original category gives
a zero-error trial: here the mixed weaves are grid corners.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

namespace Initial

variable (I : Input) {x y : I.S.Obj}

/-- Background the unit. -/
abbrev A : Cat.Ambient I.m where
  H := I.G
  F := AddFun.id I.G
  volF _ := rfl
  b := I.G.unit

def forget (X : I.G.Obj) : (AddFun.id I.G).Link ((A I).act.obj X) X :=
  ⟨X.unitLeft⟩

abbrev l (x : I.S.Obj) :
    (AddFun.id I.G).Link ((A I).model.obj x) (I.m.obj x) :=
  forget I _

theorem forget_map {X Y : I.G.Obj} (f : X ⟶ₒ Y) :
    (forget I X).relHom (forget I Y) ((A I).act.map f) f :=
  (AddFun.Link.relHom_iff ..).mpr (Obj.unitLeft_nat f)

theorem cut_old (U : (I.m.obj x).Cut) :
    (l I x).cut ((A I).old U) = U :=
  (forget_map I U.incl).range.eq.trans U.range_incl

theorem old_cut (U : ((A I).obj x).Cut) :
    (A I).old ((l I x).cut U) = U := by
  rw [← d1_eq_zero, d1, ← (l I x).gap_cut, ← (l I x).gap_cut U, cut_old]
  simp

theorem nat (f : x ⟶ₚ y) :
    (l I x).map (l I y) ((A I).model.map f) = I.m.map f :=
  forget_map I _

def cost : Costs (A I).model := I.cost.pull (l I) (nat I)

theorem d_top (x : I.S.Obj) :
    ((cost I).d x).d ⊤ = (I.cost.d x).d ⊤ :=
  congrArg _ (l I x).cut_top

theorem good (hx : I.good x) : ((cost I).d x).Bounded 0 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro U h
    rw [d_top, I.good_top hx, sub_zero, zero_mul]
    exact I.good_d hx _ h
  · intro U h
    rw [zero_mul]
    exact I.good_d hx _ h

theorem var {e k} (he : I.cost.StableVar x y e k) :
    (cost I).Var x y ((A I).act.mapIso e) k :=
  I.cost.pull_var (l I) (nat I) ((A I).act.mapIso e) e (forget_map I e.hom) he.toVar

theorem cyl (y : I.S.Obj) (P : ((A I).obj x).Cut) :
    (l I _).cut ((A I).right y P) = (I.m.rect x y).left ((l I x).cut P) := by
  conv => lhs; rw [← old_cut I P]
  rw [(A I).right_old, cut_old, I.m.rect_left]

theorem corner (P Q : ((A I).obj x).Cut) (U : (I.m.obj y).Cut) :
    (l I _).cut ((A I).weave P Q U) =
      (I.m.rect x y).corner ((l I x).cut P) ((l I x).cut Q) U ⊤ := by
  rw [Cat.Ambient.weave, (l I _).cut_sup, (l I _).cut_inf,
    cyl I, cyl I, (A I).left_old, cut_old,
    Rect.corner, Rect.box_top_right, Rect.box_eq_inf, I.m.rect_right]

variable (g : I.cost.Grid)
include g

theorem reg {P Q U} (hp : ((cost I).d x).reg P) (hq : ((cost I).d x).reg Q)
    (hU : (I.cost.d y).reg U) :
    ((cost I).d _).reg ((A I).weave P Q U) := by
  change (I.cost.d _).reg ((l I _).cut _)
  rw [corner I]
  exact (g x y).reg_corner hp hq hU (I.cost.d y).reg_top

theorem d {P Q U} (hp : ((cost I).d x).reg P) (hq : ((cost I).d x).reg Q)
    (h : P ≤ Q) (hU : (I.cost.d y).reg U) :
    ((cost I).d _).d ((A I).weave P Q U) =
      ((cost I).d x).d P * (I.m.obj y).vol + len P * (I.cost.d y).d ⊤ +
        (((cost I).d x).d Q - ((cost I).d x).d P) * len U +
        (len Q - len P) * (I.cost.d y).d U := by
  change (I.cost.d x).reg ((l I x).cut P) at hp
  change (I.cost.d x).reg ((l I x).cut Q) at hq
  have fe (z : I.S.Obj) (V) : ((cost I).d z).d V = (I.cost.d z).d ((l I z).cut V) := rfl
  have t := (I.cost.d y).reg_top
  rw [fe, fe, fe, corner I,
    (g x y).d_corner ((l I x).cut_mono h) le_top hp hq hU t,
    (g x y).d_box hp t, (g x y).d_box hq hU, (g x y).d_box hp hU,
    (l I x).len_cut, (l I x).len_cut, Obj.len_top]
  cash only

end Initial
open Initial

/-- Weaves of regular cuts have the exact grid degrees in the unit ambient;
this supplies the initial trial. -/
public theorem initial (I : Input) (g : I.cost.Grid) : ∃ T : Trial I, T.err = 0 :=
  ⟨{
    A := Initial.A I
    vol_b := TensorVol.vol_unit
    cost := Initial.cost I
    err := 0
    err_nonneg := le_rfl
    err_le_one := zero_le_one
    d_top := Initial.d_top I
    good := Initial.good I
    var := Initial.var I
    reg_weave hp hq _ hU := reg I g hp hq hU
    d_weave hp hq h hU := (d I g hp hq h hU).ge
    var_weave {_ _ _ e _ _ _ U} he hp hq h hU := by
      rw [d I g hp hq h hU, d I g hp hq h ((he.reg U).mpr hU),
        Obj.Hom.len_map_of_injective e.bijective.1, e.vol_eq]
      cash only
  }, rfl⟩

end OAI.NumberTheory.BSD.C03.ExtD.Trial
