module

public import OAI.NumberTheory.Langlands.AR.Hom.HomBasic
public import OAI.NumberTheory.Langlands.AR.Sat
public import OAI.NumberTheory.Langlands.AF.Refit
import OAI.NumberTheory.Langlands.AF.RebaseGraph
import Mathlib.Data.EReal.Inv

/-!
# Extending morphisms to saturation

Assume degree scales (inequality) and additionally scales exactly at top.
Then transport of graphs shows ready arrows extend.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Hom

open scoped Ac

variable {I : Type} {n : I → ℝ} {R S : AR n} {r : ℝ}

def ExactTop (F : Hom R S) (r : ℝ) : Prop :=
  ∀ X, S.d (F.row X) ⊤ = r * R.d X ⊤

theorem exactTop (F : Hom R S) (r : ℝ) (hr : R.Flat) (hs : S.Flat) :
    F.ExactTop r :=
  fun X => by rw [hs.d_top, hr.d_top, mul_zero]

variable {F : Hom R S}

theorem Scales.ready (h : F.Scales r) (ht : F.ExactTop r)
    {X Y} {f} {g} (p : R.Ready (X := X) (Y := Y) f g)
    {f'} {g' : ∀ v, Mor (S.win v (F.row X)) (S.win v (F.row Y))}
    (sg : F.gen.map f ≫ₐ (F.genIso Y).hom = (F.genIso X).hom ≫ₐ f')
    (sw : ∀ v a b, (F.loc v).map ((g v).seg a b) ≫ₐ (F.winIso v Y a b).hom =
      (F.winIso v X a b).hom ≫ₐ (g' v).seg a b) :
    S.Ready f' g' := by
  have ge : (S.gen.map (F.row.bipIso X Y).hom).push (F.genSub (R.gen.graphSb f)) =
      S.gen.graphSb f' :=
    h.gen.exact.rebase_graphSb R.gen S.gen F.row F.genIso F.genIso_nat sg
  constructor
  · rw [Integral, ht X, ← ge, d_iso]
    exact (mul_le_mul_of_nonneg_left p.integral (EReal.coe_nonneg.mpr h.gen.nonneg)).trans
      (h.mul_d_le _)
  · intro v a b
    rw [← ge, sp_iso, ← h.sp, p.sp_graph]
    exact (h.loc v).exact.rebase_graphSb (R.winAt v a b) (S.winAt v a b) F.row
      (fun X => F.winIso v X a b) (F.winIso_nat v a b) (sw v a b)

variable [SatAPI]

@[instance_reducible]
def satGen (F : Hom R S) : AF R.sat.C S.G :=
  (R.sat.gen.seq F.gen).refit (fun X => S.gen (F.row X)) (fun X => F.gi.app X)

@[instance_reducible]
def satWin (F : Hom R S) (v : I) : AF R.sat.C (Win (S.L v)) :=
  ((R.sat.win v).seq (Win.map (F.loc v))).refit
    (fun X => S.win v (F.row X)) (fun X => (F.wi v).app X)

@[instance_reducible]
def satGi (F : Hom R S) : AI (R.sat.gen.seq F.gen) F.satGen :=
  AF.refitIso ..

@[instance_reducible]
def satWi (F : Hom R S) (v : I) :
    AI ((R.sat.win v).seq (Win.map (F.loc v))) (F.satWin v) :=
  AF.refitIso ..

theorem Scales.sat_ready (h : F.Scales r) (ht : F.ExactTop r)
    {X Y : R.sat.C} (f : Mor X Y) :
    S.Ready (X := F.row X) (Y := F.row Y)
      (F.satGen.map f) (fun v => (F.satWin v).map f) :=
  h.ready ht (R.ready_sat f) (F.satGi.natural f)
    (fun v a b => congrArg (fun x => x.seg a b) ((F.satWi v).natural f))

@[instance_reducible]
def satRow (F : Hom R S) (h : F.Scales r) (ht : F.ExactTop r) : AF R.sat.C S.sat.C where
  obj X := S.fill (F.row X)
  map f := (h.sat_ready ht f).arrow
  map_aid X := Sat.ext S (F.satGen.map_aid X)
  map_seq f g := Sat.ext S (F.satGen.map_seq f g)
  map_add f g := Sat.ext S (F.satGen.map_add f g)

@[instance_reducible]
def sat (F : Hom R S) (h : F.Scales r) (ht : F.ExactTop r) : Hom R.sat S.sat where
  row := F.satRow h ht
  gen := F.gen
  loc := F.loc
  gi := F.satGi
  wi := F.satWi

variable (h : F.Scales r) (ht : F.ExactTop r)

theorem Scales.sat : (F.sat h ht).Scales r where
  gen := h.gen
  loc := h.loc
  sp v _ := h.sp v
  mul_d_le U := h.mul_d_le U

theorem Clocks.sat {c d} (hc : F.Clocks c d) :
    (F.sat h ht).Clocks c.sat d.sat :=
  hc

theorem sat_map_fill {X Y : R.C} (f : Mor X Y) :
    (F.sat h ht).row.map (R.fill.map f) = S.fill.map (F.row.map f) := by
  apply S.saturated_sat.faithful
  apply ((F.sat h ht).genIso (R.fill X)).hom_isIso.cancel_left.mp
  rw [← (F.sat h ht).genIso_nat]
  exact F.genIso_nat f

end OAI.NumberTheory.Langlands.AR.Hom
