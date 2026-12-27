module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Retune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Spark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.GlobalPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Elements

/-!
# The spark in the actual system

Construction of `Sheet.seed`. See also Kindling for formulas.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet

open _root_.CategoryTheory CategoryTheory
open P4 Wide

variable {C : Context} (D E : Sheet C) (a b : Spokes) (M : FAb)

/-- The spark, sent forward along arithmetic evaluation. -/
def litSpark : (D.pushed a M).Global ((C.R.eval.obj M.obj).obj D.lamp) :=
  (D.spark (D.ribbon a)).push _ (D.can a M)

lemma litSpark_bound : (D.litSpark a M).Bound 0 :=
  (D.spark_bound _).push _ _

/-- The spark on the actual wide system. -/
def ember : (D.wide a M).Global (D.W.obj M.obj) :=
  ((D.litSpark a M).pre (D.litAt M.obj).hom).map (D.connect a M).inv

lemma ember_connect :
    (D.ember a M).map (D.connect a M).hom = (D.litSpark a M).pre (D.litAt M.obj).hom := by
  rw [ember, Global.map_map, Iso.inv_hom_id, Global.map_id]

lemma ember_bound : (D.ember a M).Bound 0 :=
  ((D.litSpark_bound a M).pre _).map ((D.fits_connect_inv a M).refl 0)

lemma ember_depth (v) : ((D.ember a M).view v).Depth 0 := by
  simpa using D.ember_bound a M v

section
variable {M} {N : FAb} (f : M ⟶ N)

lemma litSpark_coeff :
    (D.litSpark a M).map (pushNat (C.R.eval.map f.hom) _ _) =
      (D.litSpark a N).pre ((C.R.eval.map f.hom).app _) :=
  Global.map_pushNat ..

private lemma cancel {T} {x y : (D.wide a N).Global T}
    (e : x.map (D.connect a N).hom = y.map (D.connect a N).hom) : x = y := by
  have h := congrArg (fun z => Global.map z (D.connect a N).inv) e
  simpa only [Global.map_map, Iso.hom_inv_id, Global.map_id] using h

lemma ember_coeff :
    (D.ember a M).map (D.coeff a f) = (D.ember a N).pre (D.W.map f.hom) := by
  apply cancel
  rw [Global.map_map, Global.pre_map, D.coeff_connect, ← Global.map_map, D.ember_connect,
    Global.pre_map, litSpark_coeff, Global.pre_pre, D.ember_connect, Global.pre_pre,
    D.lit_natural]

end

section
variable {D E a b} (h : Pass D E a b)

lemma litSpark_shift :
    (D.litSpark a M).map ((D.srcShift E a b).push _ _ _) =
      (E.litSpark b M).pre ((C.R.eval.obj M.obj).map (spread h.sheet)) := by
  unfold litSpark srcShift
  rw [← Global.map_push,
    spark_res h.sheet (D.grants h.src) (E.grants h.trg) h.star, Global.pre_push]

lemma ember_shift :
    (D.ember a M).map (D.shift E a b M) = (E.ember b M).pre ((inc h.sheet).app M.obj) := by
  apply cancel
  rw [Global.map_map, Global.pre_map, D.shift_connect, ← Global.map_map, D.ember_connect,
    Global.pre_map, litSpark_shift M h, Global.pre_pre, E.ember_connect, Global.pre_pre,
    inc_litAt]

end

@[reassoc] lemma ember_evalE {o} (ho : (D.source a).High o) (h : 0 ≤ o) :
    (D.ember a M).app ((D.high_iff a M o).mpr ho) ((D.ember_bound a M).mono h) ≫
        (D.evalE a M o).hom =
      (D.litAt M.obj).hom ≫
        (C.R.eval.obj M.obj).map ((D.spark (D.ribbon a)).app ho ((D.spark_bound _).mono h)) := by
  have ha := (D.high_iff a M o).mpr ho
  rw [← D.connect_onE a M ha, ← Global.map_app, Global.congr_app (D.ember_connect a M),
    Global.pre_app _ ((D.litSpark_bound a M).mono h)]
  exact congrArg (_ ≫ ·) (Global.push_app _ _ ho ((D.spark_bound _).mono h))

@[reassoc] lemma ember_evalB (v l) :
    ((D.ember a M).view v).app (D.ember_depth a M v) l ≫ (D.evalB a M v 0 l).hom =
      (D.litAt M.obj).hom ≫
        (C.R.eval.obj M.obj).map
          (((D.spark (D.ribbon a)).view v).app (D.spark_depth _ _) l) := by
  have e := congrArg (fun x => Global.view x v) (D.ember_connect a M)
  simp only [Global.map_view, Global.pre_view] at e
  have h : ((D.litSpark a M).view v).Depth 0 := by
    simpa using D.litSpark_bound a M v
  rw [← D.connect_app a M, ← Band.Local.map_app, Band.Local.congr_app e,
    Band.Local.pre_app h]
  exact congrArg (_ ≫ ·) (Band.Local.push_app _ ((D.can a M).band v) (D.spark_depth _ _) l)

/-! Seed to meromorphic sections -/

open Common

def coal : D.W.obj M.obj ⟶ (D.wide a M).M (Splaces ℚ ∅) :=
  ((D.wide a M).mero _).factorThru (D.ember a M).toTotal
    (((D.ember a M).factors_mero_iff _).mpr fun v _ => D.ember_depth a M v)

@[reassoc] lemma coal_arrow :
    D.coal a M ≫ ((D.wide a M).mero _).arrow = (D.ember a M).toTotal :=
  Subobject.factorThru_arrow ..

lemma coal_coeff {M N : FAb} (f : M ⟶ N) :
    D.W.map f.hom ≫ D.coal a N =
      D.coal a M ≫ (D.coeff a f).mapM ((D.coeff_fits a f).integral _) := by
  rw [← cancel_mono ((D.wide a N).mero (Splaces ℚ ∅)).arrow, Category.assoc,
    Category.assoc, coal_arrow, Hom.mapM_arrow, coal_arrow_assoc, ← Global.map_toTotal,
    ember_coeff, Global.pre_toTotal]

def fire : FAb.incl ⋙ D.W ⟶ D.view (.mero ∅) a where
  app M := D.coal a M
  naturality _ _ f := coal_coeff _ _ f

variable {D E a b}

lemma coal_shift (h : Pass D E a b) :
    D.coal a M ≫ (D.shift E a b M).mapM ((h.integral M).mono (Set.empty_subset _)) =
      (inc h.sheet).app M.obj ≫ E.coal b M := by
  rw [← cancel_mono ((E.wide b M).mero (Splaces ℚ ∅)).arrow, Category.assoc,
    Category.assoc, coal_arrow, Hom.mapM_arrow, coal_arrow_assoc, ← Global.map_toTotal,
    ember_shift M h, Global.pre_toTotal]

lemma fire_change (h : Pass D E a b) :
    D.fire a ≫ h.change (.mero ∅) (h.nodeReady (.glob ∅)) =
    Functor.whiskerLeft _ (inc h.sheet) ≫ E.fire b :=
  NatTrans.ext (funext fun M => coal_shift M h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
