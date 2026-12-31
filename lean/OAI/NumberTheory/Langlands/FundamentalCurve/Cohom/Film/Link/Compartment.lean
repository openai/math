module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Strip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.IsoThrough
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Touch
import OAI.NumberTheory.Langlands.AFExact

/-!
# Chart comparison by stage transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Link

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {K : Ac.{0}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {S : Arith} {j : TFun K S.C} {t' : CohomTape K} {l : Film j t'}
    (a : k.Link l)
    {d : Anchor} {r : Page} {w : ℝ} (C : k.Chart d r w) (D : l.Chart d r w)

abbrev coeff := mapT a.F a.h
abbrev localIso := incTIso a.F a.h

abbrev Change :=
  AI (C.F.seq a.coeff.toAF) (a.G.toAF.seq D.F)

def Changes (η : a.Change C D) : Prop :=
  ∀ X, ((C.shot X).over a.F a.h).Pose (D.shot (a.F X))
    ((η.app (i X)).hom ≫ₐ D.F.map (a.e.app X).hom)
    (fun n => (a.strip (r.slot w n) X).hom)

theorem coeff_exact : a.coeff.Exact := map_exact _ a.h

theorem change_exists [k.Ready] [l.Ready] (hm : a.Matched) : ∃ η, a.Changes C D η := by
  choose f hf using fun X => pose_exists (x := (C.shot X).over a.F a.h)
    (y := D.shot (a.F X)) (a.strip_roll d r w · X)
  obtain ⟨η,hη⟩ := k.through (C.exact.seq a.coeff_exact) (a.exact.seq D.exact)
    (a.e.toAI.post D.F) f
    (fun X => (hf X).isIso fun _ => (a.strip _ X).hom_isIso)
    (fun {X Y} g =>
      (((C.pose g).map _ a.h).seq (hf Y)).eq ((hf X).seq (D.pose (a.F.map g)))
        (fun n => a.strip_nat (r.slot w n) g)) (by
      intro X P
      rw [C.exact.seq_sub,a.exact.seq_sub]
      change _ = (D.F.map (a.e.app X).hom).push _
      rw [← D.exact.sub_push]
      exact a.touch D (hm _) (((C.veil P).map _ a.h).push (hf X)))
  refine ⟨η,fun X => ?_⟩

  have h : (η.app (i X)).hom ≫ₐ D.F.map (a.e.app X).hom = f X := hη X
  rw [h]; exact hf X
end Link
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
