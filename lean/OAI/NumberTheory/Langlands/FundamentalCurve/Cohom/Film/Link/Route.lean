module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Compatible
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Seed

/-!
# Route between chart systems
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
    {d : Anchor} (U : k.Shelf d) (V : l.Shelf d)

structure Route where
  η : ∀ w r, a.Change (U.c w r) (V.c w r)
  ok : ∀ w r, a.Changes _ _ (η w r)

theorem route_exists [k.Ready] [l.Ready] (hm : a.Matched) : Nonempty (a.Route U V) := by
  choose η ok using fun w r => a.change_exists (U.c w r) (V.c w r) hm
  exact ⟨⟨η,ok⟩⟩

namespace Route
variable {a U V} (z : a.Route U V)

private theorem comm {r s : Page} {u v p f g}
    (hf : (U.c u r).Passes (U.c v s) p f)
    (hg : (V.c u r).Passes (V.c v s) p g)
    (h : ∀ n, r.span u n ≤ s.span v n) (X) :
    a.coeff.map (f.app X) ≫ₐ ((z.η v s).app X).hom =
      ((z.η u r).app X).hom ≫ₐ g.app (a.G X) := by
  refine k.test ((f.post _).seq (z.η v s).hom) ((z.η u r).hom.seq (g.pre _))
    ((U.c u r).exact.seq a.coeff_exact) (a.exact.seq (V.c v s).exact) ?_ X
  intro X
  apply ((V.c v s).F.iso (a.e.app X)).hom_monic.cancel.mp
  dsimp only [AT.seq_app,AT.post_app,AT.pre_app,AF.iso_hom,AI.hom_app]
  rw [Mor.seq_assoc,Mor.seq_assoc,← g.natural,
    ← Mor.seq_assoc ((z.η u r).app _).hom]
  exact (((hf X).map _ a.h).seq (z.ok v s X)).eq ((z.ok u r X).seq (hg _))
    (fun n => a.strip_step p _ _ (h n) _)

theorem rad (p r) {u v} (h : u ≤ v) (X) :
    a.coeff.map ((U.rad p r h).app X) ≫ₐ ((z.η v r).app X).hom =
      ((z.η u r).app X).hom ≫ₐ (V.rad p r h).app (a.G X) :=
  z.comm (U.passes_rad p r h) (V.passes_rad p r h) (r.mono h) X

theorem res (w b X) :
    a.coeff.map ((U.res w b).app X) ≫ₐ ((z.η w both).app X).hom =
      ((z.η w (side b)).app X).hom ≫ₐ (V.res w b).app (a.G X) :=
  z.comm (U.passes_res w b) (V.passes_res w b) (toBoth b w) X

theorem compatible (w r) :
    (U.proj w r).CompatibleBase (V.proj w r) a.e a.localIso (z.η w r).hom :=
  (z.ok w r).compatible (U.ok w r) (V.ok w r)

theorem seed {w} (hw : 0 < w) (b X) :
    a.coeff.map (U.seed hw b X) ≫ₐ ((z.η w (side b)).app (i X)).hom ≫ₐ
      (V.c w (side b)).F.map (a.e.app X).hom =
    (a.localIso.app _).hom ≫ₐ
      (inc K).map ((a.F.mul _ _).inv ≫ₐ (a.τ hw).hom ▷ₐ a.F X) ≫ₐ V.seed hw b (a.F X) := by
  refine (((U.pose_seed hw b X).map _ a.h).seq (z.ok _ _ X)).eq
    ((over_const _ a.h _).seq ((const_map _).seq (V.pose_seed hw b _))) ?_
  exact fun n => (a.strip_step _ (.yes hw) ((side b).slot w n) ((side b).base _ _) X).trans
    (Mor.aid_seq _).symm

end Route
end Link
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
