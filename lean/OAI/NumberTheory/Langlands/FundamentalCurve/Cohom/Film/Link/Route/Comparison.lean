module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Link.Route
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Complex
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Compare

/-!
# Comparison of complexes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Link

namespace Route

open Page ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {K : Ac.{0}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    {S : Arith} {j : TFun K S.C} {t' : CohomTape K} {l : Film j t'}
    (a : k.Link l)
    {d : Anchor} (U : k.Shelf d) (V : l.Shelf d)

variable {a U V} (z : a.Route U V)

open Fan Lens Shelf

def iso (w X) : IsoA (changeCoeff a.F a.h (U.gamma w X)) (V.gamma w (a.G X)) :=
  Fan.iso a.coeff.toAF (U.rig w X) (V.rig w _)
    (fun r => (z.η w r).app X) (fun b => z.res w b X)

theorem via (w X) :
    ((U.lens w X).map a.coeff.toAF).Via (V.lens w (a.G X))
      (z.iso w X).hom (fun r => ((z.η w r).app X).hom) :=
  Fan.via_iso a.coeff.toAF (U.rig w X) (V.rig w _)
    (fun r => (z.η w r).app X) (fun b => z.res w b X)

@[instance_reducible]
def natural (w) :
    AI ((U.gamma w).seq (changeCoeff a.F a.h).toAF) (a.G.toAF.seq (V.gamma w)) where
  app := z.iso w
  natural f := Detects.eq (V.detects w _)
    (((U.via w f).map a.coeff.toAF).seq (z.via w _))
    ((z.via w _).seq (V.via w (a.G.map f)))
    (fun r => (z.η w r).natural f)

variable (a) in
theorem over (A) :
    ((plain A).map a.coeff.toAF).Via (plain (a.F A))
      ((baseIso a.F a.h).app A).hom (fun _ => (a.localIso.app A).hom) := by
  intro r
  rw [baseIso_eval_hom]
  change (a.localIso.app A).hom ≫ₐ aid _ = a.coeff.map (aid _) ≫ₐ _
  rw [AF.map_aid, Mor.aid_seq, Mor.seq_aid]


theorem pf (w) : (U.pf w).CompatibleBase (V.pf w) a.e (baseIso a.F a.h)
    (z.natural w).hom :=
  fun X A => Detects.eq (V.detects w _)
    ((Lens.mul a.coeff (U.lens w X) (plain A)).seq
      (((U.via_move w X A).map _).seq ((z.via w _).seq (V.via w _))))
    (((z.via w X).tensor (over a A)).seq (V.via_move w _ _))
    (fun r => z.compatible w r X A)

theorem leg (w X b) :
    src.map ((z.natural w).app X).hom ≫ₐ V.leg w _ b =
    (mapT a.F a.h).map (U.leg w X b) ≫ₐ ((z.η w (side b)).app X).hom :=
  match b with
  | false => z.via w X left
  | true => z.via w X right

def comparison :
    Comparison U.cohom V.cohom a.F a.h a.G a.e a.τ Set.univ where
  η := z.natural
  rad {p u v} _ h X := Detects.eq (V.detects v _)
    (((U.via_rad p h X).map a.coeff.toAF).seq (z.via v X))
    ((z.via u X).seq (V.via_rad p h _))
    (fun r => z.rad p r h X)
  pf := z.pf
  lift {_} hw A := by
    dsimp only [Shelf.cohom]
    apply V.leg_ext; intro b
    simp only [Mor.seq_assoc]
    rw [V.leg_map, raₐ% z.leg, ← Mor.seq_assoc, ← AF.map_seq,U.lift_leg]
    erw [V.lift_leg]
    exact z.seed hw b A

end Route
end Link
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
