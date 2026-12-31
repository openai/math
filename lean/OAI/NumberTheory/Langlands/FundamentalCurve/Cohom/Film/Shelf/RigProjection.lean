module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Fan.FanIso
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Shelf.Rig

/-!
# Tensoring complexes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Shelf

open CategoryTheory.Langlands

open Page ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor} (s : k.Shelf d)

open Fan Lens

@[instance_reducible]
def plain (X : H) : Lens (Cohom.coeff H X) :=
  ⟨fun _ => inc H X, fun _ => aid _⟩

theorem plain_map {A B : H} (f : Mor A B) :
    (plain A).Via (plain B) ((Cohom.coeff H).map f) (fun _ => (inc H).map f) :=
  fun _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm

theorem plain_mul (A B : H) :
    ((plain A).tensor (plain B)).Via (plain (A ⊗ₒ B))
      ((Cohom.coeff H).mul A B).hom (fun _ => ((incT H).mul A B).hom) := by
  intro r
  change (aid _ ≫ₐ ((incT H).mul A B).hom) ≫ₐ aid _ = (aid _ ⊗ₐ aid _) ≫ₐ _
  rw [tMap_aid,Mor.seq_aid]

theorem plain_unit :
    (plain (tUnit H)).Via (one _) (Cohom.coeff H).unit.inv
      (fun _ => (incT H).unit.inv) := by
  intro r
  change ((incT H).unit.inv ≫ₐ aid _) ≫ₐ aid _ = aid _ ≫ₐ _
  simp

def move (w X A) : IsoA (s.gamma w X ⊗ₒ Cohom.coeff H A)
    (s.gamma w (X ⊗ₒ i A)) :=
  Fan.iso (tRight (inc H A)) (s.rig w X) (s.rig w _)
    (fun r => (s.proj w r).move X A) (fun b => s.res_pf w b X A)


theorem via_move (w X A) :
    ((s.lens w X).tensor (plain A)).Via (s.lens w _)
      (s.move w X A).hom (fun r => ((s.proj w r).move X A).hom) :=
  Fan.via_iso (tRight (inc H A)) (s.rig w X) (s.rig w _)
    (fun r => (s.proj w r).move X A) (fun b => s.res_pf w b X A)

@[instance_reducible]
def pf (w) : Projection i (Cohom.coeff H) (s.gamma w) where
  move := s.move w
  natural f g := Detects.eq (s.detects w _)
    (((s.via w f).tensor (plain_map g)).seq (s.via_move w _ _))
    ((s.via_move w _ _).seq (s.via w _))
    (fun r => (s.proj w r).natural f g)
  assoc X A B := Detects.eq (s.detects w _)
    (((s.via_move w X A).tensor (plain B).id).seq
      ((s.via_move w _ B).seq (s.via w _)))
    ((assoc _ _ _).seq (((s.lens w X).id.tensor (plain_mul A B)).seq (s.via_move w X _)))
    (fun r => (s.proj w r).assoc X A B)
  unit X := Detects.eq (s.detects w X)
    ((s.via_move w X _).seq (s.via w _))
    (((s.lens w X).id.tensor plain_unit).seq (Lens.unit _))
    (fun r => (s.proj w r).unit X)

theorem compatible (p) {u v} (h : u ≤ v) :
    (s.pf u).Compatible (s.pf v) (s.gammaRad p u v) :=
  fun X A => Detects.eq (s.detects v _)
    (((s.via_rad p h X).tensor (plain A).id).seq (s.via_move v _ _))
    ((s.via_move u X A).seq (s.via_rad p h _))
    (fun r => s.rad_pf r p h X A)

theorem leg_pf (w X A b) :
    src.map ((s.pf w).move X A).hom ≫ₐ s.leg w _ b =
    s.leg w X b ▷ₐ inc H A ≫ₐ ((s.proj w (side b)).move X A).hom :=
  match b with
  | false => s.via_move w X A left
  | true => s.via_move w X A right
end Shelf
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
