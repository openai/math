module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotTensor
public import OAI.CategoryTheory.Langlands.ProlongationOfExactFunctors
import OAI.NumberTheory.Langlands.AFExact

/-!
# Transporting stage presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Shot

open CategoryTheory.Langlands

universe u
variable [Serre.Available.{u}]
    {H : Ac.{u}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
    {W X Y Z : Prolongation H}
    {w : Shot W} {x : Shot X} {y : Shot Y} {z : Shot Z}
    {f : Mor X Y} {f' : ∀ n, Mor (x.atN n) (y.atN n)}
    {S : Sb X} {S' : ∀ n, Sb (x.atN n)}

    {K : Ac.{u}} [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
    (F : TFun H K) (h : F.Scales 1)

@[instance_reducible]
def over (x : Shot X) : Shot (mapT F h X) where
  seq := SeqA.map F.toAF x.seq
  iso := (mapT F h).iso x.iso

theorem Pose.map (hf : x.Pose y f f') :
    (x.over F h).Pose (y.over F h) ((mapT F h).map f) (fun n => F.map (f' n)) := by
  obtain ⟨u,h1,h2⟩ := hf
  refine ⟨(SeqA.map F.toAF).map u, fun n => congrArg (F.map ·) (h1 n),?_⟩
  change _ ≫ₐ (mapT F h).map y.iso.hom = (mapT F h).map x.iso.hom ≫ₐ _
  have he : (mapT F h).map ((Q H).map u) = _ := map_Q_map F.toAF h u
  exact (congrArg (· ≫ₐ (mapT F h).map y.iso.hom) he).symm.trans (by
    rw [← AF.map_seq,h2,AF.map_seq])

theorem Veil.map (hs : x.Veil S S') :
    (x.over F h).Veil ((mapT F h).sub S) (fun n => F.sub (S' n)) := by
  have ex : (mapT F h).Exact := map_exact F.toAF h
  obtain ⟨_,_,u,v,hv,rfl,vh⟩ := hs.as_range
  rw [ex.sub_range]
  convert (hv.map F h).range using 1
  exact funext fun n => by rw [← vh,h.exact.sub_range]

theorem over_const (A : H) :
    ((const A).over F h).Pose (const (F A))
      ((incTIso F h).app A).hom (fun _ => aid _) := by
  rw [incTIso_app_hom]
  refine ⟨((SeqA.shape.constAI F.toAF).app A).hom, fun _ => rfl, ?_⟩
  change _ ≫ₐ aid _ = (mapT F h).map (aid (inc H A)) ≫ₐ _
  erw [AF.map_aid,Mor.aid_seq,Mor.seq_aid]
  rfl

theorem over_tensor (x : Shot X) (y : Shot Y) :
    ((x.over F h).tensor (y.over F h)).Pose ((x.tensor y).over F h)
      ((mapT F h).mul X Y).hom (fun _ => (F.mul _ _).hom) := by
  refine ⟨((SeqA.shape.mapT F).mul x.seq y.seq).hom,fun _ => rfl,?_⟩
  have he := (mapT F h).mul_nat x.iso.hom y.iso.hom
  rw [mapT_mul] at he
  exact he.symm
end Shot
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
