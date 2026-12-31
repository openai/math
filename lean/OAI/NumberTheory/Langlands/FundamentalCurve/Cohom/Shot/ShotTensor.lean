module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotGap
import OAI.CategoryTheory.Langlands.ProlongationOfExactFunctors

/-!
# Tensoring presentations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Shot

open CategoryTheory.Langlands

universe u
variable [Serre.Available.{u}]
    {H : Ac.{u}} [Abel H] [Measured H]
    {W X Y Z : Prolongation H}
    {w : Shot W} {x : Shot X} {y : Shot Y} {z : Shot Z}
    {f : Mor X Y} {f' : ∀ n, Mor (x.atN n) (y.atN n)}
    {S : Sb X} {S' : ∀ n, Sb (x.atN n)}

theorem Veil.as_range (h : x.Veil S S') :
    ∃ (Y : Prolongation H) (y : Shot Y) (u : Mor Y X), ∃ v, y.Pose x u v ∧ u.range = S ∧
      ∀ n, (v n).range = S' n := by
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨_,plain t.obj, (Q H).map t.incl ≫ₐ x.iso.hom, _,
    ⟨t.incl, fun _ => rfl, (Mor.aid_seq _).symm⟩, Mor.range_seq .., ht⟩

variable [Tensor H] [TensorMeasured H]

@[instance_reducible]
def tensor (x : Shot X) (y : Shot Y) : Shot (X ⊗ₒ Y) :=
  ⟨x.seq ⊗ₒ y.seq, x.iso.tensor y.iso⟩

theorem Pose.tensor {g : Mor W Z} {g'} (h : x.Pose y f f') (k : w.Pose z g g') :
    (x.tensor w).Pose (y.tensor z) (f ⊗ₐ g) (fun n => f' n ⊗ₐ g' n) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  refine ⟨u ⊗ₐ v,fun n => congrArg₂ _ (hu n) (hv n),?_⟩
  change (Q H).map (u ⊗ₐ v) ≫ₐ y.iso.hom ⊗ₐ z.iso.hom = x.iso.hom ⊗ₐ w.iso.hom ≫ₐ _
  rw [Q_map_tensor,tMap_seq_tMap,tMap_seq_tMap,h,k]

theorem Veil.right (h : x.Veil S S') (y : Shot Y) :
    (x.tensor y).Veil ((tRight Y).sub S) (fun n => (tRight (y.atN n)).sub (S' n)) := by
  obtain ⟨_,_,u,v,hv,rfl,vh⟩ := h.as_range
  rw [(tRight_exact _).sub_range]
  convert (hv.tensor y.id).range using 1
  · exact funext fun n => by rw [← vh,(tRight_exact _).sub_range];rfl

theorem assoc (x : Shot X) (y : Shot Y) (z : Shot Z) :
    ((x.tensor y).tensor z).Pose (x.tensor (y.tensor z)) (tAssoc ..).hom
      (fun _ => (tAssoc ..).hom) :=
  ⟨(tAssoc x.seq y.seq z.seq).hom, fun _ => rfl,
    (tAssoc_nat x.iso.hom y.iso.hom z.iso.hom).symm⟩

theorem inc_mul (A B : H) :
    ((const A).tensor (const B)).Pose (const (A ⊗ₒ B)) ((incT H).mul A B).hom
      (fun _ => aid _) := by
  refine ⟨((SeqA.shape.constT H).mul A B).hom, fun _ => rfl, ?_⟩
  rw [incT_mul]
  change _ ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ _
  erw [tMap_aid, Mor.aid_seq, Mor.seq_aid]
  rfl

abbrev unit (H : Ac.{u}) [Abel H] [Measured H] [Tensor H] [TensorMeasured H] :
    Shot (tUnit (Prolongation H)) :=
  plain (tUnit (SeqA H))

theorem inc_unit :
    (unit H).Pose (const (tUnit H)) (incT H).unit.hom (fun _ => aid _) := by
  refine ⟨(SeqA.shape.constT H).unit.hom, fun _ => rfl, ?_⟩
  rw [incT_unit]
  exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm

theorem right_unit (x : Shot X) :
    (x.tensor (unit H)).Pose x (tRUnit X).hom (fun _ => (tRUnit _).hom) :=
  ⟨(tRUnit x.seq).hom, fun _ => rfl, (tRUnit_nat x.iso.hom).symm⟩

end Shot
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
