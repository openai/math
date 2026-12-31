module

public import OAI.NumberTheory.Langlands.ThroughCenter
import OAI.NumberTheory.Langlands.FunctorExt

/-! # Extending centered wires -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud
open scoped Ac

lemma tensor_square {C D : Ac} [Tensor C] [Tensor D]
    (F : AF C D) (μ : ∀ X Y, Mor (F X ⊗ₒ F Y) (F (X ⊗ₒ Y)))
    (br : ∀ X Y, μ X Y ≫ₐ F.map (tBraid X Y).hom = (tBraid _ _).hom ≫ₐ μ Y X)
    (wr : ∀ {X X'} (f : Mor X X') (Y),
      F.map f ▷ₐ F Y ≫ₐ μ _ _ = μ _ _ ≫ₐ F.map (f ▷ₐ Y))
    {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    F.map f ⊗ₐ F.map g ≫ₐ μ _ _ = μ _ _ ≫ₐ F.map (f ⊗ₐ g) := by
  have wl : F X ◁ₐ F.map g ≫ₐ μ _ _ = μ _ _ ≫ₐ F.map (X ◁ₐ g) := by
    apply (F.map_isIso (tBraid X Y').hom_isIso).cancel_right.mp
    rw [Mor.seq_assoc, br, ← Mor.seq_assoc, tBraid_nat, Mor.seq_assoc,wr,← Mor.seq_assoc,← br,
      Mor.seq_assoc, ← F.map_seq, Mor.seq_assoc, ← F.map_seq,tBraid_nat]
  rw [← wl_seq_wr, ← wl_seq_wr f, Mor.seq_assoc,wr,← Mor.seq_assoc, wl, Mor.seq_assoc,F.map_seq]

variable {M : Ac.{0}} [Tensor M]

abbrev decenter (A : Cloud) (X : A.center.N) : A.N := X

structure CoreLift (A : Cloud) (F : TFun A.N M) where
  arr {X Y : A.center.N} : Mor X Y → Mor (F (A.decenter X)) (F (A.decenter Y))
  wire {X Y : A.N} (f : Mor X Y) : arr (A.intoCenter.F.map f) = F.map f
  add {X Y} (f g : Mor X Y) : arr (f + g) = arr f + arr g
  seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) : arr (f ≫ₐ g) = arr f ≫ₐ arr g
  wr {X X'} (f : Mor X X') (Y : A.center.N) :
    arr f ▷ₐ F (A.decenter Y) ≫ₐ (F.mul _ _).hom = (F.mul _ _).hom ≫ₐ arr (f ▷ₐ Y)

namespace CoreLift
variable {A : Cloud} {F : TFun A.N M} (L : CoreLift A F)

def af : AF A.center.N M where
  obj X := F (A.decenter X)
  map := L.arr
  map_aid X := by
    have h := L.wire (aid (A.decenter X))
    rw [AF.map_aid, AF.map_aid] at h
    exact h
  map_seq := L.seq
  map_add := L.add

lemma braid (X Y : A.center.N) :
    (F.mul (A.decenter X) (A.decenter Y)).hom ≫ₐ L.arr (tBraid X Y).hom =
      (tBraid _ _).hom ≫ₐ (F.mul _ _).hom := by
  rw [← F.braid,← L.wire]
  rfl

@[instance_reducible] def tf : TFun A.center.N M where
  toAF := L.af
  mul X Y := F.mul (A.decenter X) (A.decenter Y)
  unit := F.unit
  mul_nat := tensor_square L.af _ L.braid L.wr
  braid := L.braid
  assoc X Y Z := by
    have h := F.assoc (A.decenter X) (A.decenter Y) (A.decenter Z)
    rw [← L.wire] at h
    exact h
  lunit X := by
    have h := F.lunit (A.decenter X)
    rw [← L.wire] at h
    exact h
  runit X := by
    have h := F.runit (A.decenter X)
    rw [← L.wire] at h
    exact h

lemma seq_tf : A.intoCenter.F.seq L.tf = F := by
  refine TFun.hext (fun _ => rfl) (fun f => heq_of_eq (L.wire f))
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · change (F.mul X Y).hom ≫ₐ L.tf.map (aid _) = _
    erw [AF.map_aid]; exact Mor.seq_aid _
  · change F.unit.hom ≫ₐ L.tf.map (aid _) = _
    erw [AF.map_aid]; exact Mor.seq_aid _

end CoreLift

@[instance_reducible] def copyTensorator {C D : Ac} [Tensor C] [Tensor D] (T : TFun C D)
    (μ) (η) (h : μ = T.mul) (k : η = T.unit) : TFun C D where
  toAF := T.toAF
  mul := μ
  unit := η
  mul_nat := by subst μ; exact fun _ _ => T.mul_nat _ _
  braid := by subst μ; exact T.braid
  assoc := by subst μ; exact T.assoc
  lunit := by subst μ η; exact T.lunit
  runit := by subst μ η; exact T.runit

@[instance_reducible] def tfCenterStrict (A : Cloud) (F : TFun M A.N) : TFun M A.center.N :=
  copyTensorator (F.seq A.intoCenter.F)
    (fun X Y => A.intoCenter.F.iso (F.mul X Y))
    (A.intoCenter.F.iso F.unit)
    (by funext X Y; exact IsoA.ext (Mor.aid_seq _).symm)
    (IsoA.ext (Mor.aid_seq _).symm)

end OAI.NumberTheory.Langlands.Cloud
