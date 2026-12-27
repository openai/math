module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HDefs

/-!
# Path transport on cohomology
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

open Plate

variable {X : Land} {A : Box X} {x y : X.Pt}

theorem Sub.fly_val (S : A.Sub) (t : Jet x y) (a) :
    (S.sub.fly t a).val = A.fly t a.val :=
  (S.ι.fly t a).symm

theorem fly_cl (t : Jet x y) {a} (ha : (A.stalk x).Cycle a) :
    A.H.fly t ((A.stalk x).cl a ha) =
      (A.stalk y).cl (A.fly t a) ((A.fly t).cycle ha) :=
  (A.classMap.fly t ⟨a, ha⟩).trans <|
    congrArg (A.classMap y) (show A.cycles.sub.fly t ⟨a, ha⟩ =
      ⟨A.fly t a, (A.fly t).cycle ha⟩ from Subtype.ext (A.cycles.fly_val ..))

theorem fly_H (t : Jet x y) : A.H.fly t = (A.fly t).H := by
  refine DG.Hom.ext fun a => ?_
  obtain ⟨a, ha, rfl⟩ := (A.stalk x).exists_cl a
  exact (fly_cl t ha).trans ((A.fly t).H_cl a ha).symm

theorem lisse_iff : A.Lisse ↔ A.H.Lives := by
  simp only [Lisse, Lives, fly_H, DG.Hom.QI]
  rfl

theorem Lisse.lives_H (a : A.Lisse) : A.H.Lives := lisse_iff.mp a

theorem RawZeroD.lisse_iff (z : A.RawZeroD) : A.Lisse ↔ A.Lives :=
  Box.lisse_iff.trans z.bij_classIso.lives_iff.symm

theorem lisse_H_iff : A.H.Lisse ↔ A.Lisse :=
  A.zeroD_H.lisse_iff.trans lisse_iff.symm

theorem Lisse.H (a : A.Lisse) : A.H.Lisse :=
  lisse_H_iff.mpr a

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
