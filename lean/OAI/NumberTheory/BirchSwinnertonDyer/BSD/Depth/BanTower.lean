module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.TowerCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi

/-! # Depth towers in `Ban` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.P3.Vol

namespace BSD.Depth

variable {P : Probe} {𝕜 : Type} [RCLike 𝕜]

instance : HasTower (Ban 𝕜 P) where
  obj X := Ban.bpi X.obj
  π X := Ban.bπ X.obj
  inj X := Ban.bι X.obj
  self _ := Ban.bι_bπ_self _
  ne _ := Ban.bι_bπ_ne _
  ext _ := Ban.bpi_ext

lemma DSeq.tower_bpi (X : DSeq (Ban 𝕜 P)) : X.tower = Ban.bpi X.obj := rfl
lemma DSeq.tπ_bπ (X : DSeq (Ban 𝕜 P)) (x : X.ι) : X.tπ x = Ban.bπ X.obj x := rfl
lemma DSeq.tι_bι (X : DSeq (Ban 𝕜 P)) (x : X.ι) : X.tι x = Ban.bι X.obj x := rfl

instance [P.Saturated] : TowerCost (Ban 𝕜 P) where
  proj X := Ban.ocost_bπ X.obj
  lift _ _ f h :=
    ⟨Ban.bliftPi f (Ban.canLiftPi_of_ocost_zero h),
      (Ban.ocost_bliftPi_eq_zero _).mpr h, fun _ => rfl⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
