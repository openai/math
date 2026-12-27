module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Fog

/-!
# Realization extension required in the bundled comparison

Only on the final applications do we specialize a sea realization to
lattice evaluation. We also want to run the comparison to the
vertical recurrence complex with faithful coefficients, for proving
identities on the degree-one marked class representative (paint).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4

open P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Shore
variable {R : Realization}

abbrev Air (R : Realization) := RCat R.W.tameΛ .G

namespace Air

abbrev up (R : Realization) : Fog R ⥤ Air R :=
  RCat.up _ (Regime.le_G _)


abbrev oceanAux (R : Realization) : RCat R.W.tameA .G ⥤ Air R :=
  R.W.extendRCat .G ⋙ ICat.strong R.W.tameΛ .G ⋙ SCat.forget R.W.tameΛ .G

@[instance_reducible] def ocean (R : Realization) : RCat R.W.tameA .G ⥤ Air R where
  obj X := RCat.of (X.seq.map R.W.extend.obj) ((oceanAux R).obj X).rseq
  map f := ⟨f.mat.map R.W.extend, ((oceanAux R).map f).good⟩
  map_id X := (oceanAux R).map_id X
  map_comp f g := (oceanAux R).map_comp f g

instance (R : Realization) : (ocean R).Additive :=
  inferInstanceAs ((oceanAux R).Additive)

lemma ocean_up (R : Realization) :
    RCat.up _ (Regime.le_G _) ⋙ ocean R = fog R ⋙ up R := rfl

/-- Restrict a sea realization to Fog. -/
abbrev lee {C : Type*} [Category* C] (J : Air R ⥤ C) : Fog R ⥤ C :=
  up R ⋙ J

end Air
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
