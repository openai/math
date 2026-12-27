module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Menu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduce

/-!
# Coefficient menu
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open CategoryTheory Common P3.Raw
open BSDSpec.Ports

/-- Pin ice. Here known directly, so that importing `menu` needn't
pull in Pin. -/
abbrev ice (X : Coeff) (p : Nat.Primes) (n : ℕ) : FRep (GalAbs ℚ) :=
  FRep.of (((X.matRep p).toCRep).modPow n).ab

abbrev profile (X : Coeff) : Profile where
  ι := X.ι
  conj := X.conj
  act := X.act
  continuous_act := X.continuous_act
  A p n := ⟨(ice X p n).ab.obj, inferInstance⟩
  vector p n := ModPow.mk p n
  vector_surj p n := ModPow.mk_surjective p n
  vector_ker p n x := ModPow.mk_eq_zero p n x
  spin p n g := ((ice X p n).spin g).hom
  lower p {n m} h := ((FRep.forgetAb (GalAbs ℚ)).map (X := ice X p n) (Y := ice X p m)
    ⟨((X.matRep p).toCRep.modPowDesc h).ab⟩).hom
  spin_vector p n g x := (X.matRep p).toCRep.modPow_ρ_mk n g x
  lower_vector p _ _ h x := (X.matRep p).toCRep.modPowDesc_mk h x

abbrev menu : Menu where
  j := qbarComplex
  conjugation := qbarConj
  j_conjugation := qbarComplex_qbarConj
  Obj := Coeff
  repr := profile
  act_conj X := X.act_conj
  mat _ _ := ⟨⟨Coeff.Hom.matrix, rfl⟩, fun _ _ => rfl⟩
  mat_id _ := rfl
  mat_comp _ _ := rfl
  mat_inj _ _ _ _ := Coeff.hom_ext
  mat_range X Y := Set.ext fun F => by
    refine ⟨?_, fun h => ⟨⟨F, h⟩, rfl⟩⟩
    rintro ⟨f,rfl⟩
    exact f.isEquivariant
  reduce {X Y} f p n :=
    ((FRep.forgetAb (GalAbs ℚ)).map (X := ice X p n) (Y := ice Y p n)
      ⟨((f.isEquivariant.matRep p).hom.modPow n).ab⟩).hom
  reduce_vector f p n x := CRep.map_modPow_mk (f.isEquivariant.matRep p).hom n x
  primary := Coeff.IsPrimary
  entry S := Entry S
  entry_mono _ _ h := Entry.mono h
  eventually_entry := eventually_entry

lemma guard_iff (S : Finset Nat.Primes) : Guard S ↔ Guarded S := Iff.rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
