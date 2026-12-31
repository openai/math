module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.AFExact

/-! # Existence of additive maps -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

noncomputable section

open scoped Ac

private def zeroAF (C D : Ac) : AF C D where
  obj _ := 0
  map _ := 0
  map_add _ _ := (add_zero _).symm
  map_aid _ := (Mor.aid_zero D).symm
  map_seq _ _ := (Mor.seq_zero ..).symm

private theorem zeroAF_exact (C D : Ac) [Abel C] [Abel D] :
    (zeroAF C D).Exact := by
  intro _ _ _ _ _ _
  change ShortExactA (0 : Mor (0 : D) 0) (0 : Mor (0 : D) 0)
  exact {
    monic := fun _ _ _ => Subsingleton.elim ..
    epic := fun _ => ⟨0, Subsingleton.elim ..⟩
    exact := fun _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, fun _ => Subsingleton.elim ..⟩
  }

/-- There is always an additive map (the zero functor). -/
public theorem AddMap.exists_map (R S : Arith) : Nonempty (AddMap R S) :=
  ⟨{
    c := zeroAF _ _
    g := zeroAF _ _
    fiber := {
      app := fun _ => S.η.zeroIso
      natural := fun _ => ((IsZeroA.zero _).eq_to _).trans ((IsZeroA.zero _).eq_to _).symm
    }
    exactC := zeroAF_exact _ _
    exactG := zeroAF_exact _ _
    isBundle := fun {_} _ => inferInstanceAs (IsBundle (0 : S.C))
  }⟩

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
