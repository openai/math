module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.CordFlare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Coupled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Backlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.CoupledOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Ticket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Enlighten

/-!
# Twins from the backlot light up in realizations

For appropriate twins we get the lift from the extension
in cords to a global realization (in particular suitable
for the period orbit argument), via path presentation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate ExtQ Common

namespace Twin

variable {V : Cord meshQ} (T : Twin V)

/-- Realization of a twin. -/
structure Neon (R : Rzn V.space) where
  S : Rzn T.U.space
  coupled : T.U.Coupled S
  global : S.Global
  incl : R.Hom S T.i ⊤
  proj : S.Hom Rzn.unit T.p ⊤

variable {T} {R : Rzn V.space}

@[instance_reducible]
def Neon.extension (a : T.Neon R) : Higher.Extension R where
  M := ⟨T.U.space, a.S⟩
  incl := T.i
  proj := T.p
  isGlobal := a.global
  hom_incl := a.incl
  hom_proj := a.proj
  injective := T.seq.inj ()
  exact := (T.seq.ex ()).linearMap_ker_eq.symm
  surjective := T.seq.surj ()

theorem neon {E : EC ℚ} {m : ℕ} (hm : 2 ≤ m)
    (T : OneTwin E.qp m) (h : T.seq.cls ∈ PathMark.backlot E m)
    (hn : Nontrivial (E.qp.cordOne.twist m).space) :
    Nonempty (T.Neon ((E.qp.realizeN (placeQ ()) 1).twist m)) := by
  obtain ⟨K, surj⟩ := RegImage.ticket E m hm T.seq (RegImage.backlot_le_reg E m hm h)
  obtain ⟨S, hc, hg, hi, hp⟩ := K.enlighten surj _
    ((E.qp.cordNQ_coupled 1).twist m)
    ((E.qp.realizeN_global _ 1).twist m)
    hn T.seq
  exact ⟨⟨S, hc, hg, hi, hp⟩⟩

end Twin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
