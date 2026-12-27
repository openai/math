module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Shade.ShadeImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good

open Plate Sing

variable {d : ℕ} {p : Specimen d ℂ} (h : p.Good)

local notation "here" => RingHom.id ℂ

theorem anti_inj (A : Type) [Field A] [CharZero A]
    {x : Betti (h.Y.pt here) A}
    (anti : bPull (h.deck.pt here).hom.continuous A x = -x)
    (hx : bPull (h.cover.pt here).hom.continuous A x = 0) : x = 0 := by
  exact Shade.inj h A anti hx

theorem anti_deg (A : Type) [Field A] [CharZero A]
    {x : Betti (h.Y.pt here) A}
    (anti : bPull (h.deck.pt here).hom.continuous A x = -x) :
    (Betti (h.Y.pt here) A).Deg d x := by
  exact Shade.middle h A anti
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good
