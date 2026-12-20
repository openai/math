module
public import OAI.NumberTheory.BSD.C02.Model.Local
public import OAI.NumberTheory.BSD.C02.Assembly.Diorama

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Tower

variable {K : NF} {v : K.Pl} (T : Tower v) {s : Scale}

inductive Shear :
    {i j : Coord s × ℕ} → T.Lat i.1 i.2 → T.Lat j.1 j.2 →
      HeckeWeil.Ent.Value (i.1.lab (.digit v.1 i.2)) (j.1.lab (.digit v.1 j.2)) → Prop
  | mk {X Y : Coord s} {k : ℕ} {U : T.Lat X k} {V : T.Lat Y k}
      (f : Tbl Y X ℤ) (h : U ≤ V.comap f) :
      Shear (i := (X,k)) (j := (Y,k)) U V (f.dmap (.digit v.1 k))

abbrev diorama (s : Scale) : Diorama s.ent where
  I := Coord s × ℕ
  lab i := i.1.lab (.digit v.1 i.2)
  Pt i := T.Lat i.1 i.2
  sq := Lat.dsq
  anc i := T.anchor i.1 i.2
  shear := T.Shear

end OAI.NumberTheory.BSD.C02.Tower
