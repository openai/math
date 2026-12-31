module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Rose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Reading a tape
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

abbrev Mini (b : LotBatch a) := a.br.Short (value b)

abbrev receipt (b : LotBatch a) : a.br.C.Obj :=
  a.br.mint.up.obj (meal a.U (a.raw.lamp a.recd) b)

abbrev report (b : LotBatch a) : Brine.Spot (value b) (receipt b) :=
  Brine.report (value b)

variable {b c d : LotBatch a} {X Y Z : a.br.C.Obj}

def Aboard (s : Brine.Spot (value b) X) (t : Brine.Spot (value c) Y)
    (g : X ⟶ Y) (f : Tape a.bow.M b c) : Prop :=
  s.Seen t g f.fire

abbrev arrow (f : Tape a.bow.M b c) : receipt b ⟶ receipt c :=
  a.br.mint.up.map (mealMap a.U (a.raw.lamp a.recd) f)

theorem arrow_aboard (hb : Mini b) (hc : Mini c) (f : Tape a.bow.M b c) :
    Aboard (report b) (report c) (arrow f) f :=
  Brine.seen_report hb hc _

variable {s : Brine.Spot (value b) X} {t : Brine.Spot (value c) Y}
    {f : Tape a.bow.M b c} {g : X ⟶ Y}

omit [Db.Law] in
theorem Aboard.seq {u : Brine.Spot (value d) Z} {k : Tape a.bow.M c d} {h : Y ⟶ Z}
    (p : Aboard s t g f) (q : Aboard t u h k) :
    Aboard s u (g ≫ h) (f.seq k) :=
  (Brine.Spot.Seen.seq p q).congr (.of_forall fun _ => (Machine.fire_seq ..).symm)

omit [Db.Law] in
theorem Aboard.eq {h : X ⟶ Y} (p : Aboard s t g f) (q : Aboard s t h f)
    (hs : s.Clear) : g = h :=
  Brine.Spot.Seen.eq p q (.of_forall fun _ => rfl) hs

omit [Db.Law] in
theorem Aboard.congr {k : Tape a.bow.M b c} (p : Aboard s t g f) (e : f.Same a.U k) :
    Aboard s t g k :=
  Brine.Spot.Seen.congr p (e.mono fun _ => congrArg _)

theorem arrow_seq (hb : Mini b) (hc : Mini c) (hd : Mini d)
    (f : Tape a.bow.M b c) (k : Tape a.bow.M c d) :
    arrow f ≫ arrow k = arrow (f.seq k) :=
  ((arrow_aboard hb hc f).seq (arrow_aboard hc hd k)).eq (arrow_aboard hb hd _)
    (Brine.clear_report hb)

theorem arrow_congr {k : Tape a.bow.M b c} (hb : Mini b) (hc : Mini c)
    (e : f.Same a.U k) : arrow f = arrow k :=
  ((arrow_aboard hb hc _).congr e).eq (arrow_aboard hb hc _) (Brine.clear_report hb)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
