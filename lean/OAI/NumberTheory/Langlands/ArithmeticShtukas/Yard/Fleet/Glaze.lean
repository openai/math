module

public import OAI.NumberTheory.Langlands.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel
import OAI.NumberTheory.Langlands.AbelRat

/-!
# Endpoint enamel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

variable {X Y : q.N} {g : PIT.Grade}

lemma echo_id (X) :
    q.Echo w (X := X) (Y := X) (.pure _ _ (aid _)) (fun _ => .pure _ _ (aid _)) :=
  q.echo_pure w (q.seesD_id w X) (q.seesA_id w X)

lemma echo_raw {X Y : q.N₀} (f : Mor X Y) :
    q.Echo w (.pure _ _ (q.rawD f)) (fun i => .pure _ _ (q.rawA f i)) :=
  q.echo_pure w ((q.link f).seesD w) ((q.link f).seesA w)

omit [Wires.ExtensionKit] in
private lemma scale_pre {L : Ac.{0}} [QLinear L] {B : Bench}
    {r : Graded B.N PIT.Grade} (F : AF L B.N)
    {X : L} {Y : B.N} (f : Car r B.A g (F X) Y) (t : ℚ) :
    (Car.pure r B.A (B.F.map (F.map (t • aid X)))).thenTo f (zero_add _) = t • f := by
  apply Car.ext
  rw [Car.arr_thenTo, Car.arr_pure, Mor.seq_assoc, Car.eta_act,
    F.map_qsmul, B.F.map_qsmul, AF.map_aid, AF.map_aid, Mor.qsmul_seq, Mor.aid_seq]
  rfl

variable {q w}

lemma Echo.transport {f f' : q.DCar g X Y} {i i' : q.ACar g X Y}
    (p : q.Echo w f i) (d : f = f') (a : ∀ j, i j = i' j) : q.Echo w f' i' := by
  rwa [← d, ← funext a]

lemma Echo.smul {f : q.DCar g X Y} {i} (p : q.Echo w f i) (t : ℚ) :
    q.Echo w (t • f) (fun j => t • i j) :=
  letI : QLinear q.N₀ := q.reed.qLinear_codomain
  ((q.echo_raw w (t • aid (q.bare X))).thenTo p (zero_add _)).transport
    (scale_pre q.inD.toAF f t) (fun j => scale_pre (q.inA j) (i j) t)

variable (q w)

/-- Fill in cabin wire identifications. -/
def mate {g} {X X' Y Y'} (x : q.each X = X') (y : q.each Y = Y')
    (f : q.DCar g X Y)
    (i : ∀ j, Car (q.gearA j) q.A.B.A g (X' j) (Y' j)) : Prop := by
  subst X' Y'
  exact q.Echo w f i

@[instance_reducible]
def enamel : Cart.Enamel q.gearD q.gearA where
  Cross X X' := q.each X = X'
  unit := rfl
  tensor := by rintro _ _ _ _ rfl rfl; rfl
  Mate := q.mate w
  id := by rintro _ _ rfl; exact q.echo_id w _
  zero := by rintro _ _ _ _ rfl rfl g; exact q.echo_zero ..
  add := by rintro _ _ _ _ _ rfl rfl; exact Echo.add
  smul := by rintro _ _ _ _ _ rfl rfl _ _ t p; exact Echo.smul p t
  thenTo := by rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl _ _ _ _ e h k; exact Echo.thenTo h k e
  whiskL := by rintro _ _ _ _ _ Z _ rfl rfl rfl _ _ h; exact Echo.whiskL h Z
  whiskR := by rintro _ _ _ _ _ Z _ rfl rfl rfl _ _ h; exact Echo.whiskR h Z

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
