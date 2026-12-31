module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Envelop

/-!
# Courier sends carriers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

section
variable {N D : Ac.{0}} [Tensor N] {F : AF N D} {a : Active F}
variable {R S T U : Graded N PIT.Grade} {g : PIT.Grade} {X Y : N}

private lemma push_hop (b : R.Hom S) (d : S.Hom U) (c : R.Hom T) (e : T.Hom U)
    (h : b.app g ≫ₐ d.app g = c.app g ≫ₐ e.app g) (f : Car R a g X Y) :
    (f.push b).push d = (f.push c).push e := by
  apply Car.ext
  simp only [Car.arr_push, Mor.seq_assoc, ← AF.map_seq, ← wl_seq, h]

end

variable [Wires.ExtensionKit.{0,0}]


namespace Courier

variable (q : Courier) (w : Height)

variable {g h k : PIT.Grade} {X Y Z : q.N}

abbrev C := Car q.R q.D.B.A
abbrev C' := Car q.R' q.D'.B.A
abbrev BC := Car q.base q.D.B.A
abbrev BC' := Car q.base' q.D'.B.A

def car (f : q.C g X Y) : q.C' g (q.img X) (q.img Y) :=
  (q.enclose f).push q.gearMap

lemma car_add (f u : q.C g X Y) : q.car (f + u) = q.car f + q.car u :=
  (congrArg (Car.push q.gearMap) (q.enclose_add f u)).trans (Car.push_add ..)

lemma car_zero : q.car (0 : q.C g X Y) = 0 :=
  add_right_cancel (((q.car_add _ 0).symm.trans (congrArg q.car (zero_add _))).trans (zero_add _).symm)

lemma car_pure (f : q.D.B.Arr X Y) :
    q.car (.pure _ _ f) = .pure _ _ (q.send f) :=
  (congrArg (Car.push q.gearMap) (q.enclose_pure _ f)).trans (Car.push_pure ..)

lemma car_thenTo (f : q.C g X Y) (u : q.C h Y Z) (e : g + h = k) :
    q.car (f.thenTo u e) = (q.car f).thenTo (q.car u) e :=
  (congrArg (Car.push q.gearMap) (q.enclose_thenTo f u e)).trans (Car.push_thenTo ..)

lemma car_whiskL (Z) (f : q.C g X Y) :
    q.car (f.whiskL Z) = (q.car f).whiskL (q.img Z) :=
  (congrArg (Car.push q.gearMap) (q.enclose_whiskL Z f)).trans (Car.push_whiskL ..)

lemma car_whiskR (f : q.C g X Y) (Z) :
    q.car (f.whiskR Z) = (q.car f).whiskR (q.img Z) :=
  (congrArg (Car.push q.gearMap) (q.enclose_whiskR f Z)).trans (Car.push_whiskR ..)

lemma car_arr (f : q.C g X Y) :
    (q.car f).arr = q.send f.arr ≫ₐ q.through'.map (q.img Y ◁ₐ (q.gear g).hom) := rfl

lemma car_act (f : q.C h X Y) (e : g + h = k) :
    q.send (f.act e) ≫ₐ q.through'.map (q.img Y ◁ₐ (q.gear k).hom) =
      q.through'.map (q.img X ◁ₐ (q.gear g).hom) ≫ₐ (q.car f).act e :=
  (congrArg (fun u => u ≫ₐ _) (q.enclose_act f e)).trans (Car.push_act q.gearMap _ e)

def baseCar (u : q.BC g X Y) : q.BC' g (q.img X) (q.img Y) :=
  .mk (q.send u.arr)

lemma baseCar_push (u : q.BC g X Y) :
    q.baseCar u = (q.enclose u).push q.baseMap := by
  apply Car.ext
  change q.send u.arr = q.send u.arr ≫ₐ q.through'.map (q.img Y ◁ₐ aid (q.base'.v g))
  erw [tMap_aid, AF.map_aid, Mor.seq_aid]

lemma base_act (u : q.BC h X Y) (e : g + h = k) :
    q.send (u.act e) = (q.baseCar u).act e := by
  rw [baseCar_push]
  refine (q.enclose_act u e).trans ?_
  have j := Car.push_act q.baseMap (q.enclose u) e
  have i (Z : q.N) (g) : q.through'.map (q.img Z ◁ₐ q.baseMap.app g) = aid _ :=
    (congrArg q.through'.map (tMap_aid ..)).trans (q.through'.map_aid _)
  erw [i, i, Mor.seq_aid, Mor.aid_seq] at j
  exact j

lemma car_rep {f : q.C g X Y} {u : q.BC g X Y} (h : q.left.Rep f u) :
    q.right.Rep (q.car f) (q.baseCar u) := by
  rw [baseCar_push]
  exact (push_hop q.gearMap q.right.i (q.left.i.moveAlong q.F) q.pigmentMap
      (q.F_i g).symm (q.enclose f)).trans <|
    (congrArg (Car.push q.pigmentMap)
      ((q.enclose_push q.left.i f).symm.trans
        ((congrArg q.enclose h).trans (q.enclose_push q.left.π u)))).trans <|
    push_hop (q.left.π.moveAlong q.F) q.pigmentMap q.baseMap q.right.π
      ((q.F_π g).trans (Mor.aid_seq _).symm) _

lemma car_legal {r : ℝ} {f : q.C g X Y} (h : (q.ink r).Legal f) :
    (q.ink' r).Legal (q.car f) :=
  let ⟨_,a,b⟩ := h
  ⟨_, q.car_rep a, q.send_ok b⟩

end Courier
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
