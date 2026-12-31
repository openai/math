module

public import OAI.NumberTheory.Langlands.CratePigment

/-!
# Recore carrying to moved coefficient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Passage

variable (q : Passage) (w : Height)

variable {g h k : PIT.Grade} {X Y Z : q.N}
variable {R : Graded q.N PIT.Grade}

lemma F_eta (R : Graded q.N PIT.Grade) (X) :
    q.F.map (R.eta X).hom = ((q.δ R).eta (q.img X)).hom := by
  erw [Graded.eta_hom, Graded.eta_hom]
  exact (q.F.map_seq ..).trans (congrArg₂ Mor.seq (q.F_runit_inv X)
    ((q.F_wl ..).trans (congrArg _ (q.F_unit_hom R))))

lemma F_join (R : Graded q.N PIT.Grade) (X) (e : g + h = k) :
    q.F.map (R.join X e) = (q.δ R).join (q.img X) e :=
  (q.F.map_seq ..).trans (congrArg₂ Mor.seq (q.F_assoc X (R.v h) (R.v g))
    ((q.F_wl ..).trans (congrArg _ (q.F_mul_hom R ((add_comm _ _).trans e)))))

lemma send_as {f : Mor X Y} {f'}
    (h : q.F.map f = f') :
    q.send (q.through.map f) = q.through'.map f' := congrArg q.through'.map h

lemma send_concatenate {f : q.D.B.Arr X Y} {g : q.D.B.Arr Y Z} {f' g'}
    (hf : q.send f = f') (hg : q.send g = g') :
    q.send (f ≫ₐ g) = f' ≫ₐ g' :=
  (q.send_seq ..).trans (congrArg₂ _ hf hg)

def enclose (f : Car R q.D.B.A g X Y) :
    Car (q.δ R) q.D'.B.A g (q.img X) (q.img Y) := .mk (q.send f.arr)

lemma enclose_add (f f' : Car R q.D.B.A g X Y) :
    q.enclose (f + f') = q.enclose f + q.enclose f' :=
  Car.ext (q.send_add f.arr f'.arr)

lemma enclose_act (f : Car R q.D.B.A h X Y) (e : g + h = k) :
    q.send (f.act e) = (q.enclose f).act e  :=
  q.send_concatenate (q.send_wr f.arr (R.v g)) (q.send_as (q.F_join R Y e))

lemma enclose_pure (R : Graded q.N PIT.Grade) (f : q.D.B.Arr X Y) :
    q.enclose (.pure R q.D.B.A f) = .pure _ _ (q.send f) :=
  Car.ext (q.send_concatenate (f := f) rfl (q.send_as (q.F_eta R Y)))

lemma enclose_thenTo (f : Car R q.D.B.A g X Y) (u : Car R q.D.B.A h Y Z) (e : g + h = k) :
    q.enclose (f.thenTo u e) = (q.enclose f).thenTo (q.enclose u) e :=
  Car.ext (q.send_concatenate (f := f.arr) rfl (q.enclose_act u e))

lemma enclose_whiskL (Z) (f : Car R q.D.B.A g X Y) :
    q.enclose (f.whiskL Z) = (q.enclose f).whiskL (q.img Z) :=
  Car.ext (q.send_concatenate (q.send_wl Z f.arr)
    (q.send_as (q.F_assoc_inv Z Y (R.v g))))
lemma enclose_arr (f : Car R q.D.B.A g X Y) {f'} (e : q.enclose f = f') :
    q.send f.arr = f'.arr := congrArg Car.arr e

lemma F_wr_as {f : Mor X Y} {f'} (e : q.F.map f = f') (Z) :
    q.F.map (f ▷ₐ Z) = f' ▷ₐ q.img Z := e ▸ q.F_wr ..

lemma F_wl_as {f : Mor X Y} {f'} (e : q.F.map f = f') (Z) :
    q.F.map (Z ◁ₐ f) = q.img Z ◁ₐ f' := e ▸ q.F_wl ..

lemma enclose_whiskR (f : Car R q.D.B.A g X Y) (Z) :
    q.enclose (f.whiskR Z) = (q.enclose f).whiskR (q.img Z) :=
  Car.ext (q.send_concatenate (q.send_as (q.F_braid X Z))
    (q.send_concatenate (q.enclose_arr _ (q.enclose_whiskL Z f))
      (q.send_as (q.F_wr_as (q.F_braid_inv Y Z) (R.v g)))))

lemma enclose_push {S} (u : R.Hom S) (f : Car R q.D.B.A g X Y) :
    q.enclose (f.push u) = (q.enclose f).push (u.moveAlong q.F) :=
  Car.ext (q.send_concatenate (f := f.arr) rfl (q.send_as (q.F_wl Y (u.app g))))

end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
