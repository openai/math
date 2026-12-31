module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatDefs
public import OAI.NumberTheory.Langlands.Stored.Active

/-!
# Bend a graded arrow by changing its auxiliary wires
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open LatticeModifications
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
    {R : Graded N G} {F : AF N C} {A : Active F}
    {X X' Y Y' : N} {g h k : G}

/-- Conjugate by passive arrows. -/
def bend (a : Mor X' X) (b : Mor Y Y') (f : Car R A g X Y) : Car R A g X' Y' :=
  (Car.pure R A (F.map a)).thenTo
    (f.thenTo (Car.pure R A (F.map b)) (add_zero _)) (zero_add _)

variable (a : Mor X' X) (b : Mor Y Y')

theorem bend_arr (f : Car R A g X Y) :
    (bend a b f).arr =
      F.map a ≫ₐ f.arr ≫ₐ F.map (b ▷ₐ (R.v g)) := by
  rw [bend, Car.arr_thenTo, Car.arr_pure, Mor.seq_assoc, Car.eta_act, Car.arr_thenTo,
    Car.act_pure, A.wr_passive]

theorem bend_act (f : Car R A g X Y) (e : h + g = k) :
    (bend a b f).act e =
      F.map (a ▷ₐ (R.v h)) ≫ₐ f.act e ≫ₐ F.map (b ▷ₐ (R.v k)) := by
  rw [bend, Car.act_thenTo _ _ (add_zero h) e, Car.act_thenTo _ _ e (add_zero k),
    Car.act_pure, Car.act_pure, A.wr_passive, A.wr_passive]

theorem bend_pure (f : Mor (F X) (F Y)) :
    bend a b (Car.pure R A f) =
      Car.pure R A (F.map a ≫ₐ f ≫ₐ F.map b) := by
  rw [bend, Car.thenTo_pure, Car.thenTo_pure]

theorem bend_regrade (f : Car R A g X Y) (e : g = h) :
    bend a b (f.regrade e) = (bend a b f).regrade e := by
  subst h
  rfl

theorem bend_unbend (x : IsoA X X') (y : IsoA Y Y') (f : Car R A g X Y) :
    bend x.hom y.inv (bend x.inv y.hom f) = f := by
  apply Car.ext
  rw [bend_arr, bend_arr, Mor.seq_assoc, Mor.seq_assoc,
    ← Mor.seq_assoc (F.map x.hom), ← F.map_seq, ← F.map_seq,
    ← wr_seq, x.hom_inv, y.hom_inv]
  simp


theorem bend_rep {c : Coat R} {f : Car R A g X Y} {u : Car c.B A g X Y} (h : c.Rep f u) :
    c.Rep (bend a b f) (bend a b u) :=
  (c.pure ..).thenTo (h.thenTo (c.pure ..) _) _

theorem bend_ok {c : Coat R} (d : c.Ink A)
    (ha : d.ok (F.map a)) (hb : d.ok (F.map b))
    {u : Car c.B A g X Y} (h : d.ok u.arr) :
    d.ok (bend a b u).arr :=
  d.thenTo (d.pure ha) (d.thenTo h (d.pure hb) _) _

theorem bend_supports {S : Store} {D : Stored S A} {r : S.Region}
    {f : Car R A g X Y} (h : D.Supports r f.arr) :
    D.Supports r (bend a b f).arr := by
  rw [bend_arr]
  exact (D.supports_passive ..).seq (h.seq (D.supports_passive ..))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
