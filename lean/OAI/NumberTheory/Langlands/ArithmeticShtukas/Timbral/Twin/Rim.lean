module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Greve
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Strand
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Specialization of a tap
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications Place Coat Display Yard Supply PIT

private theorem ring_swap {N C : Ac.{0}} [Tensor N] {F : AF N C} {A : Active F}
    {R : Graded N PIT.Grade} {u} (v)
    (f : Car R A u (tUnit _) (tUnit _)) :
    F.map (tLUnit _).inv ≫ₐ f.act (show v + u = _ from rfl) ≫ₐ F.map (tLUnit _).hom =
      F.map (tRUnit _).inv ≫ₐ
        A.wl _ (f.arr ≫ₐ F.map (tLUnit _).hom) ≫ₐ F.map (R.mul rfl) := by
  have head (X : N) : (tRUnit X).inv ≫ₐ (tBraid _ _).hom = (tLUnit X).inv := by
    rw [← Mor.seq_aid ((tRUnit X).inv ≫ₐ _), ← (tLUnit X).hom_inv, Mor.seq_assoc,
      ← Mor.seq_assoc _ _ (tLUnit X).inv, tBraid_tLUnit]
    simp
  rw [Car.act, Active.wl, A.wr_seq, A.wr_passive]
  simp only [Mor.seq_assoc]
  rw [← raₐ% F.map_seq (tRUnit _).inv, head, ← F.map_seq, ← F.map_seq, ← F.map_seq]
  rw [Graded.join, Mor.seq_assoc, tLUnit_nat, ← Mor.seq_assoc (tAssoc ..).hom,
    tAssoc_tLUnit, tBraid_inv, ← R.braid (add_comm ..)]

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop}
variable {x : Host l y} (q : t.Twin s x) (w : Height)

theorem sp_tap {u} (v) (f : q.Oar u) (ok : (q.ink w).ok f.arr) :
    (q.film w).sp (q.D.B.F.map (tLUnit _).inv ≫ₐ
      f.act (show v + u = _ from rfl) ≫ₐ q.D.B.F.map (tLUnit _).hom) =
    q.tapper w v (q.reach w f) := by
  erw [ring_swap v f]
  have lt := (q.fleet.link_lunit (q.fleet.baseD.v u)).hom.seesD w
  have rt := (q.fleet.link_runit (q.fleet.baseD.v v)).inv.seesD w
  have μ := (q.fleet.link_mul (show v + u = _ from rfl)).seesD w
  have seq := (q.fleet.medium w).seq (show (q.fleet.medium w).ok f.arr from ok) lt.ok
  exact (rt.seq (((q.fleet.seesD w seq).wl (q.fleet.baseD.v v)).seq μ)).eq

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
