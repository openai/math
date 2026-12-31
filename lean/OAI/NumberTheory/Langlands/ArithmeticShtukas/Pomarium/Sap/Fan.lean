module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Twist
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcBasic

/-! # Reassemble the spectator by a finite splitting -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
open LatticeModifications Column
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F) {a : N}
  {G : Type} [AddCommGroup G] (R : Graded N G)
  {x y : Atom N G} {n : ℕ}

lemma eject_into (p : Fin n → Mor (F a) (F (tUnit N)))
    (q : Fin n → Mor (F (tUnit N)) (F a)) (t : ∑ i, p i ≫ₐ q i = aid _) :
    (∑ i, Ent.seq (eject A (p i) R x) (into A (q i) R x)) = Ent.id .. := by
  let j (w : Mor (F a) (F a)) : Ent R A (plus x a) (plus x a) :=
    Ent.ofEq R A rfl (A.wl x.aux w)
  have h i : Ent.seq (eject A (p i) R x) (into A (q i) R x) = j (p i ≫ₐ q i) := by
    rw [eject, into, Ent.ofEq_seq, pop, Column.add,
      Mor.seq_assoc, ← Mor.seq_assoc (F.map _), ← F.map_seq, IsoA.hom_inv,
      F.map_aid, Mor.aid_seq, ← A.wl_seq]
  have add b c : j (b + c) = j b + j c := by
    simp only [j, Ent.ofEq, A.wl_add, Car.pure_add, Car.regrade_add]
  simp_rw [h]
  rw [← apply_sum_additive j add, t]
  unfold j
  rw [A.wl_aid]
  rfl

variable {A R}

lemma eject_ext {p : Fin n → Mor (F a) (F (tUnit N))}
    {q : Fin n → Mor (F (tUnit N)) (F a)} (t : ∑ i, p i ≫ₐ q i = aid _)
    {f g : Ent R A x (plus y a)}
    (h : ∀ i, f.seq (eject A (p i) R y) = g.seq (eject A (p i) R y)) :
    f = g := by
  rw [← Ent.seq_id f, ← Ent.seq_id g, ← eject_into A R _ _ t, Ent.seq_sum, Ent.seq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Ent.seq_assoc, h, Ent.seq_assoc]

private lemma pad_seq {z} (f : Ent R A x y) (g : Ent R A y z) :
    pad (f.seq g) a = Ent.seq (pad f a) (pad g a) :=
  Car.whiskR_thenTo ..

/-- Naturality with the active ent: test by popping the last spectator,
then use ordinary one-spectator naturality. -/
lemma exchange {b : N}
    {p : Fin n → Mor (F a) (F (tUnit N))}
    {q : Fin n → Mor (F (tUnit N)) (F a)}
    (t : ∑ i, p i ≫ₐ q i = aid _)
    (f : Ent R A x y)
    (h : ∀ i, A.Commute f.arr (p i))
    (h' : ∀ i, A.Commute (pad f b).arr (p i)) :
    Ent.seq (pad (pad f a) b) (turn A R y a b) =
      Ent.seq (turn A R x a b) (pad (pad f b) a) := by
  apply eject_ext t
  intro i
  rw [Ent.seq_assoc, turn_eject, ← pad_seq, seq_eject _ _ _ (h i), pad_seq,
    Ent.seq_assoc, seq_eject _ _ _ (h' i), ← Ent.seq_assoc, turn_eject]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap
