module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Central
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Link
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime.ForeignTriv
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Transition
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
Coprime linked place gives a central trivialization.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac


namespace Link

open CategoryTheory.Langlands

variable {R : Arith} {v w : R.Place} (L : v.Link w) {X Y : R.C}
variable {a b c a' b' c' : ℝ}

private def changeIso (ha : v.weight * a = w.weight * a') (X : R.C) :
    IsoA (v.shift a X) (w.shift a' X) :=
  (.refl X : IsoA X X).tensor (L.iso ha)

private theorem change_nat (ha : v.weight * a = w.weight * a') (f : Mor X Y) :
    (v.shift a).map f ≫ₐ (L.changeIso ha Y).hom =
      (L.changeIso ha X).hom ≫ₐ (w.shift a').map f :=
  (wr_seq_wl f _).trans (wl_seq_wr f _).symm

private theorem change_mul (h : a + b = c) (h' : a' + b' = c')
    (ha : v.weight * a = w.weight * a')
    (hb : v.weight * b = w.weight * b')
    (hc : v.weight * c = w.weight * c') :
    (v.shiftMul h X).hom ≫ₐ (L.changeIso hc X).hom =
      (L.changeIso hb (v.shift a X)).hom ≫ₐ (w.shift b').map (L.changeIso ha X).hom ≫ₐ
        (w.shiftMul h' X).hom := by
  simp only [shiftMul_hom, shift_map, changeIso, IsoA.tensor, IsoA.refl]
  erw [raₐ% wl_seq_wr, raₐ% tAssoc_nat, Mor.seq_assoc, ← wl_seq, L.mul, ← wl_seq]

private theorem change_zero (e : v.weight * 0 = w.weight * 0) :
    (L.changeIso e X).hom ≫ₐ (w.shiftUnit X).hom = (v.shiftUnit X).hom := by
  simp only [shiftUnit_hom, changeIso, IsoA.tensor, IsoA.refl]
  erw [← Mor.seq_assoc, ← wl_seq, L.zero]

private theorem change_tensor (ha : v.weight * a = w.weight * a') :
    (L.changeIso ha (Y ⊗ₒ X)).hom ≫ₐ (tAssoc _ _ _).hom =
      (tAssoc _ _ _).hom ≫ₐ Y ◁ₐ (L.changeIso ha X).hom :=
  tAssoc_nat₃ Y X _

/-- Central trivialization via a coprime link. -/
@[instance_reducible]
def central (p : v.Coprime w) : v.Central := by
  let d a := v.weight * a / w.weight
  have m a : v.weight * a = w.weight * d a := (mul_div_cancel₀ _ w.weight_pos.ne').symm
  refine {
    triv := fun a X hx => (L.changeIso (m a) X).trans (p.foreign hx (d a))
    nat := fun a _ _ hx hy f => ?_
    tensor := fun a _ _ hx hy => ?_
    zero := fun hx => ?_
    mul := ?_ }
  · dsimp only [IsoA.trans]
    rw [raₐ% L.change_nat, p.foreign_nat hx hy, Mor.seq_assoc]
  · dsimp only [IsoA.trans]
    erw [p.foreign_tensor hx hy, wl_seq, raₐ% L.change_tensor]
  · apply IsoA.ext
    dsimp only [IsoA.trans]
    generalize_proofs e
    have h : d 0 = 0 := by simp [d]
    revert e
    rw [h, p.foreign_zero]
    exact fun _ => L.change_zero _
  · intro a b c h X hx
    have e : d a + d b = d c := by rw [← h]; simp only [d, mul_add, add_div]
    dsimp only [IsoA.trans]
    rw [raₐ% (L.change_mul h e (m a) (m b) (m c)), p.foreign_mul hx,
      raₐ% L.change_nat, AF.map_seq, Mor.seq_assoc]
