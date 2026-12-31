module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Loose

/-!
# Triple box helpers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

structure Ax (x y z : ℕ) : Prop where
  xy : x ≠ y
  zy : z ≠ y
  zx : z ≠ x

variable {x y z : ℕ}

namespace Ax

theorem coeff_y (d : Ax x y z) (t : Weight) :
    t.coeff {z,x} = max (t.w y) 0 * t.coeff {y,z,x} :=
  t.coeff_split (by simp [d.zy.symm,d.xy.symm])

theorem vol (d : Ax x y z) (t : Weight) :
    t.vol = max (t.w z) 0 * max (t.w x) 0 * (max (t.w y) 0 * t.coeff {y,z,x}) := by
  rw [t.vol_two d.zx, d.coeff_y]

end Ax

variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [IsOrderedAddMonoid P] [Flowing P]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box P → L} {B : Box P} {i j a b : P}

namespace Rect
variable (h : Rect t W)
include h

theorem truss (d : Ax x y z) (hj : 0 ≤ j) (hi : 0 ≤ i) (ab : Apart a b) :
    (pane W B z x j i ⊔ W (cut B y a)) ⊓ (pane W B z x j i ⊔ W (cut B y b)) =
      pane W B z x j i ⊔ W (cut B y (a+b)) := by
  have fold u : pane W B z x j i ⊔ W (cut B y u) =
      pane W B x y i u ⊔ W (cut B z j) := by rw [pane, sup_assoc, sup_comm]; rfl
  obtain ⟨_,g⟩ := glass ((t.atBox B).w z) hj
  rw [fold, fold, fold, (h.showsPane d.zx.symm d.zy.symm g le_rfl rfl hi ab.left).coords
    (h.showsPane d.zx.symm d.zy.symm g le_rfl rfl hi ab.right), h.pane_split' d.xy hi ab]

variable {ι : Type*} [Fintype ι] {f : ι → P} {r : L}

theorem exhaust (d : Ax x y z) (hj : 0 ≤ j) (hi : 0 ≤ i)
    (l : Loose f) (ap : Apart a (∑ k, f k))
    (cost : (t.atBox B).w y ≤ mass a + ∑ k, mass (f k))
    (one : r ≤ pane W B z x j i ⊔ W (cut B y a))
    (all : ∀ k, r ≤ pane W B z x j i ⊔ W (cut B y (f k))) :
    r ≤ pane W B z x j i := by
  have zero : r ≤ pane W B z x j i ⊔ W (cut B y 0) := by
    rw [cut_zero]
    exact one.trans (sup_le_sup le_rfl (h.below ap.left))
  have many := l.ind (H := fun u => r ≤ pane W B z x j i ⊔ W (cut B y u)) zero all
    (fun _ _ ab p q => (le_inf p q).trans_eq (h.truss d hj hi ab))
  have u := (le_inf one many).trans_eq (h.truss d hj hi ap)
  rwa [h.zero (by rwa [map_add, map_sum]), sup_bot_eq] at u

omit [Flowing P] in
theorem exhaust_one (l : Loose f) (cost : (t.atBox B).w x ≤ mass (∑ k, f k))
    (le : r ≤ W B) (all : ∀ k, r ≤ W (cut B x (f k))) : r ≤ ⊥ := by
  rw [← h.zero cost]
  exact l.ind (H := fun u => r ≤ W (cut B x u)) (by rwa [cut_zero]) all
    (fun _ _ ap p q => (le_inf p q).trans_eq (h.split ap))

end Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
