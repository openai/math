module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Lease

/-!
# Driver battery and exchange
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump EN Lab


variable {Y : Geo finiteKit} {A D : Bus}

private lemma pairNote {a b : Type} [Finite a] [Nonempty a] [Finite b] [Nonempty b] {I : Type}
    (x : Node Y a) (y : Node Y b) (f : I → a × b) :
    note (tandem x y) f = note x (fun i => (f i).1) * note y (fun i => (f i).2) :=
  rfl

namespace Bag
variable (x : Bag Y D)

abbrev cells (n : ℕ) := wire (Fin n → x.slots)

def bank : (n : ℕ) → Node Y (x.cells n)
  | 0 => 0
  | n+1 => sendBy (Fin.consEquiv _) (tandem x.node (bank n))

lemma note_bank {I : Type} (n) (f : I → x.cells n) :
    note (x.bank n) f = ∏ j : Fin n, note x.node (fun i => f i j) := by
  induction n with
  | zero =>
    let e : x.cells 0 ≃ Unit := ⟨fun _ => (), fun _ => 0,
      fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
    rw [bank,Finset.univ_eq_empty,Finset.prod_empty]
    exact (tile_gen (G := Y) f (regate e) 0).trans (by rw [push_zero])
  | succ n h =>
    erw [bank,note_sendBy,pairNote,h,Fin.prod_univ_succ]
    rfl

end Bag

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} (P : Spool B)

lemma Bag.bank_fine (h : P.Basics) (x : Bag P.Y D) {u} (hx : P.Fine x.node u) (n : ℕ) :
    P.Fine (x.bank n) (n * u) ∧ P.fee (x.bank n) = n * P.fee x.node := by
  induction n with
  | zero =>
    simp only [bank,Nat.cast_zero,zero_mul]
    exact ⟨h.zero _,h.fee_zero _⟩
  | succ n ih =>
    rw [bank,Nat.cast_succ,add_comm (n : ℝ),add_mul,add_mul,one_mul,one_mul]
    refine ⟨h.perm _ (h.tens hx ih.1),?_⟩
    exact (h.fee_perm ..).trans
      ((h.fee_tens hx ih.1).trans (congrArg (_ + ·) ih.2))

end

namespace Bag
variable (x : Bag Y D) (n : ℕ)

/-- Solution wire. -/
abbrev cargo (x : Bag Y D) (A : Bus) (n : ℕ) := wire (A × x.cells n)

abbrev base (u : Node Y A) : Node Y (x.cargo A n) := tandem u (x.bank n)

variable {n}

abbrev load (A : Bus) {n : ℕ} (u : Node Y (x.cargo A n)) : Bag Y A := ⟨_,u⟩

variable (A)

def flip (i : Fin n) : Equiv.Perm (x.cargo A n × x.slots) where
  toFun j := ((j.1.1, Function.update j.1.2 i j.2), j.1.2 i)
  invFun j := ((j.1.1, Function.update j.1.2 i j.2), j.1.2 i)
  left_inv _ := by simp
  right_inv _ := by simp

lemma flip_apply (i : Fin n) (j) :
    x.flip A i j = ((j.1.1, Function.update j.1.2 i j.2), j.1.2 i) := rfl

variable {A}

lemma flip_base (i : Fin n) (u : Node Y A) :
    sendBy (x.flip A i) (tandem (x.base n u) x.node) =
      tandem (x.base n u) x.node := by
  let I := x.cargo A n × x.slots
  apply tile_injective (f := id) Function.surjective_id
  change note _ id = note _ id
  erw [note_sendBy]
  have fs : (x.flip A i).symm = x.flip A i := rfl
  rw [fs]
  erw [pairNote,pairNote _ (x.bank n),note_bank,pairNote _ _ id,
    pairNote _ (x.bank n), note_bank]
  simp only [id_eq]
  let f := fun j => note x.node (fun k : I => k.1.2 j)
  let g := fun j => note x.node (fun k : I => Function.update k.1.2 i k.2 j)
  let last := note x.node (fun k : I => k.2)
  change _ * (∏ j, g j) * f i = _ * (∏ j, f j) * last
  have h : g i = last := by simp [g,last]
  have e : ∏ j ∈ Finset.univ.erase i, g j = ∏ j ∈ Finset.univ.erase i, f j :=
    Finset.prod_congr rfl fun j hj => by simp [g,f,(Finset.mem_erase.mp hj).1]
  rw [←Finset.mul_prod_erase _ f (Finset.mem_univ i),
      ←Finset.mul_prod_erase _ g (Finset.mem_univ i),h,e]
  ac_rfl

def tap (i : Fin n) (f : D →+ A) : Equiv.Perm (x.cargo A n) :=
  upperWire fun q => f (q i).1

lemma tap_apply (i : Fin n) (f : D →+ A) (j) :
    x.tap i f j = (j.1 + f (j.2 i).1, j.2) := rfl

lemma tap_add (i : Fin n) (f g : D →+ A) :
    x.tap i (f+g) = (x.tap i f).trans (x.tap i g) :=
  Equiv.ext fun _ => by rw [Equiv.trans_apply,tap_apply,tap_apply,tap_apply]; simp [add_assoc]

lemma tap_neg (i : Fin n) (f : D →+ A) :
    x.tap i (-f) = (x.tap i f).symm :=
  Equiv.ext fun _ => by apply (Equiv.eq_symm_apply _).mpr; rw [tap_apply,tap_apply]; simp

abbrev extra (n : ℕ) (f : D →+ A) : Equiv.Perm (x.cargo A n × x.slots) :=
  upperWire fun v => (f v.1,0)

lemma extra_apply (n : ℕ) (f : D →+ A) (j) :
    x.extra n f j = ((j.1.1 + f j.2.1, j.1.2), j.2) := by
  change ((_,_ + 0),_) = _
  rw [add_zero]
  rfl

variable (d : Fog Y) (q : Node Y (x.cargo A n))

abbrev swapCost (i : Fin n) :=
  cost (clearFog Y) (tandem q x.node) (x.flip A i)

lemma give_extra (f : D →+ A) :
    x.give (x.load A q) d f = cost d (tandem q x.node) (x.extra n f) := by
  rw [give_feed,cost_shakes]
  exact (d.shakes_upper ..).symm

lemma flip_extra (i : Fin n) (f : D →+ A) (j) :
    ((x.tap i f).prodCongr (.refl _)) (x.flip A i j) =
      x.flip A i (x.extra n f j) := by
  rw [extra_apply,flip_apply,flip_apply]
  simp [tap_apply x i f]

lemma from_fresh (i : Fin n) (f : D →+ A) :
    x.give (x.load A q) d f ≤ cost d q (x.tap i f) + 2 * x.swapCost q i := by
  rw [x.give_extra, ←cost_pad d q _ x.node]
  exact (cost_conj _ _ _ _ _ (x.flip_extra i f)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (cost_clear ..) (by norm_num)))

lemma cost_rival (i : Fin n) (f : D →+ A) :
    cost d (x.base n 0) (x.tap i f) ≤ 2 * sendLow x := by
  erw [←cost_pad _ _ _ x.node]
  refine (cost_sq _ _ _ _ _ _ (x.flip_base i _) (x.flip_extra i f)).trans_le ?_
  erw [←give_extra]
  change x.give (pack A _ 0 _) d f ≤ _
  rw [give_pack_r]
  exact low_out ..

lemma flip_other {i s : Fin n} (h : i ≠ s) (f : D →+ A) (j) :
    ((x.tap i f).prodCongr (.refl _)) (x.flip A s j) =
      x.flip A s (((x.tap i f).prodCongr (.refl _)) j) := by
  rw [flip_apply,flip_apply]
  simp [tap_apply x i f,h]

abbrev stretch (n : ℕ) (g : Equiv.Perm A) : Equiv.Perm (x.cargo A n) :=
  g.prodCongr (.refl _)

lemma stretch_base (n : ℕ) (g : Equiv.Perm A) (u : Node Y A) :
    sendBy (x.stretch n g) (x.base n u) = x.base n (sendBy g u) := by
  erw [base,stretch,send_pair,send_refl]

lemma stretch_tap (i : Fin n) (g : Equiv.Perm A) (f h : D →+ A)
    (e : ∀ a b, g (a + f b) = g a + h b) (j) :
    x.stretch n g (x.tap i f j) = x.tap i h (x.stretch n g j) := by
  rw [tap_apply,tap_apply]
  simp [stretch,e]
end Bag

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
