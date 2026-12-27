module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cot

/-!
# Cotensor for DG

All operations by the two-sided functoriality on abelian groups.
Most identities can be tested on elementary symbols homogeneous
in both factors.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Plate

variable {p : Nat.Primes} {n : ℕ} {A B : DG} {x : A} {y : B} {i j : ℤ}

namespace Cot

@[simp] theorem sym_tw_left {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (x : G) (y : H) : sym p n (tw i x) y = tw i (sym p n x y) := by
  unfold tw; split <;> simp

@[simp] theorem sym_tw_right {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (x : G) (y : H) : sym p n x (tw i y) = tw i (sym p n x y) := by
  unfold tw; split <;> simp

section Bi

variable (p A B) in
def left (i : ℤ) : Cot p A B →+ Cot p A B := map p (A.part i) (.id _)

theorem left_sym (dx : A.Deg i x) :
    left p A B j (sym p n x y) = if j = i then sym p n x y else 0 := by
  by_cases k : Killed p n x ∧ Killed p n y
  · rw [left, map_sym _ _ k.1 k.2, AddMonoidHom.id_apply, dx.part]
    split <;> simp
  rw [sym_junk k]
  simp

theorem finite_left (z : Cot p A B) : (Function.support (fun i => left p A B i z)).Finite := by
  induction z using induction with
  | sym n x y hx hy =>
    refine (A.finite_part x).subset (fun i hi => ?_)
    exact fun h => hi (by dsimp only at h ⊢; rw [left, map_sym _ _ hx hy, h, sym_zero_left])
  | add x y hx hy =>
    simp only [map_add]
    exact (hx.union hy).subset (Function.support_add _ _)

variable {G : Type*} [AddCommGroup G] (f : ℤ → Cot p A B →+ G)

private theorem finite_sumLeft (z : Cot p A B) :
    Function.HasFiniteSupport (fun i => f i (left p A B i z)) :=
  (finite_left z).subset fun i hi e => hi (by dsimp only at e ⊢; rw [e, map_zero])

def sumLeft : Cot p A B →+ G := by
  refine .mk' (fun z => ∑ᶠ i, f i (left p A B i z)) ?_
  intro z z'
  simp only [map_add]
  exact finsum_add_distrib (finite_sumLeft _ _) (finite_sumLeft _ _)

theorem sumLeft_sym (dx : A.Deg i x) :
    sumLeft f (sym p n x y) = f i (sym p n x y) := by
  change ∑ᶠ j, f j (left p A B j (sym p n x y)) = _
  rw [finsum_eq_single _ i (fun j h => by rw [left_sym dx, _root_.ite_eq_right h, map_zero]),
    left_sym dx, _root_.ite_eq_left rfl]

end Bi

section DG

variable (p A B) in
def part (k : ℤ) : Cot p A B →+ Cot p A B :=
  sumLeft (fun i => map p (.id _) (B.part (k-i)))

theorem part_sym (dx : A.Deg i x) (dy : B.Deg j y) (k : ℤ) :
    part p A B k (sym p n x y) = if k = i+j then sym p n x y else 0 := by
  by_cases h : Killed p n x ∧ Killed p n y
  · rw [part, sumLeft_sym _ dx, map_sym _ _ h.1 h.2, dy.part]
    simp only [show k-i = j ↔ k = i+j by omega]
    split <;> simp
  rw [sym_junk h]
  simp

/-- To prove a property of one symbol, reduce to bihomogeneous symbols of the same depth. -/
theorem on_symbols (P : Cot p A B → Prop) (hx : Killed p n x) (hy : Killed p n y)
    (add : ∀ z z', P z → P z' → P (z+z'))
    (step : ∀ i j a b, Killed p n a → Killed p n b → A.Deg i a → B.Deg j b →
      P (sym p n a b)) :
    P (sym p n x y) := by
  have h0 : P 0 := by
    simpa using step 0 0 _ _ killed_zero killed_zero (DG.deg_zero ..) (DG.deg_zero ..)
  refine (DG.of_parts (x := x) (fun a => Killed p n a ∧ P (sym p n a y))
    (by simp [h0]) ?_ ?_).2
  · rintro a b ⟨ha, h⟩ ⟨hb, k⟩
    exact ⟨ha.add hb, by rw [sym_add_left ha hb]; exact add _ _ h k⟩
  intro i
  refine ⟨hx.map _, (DG.of_parts (x := y)
    (fun b => Killed p n b ∧ P (sym p n (A.part i x) b)) (by simp [h0]) ?_ ?_).2⟩
  · rintro a b ⟨ha, h⟩ ⟨hb, k⟩
    exact ⟨ha.add hb, by rw [sym_add_right ha hb]; exact add _ _ h k⟩
  · exact fun _ => ⟨hy.map _,
      step _ _ _ _ (hx.map _) (hy.map _) (DG.deg_part ..) (DG.deg_part ..)⟩

@[elab_as_elim]
theorem induction_deg {motive : Cot p A B → Prop} (z : Cot p A B)
    (sym : ∀ n i j x y, Killed p n x → Killed p n y → A.Deg i x → B.Deg j y →
      motive (Cot.sym p n x y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z :=
  induction z (fun _ _ _ hx hy => on_symbols motive hx hy add (sym _)) add

variable (p A B) in
def d : Cot p A B →+ Cot p A B :=
  map p A.d (.id _) + map p A.odd B.d

theorem d_sym (hx : Killed p n x) (hy : Killed p n y) :
    d p A B (sym p n x y) = sym p n (A.d x) y + sym p n (A.odd x) (B.d y) := by
  rw [d, AddMonoidHom.add_apply, map_sym _ _ hx hy, map_sym _ _ hx hy, AddMonoidHom.id_apply]

theorem d_d (z : Cot p A B) : d p A B (d p A B z) = 0 := by
  induction z using induction with
  | sym n x y hx hy =>
    rw [d_sym hx hy, map_add, d_sym (hx.map _) hy, d_sym (hx.map _) (hy.map _)]
    simp
  | add _ _ h k => simp [h, k]

theorem part_d (z : Cot p A B) :
    part p A B i (d p A B z) = d p A B (part p A B (i-1) z) := by
  induction z using induction_deg with
  | sym n a b x y hx hy dx dy =>
    rw [d_sym hx hy, map_add, part_sym dx.d dy,
      part_sym (DG.deg_odd.mpr dx) dy.d, part_sym dx dy]
    simp only [show i = a+1+b ↔ i-1 = a+b by omega,
      show i = a+(b+1) ↔ i-1 = a+b by omega]
    split
    · rw [d_sym hx hy]
    · simp
  | add _ _ h k => simp [h, k]

theorem part_part (z : Cot p A B) :
    part p A B i (part p A B j z) = if i = j then part p A B i z else 0 := by
  induction z using induction_deg with
  | sym n a b x y hx hy dx dy =>
    rw [part_sym dx dy j]
    by_cases e : i = j
    · by_cases h : j = a+b <;> simp [e, h, part_sym dx dy]
    · rw [_root_.ite_eq_right e]; split
      · rw [part_sym dx dy, _root_.ite_eq_right (by omega)]
      · rw [map_zero]
  | add _ _ h k =>
    rw [map_add, map_add, h, k]
    split <;> simp

theorem sum_part (z : Cot p A B) :
    ∃ s : Finset ℤ, ∑ i ∈ s, part p A B i z = z := by
  suffices ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → ∑ i ∈ t, part p A B i z = z by
    obtain ⟨s, hs⟩ := this
    exact ⟨_, hs s (by rfl)⟩
  induction z using induction_deg with
  | sym n i j x y hx hy dx dy =>
    refine ⟨{i+j}, fun t ht => ?_⟩
    simp [part_sym dx dy, Finset.singleton_subset_iff.mp ht]
  | add _ _ h k =>
    obtain ⟨s, hs⟩ := h
    obtain ⟨t, ht⟩ := k
    refine ⟨s ∪ t, fun u hu => ?_⟩
    simp [Finset.sum_add_distrib, hs _ (Finset.subset_union_left.trans hu),
      ht _ (Finset.subset_union_right.trans hu)]

end DG
end Cot

variable (p A B) in
/-- Cotensor DG, carrying the Koszul differential. -/
@[expose, instance_reducible]
def dgCot : DG where
  carrier := Cot p A B
  d := Cot.d p A B
  part := Cot.part p A B
  d_d := Cot.d_d
  part_d _ := Cot.part_d
  part_part _ _ := Cot.part_part
  sum_part := Cot.sum_part

namespace dgCot

theorem d_sym (hx : Killed p n x) (hy : Killed p n y) :
    (dgCot p A B).d (Cot.sym p n x y) =
      Cot.sym p n (A.d x) y + Cot.sym p n (A.odd x) (B.d y) := Cot.d_sym hx hy

theorem deg_sym (dx : A.Deg i x) (dy : B.Deg j y) :
    (dgCot p A B).Deg (i+j) (Cot.sym p n x y) :=
  (Cot.part_sym dx dy _).trans (_root_.ite_eq_left rfl)

theorem ge (ha : A.GE i) (hb : B.GE j) : (dgCot p A B).GE (i+j) := by
  intro k hk
  refine DG.vanishes_iff.mpr fun z => ?_
  induction z using Cot.induction_deg with
  | sym n a b x y hx hy dx dy =>
    by_cases h : a < i
    · rw [ha h dx, Cot.sym_zero_left, map_zero]
    by_cases h' : b < j
    · rw [hb h' dy, Cot.sym_zero_right, map_zero]
    exact (deg_sym dx dy).eq_zero (by omega)
  | add _ _ h k => simp [h, k]

end dgCot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
