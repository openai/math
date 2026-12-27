module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Box
public import Mathlib.Data.ZMod.Basic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Pointwise

namespace BSD.Probe

def digits (m n : ℕ) : Set (ZMod m) :=
  (fun x : ℤ => (x : ZMod m)) '' (Set.Icc 0 n)

variable {m n : ℕ}

theorem finite_digits : (digits m n).Finite :=
  (Set.finite_Icc ..).image _

theorem intCast_mem_digits {x : ℤ} (hx : x ∈ Set.Icc (0:ℤ) n) :
    (x : ZMod m) ∈ digits m n := ⟨_,hx,rfl⟩

theorem natCast_mem_digits {x : ℕ} (hx : x ≤ n) :
    (x : ZMod m) ∈ digits m n :=
  ⟨x, ⟨by omega,by omega⟩, by simp⟩

@[simp] theorem zero_mem_digits : (0 : ZMod m) ∈ digits m n := by
  simpa using natCast_mem_digits (m := m) (Nat.zero_le n)

theorem nonempty_digits : (digits m n).Nonempty :=
  ⟨_,zero_mem_digits⟩

theorem digits_mono {k} (h : n ≤ k) : digits m n ⊆ digits m k :=
  Set.image_mono (Set.Icc_subset_Icc_right (by omega))

theorem mem_digits_iff [NeZero m] {x : ZMod m} :
    x ∈ digits m n ↔ x.val ≤ n := by
  constructor
  · rintro ⟨x,⟨h0,h1⟩,rfl⟩
    obtain ⟨x,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    dsimp only
    rw [Int.cast_natCast, ZMod.val_natCast]
    exact (Nat.mod_le ..).trans (by omega)
  · intro h
    simpa using natCast_mem_digits (m := m) h

theorem digits_eq_univ [NeZero m] (h : m ≤ n + 1) : digits m n = Set.univ :=
  Set.eq_univ_of_forall fun x => mem_digits_iff.mpr (by have := x.val_lt; omega)

theorem digits_inj (h : n < m) :
    (Set.Icc (0 : ℤ) n).InjOn (fun x : ℤ => (x : ZMod m)) := by
  let : NeZero m := ⟨by omega⟩
  rintro x ⟨hx0,hx1⟩ y ⟨hy0,hy1⟩ he
  have ex := (ZMod.val_intCast (n := m) x).trans (Int.emod_eq_of_lt hx0 (by omega))
  have ey := (ZMod.val_intCast (n := m) y).trans (Int.emod_eq_of_lt hy0 (by omega))
  dsimp only at he
  rw [← ex, ← ey, he]

private theorem side (n : ℕ) : (Set.Icc (0 : ℤ) n).ncard = n+1 := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]; omega

theorem ncard_digits [NeZero m] :
    (digits m n).ncard = min (n+1) m := by
  rcases lt_or_ge n m with h|h
  · rw [digits, Set.InjOn.ncard_image (digits_inj h), side, min_eq_left h]
  · rw [digits_eq_univ (by omega), Set.ncard_univ, min_eq_right (by omega)]
    simp [Nat.card_eq_fintype_card, ZMod.card]

private theorem flip (n : ℕ) : - Set.Icc (0 : ℤ) n = {-(n:ℤ)} + Set.Icc (0 : ℤ) n := by
  rw [← Set.Icc_self, Set.Icc_add_Icc le_rfl (by omega), Set.neg_Icc]
  simp

theorem digits_add (m n k : ℕ) :
    digits m (n+k) = digits m n + digits m k := by
  have e : Set.Icc (0:ℤ) (n+k : ℕ) = Set.Icc (0:ℤ) n + Set.Icc (0:ℤ) k := by
    simp [Set.Icc_add_Icc (Int.natCast_nonneg n) (Int.natCast_nonneg k)]
  rw [digits,e]
  exact Set.image_add (Int.castAddHom _)

theorem neg_digits (m n : ℕ) : -digits m n = {-(n : ZMod m)} + digits m n := by
  change -((Int.castAddHom _) '' _) = _
  rw [← Set.image_neg, flip, Set.image_add, Set.image_singleton, map_neg]
  simp; rfl

theorem image_digits {m'} (h : m' ∣ m) :
    (ZMod.castHom h (ZMod m')) '' digits m n = digits m' n := by
  simp only [digits, Set.image_image, map_intCast]

theorem injOn_digits {m'} (h : m' ∣ m) (hne : n < m') :
    (digits m n).InjOn (ZMod.castHom h (ZMod m')) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  simp only [map_intCast] at he
  rw [digits_inj hne hx hy he]

namespace Stone.Privacy

variable {P : Probe.{0}} {B : P.Stone} (S q : B.Privacy)

abbrev ibox (n : ℕ) : (q.W ℤ).Part := S.box q (Set.Icc 0 n)

abbrev mbox (m n : ℕ) : (q.W (ZMod m)).Part := S.box q (digits m n)

@[simp] theorem neg_ibox (n : ℕ) : - S.ibox q n = S.ibox q n := by
  rw [ibox, ← box_neg, flip, box_singleton_add]

@[simp] theorem neg_mbox (m n : ℕ) : - S.mbox q m n = S.mbox q m n := by
  rw [mbox, ← box_neg, neg_digits, box_singleton_add]

@[simp] theorem ibox_zero : S.ibox q 0 = ⊥ := by
  simp [ibox]

@[simp] theorem mbox_zero (m : ℕ) : S.mbox q m 0 = ⊥ := by
  simp [mbox,digits]

theorem ibox_add (n k : ℕ) : S.ibox q (n+k) = S.ibox q n + S.ibox q k := by
  have hn := Int.natCast_nonneg n
  have hk := Int.natCast_nonneg k
  simp [ibox, ← box_add _ _ (Set.nonempty_Icc.mpr hn) (Set.nonempty_Icc.mpr hk),
    Set.Icc_add_Icc hn hk]

theorem mbox_add (m n k : ℕ) : S.mbox q m (n+k) = S.mbox q m n + S.mbox q m k := by
  simp [mbox, digits_add, box_add _ _ nonempty_digits nonempty_digits]

theorem ibox_sub_ibox (n k : ℕ) : S.ibox q n - S.ibox q k = S.ibox q (n+k) := by
  change S.ibox q n + - S.ibox q k = _
  rw [neg_ibox, ibox_add]

theorem mbox_sub_mbox (m n k : ℕ) : S.mbox q m n - S.mbox q m k = S.mbox q m (n+k) := by
  change S.mbox q m n + - S.mbox q m k = _
  rw [neg_mbox, mbox_add]

theorem ibox_mono : Monotone (S.ibox q) :=
  fun _ _ h => box_mono le_rfl (Set.Icc_subset_Icc_right (by omega))

theorem mbox_mono (m) : Monotone (S.mbox q m) :=
  fun _ _ h => box_mono le_rfl (digits_mono h)

theorem mbox_large [NeZero m] (h : m ≤ n + 1) : S.mbox q m n = S.box q Set.univ := by
  rw [mbox, digits_eq_univ h]

theorem image_ibox (m n : ℕ) :
    (S.ibox q n).image (q.push (Int.castAddHom (ZMod m))) = S.mbox q m n :=
  box_image_push ..

theorem image_mbox {m'} (h : m' ∣ m) (n) :
    (S.mbox q m n).image (q.push (ZMod.castHom h _).toAddMonoidHom) = S.mbox q m' n := by
  rw [mbox, box_image_push]
  change S.box q ((ZMod.castHom h (ZMod m')) '' _) = _
  rw [image_digits]

theorem box_Icc_int (a b : ℤ) :
    S.box q (Set.Icc a b) = S.ibox q (b-a).toNat := by
  by_cases h : a ≤ b
  · rw [← S.box_singleton_add q (-a), ← Set.Icc_self, Set.Icc_add_Icc le_rfl h,
      neg_add_cancel, ibox, Int.toNat_of_nonneg (by omega)]
    rw [sub_eq_add_neg, add_comm]
  · rw [Set.Icc_eq_empty h, box_empty, Int.toNat_of_nonpos (by omega), ibox_zero]

theorem iSup_ibox : ⨆ n, S.ibox q n = S.box q Set.univ := by
  apply le_antisymm (iSup_le fun _ => box_le_box_univ)
  let A (n : ℕ) := Set.Icc (-(n:ℤ)) (n:ℤ)
  have hm : Monotone A :=
    fun _ _ _ => Set.Icc_subset_Icc (by omega) (by omega)
  have hu : Set.univ = ⋃ n, A n := by
    refine Set.Subset.antisymm (fun x _ => Set.mem_iUnion.mpr ⟨x.natAbs,?_⟩)
      (Set.subset_univ _)
    exact ⟨by omega, by omega⟩
  rw [hu, box_iUnion _ _ _ hm.directed_le]
  refine iSup_le fun n => ?_
  unfold A
  rw [box_Icc_int]
  exact le_iSup _ _

variable {S q} {r : ℝ}

theorem Width.h_ibox (hw : S.Width q r) (n : ℕ) :
    h (S.ibox q n) ⊥ = ENNReal.ofReal (r * Real.log (n+1)) := by
  rw [ibox, hw.h_box (Set.finite_Icc ..), side, Nat.cast_add, Nat.cast_one]

theorem Width.h_mbox (hw : S.Width q r) (m n : ℕ) [NeZero m] :
    h (S.mbox q m n) ⊥ = ENNReal.ofReal (r * Real.log (min (n+1) (m:ℝ))) := by
  rw [mbox, hw.h_box finite_digits, ncard_digits, Nat.cast_min, Nat.cast_add, Nat.cast_one]

end Stone.Privacy

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
