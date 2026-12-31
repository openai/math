module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.VectorField.Contract
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Abel

/-!
# Coordinate bases on forms
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms

variable {R A : Type} [CommRing R] [CommRing A] {f : R →+* A}

open Module

abbrev Rows (ι : Type) [LinearOrder ι] (n : ℕ) :=
  {l : List ι // l.length = n ∧ l.Pairwise (· < ·)}

variable {ι : Type}

/-- Coordinates generating one-forms and having dual derivations. -/
structure Coords (f : R →+* A) (x : ι → A) : Prop where
  span (a : A) : D f a ∈ Submodule.span A (Set.range (D f ∘ x))
  dual (i : ι) : ∃ v : VectorField f, v.v (x i) = 1 ∧ ∀ j ≠ i, v.v (x j) = 0

def wedge (f : R →+* A) (x : ι → A) (l : List ι) : Forms f := sym f 1 (l.map x)

lemma wedge_nil (f : R →+* A) (x : ι → A) : wedge f x [] = 1 := rfl

lemma wedge_cons (f : R →+* A) (x : ι → A) (i : ι) (l : List ι) :
    wedge f x (i::l) = D f (x i) * wedge f x l := (D_sym ..).symm

namespace VectorField

lemma contract_skew (U V : VectorField f) (a : Forms f) :
    U.contract (V.contract a) = -V.contract (U.contract a) := by
  induction a using induction with
  | add _ _ ih jh => simp [map_add, ih, jh, add_comm]
  | sym a l =>
    induction l with
    | nil => simp [sym_nil, contract_C]
    | cons x l ih =>
      rw [← D_sym]
      simp only [contract_D_mul, map_sub, map_smul, ih, mul_neg]
      abel

end VectorField

namespace Coords

variable {x : ι → A} (h : Coords f x)

def v (h : Coords f x) (i : ι) : VectorField f := (h.dual i).choose

lemma contract_wedge_zero (i : ι) (l : List ι) (hi : i ∉ l) :
    (h.v i).contract (wedge f x l) = 0 := by
  induction l with
  | nil => exact (h.v i).contract_C 1
  | cons j l ih =>
    obtain ⟨hne,hni⟩ := not_or.mp (hi ∘ List.mem_cons.mpr)
    have e : (h.v i).v (x j) = 0 := (h.dual i).choose_spec.2 _ (Ne.symm hne)
    rw [wedge_cons, VectorField.contract_D_mul, e, ih hni, mul_zero, zero_smul, sub_self]

def extract (h : Coords f x) : List ι → Forms f →ₗ[A] Forms f
  | [] => .id
  | i::l => (extract h l).comp (h.v i).contract

lemma extract_self (l : List ι) (hl : l.Nodup) : h.extract l (wedge f x l) = 1 := by
  induction l with
  | nil => rw [extract, LinearMap.id_apply, wedge_nil]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have e : (h.v i).v (x i) = 1 := (h.dual i).choose_spec.1
    rw [extract, LinearMap.comp_apply, wedge_cons, VectorField.contract_D_mul, e,
      h.contract_wedge_zero _ _ hi, mul_zero, one_smul, sub_zero, ih hl]

lemma extract_zero (l : List ι) (i : ι) (hi : i ∈ l) (a : Forms f)
    (ha : (h.v i).contract a = 0) : h.extract l a = 0 := by
  induction l generalizing a with
  | nil => cases hi
  | cons j l ih =>
    rw [extract, LinearMap.comp_apply]
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [ha, map_zero]
    · apply ih hi
      rw [VectorField.contract_skew, ha, map_zero, neg_zero]

end Coords

variable [LinearOrder ι] {n : ℕ}

lemma Rows.nodup (l : Rows ι n) : l.val.Nodup := l.property.2.imp fun e => ne_of_lt e

lemma Rows.eq_of_subset (l r : Rows ι n) (hle : l.val ⊆ r.val) : l = r := by
  have e : l.val.toFinset = r.val.toFinset :=
    Finset.eq_of_subset_of_card_le (fun _ hi =>
      List.mem_toFinset.mpr (hle (List.mem_toFinset.mp hi))) (by
      simp [List.toFinset_card_of_nodup l.nodup, List.toFinset_card_of_nodup r.nodup,
        l.property.1, r.property.1])
  exact Subtype.ext (l.property.2.eq_of_mem_iff r.property.2 fun i => by
    rw [← List.mem_toFinset, e, List.mem_toFinset])

lemma rows_finite [Finite ι] : Finite (Rows ι n) :=
  letI := Fintype.ofFinite ι
  Finite.of_injective (fun l => l.val.toFinset)
    (fun l r h => l.eq_of_subset r fun i hi =>
      List.mem_toFinset.mp (show i ∈ r.val.toFinset by
        rw [← show l.val.toFinset = r.val.toFinset from h]
        exact List.mem_toFinset.mpr hi))

def row (f : R →+* A) (x : ι → A) (l : Rows ι n) : grade f n :=
  ⟨wedge f x l.val, sym_mem _ _ _ (by simp [l.property.1])⟩

namespace Coords

variable {x : ι → A} (h : Coords f x)

include h in
lemma independent : LinearIndependent A (row (n := n) f x) := by
  refine linearIndependent_iff'.mpr ?_
  intro s g hg l hl
  let W := (h.extract l.val).comp (grade f n).subtype
  replace hg := congrArg W hg
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem l hl] at hg
  · rw [map_smul] at hg
    change g l • h.extract l.val (wedge ..) = 0 at hg
    rw [h.extract_self _ l.nodup, ← C_mul, mul_one] at hg
    exact C_injective f (hg.trans (map_zero _).symm)
  · intro r _ hne
    obtain ⟨i,hi,hni⟩ : ∃ i ∈ l.val, i ∉ r.val := by
      by_contra! hc; exact hne (l.eq_of_subset r hc).symm
    rw [map_smul]
    have e : W (row f x r) = 0 := h.extract_zero _ i hi _ (h.contract_wedge_zero _ _ hni)
    rw [e, smul_zero]

end Coords

lemma wedge_insert (f : R →+* A) (x : ι → A) (i : ι) (l : List ι)
    (hl : l.Pairwise (· < ·)) :
    wedge f x (i::l) = 0 ∨
      ∃ (r : List ι) (a : ℤ), r.length = l.length + 1 ∧ r ⊆ i::l ∧
        r.Pairwise (· < ·) ∧ wedge f x (i::l) = a • wedge f x r := by
  induction l with
  | nil => exact .inr ⟨[i], 1, by simp⟩
  | cons j l ih =>
    obtain ⟨hj,hl'⟩ := List.pairwise_cons.mp hl
    rcases lt_trichotomy i j with h | rfl | h
    · refine .inr ⟨_, 1, rfl, List.Subset.refl _, List.pairwise_cons.mpr ⟨?_, hl⟩,
        (one_smul _ _).symm⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · assumption
      · exact h.trans (hj _ hk)
    · left; rw [wedge_cons, wedge_cons, ← mul_assoc, D_sq, zero_mul]
    · rw [wedge_cons, wedge_cons, ← mul_assoc, D_skew, neg_mul, mul_assoc,
        ← wedge_cons _ _ i l]
      rcases ih hl' with e | ⟨r,a,len,hr,hp,e⟩
      · left; simp [e]
      refine .inr ⟨j::r, -a, by simp [len], ?_,
        List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · simp
        rcases List.mem_cons.mp (hr hk) with rfl | hk
        · simp
        · simp [hk]
      · intro k hk
        rcases List.mem_cons.mp (hr hk) with rfl | hk
        · assumption
        · exact hj _ hk
      · rw [e, mul_smul_comm, neg_smul, wedge_cons]

namespace Coords

variable {x : ι → A} (h : Coords f x)

include h in
lemma span_le_grade_reverse (n : ℕ) (S : Submodule A (Forms f))
    (hs : ∀ l : Rows ι n, wedge f x l.val ∈ S) : grade f n ≤ S := by
  induction n generalizing S with
  | zero =>
    intro y hy
    obtain ⟨a,rfl⟩ := range_C hy
    rw [← mul_one (C f _), C_mul]
    exact S.smul_mem a (hs ⟨[], by simp⟩)
  | succ n ih =>
    intro y hy
    induction y, hy using grade_induction with
    | add _ _ _ _ hy hz => exact S.add_mem hy hz
    | sym a l hl =>
      rcases l with _ | ⟨b,l⟩
      · simp at hl
      simp only [List.length_cons, Nat.add_left_inj] at hl
      rw [← D_sym]
      generalize hz : D f b = z
      have hmem := hz ▸ h.span b
      clear hz
      induction hmem using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ hy hz => rw [add_mul]; exact S.add_mem hy hz
      | smul c _ _ hz => rw [smul_mul_assoc]; exact S.smul_mem c hz
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        let T : Forms f →ₗ[A] Forms f :=
          ⟨⟨(D f (x i) * ·), mul_add _⟩, fun _ _ => mul_smul_comm ..⟩
        apply ih (S.comap T) _ (sym_mem f a _ hl)
        intro r
        change D f (x i) * wedge f x r.val ∈ S
        rw [← wedge_cons]
        rcases wedge_insert f x i _ r.property.2 with e | ⟨l',a',hlen,_,hp,e⟩
        · rw [e]; exact S.zero_mem
        · rw [e]
          exact zsmul_mem (hs ⟨l', by rw [hlen, r.property.1], hp⟩) a'

include h in
lemma spanning : ⊤ ≤ Submodule.span A (Set.range (row (n := n) f x)) := by
  let S := Submodule.span A (Set.range (row (n := n) f x))
  have le : grade f n ≤ S.map (grade f n).subtype :=
    h.span_le_grade_reverse _ _ fun r =>
      ⟨row f x r, Submodule.subset_span ⟨r,rfl⟩, rfl⟩
  intro y _
  obtain ⟨z,hz,e⟩ := le y.prop
  exact (show z = y from Subtype.ext e) ▸ hz

def basis (h : Coords f x) (n : ℕ) : Basis (Rows ι n) A (grade f n) :=
  .mk h.independent h.spanning

lemma basis_apply (l : Rows ι n) : h.basis n l = row f x l :=
  Basis.mk_apply _ _ _

include h in
lemma vanish [Fintype ι] (hn : Fintype.card ι < n) : grade f n = ⊥ :=
  bot_unique (h.span_le_grade_reverse _ _ fun r => False.elim
    (hn.not_ge (r.property.1 ▸ List.Nodup.length_le_card r.nodup)))

end Coords
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms
