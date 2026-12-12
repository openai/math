import OAI.RepresentationTheory.Algebraic.TensorWords

/-!
We index the summands of a mixed tensor word by length and charge and count their multiplicities.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.EnhancedSewing AnnularWords
namespace Annulus.SimpleObjects

abbrev HighestWeight (h : PhaseMode) := PhaseMode.rec (motive := fun _ => Type) (ℕ × ℤ) ℕ h

namespace HighestWeight
variable {h : PhaseMode}

abbrev lit (i : ℕ) : HighestWeight .lifted := i

abbrev bare (n : ℕ) (k : ℤ) : HighestWeight .bare := (n, k)

def symmetricDegree : {h : PhaseMode} → HighestWeight h → ℕ
  | .bare => Prod.fst
  | .lifted => fun i => 2 * (i : ℕ)

def detExponent : {h : PhaseMode} → HighestWeight h → ℤ
  | .bare => Prod.snd
  | .lifted => fun i => -((i : ℕ) : ℤ)

def charge : {h : PhaseMode} → HighestWeight h → ℤ
  | .bare => fun i => i.1 + 2 * i.2
  | .lifted => fun _ => 0

lemma charge_eq (i : HighestWeight h) : i.charge = i.symmetricDegree + 2 * i.detExponent := by
  cases h
  · rfl
  simp only [charge, symmetricDegree, detExponent]
  omega

lemma ext {i j : HighestWeight h} (en : i.symmetricDegree = j.symmetricDegree)
    (ec : i.charge = j.charge) :
    i = j := by
  cases h
  · exact Prod.ext en (by simp only [charge] at ec; rw [show i.1 = j.1 from en] at ec; omega)
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) en

lemma n_mod (i : HighestWeight h) : (i.symmetricDegree : ℤ) % 2 = i.charge % 2 := by
  rw [charge_eq]
  omega

def nil : {h : PhaseMode} → HighestWeight h
  | .bare => (0,0)
  | .lifted => lit 0

def join : {h : PhaseMode} → HighestWeight h → HighestWeight h → HighestWeight h
  | .bare => fun i j => (i.1+j.1,i.2+j.2)
  | .lifted => fun i j => lit ((i : ℕ) + (j : ℕ))

def erase (i : HighestWeight h) : HighestWeight .bare := (i.symmetricDegree, i.detExponent)

lemma n_nil : (HighestWeight.nil (h := h)).symmetricDegree = 0 := by cases h <;> rfl

lemma charge_nil : (HighestWeight.nil (h := h)).charge = 0 := by cases h <;> rfl

lemma n_join (i j : HighestWeight h) :
    (i.join j).symmetricDegree = i.symmetricDegree + j.symmetricDegree := by
  cases h
  · rfl
  exact Nat.left_distrib ..

lemma k_join (i j : HighestWeight h) : (i.join j).detExponent = i.detExponent + j.detExponent := by
  cases h
  · rfl
  simp only [join, detExponent, lit, Nat.cast_add]
  omega

lemma charge_join (i j : HighestWeight h) : (i.join j).charge = i.charge + j.charge := by
  rw [charge_eq, n_join, k_join, charge_eq, charge_eq]
  omega

lemma n_erase (i : HighestWeight h) : i.erase.symmetricDegree = i.symmetricDegree := rfl

lemma charge_erase (i : HighestWeight h) : i.erase.charge = i.charge := i.charge_eq.symm

def ofNC : (h : PhaseMode) → (n : ℕ) → (c : ℤ) → HighestWeight h
  | .bare => fun n c => (n,(c-n)/2)
  | .lifted => fun n _ => lit (n/2)

lemma ofNC_spec {n : ℕ} {c : ℤ} (e : (n : ℤ) % 2 = c % 2) (w : h = .lifted → c = 0) :
    (ofNC h n c).symmetricDegree = n ∧ (ofNC h n c).charge = c := by
  cases h
  · exact ⟨rfl, by simp only [ofNC, charge]; omega⟩
  exact ⟨by simp only [ofNC, HighestWeight.symmetricDegree, lit]; have := w rfl; omega, (w rfl).symm⟩

def copies (i j : HighestWeight h) : ℕ :=
  if j.charge = i.charge then
    let m := (i.symmetricDegree+j.symmetricDegree)/2
    i.symmetricDegree.choose m - i.symmetricDegree.choose (m+1)
  else 0

lemma copies_pos {i j : HighestWeight h} :
    0 < i.copies j ↔ j.symmetricDegree ≤ i.symmetricDegree ∧ j.charge = i.charge := by
  by_cases e : j.charge = i.charge
  · simp only [copies, ite_eq_left e, Nat.sub_pos_iff_lt, and_iff_left e]
    have mi := i.n_mod
    have mj := j.n_mod
    rw [e] at mj
    refine ⟨fun h => ?_, fun h => RepresentationTheory.Algebraic.GL2.ballot_pos _ _ (by omega)
        (by omega)⟩
    by_contra hn
    rw [Nat.choose_eq_zero_of_lt (by omega : i.symmetricDegree < (i.symmetricDegree + j.symmetricDegree)/2)] at h
    omega
  · simp [copies, e]

lemma copies_self (i : HighestWeight h) : i.copies i = 1 := by
  simp [copies, ← two_mul]

structure Summand (i : HighestWeight h) where
  tag : HighestWeight h
  ix : Fin (i.copies tag)

def highestSummand (i : HighestWeight h) : i.Summand := ⟨i, ⟨0, by rw [copies_self]; decide⟩⟩

namespace Summand
variable {i : HighestWeight h}

lemma ext {a b : i.Summand} (t : a.tag = b.tag) (v : a.ix.val = b.ix.val) : a = b := by
  rcases a with ⟨j, ⟨r, _⟩⟩
  rcases b with ⟨k, ⟨s, _⟩⟩
  cases t; cases v; rfl

lemma length_le (c : i.Summand) : c.tag.symmetricDegree ≤ i.symmetricDegree :=
  (copies_pos.mp (lt_of_le_of_lt (Nat.zero_le _) c.ix.isLt)).1

lemma charge (c : i.Summand) : c.tag.charge = i.charge :=
  (copies_pos.mp (lt_of_le_of_lt (Nat.zero_le _) c.ix.isLt)).2

lemma eq_prime_iff (c : i.Summand) : c = i.highestSummand ↔ c.tag = i := by
  constructor
  · rintro rfl; rfl
  intro t
  refine Summand.ext t ?_
  change c.ix.val = 0
  exact Nat.lt_one_iff.mp (lt_of_lt_of_eq c.ix.isLt (by rw [t, copies_self]))

lemma length_lt {c : i.Summand} (ne : c ≠ i.highestSummand) :
    c.tag.symmetricDegree < i.symmetricDegree :=
  lt_of_le_of_ne c.length_le fun e => ne ((eq_prime_iff _).mpr (HighestWeight.ext e c.charge))

lemma subsingleton (h : i.symmetricDegree ≤ 1) : Subsingleton i.Summand := by
  have E (c : i.Summand) : c = i.highestSummand := by
    by_contra ne
    have := length_lt ne
    have := c.tag.n_mod
    have := i.n_mod
    have := c.charge
    omega
  exact ⟨fun a b => (E a).trans (E b).symm⟩

instance : Finite i.Summand := by
  let key (m : ℕ) := ofNC h m i.charge
  have ek (c : i.Summand) : key c.tag.symmetricDegree = c.tag := by
    unfold key
    rw [← c.charge]
    obtain ⟨e, f⟩ := ofNC_spec (h := h) c.tag.n_mod (by rintro rfl; rfl)
    exact HighestWeight.ext e f
  let f (c : i.Summand) : Σ m : Fin (i.symmetricDegree+1), Fin (i.copies (key m.val)) :=
    ⟨⟨_, Nat.lt_succ_of_le c.length_le⟩, ⟨c.ix.val, lt_of_lt_of_eq c.ix.isLt
      (congrArg (copies i) (ek c).symm)⟩⟩
  refine Finite.of_injective f fun a b e => Summand.ext ?_ ?_
  · exact HighestWeight.ext (congrArg (fun z => z.1.val) e) (a.charge.trans b.charge.symm)
  · exact congrArg (fun z => z.2.val) e

instance : Fintype i.Summand := Fintype.ofFinite _

end Summand
end HighestWeight
end Annulus.SimpleObjects

namespace AnnularWords.Word
open Annulus.SimpleObjects
variable {h : PhaseMode}

def weightLabel (x : Word h) : HighestWeight h := HighestWeight.ofNC h x.n x.weight

lemma weightLabel_n (x : Word h) : x.weightLabel.symmetricDegree = x.n :=
  (HighestWeight.ofNC_spec x.parity x.balanced).1

lemma weightLabel_charge (x : Word h) : x.weightLabel.charge = x.weight :=
  (HighestWeight.ofNC_spec x.parity x.balanced).2

lemma weightLabel_nil : (Word.nil (h := h)).weightLabel = .nil :=
  HighestWeight.ext ((weightLabel_n _).trans HighestWeight.n_nil.symm)
    (by rw [weightLabel_charge, weight_nil, HighestWeight.charge_nil])

lemma weightLabel_append (x y : Word h) :
    (x.append y).weightLabel = x.weightLabel.join y.weightLabel :=
  HighestWeight.ext
    (by rw [weightLabel_n, n_append, HighestWeight.n_join, weightLabel_n, weightLabel_n])
    (by rw [weightLabel_charge, weight_append, HighestWeight.charge_join, weightLabel_charge, weightLabel_charge])

lemma weightLabel_letter_true : (letter true).weightLabel = .bare 1 0 := by
  apply HighestWeight.ext (weightLabel_n _)
  rw [weightLabel_charge, weight_letter]; rfl

end AnnularWords.Word

namespace Annulus.SimpleObjects.HighestWeight

lemma exists_word {h : PhaseMode} (i : HighestWeight h) (b : |i.charge| ≤ i.symmetricDegree) :
    ∃ x : Word h, x.weightLabel = i := by
  let k := ((i.symmetricDegree+i.charge)/2).toNat
  have := abs_le.mp b
  have := i.n_mod
  obtain ⟨x, w, n⟩ :=
    RepresentationTheory.Algebraic.exists_word_bits (h := h) k (i.symmetricDegree-k)
    (fun e => by have c : i.charge = 0 := by cases e; rfl
                 unfold k; omega)
  refine ⟨x, ext ?_ ?_⟩
  · rw [x.weightLabel_n, n]; unfold k; omega
  · rw [x.weightLabel_charge, w]; unfold k; omega

lemma exists_word_lit (i : HighestWeight .lifted) :
    ∃ x : Word .lifted, x.weightLabel = i :=
  exists_word i (by simp [charge])

lemma exists_bigger_word {h : PhaseMode} (i : HighestWeight h) :
    ∃ x : Word h, i.symmetricDegree ≤ x.n ∧ i.charge = x.weight := by
  obtain ⟨x, w, n⟩ := RepresentationTheory.Algebraic.exists_word_bits (h := h)
    (i.symmetricDegree+i.charge.toNat) (i.symmetricDegree+(-i.charge).toNat)
    (by rintro rfl; rfl)
  exact ⟨x, by omega, by omega⟩

end Annulus.SimpleObjects.HighestWeight

end

end OAI.Geometry.ExoticSphere
