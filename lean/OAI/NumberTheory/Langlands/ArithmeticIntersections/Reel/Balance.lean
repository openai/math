module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Install
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Balance of ordered external tensor words

For literal arrows at one scale. Additional property of installed reels
(use in case tensor balances desired).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel


open OC Arith Filter
open scoped Ac

@[expose] section

/-- Sum of n pure tensors, all with same ordered tree and common source and target per leaf. -/
inductive Choir (p : ℕ) [Fact p.Prime] (n : ℕ) where
  | leaf (X Y : Block) (M : Fin n → Ink X Y (QpBar p)) (small : ∀ k, (M k).Small)
  | fork (l r : Choir p n)

namespace Choir

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {C : Ac.{0}}

/-- Set of possible entries (vector across summands) of the resulting tensor matrices. -/
def entries (l : ℕ) : Choir p n → Set (Fin n → QpBar p)
  | leaf _ _ M _ => {f | ∃ y x, (fun k => M k l y x) = f}
  | fork a b => {f | ∃ g ∈ entries l a, ∃ h ∈ entries l b, g * h = f}

def Silent (c : Choir p n) :=
  ∀ᶠ l in atTop, ∀ f ∈ entries l c, ∑ k, f k = 0

structure Chord (C : Ac.{0}) (n : ℕ) where
  X : C
  Y : C
  map : Fin n → Mor X Y

def Chord.Safe (z : Chord C n) : Prop :=
  ∑ k, z.map k = 0

def Chord.mul [Tensor C] (z w : Chord C n) : Chord C n :=
  ⟨_, _, fun k => z.map k ⊗ₐ w.map k⟩


def chord [Tensor C] (d : Diagram p C) : Choir p n → Chord C n
  | leaf _ _ M _ => ⟨_, _, fun k => d.map (M k)⟩
  | fork a b => (chord d a).mul (chord d b)

end Choir

def ReelCase.Balance {p : ℕ} [Fact p.Prime] {R : Arith} [SlopeTensor R]
    {v : R.Place} (d : ReelCase p v) : Prop :=
  letI := d.central
  ∀ {n} (c : Choir p n), c.Silent → ∀ a, (c.chord (d.shelf a)).Safe

def Archive.Balance {B : Base} [SlopeTensor B.R] (d : Archive B) :=
  ∀ p, (d p).Balance

end

variable {B : Base} {s : OC.Scale} {d : Realization s B} [SlopeTensor B.R]
  {p : Nat.Primes} [(B.prime p).Central] {T : PlaceTower} {I : PrimeAct d p}

namespace Choir

variable {n : ℕ}

private def slot (I : PrimeAct d p) (X Y : Wire s)
    (m : Fin n → Mat X.space Y.space (QpBar p)) : Chord (B.prime p).L n :=
  ⟨I.inc.obj X, I.inc.obj Y, fun k => I.inc.map X Y (m k)⟩

private lemma fits (w : I.Law T) (a) (c : Choir p n) :
    ∃ (X Y : Wire s) (m : Fin n → Mat X.space Y.space (QpBar p)),
      (∀ k, (m k).Small) ∧
      c.chord ((install I).shelf a) = slot I X Y m ∧
      ∀ i y x, (fun k => m k i y x) = 0 ∨
        (fun k => m k i y x) ∈ c.entries (index s a i) := by

  induction c with
  | leaf X Y M sm =>
    rw [chord]
    refine ⟨.leaf (X.space s a), .leaf (Y.space s a), fun k => (M k).stretch s a,
      fun k => (sm k).stretch s a, rfl, fun i y x => ?_⟩
    simp_rw [Ink.stretch_apply]
    split
    · rw [entries]
      exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl rfl
  | fork b c hb hc =>
    obtain ⟨X, Y, m, sm, e, h⟩ := hb
    obtain ⟨X', Y', m', sm', e', h'⟩ := hc
    rw [chord, e, e']
    refine ⟨X.pair X', Y.pair Y', fun k => (m k).tensor (m' k),
      fun k => (Mat.small_admission p).tensor (sm k) (sm' k), ?_, fun i y x => ?_⟩
    · exact congrArg (Chord.mk _ _) (funext fun k =>
        (w.inc.tensor (A := X) (B := Y) (A' := X') (B' := Y') (sm k) (sm' k)).symm)
    · let g := fun k => m k i y.1 x.1
      let f := fun k => m' k i y.2 x.2
      change g * f = 0 ∨ g * f ∈ _
      rcases h i y.1 x.1 with z|z
      · exact Or.inl (by rw [show g = 0 from z, zero_mul])
      rcases h' i y.2 x.2 with r|r
      · exact Or.inl (by rw [show f = 0 from r, mul_zero])
      rw [entries]
      exact Or.inr ⟨_, z, _, r, rfl⟩


private lemma muted (w : I.Law T) (X Y : Wire s) {m : Fin n → Mat X.space Y.space (QpBar p)}
    (sm : ∀ k, (m k).Small)
    (e : ∀ᶠ i in s.U, ∀ y x, ∑ k, m k i y x = 0) :
    (slot I X Y m).Safe := by
  change ∑ k, I.inc.map X Y (m k) = 0
  cases isEmpty_or_nonempty (Fin n)
  · simp
  rename_i hn
  obtain ⟨k⟩ := hn
  have z := (Mat.small_admission p).zero ((Mat.small_admission p).grade (sm k))
  have h : I.inc.map X Y 0 = 0 := by
    simpa using (w.inc.add (A := X) (B := Y) z z)
  have aux (s : Finset (Fin n)) : (∑ i ∈ s, m i).Small ∧
      ∑ i ∈ s, I.inc.map X Y (m i) = I.inc.map X Y (∑ i ∈ s, m i) := by
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨z, h.symm⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih.2]
      exact ⟨(Mat.small_admission p).add (sm i) ih.1, (w.inc.add (sm i) ih.1).symm⟩
  rw [(aux _).2, ← h]
  refine w.inc.congr (aux _).1 ?_
  filter_upwards [e] with i hi
  ext y x
  simpa [Finset.sum_apply, Matrix.sum_apply] using hi y x

end Choir


theorem balance_install (w : I.Law T) : (install I).Balance := by
  dsimp only [ReelCase.Balance]
  intro n c h a
  obtain ⟨X, Y, m, sm, e, hd⟩ := Choir.fits w a c
  rw [e]
  apply Choir.muted w _ _ sm
  filter_upwards [(index_grows s a).eventually h] with i hi
  intro y x
  rcases hd i y x with r|r
  · exact Finset.sum_eq_zero fun k _ => congrFun r k
  · exact hi _ r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
