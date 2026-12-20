module
public import OAI.NumberTheory.HeckeWeil.T.Parity.Sublinear

/-!
# The parity-check grid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open scoped Classical

namespace Parity

variable {I : Type} [Fintype I] {n : ℕ}

/-- Points of a box. -/
abbrev Cell (I : Type) (n : ℕ) := I → Fin n

/-- Origin touching check y via bit i. -/
def touch (i : I) (y : Cell I n) (j : I) : Fin (n + 1) :=
  if j = i then (y j).castSucc else (y j).succ

/-- Origins not touching checks (in direction `i`). -/
abbrev Free (n : ℕ) (i : I) : Type :=
  ↥(Set.range (touch (n := n) i))ᶜ

/-- Binary field. -/
abbrev Bit := ZMod 2

/-- One bit per direction at each origin. -/
abbrev Grid (I : Type) (n : ℕ) := Cell I (n + 1) → I → Bit

/-- One bit per origin. -/
abbrev Word (I : Type) (n : ℕ) := Cell I (n + 1) → Bit

/-- One bit per check. -/
abbrev Syndrome (I : Type) (n : ℕ) := Cell I n → Bit

/-- Evaluate checks. -/
def checks (g : Grid I n) (y : Cell I n) : Bit :=
  ∑ i, g (touch i y) i

/-- Repeat a word in every direction. -/
def repeatBit (b : Word I n) : Grid I n := fun o _ => b o

/-- Syndrome on words. -/
def parity (b : Word I n) := checks (repeatBit b)

/-- Words with zero syndrome. -/
abbrev Code (I : Type) [Fintype I] (n : ℕ) := {b : Word I n // parity b = 0}

lemma checks_zero : checks (0 : Grid I n) = 0 := by ext; simp [checks]

lemma checks_add (g h : Grid I n) : checks (g + h) = checks g + checks h := by
  ext; simp [checks, Finset.sum_add_distrib]

omit [Fintype I] in
lemma touch_inj (i : I) : Function.Injective (touch (n := n) i) := by
  intro a b h
  funext j
  by_cases e : j = i <;> simpa [touch, e] using congrFun h j

/-- Partition into checked and free. -/
def freeSplit (i : I) : Cell I n ⊕ Free n i ≃ Cell I (n + 1) :=
  (Equiv.sumCongr (Equiv.ofInjective _ (touch_inj i)) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

lemma word_ext (i : I) {b c : Word I n} (hp : parity b = parity c)
    (hf : ∀ o : Free n i, b o = c o) : b = c := by
  funext o
  induction k : n - (o i).val using Nat.strong_induction_on generalizing o with
  | h k ih =>
    by_cases h : o ∈ Set.range (touch i)
    · obtain ⟨y, rfl⟩ := h
      have e := congrFun hp y
      simp only [parity, checks, repeatBit] at e
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => c (touch j y)) (Finset.mem_univ i)] at e
      refine add_right_cancel (e.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)))
      symm
      refine ih _ ?_ _ rfl
      have hj := (Finset.mem_erase.mp hj).1.symm
      simp [touch, hj] at *
      omega
    · exact hf ⟨o, h⟩

lemma word_bij (i : I) : Function.Bijective
    (fun b : Word I n => (parity b, fun o : Free n i => b o)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun b c h => word_ext i (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2), ?_⟩
  simp only [Word, Fintype.card_prod, Fintype.card_fun,
    ← Fintype.card_congr (freeSplit (n := n) i), Fintype.card_sum, pow_add]

/-- Free bit readout parametrizes code. -/
def free (i : I) : Code I n ≃ (Free n i → Bit) :=
  Equiv.ofBijective (fun b o => b.val o) (by
    constructor
    · intro b c h
      exact Subtype.ext (word_ext i (b.property.trans c.property.symm) (congrFun h))
    · intro f
      obtain ⟨b, h⟩ := (word_bij i).surjective (0, f)
      exact ⟨⟨b, (Prod.mk.inj h).1⟩, (Prod.mk.inj h).2⟩)

lemma parity_surj [Nonempty I] :
    Function.Surjective (parity : Word I n → Syndrome I n) := by
  intro y
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨b, h⟩ := (word_bij i).surjective (y, 0)
  exact ⟨b, (Prod.mk.inj h).1⟩

variable {E : Type} [AddCommGroup E] (x : I → E)

/-- Position offset of an origin. -/
def loc (o : Cell I (n + 1)) : E := ∑ i, (o i).val • x i

/-- Position of check. -/
def checkLoc (y : Cell I n) := loc x (fun i => (y i).succ)

lemma loc_touch (i : I) (y : Cell I n) :
    x i + loc x (touch i y) = checkLoc x y := by
  rw [checkLoc, loc, loc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (y j).succ.val • x j) (Finset.mem_univ i),
    ← add_assoc]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun j hj => ?_)
  · simp [touch, succ_nsmul']
  · simp [touch, (Finset.mem_erase.mp hj).1]

lemma sum_free (i : I) :
    ∑ o : Free n i, (x i + loc x o.val) = Nat.card (Cell I (n + 1)) • x i +
      ((∑ o : Cell I (n + 1), loc x o) - ∑ y : Cell I n, checkLoc x y) := by
  rw [← add_sub_assoc, eq_sub_iff_add_eq', Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib, ← (freeSplit (n := n) i).sum_comp,
    Fintype.sum_sum_type]
  simp_rw [← loc_touch x i]
  rfl

end Parity

end OAI.NumberTheory.HeckeWeil.T
