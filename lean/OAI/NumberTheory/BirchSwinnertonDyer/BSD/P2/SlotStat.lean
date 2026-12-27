module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.List.Permutation


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat

namespace BSD.P2

/-- Betti lengths, indexed by cuts (Koszul slot), twist and degree. -/
structure SlotStat (T : Type*) [Zero T] [LE T] where
  betti : List (Cut T) → T → ℤ → ℝ

namespace SlotStat

section

variable {T : Type*} [Zero T] [LE T] (b : SlotStat T)

/-- Euler length of a slot at a twist. -/
def euler (ps : List (Cut T)) (D : T) : ℝ :=
  ∑ᶠ k : ℤ, (-1 : ℝ)^k * b.betti ps D k

/-- Concentration in degree q with length x. -/
def At (ps : List (Cut T)) (D : T) (q : ℤ) (x : ℝ) : Prop :=
  ∀ k, b.betti ps D k = if k = q then x else 0

/-- Numerical acyclicity. -/
def Vanishes (ps : List (Cut T)) (D : T) : Prop :=
  ∀ k, b.betti ps D k = 0

variable {b} {ps : List (Cut T)} {D : T} {q k : ℤ} {x : ℝ}

theorem At.betti (h : b.At ps D q x) : b.betti ps D q = x := by simp [h q]

theorem At.betti_ne (h : b.At ps D q x) (hk : k ≠ q) : b.betti ps D k = 0 := by
  simp [h k, hk]

@[simp] theorem at_zero : b.At ps D q 0 ↔ b.Vanishes ps D := by simp [At, Vanishes]

theorem euler_concentrated (h : ∀ k, k ≠ q → b.betti ps D k = 0) :
    b.euler ps D = (-1 : ℝ)^q * b.betti ps D q :=
  finsum_eq_single _ _ (fun k ne => by rw [h k ne, mul_zero])

theorem At.euler (h : b.At ps D q x) : b.euler ps D = (-1 : ℝ)^q * x := by
  rw [euler_concentrated (fun _ => h.betti_ne), h.betti]

theorem Vanishes.euler (h : b.Vanishes ps D) : b.euler ps D = 0 := by
  simp [SlotStat.euler, h _]

theorem at_of_concentrated (h : ∀ k, k ≠ q → b.betti ps D k = 0) :
    b.At ps D q ((-1 : ℝ)^q * b.euler ps D) := by
  intro k
  split
  · subst k; rw [euler_concentrated h, ← mul_assoc, ← mul_zpow]; simp
  · exact h _ ‹_›

end

/-- Numerical exact triangle X → Y → Z. Records the three triangle inequalities
(we only need these and the Euler consequence of long exactness). -/
structure Tri (X Y Z : ℤ → ℝ) : Prop where
  left (k) : X k ≤ Z (k - 1) + Y k
  mid (k) : Y k ≤ X k + Z k
  right (k) : Z k ≤ Y k + X (k + 1)

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Elementary properties of slot statistics (from the long exact sequences
for putting in a cut, or for a composite). -/
structure IsLES (b : SlotStat T) : Prop where
  nonneg (ps D k) : 0 ≤ b.betti ps D k
  perm {ps ps' : List (Cut T)} (h : ps.Perm ps') : b.betti ps = b.betti ps'
  cons (A : Cut T) (ps D) : Tri (b.betti ps (D - A)) (b.betti ps D) (b.betti (A :: ps) D)
  euler_cons (A : Cut T) (ps D) :
    b.euler (A :: ps) D = b.euler ps D - b.euler ps (D - A)
  zero (ps D) : b.Vanishes (0 :: ps) D
  add (A B : Cut T) (ps D) :
    Tri (b.betti (A :: ps) (D - B)) (b.betti ((A+B) :: ps) D) (b.betti (B :: ps) D)

variable {b : SlotStat T} {ps ps' : List (Cut T)} {D : T} {A : Cut T} {k : ℤ} {x : ℝ}

namespace IsLES

variable (h : b.IsLES)

include h

theorem euler_perm (hp : ps.Perm ps') : b.euler ps D = b.euler ps' D := by
  unfold euler
  rw [h.perm hp]

theorem vanishes_perm (hp : ps.Perm ps') : b.Vanishes ps D ↔ b.Vanishes ps' D := by
  unfold Vanishes
  rw [h.perm hp]

theorem at_perm (hp : ps.Perm ps') : b.At ps D k x ↔ b.At ps' D k x := by
  unfold At
  rw [h.perm hp]

theorem nonneg_of_at (ht : b.At ps D k x) : 0 ≤ x := ht.betti ▸ h.nonneg ps D k

/-- Invariance for an invisible increment. -/
theorem betti_sub (hA : b.Vanishes (A :: ps) D) :
    b.betti ps (D - A) = b.betti ps D := by
  ext j
  apply le_antisymm
  · simpa [hA _] using (h.cons A ps D).left j
  · simpa [hA _] using (h.cons A ps D).mid j

theorem euler_sub (hA : b.Vanishes (A :: ps) D) :
    b.euler ps (D - A) = b.euler ps D := by
  unfold euler
  rw [h.betti_sub hA]

theorem betti_add (hA : b.Vanishes (A :: ps) (D + A)) :
    b.betti ps (D + A) = b.betti ps D := by
  simpa using (h.betti_sub hA).symm

theorem euler_add (hA : b.Vanishes (A :: ps) (D + A)) :
    b.euler ps (D + A) = b.euler ps D := by
  unfold euler
  rw [h.betti_add hA]

theorem cons_eq_zero (ha : b.betti ps (D - A) (k+1) = 0)
    (hd : b.betti ps D k = 0) : b.betti (A :: ps) D k = 0 := by
  apply le_antisymm _ (h.nonneg ..)
  simpa [ha, hd] using (h.cons A ps D).right k

theorem cons_vanishes (ha : b.Vanishes ps (D - A))
    (hd : b.Vanishes ps D) : b.Vanishes (A :: ps) D :=
  fun _ => h.cons_eq_zero (ha _) (hd _)

theorem add_vanishes {B : Cut T} (ha : b.Vanishes (A :: ps) (D - B))
    (hb : b.Vanishes (B :: ps) D) : b.Vanishes ((A+B) :: ps) D := by
  intro k
  apply le_antisymm _ (h.nonneg ..)
  simpa [ha _, hb _] using (h.add A B ps D).mid k

theorem append_vanishes (qs : List (Cut T)) (ha : ∀ D, b.Vanishes ps D) :
    b.Vanishes (qs ++ ps) D := by
  induction qs generalizing D with
  | nil => exact ha _
  | cons A qs ih => exact h.cons_vanishes ih ih

end IsLES
end SlotStat
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
