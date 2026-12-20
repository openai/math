module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Bisect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical

/-! Respecting an arbitrary partition. -/

variable {A X Y : Type} (k : X → Y)

/-- Work within buckets. -/
lemma factors_keeps [Finite A] [Finite X] {n : ℕ}
    (bound : Nat.card X ≤ 2^n) (p : A → Perm X) (ok : ∀ a, Keeps k (p a)) :
    Factors (2*n) p (Keeps k) :=
  factors_bucket k (fun _ q => factors
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans bound) q) p ok

namespace Partition

def size (y : Y) := Nat.card (Bucket k y)

variable [Finite X]

def code (y) : Bucket k y ≃ Fin (size k y) :=
  letI := Fintype.ofFinite (Bucket k y)
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, size, Nat.card_eq_fintype_card])

def slot (x : X) : ℕ := code k _ ⟨x,rfl⟩

lemma slot_eq {x y} (h : k x = y) : slot k x = code k y ⟨x,h⟩ := by subst y; rfl

lemma ext {x z} (e : k x = k z) (h : slot k x = slot k z) : x = z := by
  rw [slot_eq k e,slot_eq k (rfl : k z = k z)] at h
  exact congrArg Subtype.val ((code k _).injective (Fin.ext h))

private lemma lift_exists (q : Grouped (size k)) :
    ∃ p : Perm X, (∀ x, k (p x) = join (size k) q (k x)) ∧
      (∀ x, slot k (p x) = slot k x) := by
  let g := join (size k) q
  have step (x) : ∃ z, k z = g (k x) ∧ slot k z = slot k x := by
    have lt : slot k x < size k (g (k x)) := by
      rw [keeps_join (size k) q]
      exact (code k (k x) ⟨x,rfl⟩).isLt
    let z := (code k _).symm ⟨slot k x, lt⟩
    refine ⟨z.val,z.property,?_⟩
    rw [slot_eq k z.property]
    simp [z]
  choose f key rank using step
  have i : Function.Injective f := by
    intro x z e
    apply ext k
    · apply g.injective
      rw [← key,← key,e]
    · rw [← rank x, ← rank z,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp i), key, rank⟩

/-- Between equal-size buckets. Constructed by preserving positions. -/
private lemma action_exists :
    ∃ m : Grouped (size k) →* Perm X,
      ∀ q x, k (m q x) = join (size k) q (k x) := by
  choose f key rank using lift_exists k
  refine ⟨⟨⟨f,?_⟩,?_⟩,key⟩
  · refine Equiv.ext fun x => ext k ?_ ?_ <;> simp [key,rank]
  · intro p q
    change f (p*q) = _
    refine Equiv.ext fun x => ext k ?_ ?_ <;> simp [key,rank]

variable [Finite Y]

omit [Finite X] in
lemma descend (surj : Function.Surjective k) (p : Perm X) (ok : Respects k p) :
    ∃ g : Perm Y, ∀ x, k (p x) = g (k x) := by
  obtain ⟨r,hr⟩ := surj.hasRightInverse
  let f y := k (p (r y))
  have i : Function.Injective f := by
    intro y z e
    have h := (ok _ _).mp e
    rwa [hr, hr] at h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp i),
    fun x => (ok _ _).mpr (hr _).symm⟩

omit [Finite X] in
private lemma reduce (surj : Function.Surjective k) (p : Perm X) (ok : Respects k p) :
    ∃ q, ∀ x, k (p x) = join (size k) q (k x) := by
  obtain ⟨g,h⟩ := descend k surj p ok
  have same : Keeps (size k) g := by
    intro y
    symm
    apply Nat.card_congr
    exact p.subtypeEquiv (fun x => by rw [h, g.injective.eq_iff])
  obtain ⟨q,rfl⟩ := exists_grouped (size k) g same
  exact ⟨q,h⟩

private lemma via [Finite A] {n : ℕ} (surj : Function.Surjective k)
    (bound : Nat.card X ≤ 2^n) (p : A → Perm X) (ok : ∀ a, Respects k (p a)) :
    Factors (4*n) p (Respects k) := by
  obtain ⟨m,hm⟩ := action_exists k
  choose q h using fun a => reduce k surj (p a) (ok a)
  have bY := (Nat.card_le_card_of_surjective k surj).trans bound
  have layers : Factors (2*n) q :=
    Factors.pi fun _ => factors
      ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans bY) _
  have outer : Factors (2*n) (fun a => m (q a)) (Respects k) :=
    layers.map m (fun r _ x z => by rw [hm,hm, (join (size k) r).injective.eq_iff])
  let inside a := (m (q a))⁻¹ * p a
  have iq a : Keeps k (inside a) := by
    intro x
    apply (join (size k) (q a)).injective
    rw [← hm]; simp [inside,h]
  have inner : Factors (2*n) inside (Respects k) :=
    (factors_keeps k bound inside iq).mono fun _ => Keeps.respects k
  simpa [inside, ← add_mul] using outer.mul inner

end Partition

/-- Factor keeping partition, by within-bucket and between-bucket permutations. -/
lemma factors_respects [Finite A] [Finite X] {n : ℕ}
    (bound : Nat.card X ≤ 2^n) (p : A → Perm X) (ok : ∀ a, Respects k (p a)) :
    Factors (4*n) p (Respects k) := by
  let r := Set.rangeFactorization k
  have eq x z : r x = r z ↔ k x = k z := Subtype.ext_iff
  have hr a : Respects r (p a) := fun x z => by rw [eq,eq]; exact ok a x z
  refine (Partition.via r Set.rangeFactorization_surjective bound p hr).mono ?_
  intro g hg x z
  rw [← eq, ← eq]; exact hg x z
