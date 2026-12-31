module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.GroupTheory.Sylow

/-!
# Beneš permutation lemma

Auxiliary to the universal tensor lemma. A list of shifts of an elementary
2-group suffices to realize any permutation by steps along those shifts.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Universal

section
open Equiv Function

variable {A : Type} [Finite A]

private theorem exists_transversal (p : Perm (Bool × A)) :
    ∃ (i : A → Bool), Injective (fun x => (p (i x, x)).2) := by
  classical
  let t (x : A) := Finset.univ.image fun b => (p (b, x)).2
  have h (s : Finset A) : s.card ≤ (s.biUnion t).card := by
    have hc : ((Finset.univ : Finset Bool) ×ˢ s).card ≤
        ((Finset.univ : Finset Bool) ×ˢ s.biUnion t).card := by
      refine Finset.card_le_card_of_injOn p ?_ p.injective.injOn
      rintro ⟨b, x⟩ h
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨x, (Finset.mem_product.mp h).2, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    simp at hc
    omega
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
  choose i _ hi using fun x => Finset.mem_image.mp (ht x)
  exact ⟨i, (show (fun x => (p (i x, x)).2) = f from funext hi).symm ▸ hf⟩

private def flip (i : A → Bool) : Perm (Bool × A) where
  toFun p := (p.1 ^^ i p.2, p.2)
  invFun p := (p.1 ^^ i p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Two short switches preserving the pair partition suffice to factor any
permutation through two independent permutations in the two halves. -/
theorem split (p : Perm (Bool × A)) :
    ∃ (i o : Bool × A → Bool × A) (f : Bool → Perm A),
      (∀ x, (i x).2 = x.2) ∧ (∀ x, (o x).2 = x.2) ∧
      ⇑p = o ∘ (fun x => (x.1, f x.1 x.2)) ∘ i := by
  obtain ⟨i, hi⟩ := exists_transversal p
  let g := Equiv.ofBijective _ ⟨hi, Finite.surjective_of_injective hi⟩
  let o := (fun x => (p (i x, x)).1) ∘ g.symm
  let q := ((flip i).trans p).trans (flip o)
  have hq (x) : q (false, x) = (false, g x) := by
    change flip o (p (false ^^ i x, x)) = _
    simp only [Bool.false_xor]
    change ((p (i x, x)).1 ^^ (p (i (g.symm (g x)), g.symm (g x))).1, g x) = _
    simp
  have fst (b x) : (q (b, x)).1 = b := by
    cases b
    · rw [hq]
    · apply Bool.eq_true_of_not_eq_false
      intro e
      let y := g.symm (q (true, x)).2
      have : q (true, x) = q (false, y) := by
        rw [hq]
        exact Prod.ext e (g.apply_symm_apply _).symm
      cases q.injective this
  have inj (b) : Injective (fun x => (q (b, x)).2) :=
    fun x y e => congrArg Prod.snd (q.injective (Prod.ext ((fst _ _).trans (fst _ _).symm) e))

  let f (b) : Perm A :=
    Equiv.ofBijective _ ⟨inj b, Finite.surjective_of_injective (inj b)⟩
  refine ⟨(flip i).symm, (flip o).symm, f, fun _ => rfl, fun _ => rfl, ?_⟩
  have : (fun x : Bool × A => (x.1, f x.1 x.2)) = q :=
    funext fun x => Prod.ext (fst _ _).symm rfl
  rw [this]
  ext x <;> simp [q]

end
open Equiv

variable {G : Type} [AddCommGroup G]

def Routes : List G → (G → G) → Prop
  | [], p => p = id
  | a :: l, p => ∃ f g, p = g ∘ f ∧ (∀ x, f x = x ∨ f x = x + a) ∧ Routes l g

private theorem snoc {l : List G} {p q : G → G} {a : G} (hp : Routes l p)
    (hq : ∀ x, q x = x ∨ q x = x + a) : Routes (l ++ [a]) (q ∘ p) := by
  induction l generalizing p with
  | nil =>
    rw [Routes] at hp
    subst p
    exact ⟨q, id, rfl, hq, rfl⟩
  | cons b l ih =>
    obtain ⟨f, g, rfl, hf, hg⟩ := hp
    exact ⟨f, q ∘ g, rfl, hf, ih hg⟩

section Pair
variable {H : Type} [AddCommGroup H]
variable (e : Bool × H ≃ G)

private def reindex (p : Bool × H → Bool × H) : G → G := e ∘ p ∘ e.symm

omit [AddCommGroup G] [AddCommGroup H] in
private theorem reindex_comp (p q) : reindex e (p ∘ q) = reindex e p ∘ reindex e q := by
  ext; simp [reindex]

private def half (p : Bool → H → H) (x : Bool × H) : Bool × H := (x.1, p x.1 x.2)

private theorem pair (i : H → G) (he : ∀ b x y, e (b, x+y) = e (b, x) + i y)
    (l : List H) (p : Bool → H → H) (hp : ∀ b, Routes l (p b)) :
    Routes (l.map i) (reindex e (half p)) := by
  induction l generalizing p with
  | nil =>
    simp only [Routes] at hp
    rw [List.map_nil, Routes]
    ext
    simp [reindex, half, hp]
  | cons b l ih =>
    simp only [Routes] at hp
    choose f g eq hf hg using hp
    refine ⟨reindex e (half f), _, ?_, ?_, ih g hg⟩
    · rw [← reindex_comp]
      congr 1
      ext <;> simp [half, eq]
    · intro x
      obtain ⟨⟨c, y⟩, rfl⟩ := e.surjective x
      rcases hf c y with h|h
      · left; simp [reindex, half, h]
      · right; simpa [reindex, half, h] using he c y b

private theorem pair_perm [Finite H] (i : H → G) (a : G)
    (he : ∀ b x y, e (b, x+y) = e (b, x) + i y)
    (ha : ∀ b x, e (!b, x) = e (b, x) + a)
    (l : List H) (hl : ∀ p : Perm H, Routes l p)
    (p : Perm G) : Routes (a :: (l.map i ++ [a])) p := by
  let p' := (e.trans p).trans e.symm
  have h : ⇑p = reindex e p' := by ext; simp [reindex, p']
  obtain ⟨f, g, q, hf, hg, eq⟩ := split p'
  rw [h, eq, reindex_comp, reindex_comp]
  have step (f : Bool × H → Bool × H) (hf : ∀ x, (f x).2 = x.2) (x : G) :
      reindex e f x = x ∨ reindex e f x = x + a := by
    obtain ⟨⟨b, y⟩, rfl⟩ := e.surjective x
    have : f (b, y) = (b, y) ∨ f (b, y) = (!b, y) := by
      specialize hf (b, y)
      revert hf
      generalize f (b, y) = z
      rcases z with ⟨b', y'⟩
      cases b <;> cases b' <;> simp
    rcases this with h | h <;> simp [reindex, h, ha]
  exact ⟨reindex e f, _, rfl, step _ hf, snoc (pair e i he l (fun b => q b)
    (fun _ => hl _)) (step _ hg)⟩
end Pair

theorem exists_routes [Finite G] (h : ∀ x : G, x+x = 0)
    (m : ℕ) (hc : Nat.card G = 2^m) :
    ∃ l : List G, l.length = 2*m ∧ ∀ p : Perm G, Routes l p := by
  induction m generalizing G with
  | zero =>
    rw [pow_zero, Nat.card_eq_one_iff_unique] at hc
    have := hc.1
    exact ⟨[], rfl, fun _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    obtain ⟨H, hH⟩ : ∃ H : AddSubgroup G, Nat.card H = 2^m := by
      have hd : 2^m ∣ Nat.card (Multiplicative G) := by
        change _ ∣ Nat.card G
        rw [hc, pow_succ]; exact dvd_mul_right _ _
      obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 hd
      exact ⟨AddSubgroup.toSubgroup.symm K, hK⟩
    obtain ⟨a, ha⟩ : ∃ a : G, a ∉ H := by
      by_contra! hall
      have : H = ⊤ := top_unique fun x _ => hall x
      rw [this, AddSubgroup.card_top, hc, pow_succ] at hH
      have : 0 < 2^m := by positivity
      omega
    let f (x : Bool × H) := cond x.1 (x.2 + a) (x.2 : G)
    have ne (x y : H) : (x:G) + a ≠ y :=
      fun e => ha (by simpa [← e] using H.sub_mem y.property x.property)
    have bij : Function.Bijective f := by
      rw [Nat.bijective_iff_injective_and_card, Nat.card_prod, hH, hc, pow_succ']
      refine ⟨?_, by simp [Nat.card_eq_fintype_card]⟩
      rintro ⟨b, x⟩ ⟨c, y⟩
      cases b <;> cases c <;> simp [f, ne, (ne y x).symm]
    obtain ⟨l, len, hl⟩ := ih (fun x : H => Subtype.ext (h _)) hH
    refine ⟨_, ?_, pair_perm (.ofBijective f bij) Subtype.val a ?_ ?_ l hl⟩
    · simp [len]; omega
    · intro b x y
      cases b <;> simp [f, add_right_comm]
    · intro b x
      cases b <;> simp [f, add_assoc, h]

end OAI.Geometry.Langlands.EF.Universal
