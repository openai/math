module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Low-degree hulls and their Hilbert functions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function

abbrev GLV (F V : Type*) [Field F] [AddCommGroup V] [Module F V] := V ≃ₗ[F] V

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Restriction of a polynomial to GL (in matrix entries; total degree bound). -/
inductive Low : ℕ → (GLV F V → F) → Prop
  | const (a : F) : Low 0 (fun _ ↦ a)
  | entry (u : V →ₗ[F] F) (v : V) : Low 1 (fun g ↦ u (g v))
  | add {d} {f g} : Low d f → Low d g → Low d (fun x ↦ f x + g x)
  | mul {d e} {f g} : Low d f → Low e g → Low (d + e) (fun x ↦ f x * g x)
  | mono {d e} {f} : Low d f → d ≤ e → Low e f

variable {f g : GLV F V → F} {d e : ℕ}

lemma Low.konst (a : F) : Low (V := V) d (fun _ ↦ a) :=
  (Low.const a).mono (Nat.zero_le _)

lemma Low.neg (hf : Low d f) : Low d (fun x ↦ - f x) := by
  simpa using hf.mul (.const (-1))

lemma Low.sub (hf : Low d f) (hg : Low d g) : Low d (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Low.sum {ι : Type*} (s : Finset ι) (f : ι → GLV F V → F) (h : ∀ i ∈ s, Low d (f i)) :
    Low d (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (konst (V := V) (d := d) (0 : F))
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

lemma Low.prod {ι : Type*} (s : Finset ι) (f : ι → GLV F V → F) (h : ∀ i ∈ s, Low d (f i)) :
    Low (d * s.card) (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Low.const (V := V) (1 : F))
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add, mul_one]
    rw [add_comm]
    exact h.1.mul (ih h.2)

lemma Low.translate (hf : Low d f) (a b : GLV F V) : Low d (fun x ↦ f (a * x * b)) := by
  induction hf with
  | const c => exact .const c
  | entry u v => exact .entry (u.comp a.toLinearMap) (b v)
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | mono _ h ih => exact ih.mono h

lemma Low.left (hf : Low d f) (a : GLV F V) : Low d (fun x ↦ f (a * x)) := by
  simpa using hf.translate a 1

lemma Low.right (hf : Low d f) (a : GLV F V) : Low d (fun x ↦ f (x * a)) := by
  simpa using hf.translate 1 a

/-- Low-degree Zariski closure (on the finite set of rational points). -/
def hull (d : ℕ) (s : Set (GLV F V)) : Set (GLV F V) :=
  {x | ∀ (f : GLV F V → F), Low d f → (∀ y ∈ s, f y = 0) → f x = 0}

lemma subset_hull (d : ℕ) (s : Set (GLV F V)) : s ⊆ hull d s :=
  fun _ hx _ _ h ↦ h _ hx

variable {s t a : Set (GLV F V)}

lemma hull_subset (h : s ⊆ hull d t) : hull d s ⊆ hull d t :=
  fun _ hx f hf hz ↦ hx f hf (fun _ hy ↦ h hy f hf hz)

def Test (d : ℕ) (s : Set (GLV F V)) :=
  {f : s → F // ∃ g : GLV F V → F, Low d g ∧ ∀ x : s, f x = g x}

def hilb (d : ℕ) (s : Set (GLV F V)) : ℕ :=
  Nat.log (Nat.card F) (Nat.card (Test d s))

def Low.test (hf : Low d f) (s : Set (GLV F V)) : Test d s :=
  ⟨fun x ↦ f x, f, hf, fun _ ↦ rfl⟩

lemma Low.test_inj (hf : Low d f) (hg : Low d g) (h : hf.test s = hg.test s) :
    ∀ x ∈ s, f x = g x :=
  fun x hx ↦ congrArg (fun p : Test d s ↦ p.val ⟨x,hx⟩) h

def Test.rep (p : Test d s) : GLV F V → F := p.property.choose
lemma Test.low (p : Test d s) : Low d p.rep := p.property.choose_spec.1

lemma Test.ext {p p' : Test d s} (h : ∀ x ∈ s, p.rep x = p'.rep x) : p = p' := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [p.property.choose_spec.2 x, p'.property.choose_spec.2 x]
  exact h x x.property

instance : Nonempty (Test d s) := ⟨(Low.konst 0).test s⟩

section
variable [Finite F] [Finite (GLV F V)]

instance : Finite (Test d s) := by unfold Test; infer_instance

lemma hilb_le (d : ℕ) (s : Set (GLV F V)) : hilb d s ≤ s.ncard := by
  apply le_trans (Nat.log_mono_right
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))
  rw [Nat.card_fun, Nat.log_pow Finite.one_lt_card, Nat.card_coe_set_eq]

lemma one_le_hilb (hne : s.Nonempty) : 1 ≤ hilb d s := by
  apply Nat.le_log_of_pow_le Finite.one_lt_card
  rw [pow_one]
  refine Nat.card_le_card_of_injective (fun c ↦ (Low.konst c).test s) ?_
  obtain ⟨x,hx⟩ := hne
  exact fun _ _ h ↦ Low.test_inj _ _ h x hx

lemma hilb_le_hull (hle : d ≤ e) (h : s ⊆ hull e t) : hilb d s ≤ hilb e t := by
  apply Nat.log_mono_right
  refine Nat.card_le_card_of_injective (fun p ↦ (p.low.mono hle).test t) ?_
  intro p q he
  apply Test.ext
  intro x hx
  exact sub_eq_zero.mp (h hx _ ((p.low.sub q.low).mono hle)
    fun y hy ↦ sub_eq_zero.mpr (Low.test_inj _ _ he y hy))

lemma hilb_mono (hle : d ≤ e) (h : s ⊆ t) : hilb d s ≤ hilb e t :=
  hilb_le_hull hle (h.trans (subset_hull _ _))

lemma hilb_grow (hf : Low e f) (hsa : s ⊆ a) (hs : ∀ x ∈ s, f x = 0)
    (ht : ∀ g, Low d g → (∀ x ∈ a, f x = 0 ∨ g x = 0) → ∀ x ∈ t, g x = 0) :
    hilb d s + hilb d t ≤ hilb (d + e) a := by
  apply Nat.le_log_of_pow_le Finite.one_lt_card
  unfold hilb
  rw [pow_add]
  refine (mul_le_mul' (Nat.pow_log_le_self _ Nat.card_pos.ne')
    (Nat.pow_log_le_self _ Nat.card_pos.ne')).trans ?_
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun r ↦ ((r.1.low.mono (by omega)).add (r.2.low.mul hf)).test a) ?_
  rintro ⟨p, q⟩ ⟨p', q'⟩ he
  change (_ : Test _ _) = _ at he
  have h := Low.test_inj _ _ he
  dsimp only at h
  obtain rfl : p = p' := Test.ext fun x hx ↦ by simpa [hs x hx] using h x (hsa hx)
  congr 1
  refine Test.ext fun x hx ↦ sub_eq_zero.mp (ht _ (q.low.sub q'.low) ?_ x hx)
  intro y hy
  by_cases hz : f y = 0
  · exact .inl hz
  exact .inr (sub_eq_zero.mpr <| mul_right_cancel₀ hz (add_left_cancel (h y hy)))

section
open Finset

variable {X Y : Type*} [Finite X]

lemma sum_ncard_fiber [Fintype Y] (s : Set X) (f : X → Y) :
    s.ncard = ∑ y, {x ∈ s | f x = y}.ncard := by
  classical
  rw [s.ncard_eq_toFinset_card, card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp)]
  apply sum_congr rfl
  intro y _
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext
  simp

lemma two_tier [Finite Y] {s : Set X} (f : X → Y) (t : Set Y) (A B : ℕ) {q : ℕ}
    (h₁ : ∀ y ∉ t, q * {x ∈ s | f x = y}.ncard ≤ A)
    (h₂ : ∀ y ∈ t, q * {x ∈ s | f x = y}.ncard ≤ B) :
    q * s.ncard ≤ Nat.card Y * A + t.ncard * B := by
  classical
  let := Fintype.ofFinite Y
  calc
    _ ≤ ∑ y, (A + if y ∈ t then B else 0) := by
      rw [sum_ncard_fiber s f, mul_sum]
      apply sum_le_sum
      intro y _
      split_ifs with h
      · exact (h₂ y h).trans (Nat.le_add_left _ _)
      · simpa using h₁ y h
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card]
      have : {y ∈ (univ : Finset Y) | y ∈ t} = t.toFinite.toFinset := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
      rw [this]
      simp

end

lemma hilb_fibers (hf : Low 1 f) (r : ℕ) (u : Finset F)
    (hu : ∀ y ∈ u, r ≤ hilb d {x ∈ s | f x = y}) :
    r * u.card ≤ hilb (d + u.card) s := by
  classical
  induction u using Finset.induction_on generalizing s with
  | empty => simp
  | @insert y u hy ih =>
    simp only [Finset.forall_mem_insert] at hu
    rw [Finset.card_insert_of_notMem hy, mul_add, mul_one, add_comm, ← add_assoc]
    have grow := hilb_grow (d := d + u.card) (t := {x ∈ s | f x ≠ y}) (hf.sub (.konst y))
      (s := {x ∈ s | f x = y}) (a := s) (fun _ h ↦ h.1) (fun _ h ↦ sub_eq_zero.mpr h.2)
      (fun g _ h x hx ↦ (h x hx.1).resolve_left <| sub_ne_zero.mpr hx.2)
    refine le_trans (add_le_add (hu.1.trans (hilb_mono (by omega) .rfl)) (ih ?_)) grow
    intro z hz
    apply (hu.2 z hz).trans (hilb_mono le_rfl ?_)
    rintro x ⟨hx,rfl⟩
    exact ⟨⟨hx, by rintro rfl; contradiction⟩,rfl⟩

lemma ncard_le_aux {ι : Type*} (Fct : ι → GLV F V → F) (h : ∀ i, Low 1 (Fct i))
    (c : Finset ι) (hinj : ∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ c, Fct i x = Fct i y) → x = y)
    (b k : ℕ) (hs : hilb (k * b) s < b ^ k) :
    Nat.card F * s.ncard ≤ (b+1) ^ c.card * Nat.card F ^ k := by
  classical
  have base {s : Set (GLV F V)} (h : hilb (0 * b) s < b ^ 0) : s = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (fun hn ↦ by rw [pow_zero] at h; exact h.not_ge (one_le_hilb hn))
  induction c using Finset.induction_on generalizing s k with
  | empty =>
    rcases k with -|k
    · simp [base hs]
    simp only [Finset.card_empty, pow_zero, one_mul, pow_succ']
    refine Nat.mul_le_mul_left _ (le_trans (Set.ncard_le_one s.toFinite |>.mpr ?_) ?_)
    · simpa using hinj
    · exact Nat.one_le_pow _ _ Nat.card_pos
  | @insert i c hi ih =>
    rcases k with -|k
    · simp [base hs]
    let S (y : F) := {x ∈ s | Fct i x = y}
    have hinj' (y : F) :
        ∀ x ∈ S y, ∀ x' ∈ S y, (∀ j ∈ c, Fct j x = Fct j x') → x = x' := by
      rintro x hx x' hx' h
      apply hinj x hx.1 x' hx'.1
      rw [Finset.forall_mem_insert]
      exact ⟨hx.2.trans hx'.2.symm, h⟩
    let t := {y | b ^ k ≤ hilb (k*b) (S y)}
    have ht : t.ncard ≤ b := by
      by_contra! hlt
      obtain ⟨u,hu,hcard⟩ := Set.exists_subset_card_eq hlt.le
      have hf := hilb_fibers (d := k*b) (s := s) (h i) (b^k) u.toFinite.toFinset
        (fun y hy ↦ hu (by simpa using hy))
      rw [← u.ncard_eq_toFinset_card, hcard, ← pow_succ, ← Nat.succ_mul] at hf
      exact hs.not_ge hf
    refine (two_tier (Fct i) t _ _
      (fun y hy ↦ ih (hinj' y) k (lt_of_not_ge hy))
      (fun y _ ↦ ih (hinj' y) (k+1) ((hilb_mono le_rfl (fun _ h ↦ h.1)).trans_lt hs))).trans ?_
    refine (add_le_add le_rfl (mul_le_mul' ht le_rfl)).trans ?_
    rw [Finset.card_insert_of_notMem hi]
    exact le_of_eq (by ring)

end

variable [FiniteDimensional F V]

def coords (x : GLV F V) (i : Fin (finrank F V) × Fin (finrank F V)) : F :=
  (finBasis F V).coord i.1 (x (finBasis F V i.2))

lemma coords_injective : Injective (coords (F := F) (V := V)) := by
  intro x y h
  apply LinearEquiv.toLinearMap_injective
  apply (finBasis F V).ext
  intro j
  exact (finBasis F V).ext_elem fun i ↦ congrFun h (i,j)

variable [Finite F]

lemma finite_GL : Finite (GLV F V) :=
  Finite.of_injective coords coords_injective

lemma card_GL_le : Nat.card (GLV F V) ≤ Nat.card F ^ (finrank F V ^ 2) := by
  simpa [Nat.card_fun, pow_two] using
    (Nat.card_le_card_of_injective (coords (F := F) (V := V)) coords_injective)

lemma ncard_le_of_hilb (b k : ℕ) (hs : hilb ((k+1) * b) s < b ^ (k+1)) :
    s.ncard ≤ (b+1) ^ (finrank F V ^ 2) * Nat.card F ^ k := by
  have : Finite (GLV F V) := finite_GL
  have h := ncard_le_aux (fun i x ↦ coords x i) (fun i ↦ Low.entry _ _) Finset.univ
    (fun x _ y _ h ↦ coords_injective (funext fun i ↦ h i (Finset.mem_univ _))) b (k+1) hs
  rw [pow_succ, ← mul_assoc, mul_comm _ (Nat.card F)] at h
  simpa [pow_two] using (Nat.le_of_mul_le_mul_left h Nat.card_pos)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
