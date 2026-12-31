module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Weight
public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Awarding pairs of numbers to diagrams

In this file `A` is any abelian category. In an application it can be the category of
quiver diagrams in one coefficient category, with objects of interest recording
positive evaluations on a tail of a tester.

We isolate exactly two properties needed by the mesh argument regarding the numerical
rewards `Weight`. Filtered deficit follows from a rebate at each step; for crossing
we need pricing of some subquotients that might themselves have no disk reading.
We use only ordinary exact sequences in A (including a pushout sequence), so once
one sequence at a time can be priced no functoriality of chosen cones is needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open scoped Ac

/-- One step, measured as in `Price.Capped.deficit_step` (we round 1/π up). -/
structure Rebate (k c : ℝ) (x y z : Weight) : Prop where
  le : y.1 ≤ x.1 + z.1
  change : dist x.2 y.2 ≤ c * z.1
  bound (δ : ℝ) (pos : 0 < δ) (small : δ ≤ 1/2) :
    dist y.2 (x.2 + z.2) ≤ k * (3 * δ * z.1 + δ⁻¹ * (x.1 + z.1 - y.1))

variable {A : Ac} [Abel A]

/-- Basic partial pricing. `P X x` means X is priced and x is its price. -/
structure Awards (k c : ℝ) (P : A → Weight → Prop) : Prop where
  k_nn : 0 ≤ k
  c_nn : 0 ≤ c
  nn {X x} : P X x → 0 ≤ x.1
  unique {X x y} : P X x → P X y → x = y
  join {X Y x y} : P X x → P Y y → P (bip X Y) (x + y)
  step {X Y Z : A} {f : Mor X Y} {g : Mor Y Z} (s : ShortExactA f g) {x y} :
    P X x → P Y y → ∃ z, P Z z ∧ Rebate k c x y z

noncomputable section

variable {k c : ℝ} {x y z u : Weight}

lemma Rebate.advance (h : Rebate k c x y z) (ny : 0 ≤ y.1) (coarse : Coarser k x u) :
    Coarser k y (u + z) where
  nn := ny
  le := h.le.trans (add_le_add_left coarse.le _)
  bound δ p s := calc
    dist y.2 (u.2 + z.2) ≤ dist y.2 (x.2 + z.2) + dist x.2 u.2 := by
      simpa using dist_triangle y.2 (x.2 + z.2) (u.2 + z.2)
    _ ≤ _ := (add_le_add (h.bound δ p s) (coarse.bound δ p s)).trans
      (le_of_eq (by rw [Prod.fst_add]; ring))

lemma Coarser.refl (hk : 0 ≤ k) (hx : 0 ≤ x.1) : Coarser k x x where
  nn := hx
  le := le_rfl
  bound _ p _ := by
    simp only [dist_self, sub_self, mul_zero, add_zero]
    positivity


variable {X Y Z U : A}

/-- If X → Y → Z has composite the mono in a short exact sequence ending
at U, then writing D for Y / X we have 0 → Y → Z+D → U → 0. -/
lemma stitches {f : Mor X Y} {g : Mor Y Z} {t : Mor Z U}
    (h : ShortExactA (f ≫ₐ g) t) :
    ∃ (D : A) (a : Mor Y D) (b : Mor Y (bip Z D)) (c : Mor (bip Z D) U),
      ShortExactA f a ∧ ShortExactA b c := by
  let D := f.range.quot
  let a : Mor Y D := f.range.proj
  have ha : ShortExactA f a := ⟨h.monic.of_seq, f.exact_range, f.range.proj_epic⟩
  have eq : f ≫ₐ g ≫ₐ t = 0 := (f.seq_assoc ..).symm.trans h.exact.seq_eq_zero
  let d := ha.exact.desc ha.epic (g ≫ₐ t) eq
  have hd y : d (a y) = t (g y) := by
    rw [← Mor.seq_apply, ← Mor.seq_apply]
    exact Mor.congr (ha.exact.seq_desc ..) y
  refine ⟨D, a, bip.lift g a, bip.desc t (-d), ha, ⟨Mor.monic_iff.mpr ?_, ?_, ?_⟩⟩
  · intro y hy
    rw [bip.lift_apply, bip.pair_eq_zero] at hy
    obtain ⟨x, rfl⟩ := (ha.exact y).mp hy.2
    have := Mor.monic_iff.mp h.monic x ((Mor.seq_apply ..).trans hy.1)
    simp [this]

  · intro p
    obtain ⟨z,v,rfl⟩ : ∃ z v, bip.pair z v = p := ⟨_,_,bip.pair_eta p⟩
    simp only [bip.desc_apply, Mor.neg_apply, bip.fst_pair, bip.snd_pair, ← sub_eq_add_neg,
      sub_eq_zero, bip.lift_apply, bip.pair_inj]
    constructor
    · intro hp
      obtain ⟨y,rfl⟩ := ha.epic v
      have ec : t (z - g y) = 0 := by rw [t.map_sub, hp, hd, sub_self]
      obtain ⟨x,hx⟩ := (h.exact _).mp ec
      rw [Mor.seq_apply] at hx
      exact ⟨f x + y, by rw [g.map_add, hx, sub_add_cancel],
        by rw [a.map_add, ha.exact.apply_eq_zero, zero_add]⟩
    · rintro ⟨y,rfl,rfl⟩
      exact (hd y).symm
  · intro u
    obtain ⟨z,rfl⟩ := h.epic u
    exact ⟨bip.pair z 0, by simp⟩

namespace Awards
variable {P : A → Weight → Prop} (w : Awards k c P)
include w

lemma rebate {f : Mor X Y} {g : Mor Y Z} (s : ShortExactA f g)
    (hx : P X x) (hy : P Y y) (hz : P Z z) :
    Rebate k c x y z := by
  obtain ⟨z',hz',r⟩ := w.step s hx hy
  rwa [w.unique hz hz']

/-- Filtering comparison. Start at slot piece 0 (one piece), then
slot `i+1` adds piece 0 again. Only positive-size slots are used. -/
lemma repeat_coarser (n : ℕ) (piece : ℕ → A) (r : ℕ → Weight)
    (hr : ∀ i ≤ n, P (piece i) (r i))
    (h : ∀ i < n, ∃ (f : Mor (piece i) (piece (i+1))) (g : Mor (piece (i+1)) (piece 0)),
      ShortExactA f g) :
    Coarser k (r n) ((n + 1 : ℝ) • r 0) := by
  induction n with
  | zero => simpa using Coarser.refl w.k_nn (w.nn (hr 0 le_rfl))
  | succ n ih =>
    obtain ⟨_,_,s⟩ := h n (by omega)
    have ht := ih (fun i a => hr i (by omega)) (fun i a => h i (by omega))
    simpa only [Nat.cast_add, Nat.cast_one, add_smul, one_smul] using
      (w.rebate s (hr n (by omega)) (hr _ le_rfl) (hr 0 (by omega))).advance
        (w.nn (hr _ le_rfl)) ht


/-- Crossing via pricing a quotient diagram and a second SES. -/
lemma threads {f : Mor X Y} {g : Mor Y Z} {t : Mor Z U}
    (s : ShortExactA (f ≫ₐ g) t)
    (hx : P X x) (hy : P Y y) (hz : P Z z) (hu : P U u) :
    Threads c x y z u := by
  obtain ⟨_,_,_,_,s₁,s₂⟩ := stitches s
  obtain ⟨d,hd,r⟩ := w.step s₁ hx hy
  have b : z.1 + d.1 ≤ y.1 + u.1 := (w.rebate s₂ hy (w.join hz hd) hu).le
  exact r.change.trans (mul_le_mul_of_nonneg_left (by linarith) w.c_nn)

end Awards

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
