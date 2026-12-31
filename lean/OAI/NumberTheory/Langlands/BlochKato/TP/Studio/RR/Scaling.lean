module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Rectangle
import Mathlib.Tactic.Linarith

/-!
Spectator homogeneity even for lengths of arbitrary lattice expressions on
a slice of a rectangular system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

private theorem test_zero (a b : ℝ) (h : ∀ n : ℕ, |n*a| ≤ b) : a = 0 := by
  by_contra ha
  obtain ⟨n,hn⟩ := exists_nat_gt (b / |a|)
  rw [div_lt_iff₀ (abs_pos.mpr ha)] at hn
  apply not_le.mpr hn
  simpa [abs_mul] using h n

private theorem linear (f : ℝ → ℝ) (nn : ∀ r, 0 ≤ f r)
    (add : ∀ r s, 0 ≤ r → 0 ≤ s → f (r+s) = f r + f s)
    {r} (hr : 0 ≤ r) : f r = r * f 1 := by
  have z : f 0 = 0 := by
    have w := add 0 0 le_rfl le_rfl
    rw [zero_add] at w; linarith
  have nat (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : f (n*s) = n*f s := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add _ _ (mul_nonneg (Nat.cast_nonneg _) hs) hs,
        ih, add_mul, one_mul]
  have nat' (n : ℕ) : f n = n*f 1 := by simpa using nat n 1 zero_le_one
  have mono {s t} (hs : 0 ≤ s) (le : s ≤ t) : f s ≤ f t := by
    have w := add _ _ hs (sub_nonneg.mpr le)
    rw [add_sub_cancel] at w
    linarith [nn (t-s)]
  apply sub_eq_zero.mp
  refine test_zero _ (f 1) fun n => ?_
  have p := mul_nonneg (Nat.cast_nonneg n) hr
  have l := mono (Nat.cast_nonneg _) (Nat.floor_le p)
  have u := mono p (Nat.le_ceil (n*r))
  rw [nat', nat n _ hr] at l u
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor (n*r)).le (nn 1)],
    by linarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one p).le (nn 1)]⟩

variable {P : Type*} [AddCommGroup P] [Lattice P] [Fuel P] [Flowing P]

theorem money_nonneg {r} (hr : 0 ≤ r) : ∃ p : P, 0 ≤ p ∧ mass p = r := by
  obtain ⟨p,h,e⟩ := fresh (le_refl (0 : P)) hr
  exact ⟨p,h.right,e⟩

theorem money_eq (r : ℝ) : ∃ p : P, mass p = r := by
  rcases le_total 0 r with h|h
  · obtain ⟨p,_,e⟩ := money_nonneg (P := P) h
    exact ⟨p,e⟩
  · obtain ⟨p,_,e⟩ := money_nonneg (P := P) (neg_nonneg.mpr h)
    exact ⟨-p, by rw [map_neg,e,neg_neg]⟩

theorem glass_exact {x y : P} {r} (d : Apart x y) (eq : mass x + mass y = r) :
    Glass r x y :=
  ⟨d, by rw [← eq,add_sub_cancel_left,max_eq_left (money d.right)]⟩

theorem proportional [IsOrderedAddMonoid P] (b : ℝ) (g : P → ℝ) (nn : ∀ x, 0 ≤ g x)
    (add : ∀ z x y, Apart x y → mass x + mass y = b + mass z →
      g z = g (z-y) + g (z-x)) :
    ∃ k, ∀ x, 0 ≤ b + mass x → g x = (b + mass x)*k := by
  choose pole eq using fun r => money_eq (P := P) (r-b)
  let f r := g (pole r)
  have rep (r) (x) (hr : 0 ≤ r) (hx : b + mass x = r) : g x = f r := by
    let y := pole r
    have hy : b + mass y = r := by rw [eq]; abel
    let z := x ⊔ y
    have nx : 0 ≤ z-x := sub_nonneg.mpr le_sup_left
    have ny : 0 ≤ z-y := sub_nonneg.mpr le_sup_right
    obtain ⟨a,d,w⟩ := fresh (add_nonneg nx ny) hr
    have i := add z a (z-x) (d.symm.of_right nx (le_add_of_nonneg_right ny))
      (by rw [map_sub]; linarith)
    have j := add z a (z-y) (d.symm.of_right ny (le_add_of_nonneg_left nx))
      (by rw [map_sub]; linarith)
    rw [sub_sub_cancel] at i j
    exact add_right_cancel (i.symm.trans j)
  refine ⟨f 1, fun a ha => (rep _ _ ha rfl).trans (linear f (fun _ => nn _) ?_ ha)⟩
  intro r s hr hs
  let z := pole (r+s)
  have ez : b + mass z = r+s := by unfold z; rw [eq]; abel
  obtain ⟨x,nx,mx⟩ := money_nonneg (P := P) hr
  obtain ⟨y,d,my⟩ := fresh nx hs
  rw [← rep r (z-y) hr (by rw [map_sub,my]; linarith),
    ← rep s (z-x) hs (by rw [map_sub,mx]; linarith)]
  exact add z x y d (by rw [ez,mx,my])

namespace Rect

variable {L ι : Type*} [ConditionallyCompleteLattice L] [OrderBot L] [Ranked L] [Valley L]
  [IsOrderedAddMonoid P] {W : Box P → L} {t : Weight}
  (h : Rect t W) (p : Term ι) {B : ι → Box P} {T : Box P}
  (le : ∀ j ∈ p.vars, B j ≤ T)
  {i : ℕ} {z x y : P}

include h le

theorem showsTerm (g : Glass (t.w i + mass z) x y) :
    Shows (W (cut (put T i z) i x)) (W (cut (put T i z) i y))
      (p.eval fun j => W (put (B j) i z))
      (p.eval fun j => W (put (B j) i (z-y))) := by
  refine p.shows fun j hj => ?_
  rw [← put_cut]
  exact h.shows (by rwa [Weight.atBox_w, put_at]) (put_mono (le j hj) le_rfl)
    (by rw [put_at,put_at])

omit le in
/-- On any fixed spectator, term lengths scale linearly with nonnegative
width; same coefficient for all poles on that spectator. -/
theorem scaling (B : ι → Box P) (i) :
    ∃ k, ∀ a, 0 ≤ t.w i + mass a →
      rk (p.eval fun j => W (put (B j) i a)) = (t.w i + mass a) * k := by
  obtain ⟨T,up⟩ := (p.finite.image B).bddAbove
  have le : ∀ j ∈ p.vars, B j ≤ T := fun j hj => up (Set.mem_image_of_mem _ hj)
  refine proportional _ (fun a => rk (p.eval fun j => W (put (B j) i a)))
    (fun _ => rk_nn _) (fun z x y d eq => ?_)
  exact (h.showsTerm p le (glass_exact d eq)).pair_rk
    (h.showsTerm p le (glass_exact d.symm ((add_comm ..).trans eq)))

end Rect

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
