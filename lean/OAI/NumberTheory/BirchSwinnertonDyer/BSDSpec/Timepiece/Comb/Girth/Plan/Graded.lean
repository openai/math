module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Girth.Plan.Route
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Truncation.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Seam

/-!
# Graded path calculation

* Path slot as truncated polynomials via Laurent coordinates and monomial seams.
* Top power detects coefficients.
* Injectivity for endpoint orbits.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Girth

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {p : Nat.Primes} {k : ℕ}
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

namespace Plan

open Truncation

variable (P : Plan p) {N : Net (V p) X} (U : Translation N P.step P.step)

/-- Variables for the path algebra: one per link, with maximum degrees. -/
def axes : (k : ℕ) → (hk : k ≤ (p : ℕ)) → List (LM (V p) (End X) × ℕ)
| 0, _ => []
| k+1, hk => (U.diff (link k hk), P.degree k) :: axes k (Nat.le_of_succ_le hk)

lemma mem_axes (hk : k ≤ (p : ℕ)) {w} (hw : w ∈ P.axes U k hk) :
    ∃ (j : ℕ) (_ : j < k) (hj : j < (p : ℕ)),
      w = (U.diff (link j hj), P.degree j) := by
  induction k with
  | zero => simp [axes] at hw
  | succ k ih =>
    rw [axes, List.mem_cons] at hw
    rcases hw with e|hw
    · exact ⟨k, Nat.lt_succ_self _, hk, e⟩
    · obtain ⟨j,jk,hj,e⟩ := ih _ hw
      exact ⟨j, by omega, hj, e⟩

/-! ## Triangular Laurent presentation -/

private lemma presentIn (a : V p → ℝ) (hk : k ≤ (p : ℕ))
    (b : Zone (V p))
    (hb : ∀ (j : ℕ) (hj : j < (p : ℕ)), j < k →
      Commute (U.U (link j hj)) (N.cut b)) :
    Presentation (N.boundedIn b) (N.boundedIn (b ⊓ P.base a k hk)) (P.axes U k hk) := by
  induction k generalizing b with
  | zero => simp [base, axes, Presentation]
  | succ k ih =>
    rw [axes, Presentation]
    refine ⟨?_, ?_, _, ⟨U.strips P.step_pos (hb k hk (Nat.lt_succ_self _)) (a (leaf k hk))⟩, ?_⟩
    · intro w hw
      obtain ⟨j, _, hj, rfl⟩ := P.mem_axes U _ hw
      exact U.diff_commute ..
    · intro w hw
      obtain ⟨j, jk, hj, rfl⟩ := P.mem_axes U _ hw
      exact U.stable_diff (hb j hj (by omega))
    · rw [base, inf_comm (P.base ..), ← inf_assoc]
      apply ih
      intro j hj jk
      rw [N.cut_inf]
      exact (hb j hj (by omega)).mul_right
        ((U.level _ _ (links_away hj hk jk)).cut_slab _ _)

/-- Laurent presentation, coefficients in the prescribed strips. -/
lemma presentation (a : V p → ℝ) (hk : k ≤ (p : ℕ)) :
    Presentation (N.boundedIn ⊤) (N.boundedIn (P.base a k hk)) (P.axes U k hk) := by
  simpa using P.presentIn U a hk ⊤ (by simp)

/-- Monomial presentation of the kernel. -/
lemma kernel (grade : N.Graded) (thin : ∀ e, U.Thin e) (hk : k ≤ (p : ℕ)) :
    Kernel (N.boundedIn ⊤) (P.slot N k hk) (P.axes U k hk) := by
  induction k with
  | zero =>
    rw [slot_zero, axes]
    exact .nil
  | succ k ih =>
    have kp : k < (p : ℕ) := hk
    rw [slot_succ _ _ kp, axes]
    refine (ih kp.le).cons ?_ (Geometry.stable_boundedIn_top (grade _ _ _)) (N.common ..) ?_
    · intro x
      change _ ↔ ∃ y, y ∈ N.boundedIn ⊤ ∧
        (U.diff (link k hk) ^ (P.degree k + 1)).act y = x
      simpa only [Geometry.boundedIn_top, Net.Same, width, map_zero] using
        (thin (link k hk)).seam (x := x) P.step_pos (P.degree k + 1)
    · rw [← slot_succ _ _ kp]
      exact (P.saturated N hk).tail kp.le

/-! ## Top power -/

lemma vanishes (thin : ∀ e, U.Thin e) (hk : k < (p : ℕ)) :
    P.slot N (k+1) hk * U.diff (link k hk) ^ (P.degree k + 1) = 0 := by
  have he : N.wr (link k hk) (P.width k) 0 * U.diff (link k hk) ^ (P.degree k + 1) = 0 :=
    thin (link k hk) (P.degree k + 1)
  rw [slot_succ, mul_assoc, he, mul_zero]

lemma top (char : ((p : ℕ) : End X) = 0) (thin : ∀ e, U.Thin e)
    (hk : k < (p : ℕ)) :
    Truncation.Top (P.slot N (k+1) hk) (U.diff (long k hk))
      (P.axes U (k+1) hk) P.n P.m k := by
  induction k with
  | zero =>
    rw [long_zero, axes, degree, axes]
    exact Top.single P.n (P.vanishes U thin hk)
  | succ k ih =>
    rw [axes, degree]
    have sat := P.saturated N (k := k+1+1) hk
    exact (ih (shorter hk)).cons
      (sat.tail hk.le)
      ((sat.mul_preserves ((U.diff_preserves _).pow P.n)).tail hk.le)
      (P.vanishes U thin hk)
      (U.diff_commute ..) (U.diff_chain (spans hk)) char P.pow P.m_lt

/-! ## Independence along the endpoint -/

lemma endpoint_independent
    (grade : N.Graded) (char : ((p : ℕ) : End X) = 0) (thin : ∀ e, U.Thin e)
    (a : V p → ℝ) {g : Fin (P.d+1) → Series (V p) X}
    (hg : ∀ i, g i ∈ N.boundedIn (P.base a (highest p + 1) (highest_lt p)))
    (he : (P.route N).act (orbitSum (U.diff (ends p)) g) = 0) :
    ∀ i, g i = 0 :=
  (P.top U char thin (highest_lt p)).independent
    (P.presentation U a _) (P.kernel U grade thin _) char (highest_lt p)
    (((P.saturated N _).mul_preserves (U.diff_preserves _)).factors _) hg he

lemma commute_core (D : Geometry (V p) X) {M : LM (V p) (End X)}
    (level : ∀ i, (ends p).Away i → D.Level M (ax i)) (a : V p → ℝ) :
    Commute M (D.cut (P.core a)) := by
  suffices ∀ k, (hk : k ≤ (p : ℕ)) → k ≤ highest p →
      Commute M (D.cut (P.base a k hk)) from
    this _ _ le_rfl
  intro k hk h
  induction k with
  | zero => simp [base]
  | succ k ih =>
    rw [base, D.cut_inf]
    have away := mem_inside.mp (leaf_inside hk h)
    exact (ih _ (Nat.le_of_succ_le h)).mul_right ((level _ away).cut_slab ..)

lemma graded_inj (grade : N.Graded) (char : ((p : ℕ) : End X) = 0)
    (thin : ∀ e, U.Thin e)
    (a : V p → ℝ) (x : Series (V p) X)
    (hx : N.Bdd x)
    (hc : ∀ᶠ v in N.supp x, v ∈ P.constraints a)
    (he : (P.route N).act x = 0) :
    x = 0 := by
  have core : x ∈ N.boundedIn (P.core a) :=
    ⟨hx, N.zone.mp (hc.mono fun _ h => h.1)⟩
  have ribbon : N.Ribbon (ax (first p)) (a (first p)) P.reach x :=
    hc.mono fun _ h => mem_slab.mp h.2
  obtain ⟨g, hg, rfl⟩ := U.consecutive P.step_pos (P.commute_core _ (U.level _) a) core
    (d := P.d+1) ribbon
  have zero := P.endpoint_independent U grade char thin a (by rw [base]; exact hg) he
  simp [orbitSum, zero]

/-- Injectivity on a graded path, in a total window. -/
lemma graded (grade : N.Graded) (char : ((p : ℕ) : End X) = 0)
    (thin : ∀ e, U.Thin e) (a t u) : P.Detects N a t u := by
  apply P.detects_graded N grade
  intro x hx
  exact P.graded_inj U grade char thin a x
    (N.bdd_of_low (hx.mono fun _ h => (mem_slab.mp h.1).2)) (hx.mono fun _ h => h.2)

end Plan
end Girth
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
