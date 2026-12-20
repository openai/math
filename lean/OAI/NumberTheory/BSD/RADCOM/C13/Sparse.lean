module
public import OAI.NumberTheory.BSD.RADCOM.C13.RatConvex
public import Mathlib.Algebra.Module.Submodule.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

variable {V : Type*} [AddCommGroup V] {f : V → ℝ}

def diff (f : V → ℝ) (b x : V) : ℝ :=
  f (b+x) - f b

def d2 (f : V → ℝ) (b x y : V) : ℝ :=
  diff f (b+x) y - diff f b y

theorem d2_comm (f : V → ℝ) (b x y : V) :
    d2 f b x y = d2 f b y x := by
  unfold d2 diff
  rw [add_right_comm b x y]
  abel

theorem d2_add_left (f : V → ℝ) (b x y z : V) :
    d2 f b (x+y) z = d2 f b x z + d2 f (b+x) y z := by
  unfold d2
  rw [← add_assoc]
  abel


theorem d2_add_right (f : V → ℝ) (b x y z : V) :
    d2 f b x (y+z) = d2 f b x y + d2 f (b+y) x z := by
  rw [d2_comm, d2_add_left, d2_comm _ _ x y, d2_comm _ _ x z]

theorem d2_delta (f : V → ℝ) (b x y z : V) :
    d2 f (b+z) x y - d2 f b x y = d2 f (b+x) z y - d2 f b z y := by
  unfold d2
  rw [add_right_comm b z x]
  abel

theorem d2_d2 (f : V → ℝ) (b x y z w : V) :
    d2 (fun t => d2 f t x y) b z w =
    d2 (fun t => d2 f t z w) b x y := by
  unfold d2 diff
  set_option linter.unusedSimpArgs false in
  simp only [add_assoc, add_left_comm, add_comm]
  abel

@[simp] theorem d2_zero_left (f : V → ℝ) (b y : V) : d2 f b 0 y = 0 := by
  simp [d2]

@[simp] theorem d2_zero_right (f : V → ℝ) (b x : V) : d2 f b x 0 = 0 := by
  rw [d2_comm]
  simp

theorem d2_neg (f : V → ℝ) (b x : V) :
    d2 f b (-x) (-x) = d2 f (b + (-x) + (-x)) x x := by
  simp only [d2, diff, neg_add_cancel_right]
  abel

/-- If an affine progression is bounded above, it cannot increase. -/
theorem nat_slope_nonpos (F : ℕ → ℝ)
    (hed : ∀ n, F (n+1) + F (n+1) ≤ F n + F (n+2))
    (hub : ∃ C, ∀ n, F n ≤ C) :
    F 1 ≤ F 0 := by
  by_contra! hp
  obtain ⟨C,hC⟩ := hub
  obtain ⟨n,hn⟩ := Archimedean.arch (C-F 0) (sub_pos.mpr hp)
  have nm := nat_secant_le F hed (Nat.succ_pos n)
  rw [nsmul_eq_mul] at hn
  rw [Nat.cast_succ, Nat.cast_one] at nm
  apply lt_irrefl (0 : ℝ)
  linear_combination hn + hp + nm + hC (n+1)

variable [Module ℚ V]

def Stable (D : Set V) (L : Submodule ℚ V) : Prop :=
  ∀ ⦃b x : V⦄, b ∈ D → x ∈ L → b+x ∈ D

def FibreConst (D : Set V) (L : Submodule ℚ V) (f : V → ℝ) : Prop :=
  ∀ ⦃b x : V⦄, b ∈ D → x ∈ L → f (b+x) = f b

def GoodDir (D : Set V) (L : Submodule ℚ V) (f : V → ℝ) (x : V) : Prop :=
  ∀ ⦃b y⦄, b ∈ D → y ∈ L → d2 f (b+y) x x = d2 f b x x

def Generates (L : Submodule ℚ V) (S : Set V) : Prop :=
  ∀ P : V → Prop, P 0 → (∀ x, x ∈ L → x ∈ S → P x) →
    (∀ x y, x ∈ L → y ∈ L → P x → P y → P (x+y)) → ∀ x ∈ L, P x

variable {D S : Set V} {L : Submodule ℚ V} {x y b : V}

theorem noninc_of_d2_nonneg (hD : Stable D L) (hx : x ∈ L)
    (hed : ∀ b ∈ D, 0 ≤ d2 f b x x)
    (hub : ∃ C, ∀ b ∈ D, f b ≤ C) (hb : b ∈ D) :
    f (b+x) ≤ f b := by
  let F := fun n : ℕ => f (b + n • x)
  have hd (n : ℕ) : b + n • x ∈ D := hD hb (nsmul_mem hx _)
  have he (n : ℕ) : F (n+1) + F (n+1) ≤ F n + F (n+2) := by
    simp only [F, show n+2 = n+1+1 from rfl, add_smul, one_smul, ← add_assoc]
    have i := hed _ (hd n)
    unfold d2 diff at i
    linear_combination i
  obtain ⟨C,hC⟩ := hub
  simpa [F] using nat_slope_nonpos F he ⟨C, fun n => hC _ (hd n)⟩

theorem fibreConst_of_d2_nonneg (hD : Stable D L) (hgen : Generates L S)
    (hed : ∀ x, x ∈ L → x ∈ S → ∀ b ∈ D, 0 ≤ d2 f b x x)
    (hub : ∃ C, ∀ b ∈ D, f b ≤ C) :
    FibreConst D L f := by
  have noninc : ∀ x ∈ L, ∀ b ∈ D, f (b+x) ≤ f b := by
    apply hgen
    · simp
    · exact fun x hx sx _ hb => noninc_of_d2_nonneg hD hx (hed x hx sx) hub hb
    · intro x y hx _ hfx hfy b hb
      rw [← add_assoc]
      exact (hfy _ (hD hb hx)).trans (hfx _ hb)
  intro b x hb hx
  refine le_antisymm (noninc _ hx _ hb) ?_
  simpa using noninc _ (L.neg_mem hx) _ (hD hb hx)

/-- If the diagonal second difference is invariant along that direction,
it must be nonpositive (for us, an upper growth estimate). -/
def ConcaveTest (D : Set V) (L : Submodule ℚ V) (f : V → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ L → (∀ b ∈ D, d2 f (b+x) x x = d2 f b x x) →
    ∀ b ∈ D, d2 f b x x ≤ 0

theorem d2_mix_invariant (gx : GoodDir D L f x) (hy : y ∈ L) (hb : b ∈ D) :
    d2 f (b+x) y x = d2 f b y x := by
  rw [← sub_eq_zero, d2_delta, gx hb hy, sub_self]

theorem d2_polar (hD : Stable D L)
    (hx : x ∈ L) (hy : y ∈ L) (gx : GoodDir D L f x)
    (gy : GoodDir D L f y) (hb : b ∈ D) :
    d2 f b (x+y) (x+y) = d2 f b x x + d2 f b y y + 2 * d2 f b x y := by
  rw [d2_add_left, d2_add_right, d2_add_right _ _ y, d2_comm _ (b+x) x y,
    d2_mix_invariant gx hy hb, gy (hD hb hx) hx, gy hb hx, d2_comm _ _ y x]
  ring

theorem all_good (hD : Stable D L) (hgen : Generates L S)
    (hsp : ∀ x, x ∈ L → x ∈ S → GoodDir D L f x)
    (htest : ConcaveTest D L f) :
    ∀ x ∈ L, GoodDir D L f x := by
  refine hgen _ ?_ hsp ?_
  · intro _ _ _ _
    simp
  intro x y hx hy gx gy
  apply fibreConst_of_d2_nonneg (f := fun b => d2 f b (x+y) (x+y)) hD hgen
  · intro z hz sz b hb
    rw [d2_d2]
    have gz := hsp z hz sz
    have hxy := L.add_mem hx hy
    rw [d2, diff, diff]
    rw [gz (hD hb hxy) hxy, gz hb hxy, sub_self]
  · refine ⟨0, htest (L.add_mem hx hy) ?_⟩
    intro b hb
    have hxy := L.add_mem hx hy
    rw [d2_polar hD hx hy gx gy (hD hb hxy), d2_polar hD hx hy gx gy hb]
    rw [gx hb hxy, gy hb hxy]
    rw [← add_assoc b, d2_mix_invariant gy hx (hD hb hx), d2_comm _ (b+x),
      d2_mix_invariant gx hy hb, d2_comm _ _ y x]

omit [Module ℚ V] in
/-- Minus half the Hessian by finite differences. -/
def q (f : V → ℝ) (b x y : V) : ℝ := (-1/2) * d2 f b x y

omit [Module ℚ V] in
theorem q_comm (f : V → ℝ) (b x y : V) : q f b x y = q f b y x := by
  rw [q, d2_comm, q]

/-- Quadraticity with nonnegative q. -/
structure Quadratic (D : Set V) (L : Submodule ℚ V) (f : V → ℝ) : Prop where
  stable : Stable D L
  const ⦃b x y z : V⦄ (hb : b ∈ D) (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) :
    q f (b+x) y z = q f b y z
  nonneg ⦃b x : V⦄ (hb : b ∈ D) (hx : x ∈ L) : 0 ≤ q f b x x

theorem sparse (hD : Stable D L) (hgen : Generates L S)
    (hsp : ∀ x, x ∈ L → x ∈ S → GoodDir D L f x)
    (htest : ConcaveTest D L f) : Quadratic D L f := by
  have g := all_good hD hgen hsp htest
  refine ⟨hD, ?_, ?_⟩
  · intro b x y z hb hx hy hz
    have H := g _ (L.add_mem hy hz) hb hx
    rw [d2_polar hD hy hz (g _ hy) (g _ hz) (hD hb hx),
      d2_polar hD hy hz (g _ hy) (g _ hz) hb, g _ hy hb hx, g _ hz hb hx] at H
    unfold q
    linear_combination -H / 4
  · intro b x hb hx
    have H := htest hx (fun _ ha => g _ hx ha hx) _ hb
    unfold q
    linear_combination H / 2

/-- Unbundled additivity implies rational homogeneity. -/
theorem rat_of_add (h : ∀ x y, x ∈ L → y ∈ L → f (x+y) = f x + f y) (hx : x ∈ L) (r : ℚ) :
    f (r • x) = r * f x := by
  have h0 : f 0 = 0 := by
    have hh := h _ _ L.zero_mem L.zero_mem
    simpa using hh
  let F : L →+ ℝ := {
    toFun := fun x => f x
    map_zero' := h0
    map_add' := fun x y => h _ _ x.property y.property
  }
  have H := map_rat_smul F r ⟨x, hx⟩
  rw [Rat.smul_def] at H
  exact H

namespace Quadratic
variable (h : Quadratic D L f) {z : V}
include h

theorem add_left (hb : b ∈ D) (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) :
    q f b (x+y) z = q f b x z + q f b y z := by
  rw [← h.const hb hx hy hz]
  rw [q, d2_add_left, mul_add, q, q]

theorem add_right (hb : b ∈ D) (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) :
    q f b x (y+z) = q f b x y + q f b x z := by
  rw [q_comm, h.add_left hb hy hz hx, q_comm _ _ y x, q_comm _ _ z x]

theorem smul_left (hb : b ∈ D) (hx : x ∈ L) (hy : y ∈ L) (r : ℚ) :
    q f b (r • x) y = r * q f b x y :=
  rat_of_add (f := fun z => q f b z y) (fun _ _ ha hc => h.add_left hb ha hc hy) hx r

theorem smul_right (hb : b ∈ D) (hx : x ∈ L) (hy : y ∈ L) (r : ℚ) :
    q f b x (r • y) = r * q f b x y := by
  rw [q_comm, h.smul_left hb hy hx, q_comm]

theorem on_line (hb : b ∈ D) (hx : x ∈ L) (r : ℚ) :
    diff f b (r • x) = r * (diff f b x + q f b x x) - (r : ℝ)^2 * q f b x x := by
  rw [eq_sub_iff_add_eq, pow_two, mul_assoc,
      ← h.smul_left hb hx hx r, ← h.smul_right hb (L.smul_mem r hx) hx r]
  refine rat_of_add (f := fun x => diff f b x + q f b x x) ?_ hx r
  intro x y hx hy
  rw [h.add_left hb hx hy (L.add_mem hx hy), h.add_right hb hx hx hy,
      h.add_right hb hy hx hy, q_comm _ _ y x]
  unfold q d2 diff
  rw [add_assoc b x y]
  ring

end Quadratic

theorem nat_curvature_nonpos (F : ℕ → ℝ) (c : ℝ)
    (hc : ∀ n, c + F (n+1) + F (n+1) ≤ F n + F (n+2))
    (hub : ∃ C, ∀ n, F n ≤ C) : c ≤ 0 := by
  by_contra! hp
  obtain ⟨C,hC⟩ := hub
  have low (n : ℕ) : n * c + (F 1 - F 0) ≤ F (n+1) - F n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linear_combination ih + hc n
  obtain ⟨k,hk⟩ := Archimedean.arch (F 0 - F 1 + 1) hp
  rw [nsmul_eq_mul] at hk
  have lo := low k
  have hi : F (k+1) ≤ F k := by
    have he (n) : F (k+(n+1)) + F (k+(n+1)) ≤ F (k+n) + F (k+(n+2)) := by
      linear_combination hc (k+n) + hp.le
    simpa using nat_slope_nonpos (fun n => F (k+n)) he ⟨C, fun n => hC _⟩
  linarith only [hk, lo, hi]

theorem nonpos_of_small_rat (x y : ℝ) (h : ∀ r : ℚ, 0 < r → x ≤ r * y) :
    x ≤ 0 := by
  rcases le_or_gt y 0 with hy|hy
  · simpa using (h 1 (by simp)).trans (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) hy)
  · by_contra! hx
    obtain ⟨r, hr, hrs⟩ := exists_rat_btwn (div_pos hx hy)
    have he := (lt_div_iff₀ hy).mp hrs
    exact he.not_ge (h r (by exact_mod_cast hr))

theorem concaveTest_of_growth (hD : Stable D L)
    (hg : ∀ b x, b ∈ D → x ∈ L → ∃ K : ℝ, ∀ ε : ℚ, 0 < ε →
      ∃ A B : ℝ, ∀ n : ℕ,
        f (b + n • x) ≤ A + n * B + (n:ℝ)^2 * ε * K) :
    ConcaveTest D L f := by
  intro x hx hc b hb
  obtain ⟨K,hK⟩ := hg b x hb hx
  refine nonpos_of_small_rat _ (2*K) (fun ε he => ?_)
  obtain ⟨A,B,hAB⟩ := hK ε he
  rw [← sub_nonpos]
  apply nat_curvature_nonpos (fun n => f (b + n • x) - n * B - (n:ℝ)^2 * ε * K)
  · intro n
    have hh : d2 f (b + n • x) x x = d2 f b x x := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, ← add_assoc, hc _ (hD hb (nsmul_mem hx _)), ih]
    rw [← hh]
    unfold d2 diff
    push_cast
    rw [show n+2=n+1+1 from rfl, add_smul (n+1), add_smul n, one_smul,
        ← add_assoc b, ← add_assoc b, ← add_assoc b]
    exact le_of_eq (by ring)
  · exact ⟨A, fun n => by linear_combination hAB n⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
