module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Words
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Point
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Leak
import Mathlib.Tactic.Linarith

/-! Through thin slots, ordinary jets track the rotated readings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
local notation "F" => U.bconst B
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}
variable {X Y Z : B.N} {n : ℕ}
local notation "rk" => Wires.crk (Cloud.W E)
local notation "ρ" => Wires.rank (Cloud.W E)
local notation "tips" => 𝓝[>] (0:ℝ)

def miss (S : Seed U G) (f : G.Expr n X Y) (a : ℝ)
    (x : I → D.Pt) (g : D.Spin) (d : ℝ) :=
  rk d (leak (S.proj (.point x) a n g) (plain S (.point x) a f) (aim U x f g))

open Pod.Gens

lemma miss_small (h : S.Laws) (f : G.Expr n X Y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ x, ∀ g ∈ D.patch n, ∀ d, 0 < d → miss S f a x g d ≤ ε*d*a := by
  induction f generalizing ε with
  | prim f =>
    filter_upwards [h.proj_jet f he] with a ha x g hg d hd
    rw [miss, plain, aim]
    have eq : Expr.eval (.prim f) = G.eval f := funext (by intro z; rw [Expr.eval])
    rw [eq]
    exact ha x g hg d hd
  | const f =>
    filter_upwards [self_mem_nhdsWithin] with a ha x g hg d hd
    have hp := h.proj_pure (.point x) ha n g hg
    rw [miss, plain, aim_const, zero_leak _ hp, crk_zero]
    exact (mul_pos (mul_pos he hd) ha).le
  | add f f' i j =>
    filter_upwards [i (half_pos he), j (half_pos he)] with a hi hj x g hg d hd
    rw [miss, plain, aim_add]
    refine (leak_add ..).trans ((add_le_add (hi x g hg d hd) (hj x g hg d hd)).trans ?_)
    linarith
  | seq f f' i j =>
    filter_upwards [i (half_pos he), j (half_pos he)] with a hi hj x g hg d hd
    rw [miss, plain, aim_seq]
    refine (leak_seq ..).trans ((add_le_add (hi x g hg d hd) (hj x g hg d hd)).trans ?_)
    linarith
  | wr f Z i =>
    let r := ρ (F Z)
    have hr : 0 ≤ r := (E).W.rank_nonneg _
    have hp : 0 < r + 1 := by linarith
    have hdlt := div_pos he hp
    filter_upwards [self_mem_nhdsWithin, i hdlt] with a ha hi x g hg d hd
    rw [miss, plain, aim_wr]
    refine (leak_bind ..).trans ((mul_le_mul_of_nonneg_right (hi x g hg d hd) hr).trans ?_)
    have e : ε / (r+1) * r ≤ ε := by
      linarith [div_mul_cancel₀ ε hp.ne']
    have b := mul_le_mul_of_nonneg_right e (mul_pos hd ha).le
    change ε / (r+1) * d * a * r ≤ _
    linarith

omit [Serre.Available] [Brew] in
lemma patch_card_one (D : DiskChart) (n : ℕ) :
    (1:ℝ) ≤ (D.patch n).card := by
  have p := Finset.card_pos.mpr ⟨_,D.one_mem n⟩
  exact_mod_cast (show 1 ≤ _ from p)

omit [Serre.Available] [Brew] in
lemma patch_card (D : DiskChart) (n : ℕ) :
    (0:ℝ) < (D.patch n).card :=
  lt_of_lt_of_le zero_lt_one (patch_card_one ..)

lemma miss_at (h : S.Laws) (f : G.Expr n X Y) (d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ x, ∀ g ∈ D.patch n, miss S f a x g d ≤ ε*a := by
  rcases le_or_gt d 0 with hd|hd
  · filter_upwards [self_mem_nhdsWithin] with a ha x g _
    rw [miss, crk_nonpos _ hd]
    exact (mul_pos he ha).le
  filter_upwards [miss_small h f (div_pos he hd)] with a h' x g hg
  simpa only [div_mul_cancel₀ _ hd.ne'] using h' x g hg d hd

lemma miss_sum (h : S.Laws) (f : G.Expr n X Y) (d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ x, ∑ g ∈ D.patch n, miss S f a x g d ≤ ε*a := by
  have hp := patch_card D n
  filter_upwards [miss_at h f d (div_pos he hp)] with a h' x
  have e := Finset.sum_le_sum (h' x)
  rwa [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hp.ne'] at e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
