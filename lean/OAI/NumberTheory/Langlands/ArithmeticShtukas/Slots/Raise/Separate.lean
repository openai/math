module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.ThinJet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Kit
import Mathlib.Tactic.Linarith

/-!
# Asymptotic independence of patches

Patches are separated nearly isomorphically by some word.
Subtract its point action at one new patch j. This allows adding j
to a list of constraints (rows kept zero), while still having
asymptotically full length at a different patch i; see
`separate_rows`. Thus the joint kernel of the entire patch list
is small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

open Filter Topology
variable [Serre.Available.{0}] [Brew]
variable {I : Type} {U : UFrame I} {B : Cloud}
local notation "E" => U.brew (fun _ => B)
variable {D : DiskChart} {G : Pod.Gens B D} {S : Seed U G}

namespace Kit
variable [B.Central] (k : Kit S)
variable {a l s : ℝ}
variable {X Y : B.N} {n : ℕ}
local notation "rk" => Wires.crk (Cloud.W E)
local notation "ℓ" => Length.sb (len (Cloud.C E))
local notation "tips" => 𝓝[>] (0:ℝ)

def strip (r u : ℝ) (x : I → D.Pt) : Prop :=
  ∀ i, r ≤ D.val (x i) ∧ D.val (x i) ≤ u

variable {r d : ℝ}

include k

private lemma step [DecidableEq D.Spin] (hr : 0 < r) (u : ℝ) (hd : 0 < d)
    (p : Finset D.Spin) (i j : D.Spin) (hi : i ∈ D.patch n)
    (hn : i ∉ insert j p) (hp : insert j p ⊆ D.patch n)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ x, strip r u x →
      branch (S.proj (.point x) a n) d p i ≤
        branch (S.proj (.point x) a n) d (insert j p) i + ε*a := by
  have hj := hp (Finset.mem_insert_self ..)
  have ne : i ≠ j := by rintro rfl; exact hn (Finset.mem_insert_self ..)
  obtain ⟨X,Y,_,⟨f,rfl⟩,mx,my,hf⟩ :=
    k.sep n i j hi hj ne d (ε/2) r u hd (half_pos he) hr
  filter_upwards [self_mem_nhdsWithin, miss_sum k.h f d (mul_pos (half_pos he) mx)] with
    a ha h x hx
  change 0 < a at ha
  have bound : d * B.W.rank X - rk d (aim U x f i - aim U x f j) ≤ ε/2 * B.W.rank X := by
    have t := aim_diff U x (fun l => hf _ (hx l).1 (hx l).2)
    linarith only [t]
  have loss := mul_le_mul_of_nonneg_left bound (div_pos ha (patch_card D n)).le
  have loss' := loss.trans (mul_le_mul_of_nonneg_right
    (div_le_self ha.le (patch_card_one ..)) (mul_pos (half_pos he) mx).le)
  have step := separate_rows (S.proj (.point x) a n) (plain S (.point x) a f)
    (aim U x f) d (D.patch n) (k.h.proj_pure _ ha n) p i j hi hn hp
  rw [rank_F, rank_F, ← my, k.rank_patch ha hi, max_eq_left hd.le] at step
  specialize h x
  unfold miss at h
  apply le_of_mul_le_mul_right _ mx
  exact step.trans ((add_le_add (add_le_add_right loss' _) h).trans (by linarith))

private lemma free_branch (hr : 0 < r) (u : ℝ) (hd : 0 < d)
    (p : Finset D.Spin) (i : D.Spin) (hi : i ∈ D.patch n)
    (hn : i ∉ p) (hp : p ⊆ D.patch n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ x, strip r u x →
      d * (a / (D.patch n).card) ≤ branch (S.proj (.point x) a n) d p i + ε*a := by
  classical
  induction p using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards [self_mem_nhdsWithin] with a ha x _
    rw [branch, knot, joint, Finset.inf_empty, Mor.push_top, ← Length.rk,
      (len _).rk_epic (k.h.proj_epic _ ha _ _ hi d), (E).W.len_eval,
      k.rank_patch ha hi, max_eq_left hd.le]
    exact le_add_of_nonneg_right (mul_pos he ha).le
  | @insert j p _ ih =>
    specialize ih (fun h => hn (Finset.mem_insert_of_mem h))
      ((Finset.subset_insert ..).trans hp) (half_pos he)
    filter_upwards [ih, k.step hr u hd p i j hi hn hp (half_pos he)] with a h t x hx
    linarith only [h x hx, t x hx]

private lemma joint_pass (hr : 0 < r) (u : ℝ) (hd : 0 < d)
    (p : Finset D.Spin) (hp : p ⊆ D.patch n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ x, strip r u x →
      ℓ (knot (S.proj (.point x) a n) d p) ≤
        d * (a - p.card * (a / (D.patch n).card)) + ε*a := by
  classical
  induction p using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards [self_mem_nhdsWithin] with a ha x _
    rw [knot, joint, Finset.inf_empty, Length.sb_top, (E).W.len_eval,
      k.rank ha, max_eq_left hd.le, Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero]
    exact le_add_of_nonneg_right (mul_pos he ha).le
  | @insert i p hn ih =>
    have hi := hp (Finset.mem_insert_self ..)
    have s := (Finset.subset_insert ..).trans hp
    filter_upwards [ih s (half_pos he), k.free_branch hr u hd p i hi hn s (half_pos he)]
      with a h t x hx
    rw [knot_insert, ← branch, Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    linarith only [h x hx, t x hx]

lemma plain_joint (hr : 0 < r) (u : ℝ) (d : ℝ)
    (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in tips, ∀ x, strip r u x →
      ℓ (knot (S.proj (.point x) a n) d (D.patch n)) ≤ ε*a := by
  rcases le_or_gt d 0 with hd|hd
  · filter_upwards [self_mem_nhdsWithin] with a ha x _
    refine ((len _).sb_le _).trans ?_
    rw [(E).W.len_eval, max_eq_right hd, zero_mul]
    exact (mul_pos he ha).le
  filter_upwards [k.joint_pass hr u hd (D.patch n) le_rfl he] with a h x hx
  simpa only [mul_div_cancel₀ _ (patch_card D n).ne', sub_self, mul_zero, zero_add]
    using h x hx

end Kit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
