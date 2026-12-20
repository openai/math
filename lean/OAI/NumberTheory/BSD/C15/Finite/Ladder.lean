module

public import OAI.NumberTheory.BSD.C15.Finite.Net
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.Central.Point.Regular
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C15

open HeckeWeil.AR ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen

/-- The generic shortening chain, on arbitrary bundles. -/
structure Ladder (A : AC) where
  B : ℕ → A.Bundle
  f : ∀ i j, (B j).fiber ⟶ₒ (B i).fiber
  refl (i) : f i i = (B i).fiber.id
  comp {i j k} (h : i ≤ j) (h' : j ≤ k) :
    f i j ∘ₒ f j k = f i k
  start : (B 0).DCut

namespace Ladder
variable {A : AC}

section Images

variable (L : Ladder A)

/-- Generic image, the starting cut after i steps. -/
def J (i : ℕ) : (L.B i).DCut := (L.f 0 i).dmap L.start

theorem J_zero : L.J 0 = L.start := by rw [J, L.refl, Hom.id_dmap]

theorem dmap_J {i j : ℕ} (h : i ≤ j) : (L.f i j).dmap (L.J i) = L.J j := by
  rw [J, ← Hom.comp_dmap, L.comp (Nat.zero_le _) h, J]

end Images

section Loss

variable [A.Tensor]

/-- Absolute kernel length on specialization, for regular f. -/
def loss (P : A.Point) (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) (X : D.DCut) : ℝ :=
  len (P.dspec D X ⊓ (P.rhom B D f).dker)

variable {P : A.Point} {B C D : A.Bundle}

theorem loss_eq (f : B.fiber ⟶ₒ D.fiber) (X : D.DCut) :
    loss P B D f X = len X - len ((P.rhom B D f).dmap (P.dspec D X)) := by
  rw [loss, eq_sub_iff_add_eq, add_comm, Hom.drank, P.len_dspec]

theorem loss_id (X : B.DCut) : loss P B B B.fiber.id X = 0 := by
  rw [loss_eq, P.rhom_id, Hom.id_dmap, P.len_dspec, sub_self]

theorem loss_comp_le {g : C.fiber ⟶ₒ D.fiber} {f : B.fiber ⟶ₒ C.fiber}
    (hg : P.Regular C D g) (hf : P.Regular B C f) (X : D.DCut) :
    loss P B D (g ∘ₒ f) X ≤ loss P C D g X + loss P B C f (g.dmap X) := by
  have h : (P.rhom C D g).dmap (P.dspec D X) ≤ P.dspec C (g.dmap X) := by
    rw [Hom.dmap_le_iff_le_dcomap]
    exact hg.sync.respect (Hom.dmap_le_iff_le_dcomap.mp le_rfl)
  rw [loss_eq, loss_eq, hg.rhom_comp hf, Hom.comp_dmap, loss,
    Hom.len_dmap (f := P.rhom B C f), gap, sub_sub_eq_add_sub, add_sub_right_comm]
  exact add_le_add le_rfl (len_mono (inf_le_inf_right _ h))

end Loss

section Charge

/-- Sum over steps. -/
private def accrued (z : ℕ → ℕ → ℝ) (j : ℕ) := ∑ i ∈ Finset.range j, z i (i+1)

private theorem accrued_step (z : ℕ → ℕ → ℝ) (i : ℕ) :
    accrued z (i+1) = accrued z i + z i (i+1) := Finset.sum_range_succ _ _

private theorem blocks {z : ℕ → ℕ → ℝ} {b d l : ℕ} {v : ℝ} (hl : b*d = l)
    (hrefl : ∀ i, z i i = 0)
    (htrans : ∀ i j k, i ≤ j → j ≤ k → z i k ≤ z i j + z j k)
    (hz : ∀ i, i+d ≤ l → v ≤ z i (i+d)) :
    b*v ≤ accrued z l := by
  have grow {i j} (h : i ≤ j) : accrued z i + z i j ≤ accrued z j := by
    induction j, h using Nat.le_induction with
    | base => exact le_of_eq (by rw [hrefl, add_zero])
    | succ j hij ih =>
      rw [accrued_step]
      exact (add_le_add le_rfl (htrans i j _ hij (Nat.le_succ j))).trans
        ((add_assoc ..).symm.le.trans (add_le_add ih le_rfl))
  rw [← hl]
  suffices ∀ k, k*d ≤ l → k*v ≤ accrued z (k*d) from this _ hl.le
  intro k
  induction k with
  | zero => simp [accrued]
  | succ k ih =>
    rw [Nat.succ_mul]
    intro hk
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add (ih ((Nat.le_add_right ..).trans hk)) (hz _ hk)).trans
      (grow (Nat.le_add_right ..))

variable {ι : Type*}

/-- Telescope and exchange the sums of charges over places and steps. -/
private theorem pay {fee : ℕ → ℝ} {s : Finset ι} {t : ι → ℝ}
    {z : ι → ℕ → ℕ → ℝ} {l : ℕ} {cost : ℝ}
    (h : ∀ i, i < l → fee (i+1) + ∑ q ∈ s, t q * z q i (i+1) ≤ fee i + cost) :
    ∑ q ∈ s, t q * accrued (z q) l ≤ fee 0 - fee l + l * cost := calc
  _ = ∑ i ∈ Finset.range l, ∑ q ∈ s, t q * z q i (i+1) := by
    simp only [accrued, Finset.mul_sum]
    exact Finset.sum_comm
  _ ≤ ∑ i ∈ Finset.range l, (fee i - fee (i+1) + cost) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sub_add_eq_add_sub, le_sub_iff_add_le']
    exact h i (Finset.mem_range.mp hi)
  _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_range_sub',
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Charge

section Failure

variable [A.Tensor] {ι : Type*}

/-- Fee inequality for a single step in case of generic injectivity,
with a specified family of points and their weights. -/
def Chargeable (s : Finset ι) (P : ι → A.Point) (t : ι → ℝ)
    (B D : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) (c : ℝ) : Prop :=
  ∀ X : D.DCut, D.DGood X → X ⊓ f.dker = ⊥ →
    B.DGood (f.dmap X) ∧
      B.fee (f.dmap X) + ∑ q ∈ s, t q * loss (P q) B D f X ≤ D.fee X + c * len X

/--
From local losses for composites of steps force failure of generic
injectivity at some **single** step.

For convenience the regularity assumptions `hreg` are not restricted to
the first `l` steps. Nor are the step chargeability assumptions `hstep`,
although only the first `l` matter.
-/
theorem failure (L : Ladder A)
    {s : Finset ι} {P : ι → A.Point} {t : ι → ℝ}
    {l : ℕ} {b d : ι → ℕ} {u v c δ : ℝ}
    (ht : ∀ q ∈ s, 0 ≤ t q)
    (hdl : ∀ q ∈ s, b q * d q = l)
    (hstart : 0 < len L.start) (hgood : (L.B 0).DGood L.start)
    (hu : (L.B 0).fee L.start ≤ u * len L.start)
    (hv : ∀ X : (L.B l).DCut, (L.B l).DGood X → -v * len X ≤ (L.B l).fee X)
    (hstep : ∀ i, Chargeable s P t (L.B (i+1)) (L.B i) (L.f i (i+1)) c)
    (hreg : ∀ q ∈ s, ∀ i j, i ≤ j → (P q).Regular (L.B j) (L.B i) (L.f i j))
    (hloss : ∀ q ∈ s, ∀ i, i + d q ≤ l →
      δ * len (L.J i) ≤ loss (P q) (L.B (i + d q)) (L.B i) (L.f i (i + d q)) (L.J i))
    (hrich : u + v + l * c < ∑ q ∈ s, t q * (b q * δ)) :
    ∃ i < l, L.J i ⊓ (L.f i (i+1)).dker ≠ ⊥ := by
  by_contra! hk
  have hi : ∀ i, i ≤ l → (L.B i).DGood (L.J i) ∧ len (L.J i) = len L.start := by
    intro i
    induction i with
    | zero => intro _; rw [L.J_zero]; exact ⟨hgood, rfl⟩
    | succ i ih =>
      intro hil
      obtain ⟨hg, hlen⟩ := ih (Nat.le_of_lt hil)
      rw [← L.dmap_J (Nat.le_succ i)]
      exact ⟨(hstep i (L.J i) hg (hk i hil)).1,
        by rw [Hom.len_dmap, gap, hk i hil, DCut.len_bot, sub_zero, hlen]⟩
  let z (q : ι) (i j : ℕ) := loss (P q) (L.B j) (L.B i) (L.f i j) (L.J i)
  have hb (q : ι) (hq : q ∈ s) : b q * (δ * len L.start) ≤ accrued (z q) l := by
    refine blocks (hdl q hq) (fun i => ?_) ?_ ?_
    · dsimp only [z]
      rw [L.refl, loss_id]
    · intro i j k hij hjk
      dsimp only [z]
      rw [← L.comp hij hjk, ← L.dmap_J hij]
      exact loss_comp_le (hreg q hq _ _ hij) (hreg q hq _ _ hjk) (L.J i)
    · intro i h
      rw [← (hi i ((Nat.le_add_right ..).trans h)).2]
      exact hloss q hq i h
  have hv' := hv (L.J l) (hi l le_rfl).1
  rw [(hi l le_rfl).2] at hv'
  refine (mul_lt_mul_of_pos_right hrich hstart).not_ge ?_
  calc
    _ ≤ ∑ q ∈ s, t q * accrued (z q) l := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb q hq) (ht q hq)
    _ ≤ (L.B 0).fee (L.J 0) - (L.B l).fee (L.J l) + l * (c * len L.start) := by
      apply pay (fee := fun i => (L.B i).fee (L.J i))
      intro i hil
      rw [← L.dmap_J (Nat.le_succ i), ← (hi i hil.le).2]
      exact (hstep i (L.J i) (hi i hil.le).1 (hk i hil)).2
    _ ≤ _ := by
      rw [L.J_zero, add_mul (u + v), add_mul u, mul_assoc (l : ℝ), ← sub_neg_eq_add (u * _),
        ← neg_mul]
      exact add_le_add (sub_le_sub hu hv') le_rfl

end Failure

end Ladder

/-! ## Preparing a net -/

namespace PK.Net
open Real Filter

/-- Length of one block at prime q. -/
def block (N : Net) (n : ℕ) (q : Nat.Primes) : ℕ :=
  N.h / N.r q * n

theorem mul_block (N : Net) (n : ℕ) {q : Nat.Primes} (hq : q ∈ N.ps) :
    N.r q * N.block n q = N.h * n := by
  rw [block, ← mul_assoc, Nat.mul_div_cancel' (N.dvd hq)]

theorem block_pos (N : Net) {n : ℕ} (hn : 0 < n) {q : Nat.Primes} (hq : q ∈ N.ps) :
    0 < N.block n q :=
  Nat.pos_of_mul_pos_left (by rw [N.mul_block n hq]; exact Nat.mul_pos N.pos hn :
    0 < N.r q * N.block n q)

/-- Exponent budget for `Net.kill` on a block. -/
theorem block_depth (N : Net) (n : ℕ) {q : Nat.Primes} (hq : q ∈ N.ps) :
    ↑(N.r q) * (↑(N.block n q) / (2 * N.h)) = (n : ℚ) / 2 := by
  rw [← mul_div_assoc, ← Nat.cast_mul, N.mul_block n hq, Nat.cast_mul,
    mul_comm _ (n : ℚ), mul_div_mul_right _ _ (by exact_mod_cast N.pos.ne')]

/-- Numeric hypothesis for `Ladder.failure`, for a schedule of at most
m/2 steps. Each prime q has its own consecutive partition of the ladder
into b(q) blocks. We will use the **same** net for all sufficiently
large starting widths m. -/
def Rich (N : Net) (n : ℕ) (ρ R H C : ℝ) (m : ℕ) : Prop :=
  ∃ (l : ℕ) (b : Nat.Primes → ℕ), 2 * l ≤ m ∧
    (∀ q ∈ N.ps, b q * N.block n q = l) ∧
    R * m + H * m + l * C <
      ∑ q ∈ N.ps, (ρ * log q) * (b q * 0.98)

private theorem repetitions {u m : ℕ} (hu : 0 < u) (hm : 2*u ≤ m) :
    ∃ k, 0 < k ∧ 2 * (k*u) ≤ m ∧ m ≤ k*u * 4 := by
  let k := m / (2*u)
  have hp : 0 < 2*u := by omega
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  refine ⟨k, hk, ?_, ?_⟩
  · rw [mul_left_comm]
    exact Nat.div_mul_le_self ..
  · have ha : m < (k+1) * (2*u) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    calc
      _ ≤ (k*2) * (2*u) := ha.le.trans (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring

theorem exists_rich {good : Nat.Primes → Prop} (hg : ∀ᶠ q in cofinite, good q)
    {n : ℕ} (hn : 0 < n) {ρ R H : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R) (hH : 0 ≤ H) (C : ℝ) :
    ∃ N : Net, (∀ q ∈ N.ps, good q) ∧ ∀ᶠ m in atTop, N.Rich n ρ R H C m := by
  obtain ⟨N, hgood, hsum⟩ := exists_large hg (((R+H)*4 + C)*n / (ρ*0.98))
  refine ⟨N, hgood, ?_⟩
  filter_upwards [eventually_ge_atTop (2*(N.h*n))] with m hm
  obtain ⟨k, hk, hk₁, hk₂⟩ := repetitions (Nat.mul_pos N.pos hn) hm
  refine ⟨k*(N.h*n), fun q => k * N.r q, hk₁, fun q hq => ?_, ?_⟩
  · rw [mul_assoc, N.mul_block n hq]
  · rw [div_mul_eq_mul_div, div_lt_iff₀' (by positivity)] at hsum
    have hm' : (m : ℝ) ≤ ↑(k*(N.h*n)) * 4 := by exact_mod_cast hk₂
    calc
      _ ≤ (R+H) * (↑(k*(N.h*n)) * 4) + ↑(k*(N.h*n)) * C := by
        rw [← add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hm' (add_nonneg hR hH)) le_rfl
      _ = k * (((R+H)*4 + C)*n*N.h) := by rw [Nat.cast_mul, Nat.cast_mul]; ring
      _ < k * (ρ * 0.98 * ∑ q ∈ N.ps, N.r q * log q) :=
        mul_lt_mul_of_pos_left hsum (by exact_mod_cast hk)
      _ = _ := by
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Nat.cast_mul]
        ring

end PK.Net
end OAI.NumberTheory.BSD.C15
